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
# Univariate Polynomial Core WPs (`BRep/Proofs/VKernelAlgPoly1CoreWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_poly1_prim_part_wp` (content stripping by positive `gcd(|c_k|)`).
2. `brep_vkalg_poly1_pseudo_rem_wp` (exact positive-multiplier integer pseudo-remainder).
3. `brep_vkalg_poly1_div_exact_wp` (exact division `A / B` in `Z[x]`, fail-closed if rem ≠ 0).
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

/-! ## 1. Shared Local Helpers for Poly1 Core Loops -/

private theorem vk_p1c_zero_in_arena {st : VkAlgArenaState} (hWf : st.Wf) :
    VkAlgNumInArena st ⟨0, 0, 0, 0⟩ := by
  have h1 := hWf.1; have h2 := hWf.2.1; have h3 := hWf.2.2.1
  exact ⟨by dsimp; omega, vkAlgNumWf_mk (by omega) (by omega) (by omega)
    (fun _ => rfl) (fun _ h => by omega) (fun h => by omega)⟩

private theorem vk_p1c_load_limb0 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {g : VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hIn : VkAlgNumInArena st g) (hg1 : g.len = 1) (hOffLt : g.off < 2 ^ 64)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ F) m) :
    loadVal m i64 arenaPtr = some limbsPtr ∧
    loadVal m i64 (limbsPtr + BitVec.ofNat 64 g.off * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (st.limbs.getD g.off 0)) := by
  unfold VkAlgArenaPrefixAt at hm
  obtain ⟨_, hmAr⟩ := vkAlgArenaLimbsAt_open
    (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hLen := hWf.1; have hLLen := hWf.2.2.1; have hIn1 := hIn.1
  have hIdx : g.off < st.limbs.length := by omega
  have hLdLP : loadVal m i64 arenaPtr = some limbsPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m)
  refine ⟨hLdLP, ?_⟩
  rw [vkAlg_bv64_mul8, vkAlg_bv64_ofNat_toNat hOffLt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hIdx, Option.getD_some]
  exact vkAlgU64ArrayAt_load hIdx (fperm% hmAr : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) m)

private theorem vk_p1c_close_buf_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr : BitVec 64}
    {outCap : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {done : List VkAlgNumModel} {mR mE : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hDoneLe : done.length ≤ outCap)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
        (4 * (outCap - done.length)) ⋆ Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) mE := by
  have hSlot := vkAlgPoly1BufSlot_repack hOutCapLe hDoneLe
    (fperm% hm : (array64 outPtr _ ⋆ VkAlgNumArrayAt outCPtr done ⋆
      VkAlgWordSlots _ _ ⋆ _) mE)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hSlot : (_ ⋆ Eq mR) mE))

private theorem vk_p1c_empty_buf_ok {arenaPtr limbsPtr tmpPtr outPtr outCPtr : BitVec 64}
    {outCap : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {mR m : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m) :
    storeOk m i64 (outPtr + 8#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufAt outPtr outCPtr outCap st [] ⋆ R)
      (storeMem m i64 (outPtr + 8#64) 0#64) := by
  obtain ⟨okL0, hmL0⟩ := store_array64 0#64 (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmL0
  have hNilM : (VkAlgNumArrayAt outCPtr [] ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * 0)) (4 * (outCap - 0)) ⋆
      array64 outPtr [outCPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ Eq mR)
      (storeMem m i64 (outPtr + 8#64) 0#64) := by
    rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero, emp_sep]
    exact fperm% hmL0
  have hPack := vkAlgPoly1BufSlot_pack (st := st) (xs := []) (dlen := 0)
    hOutCapLe (Nat.le_refl 0) (Nat.zero_le _) (fun _ h => by simp at h)
    (fun h => by omega) (fperm% hNilM)
  exact ⟨okL0, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hPack : (_ ⋆ Eq mR) _))⟩

private theorem vk_p1c_split_out_slot {outCPtr : BitVec 64} {outCap len : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hLt : len < outCap)
    (hm : (VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * len)) (4 * (outCap - len)) ⋆ F) m) :
    (VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * len)) ⋆
     VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (len + 1))) (4 * (outCap - (len + 1))) ⋆
     F) m := by
  have hSp := vkAlgWordSlots_split_sep (n := 4 * (outCap - len)) 4 (by omega) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * len + 8 * 4 = 32 * (len + 1) by omega,
    show 4 * (outCap - len) - 4 = 4 * (outCap - (len + 1)) by omega] at hSp
  unfold VkAlgNumSlot; exact hSp

private theorem vk_p1c_join_out_slot {outCPtr : BitVec 64} {outCap len : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hLt : len < outCap)
    (hm : (VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * len)) ⋆
           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (len + 1))) (4 * (outCap - (len + 1))) ⋆
           F) m) :
    (VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * len)) (4 * (outCap - len)) ⋆ F) m := by
  unfold VkAlgNumSlot at hm
  rw [show 32 * (len + 1) = 32 * len + 8 * 4 by omega, ← vkAlg_bv64_add_ofNat,
    show 4 * (outCap - (len + 1)) = 4 * (outCap - len) - 4 by omega] at hm
  exact vkAlgWordSlots_join_sep (base := outCPtr + BitVec.ofNat 64 (32 * len))
    (n := 4 * (outCap - len)) 4 (by omega) hm

private theorem vk_p1c_close_raw_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr : BitVec 64}
    {outCap : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {mR m1 : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m1) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m1 := by
  obtain ⟨mA, mB', hu, hdj, hA, hB'⟩ := sep_iff.mp
    (fperm% hm : ((array64 outPtr _ ⋆ VkAlgWordSlots outCPtr (4 * outCap)) ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ Eq mR)) m1)
  have hS : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ Eq mR)) m1 :=
    sep_iff.mpr ⟨mA, mB', hu, hdj, ⟨hOutCapLe, oldOutLen, outPad, hA⟩, hB'⟩
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hS : (_ ⋆ Eq mR) m1))

private theorem vk_p1c_open_p1buf {arenaPtr limbsPtr tmpPtr outPtr outCPtr : BitVec 64}
    {outCap : Nat} {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m) :
    ∃ (mR : Mem 64) (oldOutLen outPad : BitVec 64),
      R mR ∧ outCap ≤ vkAlgMaxPoly1Len ∧ st.Wf ∧
      loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) ∧
      loadVal m i64 (arenaPtr + 24#64) = some tmpPtr ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
       array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
       VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m := by
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨mB, mRestB, huB, hdjB, ⟨hOutCapLe, oldOutLen, outPad, hOutSep⟩, hRestB⟩ := sep_iff.mp
    (fperm% hmEq0 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m)
  have hmOpen0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutSep, hRestB⟩)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% (vkAlg_prefix12_open_limbs (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)) :
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  exact ⟨mR, oldOutLen, outPad, hRm, hOutCapLe, hWf,
    by simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmOpen0 : (array64 outPtr _ ⋆ _) m),
    by simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m),
    hmOpen0⟩

private theorem vk_p1c_trim_store_pack {arenaPtr limbsPtr tmpPtr outPtr outCPtr : BitVec 64}
    {outCap dlen : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {done : List VkAlgNumModel} {mR ml : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hDLe : dlen ≤ done.length) (hDoneLe : done.length ≤ outCap)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st n)
    (hTop : ∀ hp : 0 < dlen, 0 < (done[dlen - 1]'(by omega)).len)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
        (4 * (outCap - done.length)) ⋆ Eq mR) ml) :
    storeOk ml i64 (outPtr + 8#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufAt outPtr outCPtr outCap st (done.take dlen) ⋆ R)
      (storeMem ml i64 (outPtr + 8#64) (BitVec.ofNat 64 dlen)) := by
  obtain ⟨okLen, hmLen⟩ := store_array64 (BitVec.ofNat 64 dlen) (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) ml)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmLen
  have hPack := vkAlgPoly1BufSlot_pack (st := st) (xs := done) (dlen := dlen)
    hOutCapLe hDLe hDoneLe (fun n hn => hDoneIn n (List.mem_of_mem_take hn))
    (fun hp => by simpa [List.getElem_take] using hTop hp) (fperm% hmLen)
  exact ⟨okLen, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hPack : (_ ⋆ Eq mR) _))⟩

/-! ## 2. Function 11a: `brep_vkalg_poly1_prim_part_wp` -/

public theorem brep_vkalg_poly1_prim_part_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hGcd : Γ.Has "brep_vkalg_bi_gcd" brepVkAlgBiGcdSpec)
    (hDivEx : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec) :
    ∀ xs m Q X, brepVkAlgPoly1PrimPartSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly1_prim_part.body xs m Q X := by
  dsimp [brep_vkalg_poly1_prim_part]
  rintro ⟨arenaPtr, pPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, outCPtr, st, poly, outCap, R, hCoeffsIn, hm0, hRoR, hQ⟩
  unfold Func.wp brep_vkalg_poly1_prim_part_body
  obtain ⟨mR, oldOutLen, outPad, hRm, hOutCapLe, hWf, hLdOCap, hLdTmp, hmOpen0⟩ :=
    vk_p1c_open_p1buf hm0
  have hPRoR := hRoR mR hRm
  have hPRo := vkAlgPoly1RoAt_lift (fperm% hmOpen0 : (_ ⋆ Eq mR) m) hPRoR
  rcases hPRo with ⟨cPtr, hPLenLeCap, hPCapLeMax, _, hLdC, hLdPLen, hLdPCap, _, _, hCArr⟩
  have hP40 := vkAlg_prefix12_open4 (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
  have hI5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩; have hP40Hide : VkAlgHide _ := ⟨hP40⟩
  clear hmOpen0 hP40 hm0
  sym =>
    ftactic => apply vkAlg_wp_load64 hLdPLen
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPCap
    fsteps_nogrp
    · ftactic =>
        obtain ⟨okL0, hmOk⟩ := vk_p1c_empty_buf_ok hRm hOutCapLe hmOpenHide.val
        apply vkAlg_wp_store64_imm okL0
        exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
          (fun _ => ⟨[], hmOk⟩) (fun h => absurd rfl h)
    · ftactic =>
        have hPLen64 := vkAlg_bv64_ofNat_toNat (n := poly.coeffs.length) (by omega)
        have hOutCap64 := vkAlg_bv64_ofNat_toNat (n := outCap) (by omega)
        apply vkAlg_wp_load64 hLdOCap; sym =>
          fsteps_nogrp
          · ftactic => exact hRet5
          · ftactic =>
              have hPLenLeOut : poly.coeffs.length ≤ outCap := by
                have hM1 : poly.coeffs.length % 2 ^ 64 = poly.coeffs.length :=
                  Nat.mod_eq_of_lt (by omega)
                have hM2 : outCap % 2 ^ 64 = outCap := Nat.mod_eq_of_lt (by omega); omega
              let g0 : VkAlgNumModel := ⟨0, 0, 0, 0⟩
              obtain ⟨og0, og1, og2, og3, hmG0⟩ := vkAlgNumSlot_store g0
                (by decide) (by decide) (by decide) (by decide)
                (fperm% hP40Hide.val : (VkAlgNumSlot (tmpPtr + 128#64) ⋆ _) m)
              have hmG0Hide : VkAlgHide _ := ⟨hmG0⟩; clear hmG0
              apply vkAlg_wp_load64 hLdTmp; sym =>
                fsteps_nogrp; ftactic => (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm og0
                fsteps_nogrp; ftactic => (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm og1
                fsteps_nogrp; ftactic => (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm og2
                fsteps_nogrp; ftactic =>
                  (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm og3
                  apply wp_join_group (ts := [i64]) (P := fun (_kOut, ()) mG =>
                    ∃ (stG : VkAlgArenaState) (g : VkAlgNumModel),
                      stG.Wf ∧ st.Extends stG ∧ VkAlgNumInArena stG g ∧
                      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stG 4 ⋆
                       VkAlgNumAt (tmpPtr + 128#64) g ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
                       VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
                       VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                       array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
                       VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) mG)
                  · rintro _Jbrk ⟨_kOut, ⟨⟩⟩ mG ⟨stG, g, hWfG, hExtG, hInG, hmG⟩
                    have hGRo := vkAlgNumAt_to_ro
                      (fperm% hmG : (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) mG)
                    have hmGHide : VkAlgHide _ := ⟨hmG⟩; clear hmG
                    apply wp_join_group (ts := [i64]) (P := fun (isOne, ()) mI =>
                      mG = mI ∧ (isOne = 0#64 ∨ isOne = 1#64))
                    · rintro _Jiso ⟨isOne, ⟨⟩⟩ mI ⟨rfl, _hIso⟩
                      floop_inv
                        (inv := fun (k, ()) ml =>
                          k.toNat ≤ poly.coeffs.length ∧
                          ∃ (st' : VkAlgArenaState) (done : List VkAlgNumModel),
                            st'.Wf ∧ stG.Extends st' ∧ done.length = k.toNat ∧
                            (∀ n ∈ done, VkAlgNumInArena st' n) ∧
                            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆
                             VkAlgNumAt (tmpPtr + 128#64) g ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
                             VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
                             VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                             array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
                             VkAlgNumArrayAt outCPtr done ⋆
                             VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
                               (4 * (outCap - done.length)) ⋆ Eq mR) ml)
                        (μ := fun (k, ()) => poly.coeffs.length - k.toNat)
                      · fjump
                        refine ⟨Nat.zero_le _, stG, [], hWfG, vkAlgArenaExtends_refl stG, rfl,
                          fun _ h => by simp at h, ?_⟩
                        simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero,
                          vkAlgNumArrayAt_nil, BitVec.add_zero]
                        exact fperm% hmGHide.val
                      · rename_i ml ih2 hKLe2 st' done hWf' hExt' hDoneLen hDoneIn hmL
                        have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hKLt : k.toNat < poly.coeffs.length := by omega
                              have hK1 : (k + 1).toNat = k.toNat + 1 := by
                                change (k + 1#64).toNat = _
                                exact vkAlg_bv64_add1_toNat (x := k) (by omega)
                              have hPRoL := vkAlgPoly1RoAt_lift
                                (fperm% hmLHide.val : (_ ⋆ Eq mR) ml) hPRoR
                              rcases hPRoL with ⟨cPtrL, _, _, _, hLdCL, _, _, _, _, hCArrL⟩
                              let ck := poly.coeffs[k.toNat]'hKLt
                              have hCkRo := hCArrL k.toNat hKLt
                              have hLdCkLen : loadVal ml i64
                                  (cPtrL + k * (32 : BitVec 64) + 8#64) =
                                  some (BitVec.ofNat 64 ck.len) := by
                                rw [vkAlg_bv64_mul32]; exact hCkRo.2.2.2.2.2.1
                              have hLdOC : loadVal ml i64 outPtr = some outCPtr := by
                                simpa using loadVal_array64 (i := 0) (by simp)
                                  (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                              apply wp_join_group (ts := []) (P := fun () mStep =>
                                ∃ (st2 : VkAlgArenaState) (dEl : VkAlgNumModel),
                                  st2.Wf ∧ st'.Extends st2 ∧ VkAlgNumInArena st2 dEl ∧
                                  (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st2 4 ⋆
                                   VkAlgNumAt (tmpPtr + 128#64) g ⋆
                                   VkAlgNumSlot (tmpPtr + 160#64) ⋆
                                   VkAlgNumSlot (tmpPtr + 192#64) ⋆
                                   VkAlgNumSlot (tmpPtr + 224#64) ⋆
                                   VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                                   array64 outPtr
                                     [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
                                   VkAlgNumArrayAt outCPtr (done ++ [dEl]) ⋆
                                   VkAlgWordSlots
                                     (outCPtr + BitVec.ofNat 64 (32 * (done.length + 1)))
                                     (4 * (outCap - (done.length + 1))) ⋆ Eq mR) mStep)
                              · rintro _Js ⟨⟩ mStep ⟨st2, dEl, hWf2, hExt2, hInEl, hmStep⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hK1]; omega
                                  · ftactic =>
                                      obtain ⟨hDoneIn2, _⟩ :=
                                        vkAlgListNumInArena_extends hWf' hWf2 hExt2 hDoneIn
                                      refine ⟨by rw [hK1]; omega, st2, done ++ [dEl], hWf2,
                                        vkAlgArenaExtends_trans hExt' hExt2,
                                        by rw [hK1]; simp [hDoneLen],
                                        fun n hn => by
                                          simp only [List.mem_append, List.mem_singleton] at hn
                                          rcases hn with hn | rfl
                                          · exact hDoneIn2 n hn
                                          · exact hInEl,
                                        by rw [List.length_append, List.length_singleton]
                                           exact fperm% hmStep⟩
                              intro Js hJs
                              apply wp_join_group (ts := []) (P := fun () mC => ml = mC)
                              · rintro _Jcp ⟨⟩ mC rfl
                                sym =>
                                  ftactic => apply vkAlg_wp_load64 hLdOC
                                  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCL
                                  fsteps_nogrp; ftactic =>
                                    have hSp := vk_p1c_split_out_slot (by omega)
                                      (fperm% hmLHide.val :
                                        (VkAlgWordSlots _ (4 * (outCap - done.length)) ⋆ _) ml)
                                    rw [vkAlg_bv64_mul32, ← hDoneLen]
                                    apply wp_call_of_spec; apply hCopy
                                    dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                                    refine ⟨ck, _, fperm% hSp, fun mF hmF => by
                                      rw [vkAlg_bv64_mul32]
                                      exact vkAlg_poly1Ro_elem_at hKLt hPRoR (fperm% hmLHide.val)
                                        hLdCL (fperm% hmF), ?_⟩
                                    intro m2 hm2
                                    have hSnoc := vkAlgNumArrayAt_snoc (xs := done)
                                      (x := { ck with pad := 0 })
                                      (fperm% hm2 : (VkAlgNumArrayAt outCPtr done ⋆
                                        VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * done.length))
                                          { ck with pad := 0 } ⋆ _) m2)
                                    obtain ⟨hInCk', _⟩ := vkAlgNumInArena_extends hWf hWf'
                                      (vkAlgArenaExtends_trans hExtG hExt')
                                      (hCoeffsIn ck (List.getElem_mem hKLt))
                                    apply hJs
                                    exact ⟨st', { ck with pad := 0 }, hWf',
                                      vkAlgArenaExtends_refl st', vkAlgNumInArena_zeroPad hInCk',
                                      fperm% hSnoc⟩
                              intro Jcp hJcp
                              sym =>
                                fsteps_nogrp
                                · ftactic => rfl
                                · ftactic =>
                                    apply vkAlg_wp_load64 hLdCL; sym =>
                                      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCkLen
                                      fsteps_nogrp
                                      · ftactic => rfl
                                      · ftactic =>
                                          apply vkAlg_wp_load64 hLdCL; sym =>
                                            fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdOC
                                            fsteps_nogrp; ftactic =>
                                              have hSp := vk_p1c_split_out_slot (by omega)
                                                (fperm% hmLHide.val :
                                                  (VkAlgWordSlots _
                                                    (4 * (outCap - done.length)) ⋆ _) ml)
                                              obtain ⟨hInCk', _⟩ := vkAlgNumInArena_extends hWf hWf'
                                                (vkAlgArenaExtends_trans hExtG hExt')
                                                (hCoeffsIn ck (List.getElem_mem hKLt))
                                              obtain ⟨hInG', _⟩ :=
                                                vkAlgNumInArena_extends hWfG hWf' hExt' hInG
                                              (try dsimp only)
                                              rw [hI4, vkAlg_bv64_mul32, vkAlg_bv64_mul32,
                                                ← hDoneLen]
                                              apply wp_call_of_spec; apply hDivEx
                                              dsimp only [vals, Arg.val, brepVkAlgBiDivExactSpec]
                                              refine ⟨limbsPtr, tmpPtr, st', ck, g, _, hInCk',
                                                hInG', fperm% hSp, fun mF hmF => ⟨by
                                                  rw [hDoneLen]
                                                  exact vkAlg_poly1Ro_elem_at hKLt hPRoR
                                                    (fperm% hmLHide.val) hLdCL (fperm% hmF),
                                                  vkAlgNumAt_to_ro (fperm% hmF :
                                                    (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) mF)⟩, ?_⟩
                                              intro rc2 st2 m2 hRc2 hWf2 hExt2 h2Ok h2Err
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hNe2 : rc2 ≠ 1#64 := by assumption
                                                    have s0 := vkAlgNumAt_to_slot_sep
                                                      (fperm% (h2Err hNe2) :
                                                        (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) m2)
                                                    have hTJ := vk_p1c_join_out_slot (by omega)
                                                      (fperm% s0)
                                                    have h12 := vkAlg_prefix12_close4 (fperm% hTJ)
                                                    exact hQ rc2 st2 m2
                                                      (vkAlg_statusOk_of_1356 hRc2)
                                                      hWf2 (vkAlgArenaExtends_trans
                                                        (vkAlgArenaExtends_trans hExtG hExt') hExt2)
                                                      (fun h => absurd h hNe2)
                                                      (fun _ => vk_p1c_close_buf_err hRm hOutCapLe
                                                        (by omega) (fperm% h12))
                                                · ftactic =>
                                                    obtain ⟨qEl, hInQ, _, hm2⟩ :=
                                                      h2Ok (by assumption)
                                                    have hSnoc := vkAlgNumArrayAt_snoc (xs := done)
                                                      (x := qEl) (fperm% hm2 :
                                                        (VkAlgNumArrayAt outCPtr done ⋆
                                                         VkAlgNumAt
                                                           (outCPtr + BitVec.ofNat 64
                                                             (32 * done.length)) qEl ⋆ _) m2)
                                                    exact ⟨st2, qEl, hWf2, hExt2, hInQ,
                                                      fperm% hSnoc⟩
                          · ftactic =>
                              have hDoneFull : done.length = poly.coeffs.length := by
                                have hM : poly.coeffs.length % 2 ^ 64 = poly.coeffs.length :=
                                  Nat.mod_eq_of_lt (by omega)
                                omega
                              floop_inv
                                (inv := fun (plen2, ()) mlT =>
                                  ml = mlT ∧ plen2.toNat ≤ done.length)
                                (μ := fun (plen2, ()) => plen2.toNat)
                              · fjump; exact ⟨rfl, by rw [hPLen64]; omega⟩
                              · rename_i ihT hPLeT
                                apply wp_join_group (ts := []) (P := fun () mF =>
                                  ml = mF ∧
                                  (∀ hp : 0 < plen2.toNat,
                                    0 < (done[plen2.toNat - 1]'(by omega)).len))
                                · rintro _Jt ⟨⟩ mF ⟨rfl, hTop⟩
                                  sym => fsteps_nogrp; ftactic =>
                                    have hPBv : plen2 = BitVec.ofNat 64 plen2.toNat :=
                                      BitVec.eq_of_toNat_eq
                                        (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                                    have s0 := vkAlgNumAt_to_slot_sep (fperm% hmLHide.val :
                                      (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) ml)
                                    have h12 := vkAlg_prefix12_close4 (fperm% s0)
                                    obtain ⟨okLen, hmFin⟩ := vk_p1c_trim_store_pack hRm hOutCapLe
                                      hPLeT (by omega) hDoneIn hTop (fperm% h12)
                                    rw [hPBv]; apply vkAlg_wp_store64 okLen
                                    exact hQ 1#64 st' _ vkAlg_statusOk_1 hWf'
                                      (vkAlgArenaExtends_trans hExtG hExt')
                                      (fun _ => ⟨done.take plen2.toNat, hmFin⟩)
                                      (fun h => absurd rfl h)
                                intro Jt hJt
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hDPos : 0 < plen2.toNat := by
                                        have : (0 : BitVec 64).toNat = 0 := rfl; omega
                                      have hDm1 : (plen2 - 1).toNat = plen2.toNat - 1 := by
                                        change (plen2 - 1#64).toNat = _
                                        exact vkAlg_bv64_sub1_toNat hDPos
                                      have hLdOC : loadVal ml i64 outPtr = some outCPtr := by
                                        simpa using loadVal_array64 (i := 0) (by simp)
                                          (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                                      have hDoneRo := vkAlgNumArrayAt_to_ro (by omega)
                                        (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr done ⋆ _) ml)
                                      have hElRo := hDoneRo.2 (plen2.toNat - 1) (by omega)
                                      have hLdElLen : loadVal ml i64
                                          (outCPtr + (plen2 - 1) * (32 : BitVec 64) + 8#64) =
                                          some (BitVec.ofNat 64
                                            (done[plen2.toNat - 1]'(by omega)).len) := by
                                        rw [vkAlg_bv64_mul32, hDm1]; exact hElRo.2.2.2.2.2.1
                                      apply vkAlg_wp_load64 hLdOC; sym => fsteps_nogrp; ftactic =>
                                      apply vkAlg_wp_load64 hLdElLen; sym =>
                                        fsteps_nogrp
                                        · ftactic => rw [hDm1]; omega
                                        · ftactic => exact ⟨rfl, by rw [hDm1]; omega⟩
                                        · ftactic =>
                                            exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos
                                              (by assumption : BitVec.ofNat 64 _ ≠ 0)⟩
                                  · ftactic =>
                                      have hD0 : plen2.toNat = 0 := by
                                        have : (0 : BitVec 64).toNat = 0 := rfl; omega
                                      exact ⟨rfl, fun hp => by omega⟩
                    intro Jiso hJiso
                    sym =>
                      fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI4]; apply vkAlg_wp_load64 hGRo.2.2.2.2.2.1
                      fsteps_nogrp
                      · ftactic =>
                          have hg1 := vkAlg_bv64_eq1_nat hGRo.2.1
                            (by assumption : BitVec.ofNat 64 g.len = 1)
                          obtain ⟨hLdLP, hLdLimb0⟩ := vk_p1c_load_limb0 hWfG hInG hg1 hGRo.1
                            (fperm% hmGHide.val)
                          apply vkAlg_wp_load64 hLdLP; sym =>
                            fsteps_nogrp; ftactic =>
                              (try dsimp only); rw [hI4]; apply vkAlg_wp_load64 hGRo.2.2.2.2.1
                            fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdLimb0
                            fsteps_nogrp
                            · ftactic => exact ⟨rfl, Or.inr rfl⟩
                            · ftactic => exact ⟨rfl, Or.inl rfl⟩
                      · ftactic => exact ⟨rfl, Or.inl rfl⟩
                  intro Jbrk hJbrk
                  floop_inv
                    (inv := fun (k, ()) ml =>
                      k.toNat ≤ poly.coeffs.length ∧
                      ∃ (st' : VkAlgArenaState) (g : VkAlgNumModel),
                        st'.Wf ∧ st.Extends st' ∧ VkAlgNumInArena st' g ∧
                        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆
                         VkAlgNumAt (tmpPtr + 128#64) g ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
                         VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
                         VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                         array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
                         VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) ml)
                    (μ := fun (k, ()) => poly.coeffs.length - k.toNat)
                  · fjump
                    exact ⟨Nat.zero_le _, st, g0, hWf, vkAlgArenaExtends_refl st,
                      vk_p1c_zero_in_arena hWf, fperm% hmG0Hide.val⟩
                  · rename_i ml ih1 hKLe1 st' g hWf' hExt' hInG hmL
                    have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hKLt : k.toNat < poly.coeffs.length := by omega
                          have hK1 : (k + 1).toNat = k.toNat + 1 := by
                            change (k + 1#64).toNat = _
                            exact vkAlg_bv64_add1_toNat (x := k) (by omega)
                          have hPRoL := vkAlgPoly1RoAt_lift
                            (fperm% hmLHide.val : (_ ⋆ Eq mR) ml) hPRoR
                          rcases hPRoL with ⟨cPtrL, _, _, _, hLdCL, _, _, _, _, hCArrL⟩
                          let ck := poly.coeffs[k.toNat]'hKLt
                          have hCkRo := hCArrL k.toNat hKLt
                          have hLdCkLen : loadVal ml i64
                              (cPtrL + k * (32 : BitVec 64) + 8#64) =
                              some (BitVec.ofNat 64 ck.len) := by
                            rw [vkAlg_bv64_mul32]; exact hCkRo.2.2.2.2.2.1
                          apply wp_join_group (ts := []) (P := fun () mStep =>
                            ∃ (st2 : VkAlgArenaState) (g2 : VkAlgNumModel),
                              st2.Wf ∧ st'.Extends st2 ∧ VkAlgNumInArena st2 g2 ∧
                              (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st2 4 ⋆
                               VkAlgNumAt (tmpPtr + 128#64) g2 ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
                               VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
                               VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                               array64 outPtr
                                 [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
                               VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) mStep)
                          · rintro _Js ⟨⟩ mStep ⟨st2, g2, hWf2, hExt2, hInG2, hmStep⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic => rw [hK1]; omega
                              · ftactic =>
                                  exact ⟨by rw [hK1]; omega, st2, g2, hWf2,
                                    vkAlgArenaExtends_trans hExt' hExt2, hInG2, hmStep⟩
                          intro Js hJs
                          sym =>
                            ftactic => apply vkAlg_wp_load64 hLdCL
                            fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCkLen
                            fsteps_nogrp
                            · ftactic =>
                                apply vkAlg_wp_load64 hLdCL; sym =>
                                  fsteps_nogrp; ftactic =>
                                    obtain ⟨hInCk', _⟩ := vkAlgNumInArena_extends hWf hWf' hExt'
                                      (hCoeffsIn ck (List.getElem_mem hKLt))
                                    (try dsimp only); rw [hI4, hI5, vkAlg_bv64_mul32]
                                    apply wp_call_of_spec; apply hGcd
                                    dsimp only [vals, Arg.val, brepVkAlgBiGcdSpec]
                                    refine ⟨limbsPtr, tmpPtr, st', g, ck, _, hInG, hInCk',
                                      fperm% hmLHide.val, fun mF hmF =>
                                        ⟨vkAlgNumAt_to_ro (fperm% hmF :
                                           (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) mF),
                                         vkAlg_poly1Ro_elem_at hKLt hPRoR (fperm% hmLHide.val)
                                           hLdCL (fperm% hmF)⟩, ?_⟩
                                    intro rc1 st1 m1 hRc1 hWf1 hExt1 h1Ok h1Err
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hNe1 : rc1 ≠ 1#64 := by assumption
                                          have s0 := vkAlgNumAt_to_slot_sep (fperm% (h1Err hNe1) :
                                            (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) m1)
                                          have h12 := vkAlg_prefix12_close4 (fperm% s0)
                                          exact hQ rc1 st1 m1 (vkAlg_statusOk_of_125 hRc1) hWf1
                                            (vkAlgArenaExtends_trans hExt' hExt1)
                                            (fun h => absurd h hNe1)
                                            (fun _ => vk_p1c_close_raw_err hRm hOutCapLe
                                              (fperm% h12))
                                      · ftactic =>
                                          obtain ⟨g1, hInG1, _, _, hm1⟩ := h1Ok (by assumption)
                                          let g1c : VkAlgNumModel := ⟨g1.off, g1.len, g1.neg, 0⟩
                                          have hInG1c := vkAlgNumInArena_zeroPad hInG1
                                          have hm1' := vkAlgNumAt_to_slot_sep (fperm% hm1 :
                                            (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) m1)
                                          (try dsimp only); rw [hI4, hI5]
                                          apply wp_call_of_spec; apply hCopy
                                          dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                                          refine ⟨g1, _, fperm% hm1', fun mF hmF =>
                                            vkAlgNumAt_to_ro (fperm% hmF :
                                              (VkAlgNumAt (tmpPtr + 160#64) g1 ⋆ _) mF), ?_⟩
                                          intro m2 hm2
                                          have hm2' := vkAlgNumAt_to_slot_sep (fperm% hm2 :
                                            (VkAlgNumAt (tmpPtr + 160#64) g1 ⋆ _) m2)
                                          have hG1Ro := vkAlgNumAt_to_ro (fperm% hm2' :
                                            (VkAlgNumAt (tmpPtr + 128#64) g1c ⋆ _) m2)
                                          have hm2Hide : VkAlgHide _ := ⟨hm2'⟩; clear hm2' hm2
                                          sym =>
                                            fsteps_nogrp; ftactic =>
                                              (try dsimp only); rw [hI4]
                                              apply vkAlg_wp_load64 hG1Ro.2.2.2.2.2.1
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hg1 := vkAlg_bv64_eq1_nat hG1Ro.2.1
                                                  (by assumption : BitVec.ofNat 64 g1c.len = 1)
                                                obtain ⟨hLdLP, hLdLimb0⟩ := vk_p1c_load_limb0 hWf1
                                                  hInG1c hg1 hG1Ro.1 (fperm% hm2Hide.val)
                                                apply vkAlg_wp_load64 hLdLP; sym =>
                                                  fsteps_nogrp; ftactic =>
                                                    (try dsimp only); rw [hI4]
                                                    apply vkAlg_wp_load64 hG1Ro.2.2.2.2.1
                                                  fsteps_nogrp; ftactic =>
                                                    apply vkAlg_wp_load64 hLdLimb0
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact ⟨st1, g1c, hWf1,
                                                        vkAlgArenaExtends_trans hExt' hExt1, hInG1c,
                                                        fperm% hm2Hide.val⟩
                                                  · ftactic =>
                                                      exact ⟨st1, g1c, hWf1, hExt1, hInG1c,
                                                        fperm% hm2Hide.val⟩
                                            · ftactic => exact ⟨st1, g1c, hWf1, hExt1, hInG1c,
                                                fperm% hm2Hide.val⟩
                            · ftactic => exact ⟨st', g, hWf', vkAlgArenaExtends_refl st', hInG,
                                fperm% hmLHide.val⟩
                      · ftactic => exact ⟨st', g, hWf', hExt', hInG, fperm% hmLHide.val⟩


/-! ## 3. Function 12a: `brep_vkalg_poly1_div_exact_wp` -/

private def VkDeHeap (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64)
    (outCap : Nat) (oldOutLen outPad : BitVec 64) (st : VkAlgArenaState)
    (qArr rem : List VkAlgNumModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
  VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
  VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
  VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
  array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
  VkAlgNumArrayAt outCPtr qArr ⋆
  VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * qArr.length)) (4 * (outCap - qArr.length)) ⋆
  VkAlgNumArrayAt numsPtr rem ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆ Eq mR

private theorem vk_de_open_in {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap : Nat} {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m) :
    ∃ (mR : Mem 64) (oldOutLen outPad : BitVec 64),
      R mR ∧ outCap ≤ vkAlgMaxPoly1Len ∧ st.Wf ∧
      loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
       array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
       VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mR) m := by
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33)) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨mB, mRestB, huB, hdjB, ⟨hOutCapLe, oldOutLen, outPad, hOutSep⟩, hRestB⟩ := sep_iff.mp
    (fperm% hmEq0 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m)
  have hmOpen0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutSep, hRestB⟩)
  obtain ⟨hWf, _⟩ := vkAlgArenaLimbsAt_open
    (fperm% (vkAlg_prefix12_open_limbs (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)) :
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  exact ⟨mR, oldOutLen, outPad, hRm, hOutCapLe, hWf,
    by simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmOpen0 : (array64 outPtr _ ⋆ _) m),
    hmOpen0⟩

private theorem vk_de_rem_to_words {numsPtr : BitVec 64} {rem : List VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64} (hLe : rem.length ≤ 33)
    (hm : (VkAlgNumArrayAt numsPtr rem ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆
      F) m) : (VkAlgWordSlots numsPtr (4 * 33) ⋆ F) m := by
  have hW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt numsPtr rem ⋆ _) m)
  exact vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 33) (4 * rem.length) (by omega)
    (by rw [show 8 * (4 * rem.length) = 32 * rem.length by omega,
          show 4 * 33 - 4 * rem.length = 4 * (33 - rem.length) by omega]; exact fperm% hW)

private theorem vk_de_heap_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {qArr rem : List VkAlgNumModel} {mR mE : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hQLe : qArr.length ≤ outCap) (hRemLe : rem.length ≤ 33)
    (hm : VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st qArr rem mR mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R) mE := by
  unfold VkDeHeap at hm
  have h12 := vkAlg_prefix12_close4 (fperm% hm)
  have hNW := vk_de_rem_to_words hRemLe (fperm% h12)
  have hSlot := vkAlgPoly1BufSlot_repack hOutCapLe hQLe
    (fperm% hNW : (array64 outPtr _ ⋆ VkAlgNumArrayAt outCPtr qArr ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * qArr.length))
        (4 * (outCap - qArr.length)) ⋆ _) mE)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hSlot : (_ ⋆ Eq mR) mE))

private theorem vk_de_split_q_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap k : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {qArr rem : List VkAlgNumModel} {mR mE : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hQLe : qArr.length ≤ outCap) (hRemLe : rem.length ≤ 33) (hk : k < qArr.length)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr (qArr.take k) ⋆
      VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * k)) ⋆
      VkAlgNumArrayAt (outCPtr + BitVec.ofNat 64 (32 * (k + 1))) (qArr.drop (k + 1)) ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * qArr.length)) (4 * (outCap - qArr.length)) ⋆
      VkAlgNumArrayAt numsPtr rem ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆
      Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R) mE := by
  have h12 := vkAlg_prefix12_close4 (fperm% hm)
  have hNW := vk_de_rem_to_words hRemLe (fperm% h12)
  have hT := vkAlgNumArrayAt_to_wordSlots_sep
    (fperm% hNW : (VkAlgNumArrayAt outCPtr (qArr.take k) ⋆ _) mE)
  have hD := vkAlgNumArrayAt_to_wordSlots_sep
    (fperm% hT : (VkAlgNumArrayAt (outCPtr + BitVec.ofNat 64 (32 * (k + 1)))
      (qArr.drop (k + 1)) ⋆ _) mE)
  rw [List.length_take_of_le (by omega), List.length_drop] at hD
  have hJ1 := vkAlgWordSlots_join_sep (base := outCPtr + BitVec.ofNat 64 (32 * (k + 1)))
    (n := 4 * (outCap - (k + 1))) (4 * (qArr.length - (k + 1))) (by omega)
    (by rw [vkAlg_bv64_add_ofNat,
          show 32 * (k + 1) + 8 * (4 * (qArr.length - (k + 1))) = 32 * qArr.length by omega,
          show 4 * (outCap - (k + 1)) - 4 * (qArr.length - (k + 1)) =
            4 * (outCap - qArr.length) by omega]; exact fperm% hD)
  have hJ2 := vk_p1c_join_out_slot (outCap := outCap) (by omega) (fperm% hJ1)
  have hJ3 := vkAlgWordSlots_join_sep (base := outCPtr) (n := 4 * outCap) (4 * k) (by omega)
    (by rw [show 8 * (4 * k) = 32 * k by omega, show 4 * outCap - 4 * k = 4 * (outCap - k) by omega]
        exact fperm% hJ2)
  obtain ⟨mA, mB', hu, hdj, hA, hB'⟩ := sep_iff.mp
    (fperm% hJ3 : ((array64 outPtr _ ⋆ VkAlgWordSlots outCPtr (4 * outCap)) ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
        Eq mR)) mE)
  have hS : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
        Eq mR)) mE := sep_iff.mpr ⟨mA, mB', hu, hdj, ⟨hOutCapLe, oldOutLen, outPad, hA⟩, hB'⟩
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hS : (_ ⋆ Eq mR) mE))

private theorem vk_de_zero_q_stores {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap k : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {qArr rem : List VkAlgNumModel} {mR m : Mem 64}
    (hWf : st.Wf) (hk : k < qArr.length)
    (hm : VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st qArr rem mR m) :
    let qz : VkAlgNumModel := ⟨st.len, 0, 0, 0⟩
    let p := outCPtr + BitVec.ofNat 64 (32 * k)
    let m1 := storeMem m i64 p (BitVec.ofNat 64 st.len)
    let m2 := storeMem m1 i64 (p + 8#64) 0#64
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    VkAlgNumInArena st qz ∧
    loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 st.len) ∧
    loadVal m i64 outPtr = some outCPtr ∧ storeOk m i64 p ∧
    loadVal m1 i64 outPtr = some outCPtr ∧ storeOk m1 i64 (p + 8#64) ∧
    loadVal m2 i64 outPtr = some outCPtr ∧ storeOk m2 i64 (p + 16#64) ∧
    loadVal m3 i64 outPtr = some outCPtr ∧ storeOk m3 i64 (p + 24#64) ∧
    VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st (qArr.set k qz) rem mR m4 := by
  unfold VkDeHeap at hm ⊢
  have h1 := hWf.1; have h2 := hWf.2.1; have h3 := hWf.2.2.1
  have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hInZ : VkAlgNumInArena st ⟨st.len, 0, 0, 0⟩ :=
    ⟨by dsimp; omega, vkAlgNumWf_mk (by omega) (by omega) (by omega) (fun _ => rfl)
      (fun _ h => by omega) (fun h => by omega)⟩
  have hmAr := hm
  unfold VkAlgArenaPrefixAt at hmAr
  obtain ⟨_, hmLimbs⟩ := vkAlgArenaLimbsAt_open
    (fperm% hmAr : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hLdLen : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 st.len) := by
    simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmLimbs : (array64 arenaPtr _ ⋆ _) m)
  have hLdOC0 : loadVal m i64 outPtr = some outCPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm : (array64 outPtr _ ⋆ _) m)
  have hSp := vkAlgNumArrayAt_split_elem hk (fperm% hm : (VkAlgNumArrayAt outCPtr qArr ⋆ _) m)
  have hSl := vkAlgNumAt_to_slot_sep (fperm% hSp : (VkAlgNumAt _ _ ⋆ _) m)
  obtain ⟨o0, o1, o2, o3, ⟨_, hm1⟩, ⟨_, hm2⟩, ⟨_, hm3⟩, hm4⟩ := vkAlgNumSlot_store_steps
    ⟨st.len, 0, 0, 0⟩ (by dsimp; omega) (by dsimp; decide) (by dsimp; decide) (by dsimp; decide)
    hSl
  have hJoin := vkAlgNumArrayAt_join_elem hk (x := ⟨st.len, 0, 0, 0⟩) (fperm% hm4)
  refine ⟨hInZ, hLdLen, hLdOC0, o0,
    by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm1 : (array64 outPtr _ ⋆ _) _), o1,
    by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm2 : (array64 outPtr _ ⋆ _) _), o2,
    by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm3 : (array64 outPtr _ ⋆ _) _), o3,
    by simp only [List.length_set]; exact fperm% hJoin⟩

private theorem vk_de_init_heap {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {rem : List VkAlgNumModel} {qlen : Nat} {mR m : Mem 64}
    (hQLe : qlen ≤ outCap)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr rem ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆
      Eq mR) m) :
    ∃ qArr : List VkAlgNumModel, qArr.length = qlen ∧
      loadVal m i64 (arenaPtr + 24#64) = some tmpPtr ∧
      VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
        st qArr rem mR m := by
  have hP4 := vkAlg_prefix12_open4 (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨_, hmAr⟩ := vkAlgArenaLimbsAt_open
    (fperm% (vkAlg_prefix12_open_limbs (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)) :
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hLdTmp : loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m)
  have hSpQ := vkAlgWordSlots_split_sep (base := outCPtr) (n := 4 * outCap) (4 * qlen) (by omega)
    (fperm% hP4 : (VkAlgWordSlots outCPtr (4 * outCap) ⋆ _) m)
  rw [show 8 * (4 * qlen) = 32 * qlen by omega,
    show 4 * outCap - 4 * qlen = 4 * (outCap - qlen) by omega] at hSpQ
  obtain ⟨qArr, hQLen, hQArr⟩ := vkAlgWordSlots_to_numArray
    (fperm% hSpQ : (VkAlgWordSlots outCPtr (4 * qlen) ⋆ _) m)
  refine ⟨qArr, hQLen, hLdTmp, ?_⟩
  unfold VkDeHeap; rw [hQLen]; exact fperm% hQArr

private theorem vk_de_empty_buf_ok {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {mR m : Mem 64} {R : Mem 64 → Prop} (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mR) m) :
    storeOk m i64 (outPtr + 8#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufAt outPtr outCPtr outCap st [] ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R)
      (storeMem m i64 (outPtr + 8#64) 0#64) := by
  obtain ⟨okL0, hmL0⟩ := store_array64 0#64 (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmL0
  have hNilM : (VkAlgNumArrayAt outCPtr [] ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * 0)) (4 * (outCap - 0)) ⋆
      array64 outPtr [outCPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
      Eq mR) (storeMem m i64 (outPtr + 8#64) 0#64) := by
    rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero, emp_sep]
    exact fperm% hmL0
  have hPack := vkAlgPoly1BufSlot_pack (st := st) (xs := []) (dlen := 0)
    hOutCapLe (Nat.le_refl 0) (Nat.zero_le _) (fun _ h => by simp at h) (fun h => by omega)
    (fperm% hNilM)
  exact ⟨okL0, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hPack : (_ ⋆ Eq mR) _))⟩

private theorem vk_de_snoc_in {st : VkAlgArenaState} {xs : List VkAlgNumModel}
    {v : VkAlgNumModel} (hIn : ∀ n ∈ xs, VkAlgNumInArena st n) (hv : VkAlgNumInArena st v) :
    ∀ n ∈ xs ++ [v], VkAlgNumInArena st n := fun n hn => by
  simp only [List.mem_append, List.mem_singleton] at hn
  rcases hn with h | rfl
  · exact hIn n h
  · exact hv

private theorem vk_de_set_in {st : VkAlgArenaState} {xs : List VkAlgNumModel} {j : Nat}
    {v : VkAlgNumModel} (hIn : ∀ n ∈ xs, VkAlgNumInArena st n) (hv : VkAlgNumInArena st v) :
    ∀ n ∈ xs.set j v, VkAlgNumInArena st n := fun n hn => by
  rcases List.mem_or_eq_of_mem_set hn with h | rfl
  · exact hIn n h
  · exact hv

private theorem vk_de_sub1_lt {i n : Nat} (hnPos : 0 < n) (hnLt : n < 2 ^ 64)
    (hLt : i < (2 ^ 64 - (1 : BitVec 64).toNat + n) % 2 ^ 64) : i < n - 1 := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have hSub : (2 ^ 64 - (1 : BitVec 64).toNat + n) % 2 ^ 64 = n - 1 := by
    rw [h1, show 2 ^ 64 - 1 + n = (n - 1) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem vk_de_qle_out {alen blen outCap : Nat} (hBLeA : blen ≤ alen)
    (hALt : alen < 2 ^ 64) (hBLt : blen < 2 ^ 64) (hCLt : outCap < 2 ^ 64)
    (hALe : alen ≤ 33)
    (hNotLt : ¬ outCap % 2 ^ 64 <
      (2 ^ 64 - blen % 2 ^ 64 + alen + (1 : BitVec 64).toNat) % 2 ^ 64) :
    alen - blen + 1 ≤ outCap := by
  have hM := Nat.mod_eq_of_lt hCLt; have hMB := Nat.mod_eq_of_lt hBLt
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have hSub : (2 ^ 64 - blen % 2 ^ 64 + alen + (1 : BitVec 64).toNat) % 2 ^ 64 =
      alen - blen + 1 := by
    rw [hMB, h1, show 2 ^ 64 - blen + alen + 1 = (alen - blen + 1) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem vk_de_set_q_in {stK stJ : VkAlgArenaState} {qArr : List VkAlgNumModel}
    {k : Nat} {qk : VkAlgNumModel} (hWfK : stK.Wf) (hWfJ : stJ.Wf) (hExt : stK.Extends stJ)
    (hKPos : 0 < k)
    (hQIn : ∀ idx, k ≤ idx → ∀ hi : idx < qArr.length, VkAlgNumInArena stK qArr[idx])
    (hQk : VkAlgNumInArena stJ qk) :
    ∀ idx, k - 1 ≤ idx → ∀ hi : idx < (qArr.set (k - 1) qk).length,
      VkAlgNumInArena stJ ((qArr.set (k - 1) qk)[idx]'hi) := by
  intro idx h1 h2
  by_cases hEq : idx = k - 1
  · subst hEq; simp only [List.getElem_set_self]; exact hQk
  · simp only [List.getElem_set_ne (Ne.symm hEq)]
    exact (vkAlgNumInArena_extends hWfK hWfJ hExt (hQIn idx (by omega) (by simp at h2; omega))).1

private theorem vk_de_trim_pack {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap dlen : Nat} {oldOutLen outPad : BitVec 64} {stK : VkAlgArenaState}
    {qArr remK : List VkAlgNumModel} {mR mlK : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hQLeT : dlen ≤ qArr.length) (hQALe : qArr.length ≤ outCap) (hRMLe : remK.length ≤ 33)
    (hQAllIn : ∀ n ∈ qArr, VkAlgNumInArena stK n)
    (hTop : ∀ hp : 0 < dlen, 0 < (qArr[dlen - 1]'(by omega)).len)
    (hm : VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      stK qArr remK mR mlK) :
    storeOk mlK i64 (outPtr + 8#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stK 12 ⋆
     VkAlgPoly1BufAt outPtr outCPtr outCap stK (qArr.take dlen) ⋆
     VkAlgWordSlots numsPtr (4 * 33) ⋆ R)
      (storeMem mlK i64 (outPtr + 8#64) (BitVec.ofNat 64 dlen)) := by
  unfold VkDeHeap at hm
  have h12 := vkAlg_prefix12_close4 (fperm% hm)
  have hNW := vk_de_rem_to_words hRMLe (fperm% h12)
  obtain ⟨okLen, hmLen⟩ := store_array64 (BitVec.ofNat 64 dlen) (i := 1) (by simp)
    (fperm% hNW : (array64 outPtr _ ⋆ _) mlK)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmLen
  have hPack := vkAlgPoly1BufSlot_pack (st := stK) (xs := qArr) (dlen := dlen)
    hOutCapLe hQLeT hQALe (fun n hn => hQAllIn n (List.mem_of_mem_take hn))
    (fun hp => by simpa [List.getElem_take] using hTop hp) (fperm% hmLen)
  exact ⟨okLen, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hPack : (_ ⋆ Eq mR) _))⟩

private theorem vk_de_call_div_exact_ret {Γ : Env}
    (hDivEx : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (q : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' q →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumAt outPtr q ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_div_exact"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hDivEx; dsimp only [vals, Arg.val, brepVkAlgBiDivExactSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨q, hInQ, _, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' q m' hWf' hExt' hInQ hm'

private theorem vk_de_call_mul_ret {Γ : Env}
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
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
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
      obtain ⟨res, hInRes, _, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hm'

private theorem vk_de_call_sub_ret {Γ : Env}
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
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
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm 1#64, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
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
      obtain ⟨res, hInRes, _, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hm'

public theorem brep_vkalg_poly1_div_exact_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hDivEx : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec) :
    ∀ xs m Q X, brepVkAlgPoly1DivExactSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly1_div_exact.body xs m Q X := by
  dsimp [brep_vkalg_poly1_div_exact]
  rintro ⟨arenaPtr, aPtr, bPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
      outCap, st, pa, pb, R, hPaIn, hPbIn, hm0, hRoR, hQ⟩
  unfold Func.wp brep_vkalg_poly1_div_exact_body
  obtain ⟨mR, oldOutLen, outPad, hRm, hOutCapLe, hWf, hLdOCap, hmOpen0⟩ := vk_de_open_in hm0
  obtain ⟨hARoR, hBRoR, hSRoR⟩ := hRoR mR hRm
  have hARo := vkAlgPoly1RoAt_lift (fperm% hmOpen0 : (_ ⋆ Eq mR) m) hARoR
  have hBRo := vkAlgPoly1RoAt_lift (fperm% hmOpen0 : (_ ⋆ Eq mR) m) hBRoR
  have hSRo := vkAlgScratchHdrRoAt_lift (fperm% hmOpen0 : (_ ⋆ Eq mR) m) hSRoR
  rcases hARo with ⟨aCPtr, hALenLe, hACapLe, _, hLdAC, hLdALen, _, _, _, _⟩
  rcases hBRo with ⟨bCPtr, hBLenLe, hBCapLe, _, hLdBC, hLdBLen, _, _, _, hBArr⟩
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hRet3 : Q (3#64, ()) m := hQ 3#64 st m vkAlg_statusOk_3 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hRet6 : Q (6#64, ()) m := hQ 6#64 st m vkAlg_statusOk_6 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
  have hI5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
  have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩; clear hmOpen0 hm0
  apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.1
  sym =>
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic => apply vkAlg_wp_load64 hLdALen
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBLen
  fsteps_nogrp
  · ftactic => exact hRet3
  ftactic =>
    have hBLenPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 pb.coeffs.length ≠ 0)
    have hALen64 := vkAlg_bv64_ofNat_toNat (n := pa.coeffs.length) (by omega)
    have hBLen64 := vkAlg_bv64_ofNat_toNat (n := pb.coeffs.length) (by omega)
    have hBM1 : (BitVec.ofNat 64 pb.coeffs.length - 1).toNat = pb.coeffs.length - 1 := by
      change (BitVec.ofNat 64 pb.coeffs.length - 1#64).toNat = _
      rw [vkAlg_bv64_sub1_toNat (by omega), hBLen64]
    let bTop := pb.coeffs[pb.coeffs.length - 1]'(by omega)
    have hLdBTopLen : loadVal m i64
        (bCPtr + (BitVec.ofNat 64 pb.coeffs.length - 1) * (32 : BitVec 64) + 8#64) =
        some (BitVec.ofNat 64 bTop.len) := by
      rw [vkAlg_bv64_mul32, hBM1]; exact (hBArr (pb.coeffs.length - 1) (by omega)).2.2.2.2.2.1
    apply vkAlg_wp_load64 hLdBC
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBTopLen
  fsteps_nogrp
  · ftactic => exact hRet3
  · ftactic =>
    obtain ⟨okL0, hmOk⟩ := vk_de_empty_buf_ok hRm hOutCapLe hmOpenHide.val
    apply vkAlg_wp_store64_imm okL0
    exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
      (fun _ => ⟨[], hmOk⟩) (fun h => absurd rfl h)
  · ftactic => exact hRet6
  ftactic =>
    have hBLeA : pb.coeffs.length ≤ pa.coeffs.length := by
      have hM1 := Nat.mod_eq_of_lt (a := pa.coeffs.length) (b := 2 ^ 64) (by omega)
      have hM2 := Nat.mod_eq_of_lt (a := pb.coeffs.length) (b := 2 ^ 64) (by omega); omega
    have hQLenBv : (BitVec.ofNat 64 pa.coeffs.length - BitVec.ofNat 64 pb.coeffs.length + 1).toNat =
        pa.coeffs.length - pb.coeffs.length + 1 := by
      have hS : (BitVec.ofNat 64 pa.coeffs.length - BitVec.ofNat 64 pb.coeffs.length).toNat =
          pa.coeffs.length - pb.coeffs.length := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hALen64, hBLen64]; exact hBLeA),
          hALen64, hBLen64]
      change (_ + 1#64).toNat = _; rw [vkAlg_bv64_add1_toNat (by omega), hS]
    apply vkAlg_wp_load64 hLdOCap
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic =>
    have hQLeOut := vk_de_qle_out (outCap := outCap) hBLeA (by omega) (by omega) (by omega)
      (by omega) (by assumption)
    apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.1
  fsteps_nogrp
  ftactic =>
    (try dsimp only); rw [vkAlg_bv64_idx32_0]
    floop_inv
      (inv := fun (i, ()) ml =>
        i.toNat ≤ pa.coeffs.length ∧
        ∃ rem : List VkAlgNumModel,
          rem.length = i.toNat ∧ (∀ n ∈ rem, VkAlgNumInArena st n) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
           VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr rem ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length))
             (4 * (33 - rem.length)) ⋆ Eq mR) ml)
      (μ := fun (i, ()) => pa.coeffs.length - i.toNat)
    · fjump
      refine ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, ?_⟩
      simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, vkAlgNumArrayAt_nil, BitVec.add_zero]
      exact fperm% hmOpenHide.val
    rename_i ml ihC hILe rem hRemLen hRemIn hmL
    have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fsteps_nogrp
  · ftactic =>
      have hILt : i.toNat < pa.coeffs.length := by
        have hM := Nat.mod_eq_of_lt (a := pa.coeffs.length) (b := 2 ^ 64) (by omega); omega
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        change (i + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := i) (by omega)
      have hARoL := vkAlgPoly1RoAt_lift (fperm% hmLHide.val : (_ ⋆ Eq mR) ml) hARoR
      rcases hARoL with ⟨aCL, _, _, _, hLdACL, _, _, _, _, _⟩
      let ai := pa.coeffs[i.toNat]'hILt
      apply vkAlg_wp_load64 hLdACL
    fsteps_nogrp
    ftactic =>
      have hSp := vk_p1c_split_out_slot (outCap := 33) (by omega)
        (fperm% hmLHide.val : (VkAlgWordSlots _ (4 * (33 - rem.length)) ⋆ _) ml)
      rw [vkAlg_bv64_mul32, ← hRemLen]
      apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
      refine ⟨ai, _, fperm% hSp, fun mF hmF => by
        rw [vkAlg_bv64_mul32]
        exact vkAlg_poly1Ro_elem_at hILt hARoR (fperm% hmLHide.val) hLdACL (fperm% hmF), ?_⟩
      intro m2 hm2
    fsteps_nogrp
    · ftactic => rw [hI1]; omega
    · ftactic =>
      have hSnoc := vkAlgNumArrayAt_snoc (xs := rem) (x := { ai with pad := 0 }) (fperm% hm2 :
        (VkAlgNumArrayAt numsPtr rem ⋆ VkAlgNumAt (numsPtr + BitVec.ofNat 64 (32 * rem.length))
          { ai with pad := 0 } ⋆ _) m2)
      exact ⟨by rw [hI1]; omega, rem ++ [{ ai with pad := 0 }], by rw [hI1]; simp [hRemLen],
        vk_de_snoc_in hRemIn (vkAlgNumInArena_zeroPad (hPaIn ai (List.getElem_mem hILt))),
        by rw [List.length_append, List.length_singleton]; exact fperm% hSnoc⟩
  ftactic =>
    have hRemFull : rem.length = pa.coeffs.length := by
      have hM := Nat.mod_eq_of_lt (a := pa.coeffs.length) (b := 2 ^ 64) (by omega); omega
    obtain ⟨qArr0, hQ0Len, hLdTmpL, hmInit⟩ := vk_de_init_heap
      (qlen := pa.coeffs.length - pb.coeffs.length + 1) hQLeOut hmLHide.val
    have hmInitHide : VkAlgHide _ := ⟨hmInit⟩; clear hmInit hmLHide
    apply vkAlg_wp_load64 hLdTmpL
    floop_inv
      (inv := fun (k, ()) mlK =>
        k.toNat ≤ pa.coeffs.length - pb.coeffs.length + 1 ∧
        ∃ (stK : VkAlgArenaState) (qArr remK : List VkAlgNumModel),
          stK.Wf ∧ st.Extends stK ∧ qArr.length = pa.coeffs.length - pb.coeffs.length + 1 ∧
          remK.length = pa.coeffs.length ∧
          (∀ idx, k.toNat ≤ idx → ∀ hi : idx < qArr.length, VkAlgNumInArena stK (qArr[idx]'hi)) ∧
          (∀ n ∈ remK, VkAlgNumInArena stK n) ∧
          VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
            stK qArr remK mR mlK)
      (μ := fun (k, ()) => k.toNat)
    · fjump
      exact ⟨by rw [hQLenBv]; omega, st, qArr0, rem, hWf, vkAlgArenaExtends_refl st, hQ0Len,
        hRemFull, fun idx h1 h2 => by rw [hQLenBv] at h1; omega, hRemIn, hmInitHide.val⟩
    rename_i mlK ihK hKLe stK qArr remK hWfK hExtK hQALen hRMLen hQIn hRIn hmK
    have hmKHide : VkAlgHide _ := ⟨hmK⟩; clear hmK
  fsteps_nogrp
  · ftactic =>
      have hKPos : 0 < k.toNat := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
      have hKm1 : (k - 1).toNat = k.toNat - 1 := by
        change (k - 1#64).toNat = _; exact vkAlg_bv64_sub1_toNat hKPos
      have hHiNat : (k - 1 + BitVec.ofNat 64 pb.coeffs.length - 1).toNat =
          k.toNat - 1 + pb.coeffs.length - 1 := by
        have hA : (k - 1 + BitVec.ofNat 64 pb.coeffs.length).toNat =
            k.toNat - 1 + pb.coeffs.length := by
          rw [BitVec.toNat_add, hKm1, hBLen64, Nat.mod_eq_of_lt (by omega)]
        change (_ - 1#64).toNat = _; rw [vkAlg_bv64_sub1_toNat (by omega), hA]
      have hHiIdx : k.toNat - 1 + pb.coeffs.length - 1 < remK.length := by omega
      have hmKU := hmKHide.val; unfold VkDeHeap at hmKU
      have hHiRo := (vkAlgNumArrayAt_to_ro (by omega)
        (fperm% hmKU : (VkAlgNumArrayAt numsPtr remK ⋆ _) mlK)).2 _ hHiIdx
      clear hmKU
      let hiEl := remK[k.toNat - 1 + pb.coeffs.length - 1]'hHiIdx
      have hLdHiLen : loadVal mlK i64 (numsPtr +
          (k - 1 + BitVec.ofNat 64 pb.coeffs.length - 1) * (32 : BitVec 64) + 8#64) =
          some (BitVec.ofNat 64 hiEl.len) := by
        rw [vkAlg_bv64_mul32, hHiNat]; exact hHiRo.2.2.2.2.2.1
      apply wp_join_group (ts := []) (P := fun () mNext =>
        ∃ (stN : VkAlgArenaState) (qN remN : List VkAlgNumModel),
          stN.Wf ∧ stK.Extends stN ∧ qN.length = pa.coeffs.length - pb.coeffs.length + 1 ∧
          remN.length = pa.coeffs.length ∧
          (∀ idx, k.toNat - 1 ≤ idx → ∀ hi : idx < qN.length, VkAlgNumInArena stN (qN[idx]'hi)) ∧
          (∀ n ∈ remN, VkAlgNumInArena stN n) ∧
          VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
            stN qN remN mR mNext)
      · rintro _Jk ⟨⟩ mNext ⟨stN, qN, remN, hWfN, hExtN, hQNL, hRNL, hQNIn, hRNIn, hmN⟩
        apply ihK; · dsimp only [vals, Arg.val]; rw [hKm1]; omega
        dsimp only [vals, Arg.val]
        exact ⟨by rw [hKm1]; omega, stN, qN, remN, hWfN, vkAlgArenaExtends_trans hExtK hExtN,
          hQNL, hRNL, by rw [hKm1]; exact hQNIn, hRNIn, hmN⟩
      intro Jk hJk
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdHiLen
    fsteps_nogrp
    · ftactic =>
        obtain ⟨hInZ, hLdL, hLdO0, o0, hLdO1, o1, hLdO2, o2, hLdO3, o3, hmZ⟩ :=
          vk_de_zero_q_stores hWfK (k := k.toNat - 1) (by omega) hmKHide.val
        have hmZHide : VkAlgHide _ := ⟨hmZ⟩; clear hmZ hmKHide
        apply vkAlg_wp_load64 hLdO0
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdL
      fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32, hKm1]; apply vkAlg_wp_store64 o0
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdO1
      fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32, hKm1]; apply vkAlg_wp_store64_imm o1
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdO2
      fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32, hKm1]; apply vkAlg_wp_store64_imm o2
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdO3
      fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32, hKm1]; apply vkAlg_wp_store64_imm o3
      fsteps_nogrp; ftactic =>
        exact ⟨stK, qArr.set (k.toNat - 1) ⟨stK.len, 0, 0, 0⟩, remK, hWfK,
          vkAlgArenaExtends_refl stK, by simp [hQALen], hRMLen,
          vk_de_set_q_in hWfK hWfK (vkAlgArenaExtends_refl stK) hKPos hQIn hInZ, hRIn, hmZHide.val⟩
    ftactic =>
      have hmUnf := hmKHide.val; unfold VkDeHeap at hmUnf
      have hBRoK := vkAlgPoly1RoAt_lift (fperm% hmUnf : (_ ⋆ Eq mR) mlK) hBRoR
      rcases hBRoK with ⟨bCK, _, _, _, hLdBCK, _, _, _, _, _⟩
      have hLdOCK : loadVal mlK i64 outPtr = some outCPtr := by
        simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmUnf : (array64 outPtr _ ⋆ _) mlK)
      have hSpQ := vkAlgNumArrayAt_split_elem (i := k.toNat - 1) (by omega)
        (fperm% hmUnf : (VkAlgNumArrayAt outCPtr qArr ⋆ _) mlK)
      have hSpQ' := vkAlgNumAt_to_slot_sep (fperm% hSpQ : (VkAlgNumAt _ _ ⋆ _) mlK)
      have hSpQHide : VkAlgHide _ := ⟨hSpQ'⟩; have hmUHide : VkAlgHide _ := ⟨hmUnf⟩
      clear hSpQ hSpQ' hmUnf hmKHide
      have hInHi := hRIn _ (List.getElem_mem hHiIdx)
      have hInBT := (vkAlgNumInArena_extends hWf hWfK hExtK
        (hPbIn bTop (List.getElem_mem (by omega)))).1
      apply vkAlg_wp_load64 hLdBCK
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdOCK
    fsteps_nogrp
    ftactic =>
      (try dsimp only)
      rw [vkAlg_bv64_mul32, vkAlg_bv64_mul32, vkAlg_bv64_mul32, hHiNat, hBM1, hKm1]
      apply vk_de_call_div_exact_ret (hDivEx := hDivEx) (hInA := hInHi) (hInB := hInBT)
      · exact fperm% hSpQHide.val
      · intro mF hmF
        exact ⟨(vkAlgNumArrayAt_to_ro (by omega)
            (fperm% hmF : (VkAlgNumArrayAt numsPtr remK ⋆ _) mF)).2 _ hHiIdx,
          vkAlg_poly1Ro_elem_at (by omega) hBRoR (fperm% hmUHide.val) hLdBCK (fperm% hmF)⟩
      · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hm1E
        exact hQ rc1 st1 m1 (vkAlg_statusOk_of_1356 hRc1) hWf1 (vkAlgArenaExtends_trans hExtK hExt1)
          (fun h => absurd h hNe1)
          (fun _ => vk_de_split_q_err hRm hOutCapLe (by omega) (by omega) (by omega) (fperm% hm1E))
      intro st1 qk m1 hWf1 hExt1 hInQk hm1
      have hJoinQ := vkAlgNumArrayAt_join_elem (i := k.toNat - 1) (by omega) (x := qk) (fperm% hm1)
      have hm1H : VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
          st1 (qArr.set (k.toNat - 1) qk) remK mR m1 := by
        unfold VkDeHeap; rw [List.length_set]; exact fperm% hJoinQ
      have hm1Hide : VkAlgHide _ := ⟨hm1H⟩
      obtain ⟨hRIn1, _⟩ := vkAlgListNumInArena_extends hWfK hWf1 hExt1 hRIn
      clear hm1 hJoinQ hm1H hSpQHide hmUHide
      floop_inv
        (inv := fun (_rc, j, ()) mlJ =>
          j.toNat ≤ pb.coeffs.length ∧
          ∃ (stJ : VkAlgArenaState) (remJ : List VkAlgNumModel),
            stJ.Wf ∧ st1.Extends stJ ∧ remJ.length = pa.coeffs.length ∧
            (∀ n ∈ remJ, VkAlgNumInArena stJ n) ∧
            VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
              stJ (qArr.set (k.toNat - 1) qk) remJ mR mlJ)
        (μ := fun (_, j, ()) => pb.coeffs.length - j.toNat)
      · fjump
        exact ⟨Nat.zero_le _, st1, remK, hWf1, vkAlgArenaExtends_refl st1, hRMLen, hRIn1,
          hm1Hide.val⟩
      rename_i mlJ ihJ hJLe stJ remJ hWfJ hExtJ hRJLen hRJIn hmJ
      have hmJHide : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
    fsteps_nogrp
    · ftactic =>
        have hJLt : j.toNat < pb.coeffs.length := by
          have hM := Nat.mod_eq_of_lt (a := pb.coeffs.length) (b := 2 ^ 64) (by omega); omega
        have hJ1 : (j + 1).toNat = j.toNat + 1 := by
          change (j + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := j) (by omega)
        have hKJ : (k - 1 + j).toNat = k.toNat - 1 + j.toNat := by
          rw [BitVec.toNat_add, hKm1, Nat.mod_eq_of_lt (by omega)]
        have hmJU := hmJHide.val; unfold VkDeHeap at hmJU
        have hBRoJ := vkAlgPoly1RoAt_lift (fperm% hmJU : (_ ⋆ Eq mR) mlJ) hBRoR
        rcases hBRoJ with ⟨bCJ, _, _, _, hLdBCJ, _, _, _, _, hBArrJ⟩
        have hLdOCJ : loadVal mlJ i64 outPtr = some outCPtr := by
          simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmJU : (array64 outPtr _ ⋆ _) mlJ)
        have hmJUHide : VkAlgHide _ := ⟨hmJU⟩; clear hmJU
        let bj := pb.coeffs[j.toNat]'hJLt
        have hLdBjLen : loadVal mlJ i64 (bCJ + j * (32 : BitVec 64) + 8#64) =
            some (BitVec.ofNat 64 bj.len) := by
          rw [vkAlg_bv64_mul32]; exact (hBArrJ j.toNat hJLt).2.2.2.2.2.1
        apply wp_join_group (ts := [i64]) (P := fun (_rcOut, ()) mS =>
          ∃ (stS : VkAlgArenaState) (remS : List VkAlgNumModel),
            stS.Wf ∧ stJ.Extends stS ∧ remS.length = pa.coeffs.length ∧
            (∀ n ∈ remS, VkAlgNumInArena stS n) ∧
            VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
              stS (qArr.set (k.toNat - 1) qk) remS mR mS)
        · rintro _Js ⟨_rcOut, ⟨⟩⟩ mS ⟨stS, remS, hWfS, hExtS, hRSLen, hRSIn, hmS⟩
          sym =>
          fsteps_nogrp
          · ftactic => rw [hJ1]; omega
          · ftactic =>
            exact ⟨by rw [hJ1]; omega, stS, remS, hWfS, vkAlgArenaExtends_trans hExtJ hExtS,
              hRSLen, hRSIn, hmS⟩
        intro Js hJs
        apply vkAlg_wp_load64 hLdBCJ
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBjLen
      fsteps_nogrp
      · ftactic =>
          have hExt0J := vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExtK hExt1) hExtJ
          have hInQkJ := (vkAlgNumInArena_extends hWf1 hWfJ hExtJ hInQk).1
          have hInBjJ := (vkAlgNumInArena_extends hWf hWfJ hExt0J
            (hPbIn bj (List.getElem_mem hJLt))).1
          apply vkAlg_wp_load64 hLdOCJ
        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBCJ
        fsteps_nogrp
        ftactic =>
          have hmLim := hmJUHide.val; unfold VkAlgArenaPrefixAt at hmLim
          (try dsimp only); rw [hI4, vkAlg_bv64_mul32, vkAlg_bv64_mul32, hKm1]
          apply vk_de_call_mul_ret (hMul := hMul) (hInA := hInQkJ) (hInB := hInBjJ)
          · exact fperm% hmLim
          · intro mF hmF
            have hR := (vkAlgNumArrayAt_to_ro (by simp [hQALen]; omega)
              (fperm% hmF : (VkAlgNumArrayAt outCPtr _ ⋆ _) mF)).2 (k.toNat - 1)
              (by simp [hQALen]; omega)
            exact ⟨by simpa [List.getElem_set_self] using hR,
              vkAlg_poly1Ro_elem_at hJLt hBRoR (fperm% hmJUHide.val) hLdBCJ (fperm% hmF)⟩
          · intro st2 m2 hWf2 hExt2 hm2E
            have hmE : VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen
                outPad st2 (qArr.set (k.toNat - 1) qk) remJ mR m2 := by
              unfold VkDeHeap VkAlgArenaPrefixAt; exact fperm% hm2E
            exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExt0J hExt2)
              (fun h => absurd h (by decide))
              (fun _ => vk_de_heap_err hRm hOutCapLe (by simp [hQALen]; omega) (by omega) hmE)
          intro st2 t4 m2 hWf2 hExt2 hInT4 hm2; clear hmLim
          have hInRKJ2 := (vkAlgNumInArena_extends hWfJ hWf2 hExt2
            (hRJIn (remJ[k.toNat - 1 + j.toNat]'(by omega)) (List.getElem_mem (by omega)))).1
        fsteps_nogrp
        ftactic =>
          (try dsimp only); rw [hI4, hI5, vkAlg_bv64_mul32, hKJ]
          apply vk_de_call_sub_ret (hAdd := hAdd) (hInA := hInRKJ2) (hInB := hInT4)
          · exact fperm% hm2
          · intro mF hmF
            exact ⟨(vkAlgNumArrayAt_to_ro (by omega)
                (fperm% hmF : (VkAlgNumArrayAt numsPtr remJ ⋆ _) mF)).2 _ (by omega),
              vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ _) mF)⟩
          · intro st3 m3 hWf3 hExt3 hm3E
            have s4 := vkAlgNumAt_to_slot_sep
              (fperm% hm3E : (VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ _) m3)
            have hmE : VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen
                outPad st3 (qArr.set (k.toNat - 1) qk) remJ mR m3 := by
              unfold VkDeHeap VkAlgArenaPrefixAt; exact fperm% s4
            exact hQ 5#64 st3 m3 vkAlg_statusOk_5 hWf3
              (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt0J hExt2) hExt3)
              (fun h => absurd h (by decide))
              (fun _ => vk_de_heap_err hRm hOutCapLe (by simp [hQALen]; omega) (by omega) hmE)
          intro st3 t5 m3 hWf3 hExt3 hInT5 hm3
          have s4 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ _) m3)
          have hSpR := vkAlgNumArrayAt_split_elem (i := k.toNat - 1 + j.toNat) (by omega)
            (fperm% s4 : (VkAlgNumArrayAt numsPtr remJ ⋆ _) m3)
          have hSpR' := vkAlgNumAt_to_slot_sep (fperm% hSpR :
            (VkAlgNumAt (numsPtr + BitVec.ofNat 64 (32 * (k.toNat - 1 + j.toNat))) _ ⋆ _) m3)
        fsteps_nogrp
        ftactic =>
          (try dsimp only); rw [hI5, vkAlg_bv64_mul32, hKJ]
          apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
          refine ⟨t5, _, fperm% hSpR', fun mF hmF =>
            vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 160#64) t5 ⋆ _) mF), ?_⟩
          intro m4 hm4
          have s5 := vkAlgNumAt_to_slot_sep (fperm% hm4 : (VkAlgNumAt (tmpPtr + 160#64) t5 ⋆ _) m4)
          have hJn := vkAlgNumArrayAt_join_elem (i := k.toNat - 1 + j.toNat) (by omega)
            (x := { t5 with pad := 0 }) (fperm% s5)
          have hExtJ3 := vkAlgArenaExtends_trans hExt2 hExt3
          obtain ⟨hRJ3, _⟩ := vkAlgListNumInArena_extends hWfJ hWf3 hExtJ3 hRJIn
        fsteps_nogrp; ftactic =>
          refine ⟨st3, remJ.set (k.toNat - 1 + j.toNat) { t5 with pad := 0 }, hWf3,
            hExtJ3, by simp [hRJLen], vk_de_set_in hRJ3 (vkAlgNumInArena_zeroPad hInT5), ?_⟩
          unfold VkDeHeap VkAlgArenaPrefixAt; simp only [List.length_set] at hJn ⊢; exact fperm% hJn
      · ftactic =>
        exact ⟨stJ, remJ, hWfJ, vkAlgArenaExtends_refl stJ, hRJLen, hRJIn, hmJHide.val⟩
    · ftactic =>
      have hExtKJ := vkAlgArenaExtends_trans hExt1 hExtJ
      exact ⟨stJ, qArr.set (k.toNat - 1) qk, remJ, hWfJ, hExtKJ, by simp [hQALen], hRJLen,
        vk_de_set_q_in hWfK hWfJ hExtKJ hKPos hQIn
          (vkAlgNumInArena_extends hWf1 hWfJ hExtJ hInQk).1,
        hRJIn, hmJHide.val⟩
  ftactic =>
    have hK0 : k.toNat = 0 := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
    have hQAllIn : ∀ n ∈ qArr, VkAlgNumInArena stK n := by
      intro n hn; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hn
      exact hQIn idx (by omega) hidx
    floop_inv
      (inv := fun (i, ()) mlR => mlK = mlR ∧ i.toNat ≤ pb.coeffs.length - 1)
      (μ := fun (i, ()) => pb.coeffs.length - 1 - i.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _⟩
    rename_i ihR hILeR
  fsteps_nogrp
  · ftactic =>
      have hILt := vk_de_sub1_lt hBLenPos (by omega) (by assumption)
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        change (i + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := i) (by omega)
      have hmKU := hmKHide.val; unfold VkDeHeap at hmKU
      have hElRo := (vkAlgNumArrayAt_to_ro (by omega)
        (fperm% hmKU : (VkAlgNumArrayAt numsPtr remK ⋆ _) mlK)).2 i.toNat (by omega)
      clear hmKU
      have hLdRLen : loadVal mlK i64 (numsPtr + i * (32 : BitVec 64) + 8#64) =
          some (BitVec.ofNat 64 (remK[i.toNat]'(by omega)).len) := by
        rw [vkAlg_bv64_mul32]; exact hElRo.2.2.2.2.2.1
      apply vkAlg_wp_load64 hLdRLen
    fsteps_nogrp
    · ftactic =>
      exact hQ 6#64 stK mlK vkAlg_statusOk_6 hWfK hExtK (fun h => absurd h (by decide))
        (fun _ => vk_de_heap_err hRm hOutCapLe (by omega) (by omega) hmKHide.val)
    · ftactic => rw [hI1]; omega
    · ftactic => exact ⟨rfl, by rw [hI1]; omega⟩
  ftactic =>
    floop_inv
      (inv := fun (ql2, ()) mlT => mlK = mlT ∧ ql2.toNat ≤ qArr.length)
      (μ := fun (ql2, ()) => ql2.toNat)
    · fjump; exact ⟨rfl, by rw [hQLenBv]; omega⟩
    rename_i ihT hQLeT
    apply wp_join_group (ts := []) (P := fun () mF =>
      mlK = mF ∧ (∀ hp : 0 < ql2.toNat, 0 < (qArr[ql2.toNat - 1]'(by omega)).len))
    · rintro _Jt ⟨⟩ mF ⟨rfl, hTop⟩
      sym => fsteps_nogrp; ftactic =>
      have hQBv : ql2 = BitVec.ofNat 64 ql2.toNat :=
        BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
      obtain ⟨okLen, hmFin⟩ := vk_de_trim_pack hRm hOutCapLe hQLeT (by omega) (by omega)
        hQAllIn hTop hmKHide.val
      rw [hQBv]; apply vkAlg_wp_store64 okLen
      exact hQ 1#64 stK _ vkAlg_statusOk_1 hWfK hExtK (fun _ => ⟨qArr.take ql2.toNat, hmFin⟩)
        (fun h => absurd rfl h)
    intro Jt hJt
  fsteps_nogrp
  · ftactic =>
      have hDPos : 0 < ql2.toNat := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
      have hDm1 : (ql2 - 1).toNat = ql2.toNat - 1 := by
        change (ql2 - 1#64).toNat = _; exact vkAlg_bv64_sub1_toNat hDPos
      have hmU := hmKHide.val; unfold VkDeHeap at hmU
      have hLdOC : loadVal mlK i64 outPtr = some outCPtr := by
        simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmU : (array64 outPtr _ ⋆ _) mlK)
      have hElRo := (vkAlgNumArrayAt_to_ro (by omega)
        (fperm% hmU : (VkAlgNumArrayAt outCPtr qArr ⋆ _) mlK)).2 (ql2.toNat - 1) (by omega)
      clear hmU
      have hLdQLen : loadVal mlK i64 (outCPtr + (ql2 - 1) * (32 : BitVec 64) + 8#64) =
          some (BitVec.ofNat 64 (qArr[ql2.toNat - 1]'(by omega)).len) := by
        rw [vkAlg_bv64_mul32, hDm1]; exact hElRo.2.2.2.2.2.1
      apply vkAlg_wp_load64 hLdOC
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdQLen
    fsteps_nogrp
    · ftactic => rw [hDm1]; omega
    · ftactic => exact ⟨rfl, by rw [hDm1]; omega⟩
    · ftactic => exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0)⟩
  · ftactic =>
    have hD0 : ql2.toNat = 0 := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
    exact ⟨rfl, fun hp => by omega⟩

#assert_std3 brep_vkalg_poly1_prim_part_wp
#assert_std3 brep_vkalg_poly1_div_exact_wp

end LeanQbe.T.Examples.BRep.Proofs
