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
open LeanQbe.T.Examples.Flint.Proofs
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

private theorem vk_pp_numVal_natAbs (limbs : List Nat) (n : VkAlgNumModel) :
    (vkAlgNumVal limbs n).natAbs = vkAlgLimbsVal (vkAlgNumSlice limbs n) := by
  unfold vkAlgNumVal; split <;> simp

private theorem vk_pp_numVal_nonneg {limbs : List Nat} {n : VkAlgNumModel} (hneg : n.neg = 0) :
    vkAlgNumVal limbs n = (vkAlgLimbsVal (vkAlgNumSlice limbs n) : Int) := by
  unfold vkAlgNumVal; simp [hneg]

private theorem vk_pp_limbsVal_eq1_iff {st : VkAlgArenaState} {g : VkAlgNumModel}
    (hWf : st.Wf) (hIn : VkAlgNumInArena st g) :
    (g.len = 1 ∧ st.limbs.getD g.off 0 = 1) ↔ vkAlgLimbsVal (vkAlgNumSlice st.limbs g) = 1 := by
  have hL := hWf.1; have hLL := hWf.2.2.1; have hI1 := hIn.1; have hNW := hIn.2
  have hSL : (vkAlgNumSlice st.limbs g).length = g.len := vkAlgNumSlice_length hNW.1 hNW.2.1
  constructor
  · rintro ⟨hg1, hl1⟩
    match hs : vkAlgNumSlice st.limbs g with
    | [] => rw [hs] at hSL; simp at hSL; omega
    | [w] =>
      have hw : w = st.limbs.getD g.off 0 := by
        have h0 := vkAlgNumSlice_getD hNW.1 hNW.2.1 (k := 0) (by omega)
        rw [hs, Nat.add_zero] at h0; simpa using h0
      unfold vkAlgLimbsVal; rw [hw, hl1]; rfl
    | _ :: _ :: _ => rw [hs] at hSL; simp at hSL; omega
  · intro hv1
    have hgt0 : 0 < g.len := by
      cases hgl : g.len with
      | zero =>
        have hnil : vkAlgNumSlice st.limbs g = [] := List.eq_nil_of_length_eq_zero (hSL.trans hgl)
        rw [hnil] at hv1; simp [vkAlgLimbsVal] at hv1
      | succ _ => exact Nat.zero_lt_succ _
    have hle1 : g.len ≤ 1 := by
      apply Classical.byContradiction; intro hge2
      match hs : vkAlgNumSlice st.limbs g with
      | [] => rw [hs] at hSL; simp at hSL; omega
      | [_] => rw [hs] at hSL; simp at hSL; omega
      | w0 :: w1 :: rest =>
        have hne : w1 :: rest ≠ [] := List.cons_ne_nil _ _
        have hgLen : g.len = rest.length + 2 := by rw [hs] at hSL; simp at hSL; omega
        have htop : 0 < (w1 :: rest).getD ((w1 :: rest).length - 1) 0 := by
          have hget := vkAlgNumSlice_getD hNW.1 hNW.2.1 (k := g.len - 1) (by omega)
          have htopG := hNW.2.2.2.2.2 hgt0
          rw [hs, show g.len - 1 = rest.length + 1 by omega] at hget
          simp only [List.getD_cons_succ] at hget
          change 0 < (w1 :: rest).getD rest.length 0
          rw [hget, show g.off + (rest.length + 1) = g.off + g.len - 1 by omega]
          exact htopG
        have hpos : 0 < vkAlgLimbsVal (w1 :: rest) := vkAlgLimbsVal_pos_of_top hne htop
        rw [hs] at hv1
        change w0 + vkAlgLimbBase * vkAlgLimbsVal (w1 :: rest) = 1 at hv1
        have hB : vkAlgLimbBase = 4294967296 := rfl; rw [hB] at hv1; omega
    have hg1 : g.len = 1 := by omega
    refine ⟨hg1, ?_⟩
    match hs : vkAlgNumSlice st.limbs g with
    | [] => rw [hs] at hSL; simp at hSL; omega
    | [w] =>
      have hw : w = st.limbs.getD g.off 0 := by
        have h0 := vkAlgNumSlice_getD hNW.1 hNW.2.1 (k := 0) (by omega)
        rw [hs, Nat.add_zero] at h0; simpa using h0
      rw [hs] at hv1; simp [vkAlgLimbsVal] at hv1; omega
    | _ :: _ :: _ => rw [hs] at hSL; simp at hSL; omega

private theorem vk_pp_content_step (cs : List Int) {k : Nat} (hk : k < cs.length) :
    vkAlgPoly1Content (cs.take (k + 1)) =
      Nat.gcd (vkAlgPoly1Content (cs.take k)) (cs[k]'hk).natAbs := by
  unfold vkAlgPoly1Content
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]; rfl

private theorem vk_pp_content_break (cs : List Int) {k : Nat}
    (h1 : vkAlgPoly1Content (cs.take k) = 1) : vkAlgPoly1Content cs = 1 := by
  have hsp : cs = cs.take k ++ cs.drop k := (List.take_append_drop k cs).symm
  unfold vkAlgPoly1Content at h1 ⊢
  conv => lhs; rw [hsp]
  rw [List.foldl_append, h1]; exact vkAlgPoly1Content_one_break _

private def VkPpDivInv (st st' : VkAlgArenaState) (poly : VkAlgPoly1Model)
    (done : List VkAlgNumModel) : Prop :=
  ∀ j, j < done.length →
    let cVal := (poly.toIntList st.limbs).getD j 0
    let dVal := (done.map (vkAlgNumVal st'.limbs)).getD j 0
    ((vkAlgPoly1Content (poly.toIntList st.limbs) = 1 ∨ cVal = 0) → dVal = cVal) ∧
    ((vkAlgPoly1Content (poly.toIntList st.limbs) ≠ 1 ∧ cVal ≠ 0) →
      dVal * (vkAlgPoly1Content (poly.toIntList st.limbs) : Int) = cVal)

private theorem vk_pp_div_step {st st' st2 : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {done : List VkAlgNumModel} {dEl : VkAlgNumModel}
    (hWf' : st'.Wf) (hWf2 : st2.Wf) (hExt2 : st'.Extends st2)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n)
    (hPrev : VkPpDivInv st st' poly done)
    (hNew :
      let cVal := (poly.toIntList st.limbs).getD done.length 0
      ((vkAlgPoly1Content (poly.toIntList st.limbs) = 1 ∨ cVal = 0) →
        vkAlgNumVal st2.limbs dEl = cVal) ∧
      ((vkAlgPoly1Content (poly.toIntList st.limbs) ≠ 1 ∧ cVal ≠ 0) →
        vkAlgNumVal st2.limbs dEl * (vkAlgPoly1Content (poly.toIntList st.limbs) : Int) = cVal)) :
    VkPpDivInv st st2 poly (done ++ [dEl]) := by
  intro j hj
  rw [List.map_append, List.map_singleton, vkAlgNumVal_map_extends hWf' hWf2 hExt2 hDoneIn]
  by_cases hlt : j < done.length
  · have hget : (done.map (vkAlgNumVal st'.limbs) ++ [vkAlgNumVal st2.limbs dEl]).getD j 0 =
        (done.map (vkAlgNumVal st'.limbs)).getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlt]),
        ← List.getD_eq_getElem?_getD]
    rw [hget]; exact hPrev j hlt
  · have hjeq : j = done.length := by simp at hj; omega
    subst hjeq
    have hget : (done.map (vkAlgNumVal st'.limbs) ++ [vkAlgNumVal st2.limbs dEl]).getD
        done.length 0 = vkAlgNumVal st2.limbs dEl := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map,
        Nat.sub_self]; rfl
    rw [hget]; exact hNew

private theorem vk_pp_finish_eq {st st' : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {done : List VkAlgNumModel} {dlen : Nat}
    (hFull : done.length = poly.coeffs.length) (hDLe : dlen ≤ done.length)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n)
    (hDiv : VkPpDivInv st st' poly done)
    (hTop : ∀ hp : 0 < dlen, 0 < (done[dlen - 1]'(by omega)).len)
    (hZero : ∀ i, dlen ≤ i → i < done.length → vkAlgNumVal st'.limbs (done.getD i default) = 0) :
    (done.take dlen).map (vkAlgNumVal st'.limbs) =
      vkAlgPoly1PrimPart (poly.toIntList st.limbs) := by
  rw [List.map_take]
  refine vkAlgPoly1PrimPart_of_div_exact rfl (by simp [VkAlgPoly1Model.toIntList, hFull])
    (fun j hj => by
      have hjl : j < done.length := by simp [VkAlgPoly1Model.toIntList] at hj; omega
      have h := hDiv j hjl
      have hg : (poly.toIntList st.limbs).getD j 0 = (poly.toIntList st.limbs)[j]'hj := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [hg] at h; exact h)
    (by simp [hDLe]) ?_ (fun i hi1 hi2 => by
      simp only [List.length_map] at hi2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi2]),
        Option.getD_some, List.getElem_map]
      have h := hZero i hi1 hi2
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h)
  by_cases h0 : dlen = 0
  · exact Or.inl h0
  · right
    have hPos : 0 < dlen := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, List.getElem_map]
    intro hz
    have := (vkAlgNumVal_eq_zero_iff (hDoneIn _ (List.getElem_mem (by omega))).2).mp hz
    have := hTop hPos; omega

private theorem vk_pp_trim_step {st' : VkAlgArenaState} {done : List VkAlgNumModel} {p : Nat}
    (hDPos : 0 < p) (hLe : p ≤ done.length) (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n)
    (hEl0 : (done[p - 1]'(by omega)).len = 0)
    (hPrev : ∀ i, p ≤ i → i < done.length → vkAlgNumVal st'.limbs (done.getD i default) = 0) :
    ∀ i, p - 1 ≤ i → i < done.length → vkAlgNumVal st'.limbs (done.getD i default) = 0 := by
  intro i hi1 hi2
  by_cases heq : i = p - 1
  · subst heq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact (vkAlgNumVal_eq_zero_iff (hDoneIn _ (List.getElem_mem (by omega))).2).mpr hEl0
  · exact hPrev i (by omega) hi2

private theorem vk_pp_gcd_skip_val {st : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {k : Nat} (hk : k < poly.coeffs.length)
    (hIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hLen0 : (poly.coeffs[k]'hk).len = 0) :
    vkAlgPoly1Content ((poly.toIntList st.limbs).take (k + 1)) =
      vkAlgPoly1Content ((poly.toIntList st.limbs).take k) := by
  rw [vk_pp_content_step _ (by simp [VkAlgPoly1Model.toIntList]; exact hk)]
  have h1 : (poly.toIntList st.limbs)[k]'(by simp [VkAlgPoly1Model.toIntList]; exact hk) = 0 := by
    simp only [VkAlgPoly1Model.toIntList, List.getElem_map]
    exact (vkAlgNumVal_eq_zero_iff (hIn _ (List.getElem_mem hk)).2).mpr hLen0
  rw [h1]; simp

private theorem vk_pp_gcd_take_step {st st' st1 : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {g g1 : VkAlgNumModel} {k : Nat} (hk : k < poly.coeffs.length)
    (hValCk' : vkAlgNumVal st'.limbs (poly.coeffs[k]'hk) =
      vkAlgNumVal st.limbs (poly.coeffs[k]'hk))
    (hGVal : vkAlgLimbsVal (vkAlgNumSlice st'.limbs g) =
      vkAlgPoly1Content ((poly.toIntList st.limbs).take k))
    (hG1Val : vkAlgLimbsVal (vkAlgNumSlice st1.limbs g1) =
      Nat.gcd (vkAlgLimbsVal (vkAlgNumSlice st'.limbs g))
        (vkAlgLimbsVal (vkAlgNumSlice st'.limbs (poly.coeffs[k]'hk)))) :
    vkAlgLimbsVal (vkAlgNumSlice st1.limbs ⟨g1.off, g1.len, g1.neg, 0⟩) =
      vkAlgPoly1Content ((poly.toIntList st.limbs).take (k + 1)) := by
  change vkAlgLimbsVal (vkAlgNumSlice st1.limbs g1) = _
  rw [hG1Val, hGVal, vk_pp_content_step _ (by simp [VkAlgPoly1Model.toIntList]; exact hk)]
  congr 1; rw [← vk_pp_numVal_natAbs, hValCk']; simp [VkAlgPoly1Model.toIntList]

private def VkPpHeap (arenaPtr limbsPtr tmpPtr outPtr outCPtr : BitVec 64) (outCap : Nat)
    (oldOutLen outPad : BitVec 64) (st : VkAlgArenaState) (g : VkAlgNumModel)
    (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
  VkAlgNumAt (tmpPtr + 128#64) g ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
  VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
  VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
  array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
  VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR

private def VkPpDivHeap (arenaPtr limbsPtr tmpPtr outPtr outCPtr : BitVec 64) (outCap : Nat)
    (oldOutLen outPad : BitVec 64) (st : VkAlgArenaState) (g : VkAlgNumModel)
    (done : List VkAlgNumModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
  VkAlgNumAt (tmpPtr + 128#64) g ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
  VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
  VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
  array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
  VkAlgNumArrayAt outCPtr done ⋆
  VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length)) (4 * (outCap - done.length)) ⋆ Eq mR

private theorem vk_pp_div_step_copy {st st' : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {done : List VkAlgNumModel} {k : Nat} (hKLt : k < poly.coeffs.length)
    (hDoneLen : done.length = k) (hWf : st.Wf) (hWf' : st'.Wf) (hExt : st.Extends st')
    (hCoeffsIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n) (hDoneVal : VkPpDivInv st st' poly done)
    (hCpCond : vkAlgPoly1Content (poly.toIntList st.limbs) = 1 ∨
      vkAlgNumVal st.limbs (poly.coeffs[k]'hKLt) = 0) :
    VkAlgNumInArena st' { poly.coeffs[k]'hKLt with pad := 0 } ∧
    VkPpDivInv st st' poly (done ++ [{ poly.coeffs[k]'hKLt with pad := 0 }]) := by
  let ck := poly.coeffs[k]'hKLt
  obtain ⟨hInCk', hValCk'⟩ := vkAlgNumInArena_extends hWf hWf' hExt
    (hCoeffsIn ck (List.getElem_mem hKLt))
  have hCV : (poly.toIntList st.limbs).getD done.length 0 = vkAlgNumVal st.limbs ck := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [VkAlgPoly1Model.toIntList]; omega), Option.getD_some]
    simp [VkAlgPoly1Model.toIntList, ck, hDoneLen]
  refine ⟨vkAlgNumInArena_zeroPad hInCk',
    vk_pp_div_step hWf' hWf' (vkAlgArenaExtends_refl st') hDoneIn hDoneVal
      ⟨fun _ => by rw [vkAlgNumVal_zeroPad, hValCk', hCV],
       fun h => by rw [hCV] at h; exact False.elim (hCpCond.elim h.1 h.2)⟩⟩

private theorem vk_pp_div_step_exact {st stG st' st2 : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {g qEl : VkAlgNumModel} {done : List VkAlgNumModel} {k : Nat}
    (hKLt : k < poly.coeffs.length) (hDoneLen : done.length = k)
    (hWf : st.Wf) (hWfG : stG.Wf) (hWf' : st'.Wf) (hWf2 : st2.Wf)
    (hExtG : st.Extends stG) (hExt' : stG.Extends st') (hExt2 : st'.Extends st2)
    (hCoeffsIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hInG : VkAlgNumInArena stG g) (hGNeg : g.neg = 0)
    (hGCont : vkAlgLimbsVal (vkAlgNumSlice stG.limbs g) =
      vkAlgPoly1Content (poly.toIntList st.limbs))
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n) (hDoneVal : VkPpDivInv st st' poly done)
    (hIso0 : vkAlgPoly1Content (poly.toIntList st.limbs) ≠ 1)
    (hCkValNe : vkAlgNumVal st.limbs (poly.coeffs[k]'hKLt) ≠ 0)
    (hQMul : vkAlgNumVal st2.limbs qEl * vkAlgNumVal st'.limbs g =
      vkAlgNumVal st'.limbs (poly.coeffs[k]'hKLt)) :
    VkPpDivInv st st2 poly (done ++ [qEl]) := by
  let ck := poly.coeffs[k]'hKLt
  obtain ⟨_, hValCk'⟩ := vkAlgNumInArena_extends hWf hWf' (vkAlgArenaExtends_trans hExtG hExt')
    (hCoeffsIn ck (List.getElem_mem hKLt))
  obtain ⟨_, hValG'⟩ := vkAlgNumInArena_extends hWfG hWf' hExt' hInG
  have hCV : (poly.toIntList st.limbs).getD done.length 0 = vkAlgNumVal st.limbs ck := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [VkAlgPoly1Model.toIntList]; omega), Option.getD_some]
    simp [VkAlgPoly1Model.toIntList, ck, hDoneLen]
  rw [hValG', vk_pp_numVal_nonneg hGNeg, hGCont, hValCk'] at hQMul
  exact vk_pp_div_step hWf' hWf2 hExt2 hDoneIn hDoneVal
    ⟨fun h => by rw [hCV] at h; exact False.elim (h.elim hIso0 hCkValNe),
     fun _ => by rw [hCV]; exact hQMul⟩

private theorem vk_pp_snoc_in {st' st2 : VkAlgArenaState} {done : List VkAlgNumModel}
    {dEl : VkAlgNumModel} (hWf' : st'.Wf) (hWf2 : st2.Wf) (hExt2 : st'.Extends st2)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n) (hInEl : VkAlgNumInArena st2 dEl) :
    ∀ n ∈ done ++ [dEl], VkAlgNumInArena st2 n := fun n hn => by
  obtain ⟨hDoneIn2, _⟩ := vkAlgListNumInArena_extends hWf' hWf2 hExt2 hDoneIn
  simp only [List.mem_append, List.mem_singleton] at hn
  rcases hn with h | rfl
  · exact hDoneIn2 n h
  · exact hInEl

private theorem vk_p1c_bv0_nat {n : Nat} (hlt : n < 2 ^ 64) (h0 : BitVec.ofNat 64 n = 0) :
    n = 0 := by
  have hB : (BitVec.ofNat 64 n).toNat = 0 := by rw [h0]; rfl
  rwa [vkAlg_bv64_ofNat_toNat hlt] at hB

private theorem vk_p1c_call_gcd_ret {Γ : Env}
    (hGcd : Γ.Has "brep_vkalg_bi_gcd" brepVkAlgBiGcdSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 2#64 ∨ rc = 5#64) → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (g : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' g → g.neg = 0 →
      vkAlgLimbsVal (vkAlgNumSlice st'.limbs g) =
        Nat.gcd (vkAlgLimbsVal (vkAlgNumSlice st.limbs a))
          (vkAlgLimbsVal (vkAlgNumSlice st.limbs b)) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumAt outPtr g ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_gcd"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hGcd; dsimp only [vals, Arg.val, brepVkAlgBiGcdSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨g, hInG, hGNeg, hGVal, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' g m' hWf' hExt' hInG hGNeg hGVal hm'

private theorem vk_p1c_call_div_exact_ret {Γ : Env}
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
      vkAlgNumVal st'.limbs q * vkAlgNumVal st.limbs b = vkAlgNumVal st.limbs a →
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
      obtain ⟨q, hInQ, hQVal, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' q m' hWf' hExt' hInQ hQVal hm'

private theorem vk_p1c_call_copy {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {dst src : BitVec 64} {a : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hm : (VkAlgNumSlot dst ⋆ R) m) (hRo : ∀ mR, R mR → VkAlgNumRoAt src a mR)
    (hk : ∀ m', (VkAlgNumAt dst { a with pad := 0 } ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
      (Arg.var dst, Arg.var src, ()) k) m := by
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  exact ⟨a, R, hm, hRo, hk⟩

private theorem vk_pp_trim_inv_init {st' : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {done : List VkAlgNumModel} {ml : Mem 64}
    (hFull : done.length = poly.coeffs.length)
    (hPLen64 : (BitVec.ofNat 64 poly.coeffs.length).toNat = poly.coeffs.length) :
    ml = ml ∧ (BitVec.ofNat 64 poly.coeffs.length).toNat ≤ done.length ∧
    ∀ i, (BitVec.ofNat 64 poly.coeffs.length).toNat ≤ i → i < done.length →
      vkAlgNumVal st'.limbs (done.getD i default) = 0 :=
  ⟨rfl, by rw [hPLen64]; omega, fun _ h1 h2 => by rw [hPLen64] at h1; omega⟩

private theorem vk_pp_g1_one_break {st st' st1 : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {g1c : VkAlgNumModel} {k : Nat} (hWf1 : st1.Wf) (hExt' : st.Extends st')
    (hExt1 : st'.Extends st1) (hInG1c : VkAlgNumInArena st1 g1c) (hG1Neg : g1c.neg = 0)
    (hg1 : g1c.len = 1) (hLimb1 : BitVec.ofNat 64 (st1.limbs.getD g1c.off 0) = 1)
    (hG1Cont : vkAlgLimbsVal (vkAlgNumSlice st1.limbs g1c) =
      vkAlgPoly1Content ((poly.toIntList st.limbs).take (k + 1))) :
    st.Extends st1 ∧ g1c.neg = 0 ∧
    vkAlgLimbsVal (vkAlgNumSlice st1.limbs g1c) = vkAlgPoly1Content (poly.toIntList st.limbs) := by
  have hl1 : st1.limbs.getD g1c.off 0 = 1 :=
    vkAlg_bv64_eq1_nat (Nat.lt_trans (hWf1.2.2.2 g1c.off (by have := hInG1c.1; omega)) (by decide))
      hLimb1
  have hOne := (vk_pp_limbsVal_eq1_iff hWf1 hInG1c).mp ⟨hg1, hl1⟩
  exact ⟨vkAlgArenaExtends_trans hExt' hExt1, hG1Neg,
    hOne.trans (vk_pp_content_break _ (hG1Cont.symm.trans hOne)).symm⟩

private theorem vk_pp_iso_one_ok {st stG : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {g : VkAlgNumModel} (hWfG : stG.Wf) (hInG : VkAlgNumInArena stG g)
    (hGCont : vkAlgLimbsVal (vkAlgNumSlice stG.limbs g) =
      vkAlgPoly1Content (poly.toIntList st.limbs))
    (hg1 : g.len = 1) (hLimb1 : BitVec.ofNat 64 (stG.limbs.getD g.off 0) = 1) :
    (1#64 : BitVec 64) = 1#64 ↔ vkAlgPoly1Content (poly.toIntList st.limbs) = 1 := by
  have hl1 : stG.limbs.getD g.off 0 = 1 :=
    vkAlg_bv64_eq1_nat (Nat.lt_trans (hWfG.2.2.2 g.off (by have := hInG.1; omega)) (by decide))
      hLimb1
  exact ⟨fun _ => by rw [← hGCont]; exact (vk_pp_limbsVal_eq1_iff hWfG hInG).mp ⟨hg1, hl1⟩,
    fun _ => rfl⟩

private theorem vk_pp_iso_zero_of_limb {st stG : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {g : VkAlgNumModel} (hWfG : stG.Wf) (hInG : VkAlgNumInArena stG g)
    (hGCont : vkAlgLimbsVal (vkAlgNumSlice stG.limbs g) =
      vkAlgPoly1Content (poly.toIntList st.limbs))
    (hNe : BitVec.ofNat 64 (stG.limbs.getD g.off 0) ≠ 1) :
    (0#64 : BitVec 64) = 1#64 ↔ vkAlgPoly1Content (poly.toIntList st.limbs) = 1 :=
  ⟨fun h => absurd h (by decide), fun h1 =>
    absurd (by rw [((vk_pp_limbsVal_eq1_iff hWfG hInG).mpr (hGCont.trans h1)).2]; rfl) hNe⟩

private theorem vk_pp_iso_zero_of_len {st stG : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {g : VkAlgNumModel} (hWfG : stG.Wf) (hInG : VkAlgNumInArena stG g)
    (hGCont : vkAlgLimbsVal (vkAlgNumSlice stG.limbs g) =
      vkAlgPoly1Content (poly.toIntList st.limbs))
    (hNe : BitVec.ofNat 64 g.len ≠ 1) :
    (0#64 : BitVec 64) = 1#64 ↔ vkAlgPoly1Content (poly.toIntList st.limbs) = 1 :=
  ⟨fun h => absurd h (by decide), fun h1 =>
    absurd (by rw [((vk_pp_limbsVal_eq1_iff hWfG hInG).mpr (hGCont.trans h1)).1]; rfl) hNe⟩

private theorem vk_pp_ck_ne0 {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {k : Nat}
    (hKLt : k < poly.coeffs.length) (hIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hNe : BitVec.ofNat 64 (poly.coeffs[k]'hKLt).len ≠ 0) :
    vkAlgNumVal st.limbs (poly.coeffs[k]'hKLt) ≠ 0 := fun h0 => by
  have hPos := vkAlg_bv64_ne0_pos hNe
  have := (vkAlgNumVal_eq_zero_iff (hIn _ (List.getElem_mem hKLt)).2).mp h0; omega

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
  rcases vkAlgPoly1RoAt_lift (fperm% hmOpen0 : (_ ⋆ Eq mR) m) hPRoR with
    ⟨cPtr, hPLenLeCap, hPCapLeMax, _, hLdC, hLdPLen, hLdPCap, _, _, hCArr⟩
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
        have hNil := List.eq_nil_of_length_eq_zero
          (vk_p1c_bv0_nat (n := poly.coeffs.length) (by omega) (by assumption))
        apply vkAlg_wp_store64_imm okL0
        exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
          (fun _ => ⟨[], by simp [VkAlgPoly1Model.toIntList, hNil, vkAlgPoly1PrimPart,
            vkAlgPoly1Content], hmOk⟩) (fun h => absurd rfl h)
    · ftactic =>
        have hPLen64 := vkAlg_bv64_ofNat_toNat (n := poly.coeffs.length) (by omega)
        have hOutCap64 := vkAlg_bv64_ofNat_toNat (n := outCap) (by omega)
        apply vkAlg_wp_load64 hLdOCap; sym =>
          fsteps_nogrp
          · ftactic => exact hRet5
          · ftactic =>
              have hPLenLeOut : poly.coeffs.length ≤ outCap := by
                have hM1 := Nat.mod_eq_of_lt (a := poly.coeffs.length) (b := 2 ^ 64) (by omega)
                have hM2 := Nat.mod_eq_of_lt (a := outCap) (b := 2 ^ 64) (by omega); omega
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
                      stG.Wf ∧ st.Extends stG ∧ VkAlgNumInArena stG g ∧ g.neg = 0 ∧
                      vkAlgLimbsVal (vkAlgNumSlice stG.limbs g) =
                        vkAlgPoly1Content (poly.toIntList st.limbs) ∧
                      VkPpHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr outCap oldOutLen outPad
                        stG g mR mG)
                  · rintro _Jbrk ⟨_kOut, ⟨⟩⟩ mG ⟨stG, g, hWfG, hExtG, hInG, hGNeg, hGCont, hmG⟩
                    unfold VkPpHeap at hmG
                    have hGRo := vkAlgNumAt_to_ro
                      (fperm% hmG : (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) mG)
                    have hmGHide : VkAlgHide _ := ⟨hmG⟩; clear hmG
                    apply wp_join_group (ts := [i64]) (P := fun (isOne, ()) mI =>
                      mG = mI ∧ (isOne = 0#64 ∨ isOne = 1#64) ∧
                      (isOne = 1#64 ↔ vkAlgPoly1Content (poly.toIntList st.limbs) = 1))
                    · rintro _Jiso ⟨isOne, ⟨⟩⟩ mI ⟨rfl, hIso, hIsoIff⟩
                      floop_inv
                        (inv := fun (k, ()) ml => k.toNat ≤ poly.coeffs.length ∧
                          ∃ (st' : VkAlgArenaState) (done : List VkAlgNumModel),
                            st'.Wf ∧ stG.Extends st' ∧ done.length = k.toNat ∧
                            (∀ n ∈ done, VkAlgNumInArena st' n) ∧ VkPpDivInv st st' poly done ∧
                            VkPpDivHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr outCap oldOutLen
                              outPad st' g done mR ml)
                        (μ := fun (k, ()) => poly.coeffs.length - k.toNat)
                      · fjump; refine ⟨Nat.zero_le _, stG, [], hWfG, vkAlgArenaExtends_refl stG,
                          rfl, fun _ h => by simp at h, fun _ h => by simp at h, ?_⟩
                        unfold VkPpDivHeap
                        simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero,
                          vkAlgNumArrayAt_nil, BitVec.add_zero]; exact fperm% hmGHide.val
                      · rename_i ml ih2 hKLe2 st' done hWf' hExt' hDoneLen hDoneIn hDoneVal hmL
                        unfold VkPpDivHeap at hmL
                        have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hKLt : k.toNat < poly.coeffs.length := by omega
                              have hK1 : (k + 1).toNat = k.toNat + 1 := by
                                change (k + 1#64).toNat = _
                                exact vkAlg_bv64_add1_toNat (x := k) (by omega)
                              rcases vkAlgPoly1RoAt_lift (fperm% hmLHide.val : (_ ⋆ Eq mR) ml)
                                hPRoR with ⟨cPtrL, _, _, _, hLdCL, _, _, _, _, hCArrL⟩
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
                                  VkPpDivInv st st2 poly (done ++ [dEl]) ∧
                                  VkPpDivHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr outCap
                                    oldOutLen outPad st2 g (done ++ [dEl]) mR mStep)
                              · rintro _Js ⟨⟩ mStep ⟨st2, dEl, hWf2, hExt2, hInEl, hElVal, hmStep⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hK1]; omega
                                  · ftactic => exact ⟨by rw [hK1]; omega, st2, done ++ [dEl], hWf2,
                                      vkAlgArenaExtends_trans hExt' hExt2,
                                      by rw [hK1]; simp [hDoneLen],
                                      vk_pp_snoc_in hWf' hWf2 hExt2 hDoneIn hInEl, hElVal, hmStep⟩
                              intro Js hJs
                              apply wp_join_group (ts := []) (P := fun () mC =>
                                ml = mC ∧ (vkAlgPoly1Content (poly.toIntList st.limbs) = 1 ∨
                                  vkAlgNumVal st.limbs ck = 0))
                              · rintro _Jcp ⟨⟩ mC ⟨rfl, hCpCond⟩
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
                                      (x := { ck with pad := 0 }) (fperm% hm2 :
                                        (VkAlgNumArrayAt outCPtr done ⋆ VkAlgNumAt
                                          (outCPtr + BitVec.ofNat 64 (32 * done.length))
                                          { ck with pad := 0 } ⋆ _) m2)
                                    obtain ⟨hInC, hDivC⟩ := vk_pp_div_step_copy hKLt hDoneLen hWf
                                      hWf' (vkAlgArenaExtends_trans hExtG hExt') hCoeffsIn
                                      hDoneIn hDoneVal hCpCond
                                    apply hJs; exact ⟨st', { ck with pad := 0 }, hWf',
                                      vkAlgArenaExtends_refl st', hInC, hDivC, by
                                        unfold VkPpDivHeap
                                        rw [List.length_append, List.length_singleton]
                                        exact fperm% hSnoc⟩
                              intro Jcp hJcp
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨rfl, Or.inl (hIsoIff.mp (by assumption))⟩
                                · ftactic =>
                                    apply vkAlg_wp_load64 hLdCL; sym =>
                                      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCkLen
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hLen0 := vk_p1c_bv0_nat hCkRo.2.1 (by assumption)
                                          exact ⟨rfl, Or.inr ((vkAlgNumVal_eq_zero_iff
                                            (hCoeffsIn ck (List.getElem_mem hKLt)).2).mpr hLen0)⟩
                                      · ftactic =>
                                          have hIso0 :
                                              vkAlgPoly1Content (poly.toIntList st.limbs) ≠ 1 :=
                                            fun h1 =>
                                              (by assumption : isOne ≠ 1#64) (hIsoIff.mpr h1)
                                          have hCkValNe :=
                                            vk_pp_ck_ne0 hKLt hCoeffsIn (by assumption)
                                          apply vkAlg_wp_load64 hLdCL; sym =>
                                            fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdOC
                                            fsteps_nogrp; ftactic =>
                                              have hSp := vk_p1c_split_out_slot (by omega)
                                                (fperm% hmLHide.val : (VkAlgWordSlots _
                                                  (4 * (outCap - done.length)) ⋆ _) ml)
                                              obtain ⟨hInCk', _⟩ := vkAlgNumInArena_extends hWf hWf'
                                                (vkAlgArenaExtends_trans hExtG hExt')
                                                (hCoeffsIn ck (List.getElem_mem hKLt))
                                              obtain ⟨hInG', _⟩ :=
                                                vkAlgNumInArena_extends hWfG hWf' hExt' hInG
                                              (try dsimp only)
                                              rw [hI4, vkAlg_bv64_mul32, vkAlg_bv64_mul32,
                                                ← hDoneLen]
                                              apply vk_p1c_call_div_exact_ret (hDivEx := hDivEx)
                                                (hInA := hInCk') (hInB := hInG')
                                              · exact fperm% hSp
                                              · intro mF hmF
                                                exact ⟨by rw [hDoneLen]
                                                          exact vkAlg_poly1Ro_elem_at hKLt hPRoR
                                                            (fperm% hmLHide.val) hLdCL (fperm% hmF),
                                                  vkAlgNumAt_to_ro (fperm% hmF :
                                                    (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) mF)⟩
                                              · intro rc2 st2 m2 hRc2 hNe2 hWf2 hExt2 hm2E
                                                have s0 := vkAlgNumAt_to_slot_sep (fperm% hm2E :
                                                  (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) m2)
                                                have h12 := vkAlg_prefix12_close4
                                                  (fperm% (vk_p1c_join_out_slot (by omega)
                                                    (fperm% s0)))
                                                exact hQ rc2 st2 m2 (vkAlg_statusOk_of_1356 hRc2)
                                                  hWf2 (vkAlgArenaExtends_trans
                                                    (vkAlgArenaExtends_trans hExtG hExt') hExt2)
                                                  (fun h => absurd h hNe2)
                                                  (fun _ => vk_p1c_close_buf_err hRm hOutCapLe
                                                    (by omega) (fperm% h12))
                                              intro st2 qEl m2 hWf2 hExt2 hInQ hQMul hm2
                                              have hSnoc := vkAlgNumArrayAt_snoc (xs := done)
                                                (x := qEl) (fperm% hm2 :
                                                  (VkAlgNumArrayAt outCPtr done ⋆ VkAlgNumAt
                                                    (outCPtr + BitVec.ofNat 64 (32 * done.length))
                                                    qEl ⋆ _) m2)
                                              rw [wp_jump]; apply hJs
                                              exact ⟨st2, qEl, hWf2, hExt2, hInQ,
                                                vk_pp_div_step_exact hKLt hDoneLen hWf hWfG hWf'
                                                  hWf2 hExtG hExt' hExt2 hCoeffsIn hInG hGNeg
                                                  hGCont hDoneIn hDoneVal hIso0 hCkValNe hQMul,
                                                by unfold VkPpDivHeap
                                                   rw [List.length_append, List.length_singleton]
                                                   exact fperm% hSnoc⟩
                          · ftactic =>
                              have hDoneFull : done.length = poly.coeffs.length := by
                                have hM := Nat.mod_eq_of_lt (a := poly.coeffs.length) (b := 2 ^ 64)
                                  (by omega); omega
                              floop_inv
                                (inv := fun (plen2, ()) mlT =>
                                  ml = mlT ∧ plen2.toNat ≤ done.length ∧
                                  ∀ i, plen2.toNat ≤ i → i < done.length →
                                    vkAlgNumVal st'.limbs (done.getD i default) = 0)
                                (μ := fun (plen2, ()) => plen2.toNat)
                              · fjump; exact vk_pp_trim_inv_init hDoneFull hPLen64
                              · rename_i ihT hPLeT hTrimZ
                                apply wp_join_group (ts := []) (P := fun () mF =>
                                  ml = mF ∧ (∀ hp : 0 < plen2.toNat,
                                    0 < (done[plen2.toNat - 1]'(by omega)).len))
                                · rintro _Jt ⟨⟩ mF ⟨rfl, hTop⟩
                                  sym => fsteps_nogrp; ftactic =>
                                    have hPBv : plen2 = BitVec.ofNat 64 plen2.toNat :=
                                      BitVec.eq_of_toNat_eq
                                        (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                                    have h12 := vkAlg_prefix12_close4
                                      (fperm% (vkAlgNumAt_to_slot_sep (fperm% hmLHide.val :
                                        (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) ml)))
                                    obtain ⟨okLen, hmFin⟩ := vk_p1c_trim_store_pack hRm hOutCapLe
                                      hPLeT (by omega) hDoneIn hTop (fperm% h12)
                                    rw [hPBv]; apply vkAlg_wp_store64 okLen
                                    exact hQ 1#64 st' _ vkAlg_statusOk_1 hWf'
                                      (vkAlgArenaExtends_trans hExtG hExt')
                                      (fun _ => ⟨done.take plen2.toNat, vk_pp_finish_eq hDoneFull
                                        hPLeT hDoneIn hDoneVal hTop hTrimZ, hmFin⟩)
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
                                      have hElRo := (vkAlgNumArrayAt_to_ro (by omega)
                                        (fperm% hmLHide.val :
                                          (VkAlgNumArrayAt outCPtr done ⋆ _) ml)).2
                                        (plen2.toNat - 1) (by omega)
                                      have hLdElLen : loadVal ml i64
                                          (outCPtr + (plen2 - 1) * (32 : BitVec 64) + 8#64) =
                                          some (BitVec.ofNat 64
                                            (done[plen2.toNat - 1]'(by omega)).len) := by
                                        rw [vkAlg_bv64_mul32, hDm1]; exact hElRo.2.2.2.2.2.1
                                      apply vkAlg_wp_load64 hLdOC; sym => fsteps_nogrp; ftactic =>
                                      apply vkAlg_wp_load64 hLdElLen; sym =>
                                        fsteps_nogrp
                                        · ftactic => rw [hDm1]; omega
                                        · ftactic =>
                                            have hEl0 := vk_p1c_bv0_nat hElRo.2.1 (by assumption)
                                            exact ⟨rfl, by rw [hDm1]; omega, by
                                              rw [hDm1]; exact vk_pp_trim_step hDPos hPLeT hDoneIn
                                                hEl0 hTrimZ⟩
                                        · ftactic => exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos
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
                            · ftactic => exact ⟨rfl, Or.inr rfl, vk_pp_iso_one_ok hWfG hInG hGCont
                                hg1 (by assumption)⟩
                            · ftactic => exact ⟨rfl, Or.inl rfl, vk_pp_iso_zero_of_limb hWfG hInG
                                hGCont (by assumption)⟩
                      · ftactic => exact ⟨rfl, Or.inl rfl, vk_pp_iso_zero_of_len hWfG hInG hGCont
                          (by assumption)⟩
                  intro Jbrk hJbrk
                  floop_inv
                    (inv := fun (k, ()) ml => k.toNat ≤ poly.coeffs.length ∧
                      ∃ (st' : VkAlgArenaState) (g : VkAlgNumModel),
                        st'.Wf ∧ st.Extends st' ∧ VkAlgNumInArena st' g ∧ g.neg = 0 ∧
                        vkAlgLimbsVal (vkAlgNumSlice st'.limbs g) =
                          vkAlgPoly1Content ((poly.toIntList st.limbs).take k.toNat) ∧
                        VkPpHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr outCap oldOutLen outPad
                          st' g mR ml)
                    (μ := fun (k, ()) => poly.coeffs.length - k.toNat)
                  · fjump; exact ⟨Nat.zero_le _, st, g0, hWf, vkAlgArenaExtends_refl st,
                      vk_p1c_zero_in_arena hWf, rfl, by simp [g0, vkAlgNumSlice, vkAlgLimbsVal,
                        vkAlgPoly1Content], by unfold VkPpHeap; exact fperm% hmG0Hide.val⟩
                  · rename_i ml ih1 hKLe1 st' g hWf' hExt' hInG hGNeg hGVal hmL
                    unfold VkPpHeap at hmL; have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hKLt : k.toNat < poly.coeffs.length := by omega
                          have hK1 : (k + 1).toNat = k.toNat + 1 := by
                            change (k + 1#64).toNat = _
                            exact vkAlg_bv64_add1_toNat (x := k) (by omega)
                          rcases vkAlgPoly1RoAt_lift (fperm% hmLHide.val : (_ ⋆ Eq mR) ml)
                            hPRoR with ⟨cPtrL, _, _, _, hLdCL, _, _, _, _, hCArrL⟩
                          let ck := poly.coeffs[k.toNat]'hKLt; have hCkRo := hCArrL k.toNat hKLt
                          have hLdCkLen : loadVal ml i64
                              (cPtrL + k * (32 : BitVec 64) + 8#64) =
                              some (BitVec.ofNat 64 ck.len) := by
                            rw [vkAlg_bv64_mul32]; exact hCkRo.2.2.2.2.2.1
                          apply wp_join_group (ts := []) (P := fun () mStep =>
                            ∃ (st2 : VkAlgArenaState) (g2 : VkAlgNumModel),
                              st2.Wf ∧ st'.Extends st2 ∧ VkAlgNumInArena st2 g2 ∧ g2.neg = 0 ∧
                              vkAlgLimbsVal (vkAlgNumSlice st2.limbs g2) =
                                vkAlgPoly1Content ((poly.toIntList st.limbs).take (k.toNat + 1)) ∧
                              VkPpHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr outCap oldOutLen
                                outPad st2 g2 mR mStep)
                          · rintro _Js ⟨⟩ mStep
                              ⟨st2, g2, hWf2, hExt2, hInG2, hG2Neg, hG2Val, hmStep⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic => rw [hK1]; omega
                              · ftactic => exact ⟨by rw [hK1]; omega, st2, g2, hWf2,
                                  vkAlgArenaExtends_trans hExt' hExt2, hInG2, hG2Neg,
                                  by rw [hK1]; exact hG2Val, hmStep⟩
                          intro Js hJs; sym =>
                            ftactic => apply vkAlg_wp_load64 hLdCL
                            fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCkLen
                            fsteps_nogrp
                            · ftactic =>
                                apply vkAlg_wp_load64 hLdCL; sym =>
                                  fsteps_nogrp; ftactic =>
                                    obtain ⟨hInCk', hValCk'⟩ := vkAlgNumInArena_extends hWf hWf'
                                      hExt' (hCoeffsIn ck (List.getElem_mem hKLt))
                                    (try dsimp only); rw [hI4, hI5, vkAlg_bv64_mul32]
                                    apply vk_p1c_call_gcd_ret (hGcd := hGcd)
                                      (hInA := hInG) (hInB := hInCk')
                                    · exact fperm% hmLHide.val
                                    · intro mF hmF
                                      exact ⟨vkAlgNumAt_to_ro (fperm% hmF :
                                          (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) mF),
                                        vkAlg_poly1Ro_elem_at hKLt hPRoR (fperm% hmLHide.val)
                                          hLdCL (fperm% hmF)⟩
                                    · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hm1E
                                      have h12 := vkAlg_prefix12_close4
                                        (fperm% (vkAlgNumAt_to_slot_sep (fperm% hm1E :
                                          (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) m1)))
                                      exact hQ rc1 st1 m1 (vkAlg_statusOk_of_125 hRc1) hWf1
                                        (vkAlgArenaExtends_trans hExt' hExt1)
                                        (fun h => absurd h hNe1)
                                        (fun _ => vk_p1c_close_raw_err hRm hOutCapLe (fperm% h12))
                                    intro st1 g1 m1 hWf1 hExt1 hInG1 hG1Neg hG1Val hm1
                                    let g1c : VkAlgNumModel := ⟨g1.off, g1.len, g1.neg, 0⟩
                                    have hInG1c := vkAlgNumInArena_zeroPad hInG1
                                    have hG1Cont := vk_pp_gcd_take_step hKLt hValCk' hGVal hG1Val
                                    have hm1' := vkAlgNumAt_to_slot_sep (fperm% hm1 :
                                      (VkAlgNumAt (tmpPtr + 128#64) g ⋆ _) m1)
                                    sym => fsteps_nogrp; ftactic =>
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
                                                  obtain ⟨hE, hN, hC⟩ := vk_pp_g1_one_break hWf1
                                                    hExt' hExt1 hInG1c hG1Neg hg1 (by assumption)
                                                    hG1Cont
                                                  exact ⟨st1, g1c, hWf1, hE, hInG1c, hN, hC,
                                                    by unfold VkPpHeap; exact fperm% hm2Hide.val⟩
                                              · ftactic => exact ⟨st1, g1c, hWf1, hExt1, hInG1c,
                                                  hG1Neg, hG1Cont,
                                                  by unfold VkPpHeap; exact fperm% hm2Hide.val⟩
                                        · ftactic => exact ⟨st1, g1c, hWf1, hExt1, hInG1c, hG1Neg,
                                            hG1Cont, by unfold VkPpHeap; exact fperm% hm2Hide.val⟩
                            · ftactic =>
                                have hLen0 : ck.len = 0 := by
                                  have hM := Nat.mod_eq_of_lt (a := ck.len) (b := 2 ^ 64) hCkRo.2.1
                                  have : (0 : BitVec 64).toNat = 0 := rfl; omega
                                exact ⟨st', g, hWf', vkAlgArenaExtends_refl st', hInG, hGNeg,
                                  hGVal.trans (vk_pp_gcd_skip_val hKLt hCoeffsIn hLen0).symm,
                                  by unfold VkPpHeap; exact fperm% hmLHide.val⟩
                      · ftactic =>
                          have hKFull : k.toNat = poly.coeffs.length := by
                            have hM := Nat.mod_eq_of_lt (a := poly.coeffs.length) (b := 2 ^ 64)
                              (by omega); omega
                          have hTakeAll : (poly.toIntList st.limbs).take k.toNat =
                              poly.toIntList st.limbs := by
                            rw [List.take_of_length_le (by simp [VkAlgPoly1Model.toIntList]; omega)]
                          exact ⟨st', g, hWf', hExt', hInG, hGNeg, hTakeAll ▸ hGVal,
                            by unfold VkPpHeap; exact fperm% hmLHide.val⟩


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
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b →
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
      obtain ⟨res, hInRes, hResVal, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hResVal hm'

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
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a - vkAlgNumVal st.limbs b →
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
      obtain ⟨res, hInRes, hResVal, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hResVal hm'

private def vk_de_qTail (st : VkAlgArenaState) (qArr : List VkAlgNumModel) (k : Nat) : List Int :=
  (List.range qArr.length).map fun idx =>
    if k ≤ idx then vkAlgNumVal st.limbs (qArr.getD idx default) else 0

private theorem vk_de_qTail_getD (st : VkAlgArenaState) (qArr : List VkAlgNumModel) (k i : Nat) :
    (vk_de_qTail st qArr k).getD i 0 =
      if i < qArr.length ∧ k ≤ i then vkAlgNumVal st.limbs (qArr.getD i default) else 0 := by
  unfold vk_de_qTail
  by_cases hi : i < qArr.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
      List.getElem_map, List.getElem_range]
    by_cases hki : k ≤ i <;> simp [hi, hki]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    simp [hi]

private theorem vk_de_qTail_zero (st : VkAlgArenaState) (qArr : List VkAlgNumModel) :
    vk_de_qTail st qArr 0 = qArr.map (vkAlgNumVal st.limbs) := by
  apply List.ext_getElem (by simp [vk_de_qTail])
  intro i hi1 hi2
  simp only [vk_de_qTail, List.getElem_map, List.getElem_range, Nat.zero_le, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hi2; exact hi2),
    Option.getD_some]

private theorem vk_de_init_eq {st : VkAlgArenaState} {pa pb : VkAlgPoly1Model}
    {qArr rem : List VkAlgNumModel}
    (hRem : rem.map (vkAlgNumVal st.limbs) = pa.toIntList st.limbs) :
    vkAlgPoly1Eq (pa.toIntList st.limbs)
      (vkAlgPoly1Add (vkAlgPoly1Mul (vk_de_qTail st qArr qArr.length) (pb.toIntList st.limbs))
        (rem.map (vkAlgNumVal st.limbs))) := by
  have hq0 : vkAlgPoly1Eq (vk_de_qTail st qArr qArr.length) [] := by
    rw [vkAlgPoly1Eq_iff_getD]; intro i
    rw [vk_de_qTail_getD, List.getD_nil]
    simp only [show ¬ (i < qArr.length ∧ qArr.length ≤ i) by omega, ↓reduceIte]
  rw [vkAlgPoly1Eq_iff_evalReal]; intro x
  rw [vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul, vkAlgPoly1Eq_evalReal hq0 x, hRem]
  simp only [vkAlgEvalPoly1Real, CReal.zero_mul, CReal.zero_add]

private theorem vk_de_zero_step_eq {st stK : VkAlgArenaState} {pa pb : VkAlgPoly1Model}
    {qArr remK : List VkAlgNumModel} {k : Nat} (hKPos : 0 < k) (hKLe : k ≤ qArr.length)
    (hId : vkAlgPoly1Eq (pa.toIntList st.limbs)
      (vkAlgPoly1Add (vkAlgPoly1Mul (vk_de_qTail stK qArr k) (pb.toIntList st.limbs))
        (remK.map (vkAlgNumVal stK.limbs)))) :
    vkAlgPoly1Eq (pa.toIntList st.limbs)
      (vkAlgPoly1Add (vkAlgPoly1Mul
        (vk_de_qTail stK (qArr.set (k - 1) ⟨stK.len, 0, 0, 0⟩) (k - 1))
        (pb.toIntList st.limbs)) (remK.map (vkAlgNumVal stK.limbs))) := by
  have hEq : vkAlgPoly1Eq (vk_de_qTail stK (qArr.set (k - 1) ⟨stK.len, 0, 0, 0⟩) (k - 1))
      (vk_de_qTail stK qArr k) := by
    rw [vkAlgPoly1Eq_iff_getD]; intro i
    rw [vk_de_qTail_getD, vk_de_qTail_getD, List.length_set]
    by_cases hik : i = k - 1
    · subst hik
      rw [ite_eq_left (by omega : k - 1 < qArr.length ∧ k - 1 ≤ k - 1),
        ite_eq_right (by omega : ¬ (k - 1 < qArr.length ∧ k ≤ k - 1))]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, List.getElem_set_self]
      unfold vkAlgNumVal vkAlgNumSlice; simp [vkAlgLimbsVal]
    · by_cases hi : i < qArr.length
      · by_cases hge : k ≤ i
        · have hge1 : k - 1 ≤ i := by omega
          simp only [hi, hge, hge1, and_self, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
            List.getElem_set_ne (Ne.symm hik), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi, Option.getD_some]
        · have hng1 : ¬ (k - 1 ≤ i) := by omega
          simp [hi, hge, hng1]
      · simp [hi]
  rw [vkAlgPoly1Eq_iff_evalReal] at hId ⊢; intro x
  have h1 := hId x; rw [vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul] at h1 ⊢
  rw [vkAlgPoly1Eq_evalReal hEq x]; exact h1

private theorem vk_de_outer_step_eq {st stK st1 stJ : VkAlgArenaState} {pa pb : VkAlgPoly1Model}
    {qArr remK remJ : List VkAlgNumModel} {k : Nat} {qk : VkAlgNumModel}
    (hWfK : stK.Wf) (hWf1 : st1.Wf) (hWfJ : stJ.Wf)
    (hExt1 : stK.Extends st1) (hExtJ : st1.Extends stJ)
    (hBLen : 0 < pb.coeffs.length) (hBLeA : pb.coeffs.length ≤ pa.coeffs.length)
    (hKPos : 0 < k) (hKLe : k ≤ qArr.length)
    (hQALen : qArr.length = pa.coeffs.length - pb.coeffs.length + 1)
    (hRMLen : remK.length = pa.coeffs.length) (hRJLen : remJ.length = pa.coeffs.length)
    (hQIn : ∀ idx, k ≤ idx → ∀ hi : idx < qArr.length, VkAlgNumInArena stK (qArr[idx]'hi))
    (hInQk : VkAlgNumInArena st1 qk)
    (hId : vkAlgPoly1Eq (pa.toIntList st.limbs)
      (vkAlgPoly1Add (vkAlgPoly1Mul (vk_de_qTail stK qArr k) (pb.toIntList st.limbs))
        (remK.map (vkAlgNumVal stK.limbs))))
    (hRemJ : ∀ idx, idx < pa.coeffs.length →
      vkAlgNumVal stJ.limbs (remJ.getD idx default) =
        vkAlgNumVal stK.limbs (remK.getD idx default) -
        (if k - 1 ≤ idx ∧ idx < k - 1 + pb.coeffs.length then
          vkAlgNumVal st1.limbs qk *
            vkAlgNumVal st.limbs (pb.coeffs.getD (idx - (k - 1)) default)
         else 0)) :
    vkAlgPoly1Eq (pa.toIntList st.limbs)
      (vkAlgPoly1Add
        (vkAlgPoly1Mul (vk_de_qTail stJ (qArr.set (k - 1) qk) (k - 1)) (pb.toIntList st.limbs))
        (remJ.map (vkAlgNumVal stJ.limbs))) := by
  have hExtKJ := vkAlgArenaExtends_trans hExt1 hExtJ
  apply vkAlg_div_exact_step_poly1Eq (k := k - 1) (blen := pb.coeffs.length)
    (qk := vkAlgNumVal st1.limbs qk) hBLen
  · intro i hi; rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp [VkAlgPoly1Model.toIntList]; omega)]; rfl
  · exact hId
  · intro i; rw [vk_de_qTail_getD, vk_de_qTail_getD, List.length_set]
    by_cases hik : i = k - 1
    · subst hik
      have h1 : k - 1 < qArr.length ∧ k - 1 ≤ k - 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, List.getElem_set_self]
      exact (vkAlgNumVal_extends hWf1 hWfJ hExtJ hInQk.1 hInQk.2).2.2
    · by_cases hi : i < qArr.length
      · by_cases hge : k ≤ i
        · have hge1 : k - 1 ≤ i := by omega
          simp only [hik, hi, hge, hge1, and_self, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
            List.getElem_set_ne (Ne.symm hik), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi, Option.getD_some]
          have hI := hQIn i hge hi
          exact (vkAlgNumVal_extends hWfK hWfJ hExtKJ hI.1 hI.2).2.2
        · have hng1 : ¬ (k - 1 ≤ i) := by omega
          simp [hik, hi, hge, hng1]
      · simp [hik, hi]
  · rw [vk_de_qTail_getD]; simp [show ¬ (k - 1 < qArr.length ∧ k ≤ k - 1) by omega]
  · intro j
    by_cases hj : j < pa.coeffs.length
    · have h1 : (remJ.map (vkAlgNumVal stJ.limbs)).getD j 0 =
          vkAlgNumVal stJ.limbs (remJ.getD j default) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hRJLen, hj]),
          Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      have h2 : (remK.map (vkAlgNumVal stK.limbs)).getD j 0 =
          vkAlgNumVal stK.limbs (remK.getD j default) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hRMLen, hj]),
          Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [h1, h2, hRemJ j hj]
      by_cases hband : k - 1 ≤ j ∧ j < k - 1 + pb.coeffs.length
      · simp only [hband]
        have hbi : j - (k - 1) < pb.coeffs.length := by omega
        have h3 : (pb.toIntList st.limbs).getD (j - (k - 1)) 0 =
            vkAlgNumVal st.limbs (pb.coeffs.getD (j - (k - 1)) default) := by
          unfold VkAlgPoly1Model.toIntList
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hbi]),
            Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hbi, Option.getD_some]
        rw [h3]
      · simp only [hband, ↓reduceIte]
    · have h1 : (remJ.map (vkAlgNumVal stJ.limbs)).getD j 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hRJLen]; omega)]; rfl
      have h2 : (remK.map (vkAlgNumVal stK.limbs)).getD j 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hRMLen]; omega)]; rfl
      have hnb : ¬ (k - 1 ≤ j ∧ j < k - 1 + pb.coeffs.length) := by omega
      rw [h1, h2]; simp only [hnb, ↓reduceIte, Int.sub_zero]

private theorem vk_de_finish_eq {st stK : VkAlgArenaState} {pa pb : VkAlgPoly1Model}
    {qArr remK : List VkAlgNumModel} {dlen : Nat}
    (hId : vkAlgPoly1Eq (pa.toIntList st.limbs)
      (vkAlgPoly1Add (vkAlgPoly1Mul (vk_de_qTail stK qArr 0) (pb.toIntList st.limbs))
        (remK.map (vkAlgNumVal stK.limbs))))
    (hRem0 : ∀ i, i < remK.length → vkAlgNumVal stK.limbs (remK.getD i default) = 0)
    (hDLe : dlen ≤ qArr.length)
    (hQTrim0 : ∀ i, dlen ≤ i → i < qArr.length → vkAlgNumVal stK.limbs (qArr.getD i default) = 0) :
    vkAlgPoly1Eq
      (vkAlgPoly1Mul ((qArr.take dlen).map (vkAlgNumVal stK.limbs)) (pb.toIntList st.limbs))
      (pa.toIntList st.limbs) := by
  have hr0 : vkAlgPoly1Eq (remK.map (vkAlgNumVal stK.limbs)) [] := by
    rw [vkAlgPoly1Eq_iff_getD]; intro i
    by_cases hi : i < remK.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
        List.getElem_map, List.getD_nil]
      have h := hRem0 i hi
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
  have hqt : vkAlgPoly1Eq ((qArr.take dlen).map (vkAlgNumVal stK.limbs))
      (vk_de_qTail stK qArr 0) := by
    rw [vk_de_qTail_zero, vkAlgPoly1Eq_iff_getD]; intro i
    by_cases hi : i < dlen
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_map, List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
      by_cases hi2 : i < qArr.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi2]), Option.getD_some,
          List.getElem_map]
        have h := hQTrim0 i (by omega) hi2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h
        exact h.symm
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
  rw [vkAlgPoly1Eq_iff_evalReal] at hId ⊢; intro x
  have h1 := hId x
  rw [vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul, vkAlgPoly1Eq_evalReal hr0 x] at h1
  simp only [vkAlgEvalPoly1Real, CReal.add_zero] at h1
  rw [vkAlgEvalPoly1Real_mul, vkAlgPoly1Eq_evalReal hqt x, ← h1]

private theorem vk_de_lc_ne {st : VkAlgArenaState} {pb : VkAlgPoly1Model}
    (hPbIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n) (hPos : 0 < pb.coeffs.length)
    (hTopPos : 0 < (pb.coeffs[pb.coeffs.length - 1]'(by omega)).len) :
    vkAlgPoly1Lc (pb.toIntList st.limbs) ≠ 0 := by
  have hne : pb.toIntList st.limbs ≠ [] := by
    intro h0; have := congrArg List.length h0
    simp only [VkAlgPoly1Model.toIntList, List.length_map, List.length_nil] at this; omega
  unfold vkAlgPoly1Lc
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
    List.getLast_eq_getElem]
  simp only [VkAlgPoly1Model.toIntList, List.length_map, List.getElem_map]
  intro hz
  have hmem : pb.coeffs[pb.coeffs.length - 1]'(by omega) ∈ pb.coeffs :=
    List.getElem_mem (by omega)
  have h0 := (vkAlgNumVal_eq_zero_iff (hPbIn _ hmem).2).mp hz
  omega

private theorem vk_de_inner_upd_val {st stK st1 stJ st3 : VkAlgArenaState}
    {pa pb : VkAlgPoly1Model} {remK remJ : List VkAlgNumModel} {k j : Nat}
    {qk t5 : VkAlgNumModel}
    (hWfJ : stJ.Wf) (hWf3 : st3.Wf) (hExtJ3 : stJ.Extends st3)
    (_hKPos : 0 < k) (hJLt : j < pb.coeffs.length) (hIdxLt : k - 1 + j < pa.coeffs.length)
    (hRJLen : remJ.length = pa.coeffs.length)
    (hRJIn : ∀ n ∈ remJ, VkAlgNumInArena stJ n)
    (hT5Eq : vkAlgNumVal st3.limbs t5 =
      vkAlgNumVal stJ.limbs (remJ[k - 1 + j]'(by omega)) -
        vkAlgNumVal st1.limbs qk * vkAlgNumVal st.limbs (pb.coeffs[j]'hJLt))
    (hRJVal : ∀ idx, idx < pa.coeffs.length →
      vkAlgNumVal stJ.limbs (remJ.getD idx default) =
        vkAlgNumVal stK.limbs (remK.getD idx default) -
        (if k - 1 ≤ idx ∧ idx < k - 1 + j then
          vkAlgNumVal st1.limbs qk * vkAlgNumVal st.limbs (pb.coeffs.getD (idx - (k - 1)) default)
         else 0)) :
    ∀ idx, idx < pa.coeffs.length →
      vkAlgNumVal st3.limbs ((remJ.set (k - 1 + j) { t5 with pad := 0 }).getD idx default) =
        vkAlgNumVal stK.limbs (remK.getD idx default) -
        (if k - 1 ≤ idx ∧ idx < k - 1 + (j + 1) then
          vkAlgNumVal st1.limbs qk * vkAlgNumVal st.limbs (pb.coeffs.getD (idx - (k - 1)) default)
         else 0) := by
  intro idx hidx
  by_cases heq : idx = k - 1 + j
  · subst heq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hRJLen]; omega),
      Option.getD_some, List.getElem_set_self, vkAlgNumVal_zeroPad, hT5Eq]
    have hOld := hRJVal (k - 1 + j) hidx
    rw [List.getD_eq_getElem?_getD (l := remJ), List.getElem?_eq_getElem (by omega),
      Option.getD_some, ite_eq_right (by omega), Int.sub_zero] at hOld
    rw [hOld, ite_eq_left (by omega : k - 1 ≤ k - 1 + j ∧ k - 1 + j < k - 1 + (j + 1)),
      Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem?_getD (l := pb.coeffs), List.getElem?_eq_getElem hJLt,
      Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hRJLen]; omega),
      Option.getD_some, List.getElem_set_ne (Ne.symm heq)]
    have hI := hRJIn (remJ[idx]'(by omega)) (List.getElem_mem (by omega))
    rw [(vkAlgNumVal_extends hWfJ hWf3 hExtJ3 hI.1 hI.2).2.2]
    have hOld := hRJVal idx hidx
    rw [List.getD_eq_getElem?_getD (l := remJ), List.getElem?_eq_getElem (by omega),
      Option.getD_some] at hOld
    rw [hOld]
    by_cases h1 : k - 1 ≤ idx ∧ idx < k - 1 + j
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]

private theorem vk_de_inner_skip_val {st stK st1 stJ : VkAlgArenaState}
    {pa pb : VkAlgPoly1Model} {remK remJ : List VkAlgNumModel} {k j : Nat} {qk : VkAlgNumModel}
    (hJLt : j < pb.coeffs.length)
    (hBjVal0 : vkAlgNumVal st.limbs (pb.coeffs[j]'hJLt) = 0)
    (hRJVal : ∀ idx, idx < pa.coeffs.length →
      vkAlgNumVal stJ.limbs (remJ.getD idx default) =
        vkAlgNumVal stK.limbs (remK.getD idx default) -
        (if k - 1 ≤ idx ∧ idx < k - 1 + j then
          vkAlgNumVal st1.limbs qk * vkAlgNumVal st.limbs (pb.coeffs.getD (idx - (k - 1)) default)
         else 0)) :
    ∀ idx, idx < pa.coeffs.length →
      vkAlgNumVal stJ.limbs (remJ.getD idx default) =
        vkAlgNumVal stK.limbs (remK.getD idx default) -
        (if k - 1 ≤ idx ∧ idx < k - 1 + (j + 1) then
          vkAlgNumVal st1.limbs qk * vkAlgNumVal st.limbs (pb.coeffs.getD (idx - (k - 1)) default)
         else 0) := by
  intro idx hidx; rw [hRJVal idx hidx]
  by_cases heq : idx = k - 1 + j
  · subst heq
    rw [ite_eq_right (by omega : ¬ (k - 1 ≤ k - 1 + j ∧ k - 1 + j < k - 1 + j)),
      ite_eq_left (by omega : k - 1 ≤ k - 1 + j ∧ k - 1 + j < k - 1 + (j + 1)),
      Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem?_getD (l := pb.coeffs), List.getElem?_eq_getElem hJLt,
      Option.getD_some, hBjVal0, Int.mul_zero]
  · by_cases h1 : k - 1 ≤ idx ∧ idx < k - 1 + j
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]

private theorem vk_de_outer_hi0 {st stK st1 stJ : VkAlgArenaState} {pa pb : VkAlgPoly1Model}
    {remK remJ : List VkAlgNumModel} {k : Nat} {qk : VkAlgNumModel}
    (hKPos : 0 < k) (hBLen : 0 < pb.coeffs.length)
    (hRMLen : remK.length = pa.coeffs.length) (hRJLen : remJ.length = pa.coeffs.length)
    (hHiIdx : k - 1 + pb.coeffs.length - 1 < pa.coeffs.length)
    (hQkMul : vkAlgNumVal st1.limbs qk *
      vkAlgNumVal st.limbs (pb.coeffs[pb.coeffs.length - 1]'(by omega)) =
      vkAlgNumVal stK.limbs (remK[k - 1 + pb.coeffs.length - 1]'(by omega)))
    (hRemHi0 : ∀ idx, k + pb.coeffs.length - 1 ≤ idx → idx < remK.length →
      vkAlgNumVal stK.limbs (remK.getD idx default) = 0)
    (hRJVal : ∀ idx, idx < pa.coeffs.length →
      vkAlgNumVal stJ.limbs (remJ.getD idx default) =
        vkAlgNumVal stK.limbs (remK.getD idx default) -
        (if k - 1 ≤ idx ∧ idx < k - 1 + pb.coeffs.length then
          vkAlgNumVal st1.limbs qk * vkAlgNumVal st.limbs (pb.coeffs.getD (idx - (k - 1)) default)
         else 0)) :
    ∀ idx, k - 1 + pb.coeffs.length - 1 ≤ idx → idx < remJ.length →
      vkAlgNumVal stJ.limbs (remJ.getD idx default) = 0 := by
  intro idx hi1 hi2
  rw [hRJVal idx (by omega)]
  by_cases heq : idx = k - 1 + pb.coeffs.length - 1
  · subst heq
    rw [ite_eq_left (by omega : k - 1 ≤ k - 1 + pb.coeffs.length - 1 ∧
        k - 1 + pb.coeffs.length - 1 < k - 1 + pb.coeffs.length),
      show k - 1 + pb.coeffs.length - 1 - (k - 1) = pb.coeffs.length - 1 by omega]
    rw [List.getD_eq_getElem?_getD (l := remK), List.getElem?_eq_getElem (by omega),
      Option.getD_some, List.getD_eq_getElem?_getD (l := pb.coeffs),
      List.getElem?_eq_getElem (by omega), Option.getD_some, hQkMul]
    exact Int.sub_self _
  · have hno : ¬ (k - 1 ≤ idx ∧ idx < k - 1 + pb.coeffs.length) := by omega
    simp only [hno, ↓reduceIte, Int.sub_zero]
    exact hRemHi0 idx (by omega) (by omega)

private def VkDeOuterState (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64)
    (outCap : Nat) (oldOutLen outPad : BitVec 64) (st : VkAlgArenaState)
    (pa pb : VkAlgPoly1Model) (mR : Mem 64) (k : Nat) (stBase : VkAlgArenaState)
    (ml : Mem 64) : Prop :=
  ∃ (stK : VkAlgArenaState) (qArr remK : List VkAlgNumModel),
    stK.Wf ∧ stBase.Extends stK ∧ qArr.length = pa.coeffs.length - pb.coeffs.length + 1 ∧
    remK.length = pa.coeffs.length ∧
    (∀ idx, k ≤ idx → ∀ hi : idx < qArr.length, VkAlgNumInArena stK (qArr[idx]'hi)) ∧
    (∀ n ∈ remK, VkAlgNumInArena stK n) ∧
    vkAlgPoly1Eq (pa.toIntList st.limbs)
      (vkAlgPoly1Add (vkAlgPoly1Mul (vk_de_qTail stK qArr k) (pb.toIntList st.limbs))
        (remK.map (vkAlgNumVal stK.limbs))) ∧
    (∀ idx, k + pb.coeffs.length - 1 ≤ idx → idx < remK.length →
      vkAlgNumVal stK.limbs (remK.getD idx default) = 0) ∧
    VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      stK qArr remK mR ml

private def VkDeInnerState (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64)
    (outCap : Nat) (oldOutLen outPad : BitVec 64) (st stK st1 : VkAlgArenaState)
    (pa pb : VkAlgPoly1Model) (qArr remK : List VkAlgNumModel) (k : Nat) (qk : VkAlgNumModel)
    (mR : Mem 64) (j : Nat) (stBase : VkAlgArenaState) (ml : Mem 64) : Prop :=
  ∃ (stJ : VkAlgArenaState) (remJ : List VkAlgNumModel),
    stJ.Wf ∧ stBase.Extends stJ ∧ remJ.length = pa.coeffs.length ∧
    (∀ n ∈ remJ, VkAlgNumInArena stJ n) ∧
    (∀ idx, idx < pa.coeffs.length →
      vkAlgNumVal stJ.limbs (remJ.getD idx default) =
        vkAlgNumVal stK.limbs (remK.getD idx default) -
        (if k - 1 ≤ idx ∧ idx < k - 1 + j then
          vkAlgNumVal st1.limbs qk * vkAlgNumVal st.limbs (pb.coeffs.getD (idx - (k - 1)) default)
         else 0)) ∧
    VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      stJ (qArr.set (k - 1) qk) remJ mR ml

private theorem vk_de_copy_map_snoc {st : VkAlgArenaState} {pa : VkAlgPoly1Model}
    {rem : List VkAlgNumModel} {i : BitVec 64} (hILt : i.toNat < pa.coeffs.length)
    (hI1 : (i + 1).toNat = i.toNat + 1)
    (hPrev : rem.map (vkAlgNumVal st.limbs) = (pa.toIntList st.limbs).take i.toNat) :
    (rem ++ [{ pa.coeffs[i.toNat]'hILt with pad := 0 }]).map (vkAlgNumVal st.limbs) =
      (pa.toIntList st.limbs).take (i + 1).toNat := by
  rw [List.map_append, List.map_singleton, hPrev, hI1, vkAlgNumVal_zeroPad,
    List.take_succ_eq_append_getElem (by simp [VkAlgPoly1Model.toIntList]; exact hILt)]
  simp [VkAlgPoly1Model.toIntList]

private theorem vk_de_hi0_step {stK : VkAlgArenaState} {remK : List VkAlgNumModel}
    {k blen : Nat} (hKPos : 0 < k) (hBLen : 0 < blen)
    (hHiIdx : k - 1 + blen - 1 < remK.length)
    (hHiVal0 : vkAlgNumVal stK.limbs (remK[k - 1 + blen - 1]'hHiIdx) = 0)
    (hRemHi0 : ∀ idx, k + blen - 1 ≤ idx → idx < remK.length →
      vkAlgNumVal stK.limbs (remK.getD idx default) = 0) :
    ∀ idx, k - 1 + blen - 1 ≤ idx → idx < remK.length →
      vkAlgNumVal stK.limbs (remK.getD idx default) = 0 := by
  intro idx hi1 hi2
  by_cases heq : idx = k - 1 + blen - 1
  · subst heq; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    exact hHiVal0
  · exact hRemHi0 idx (by omega) hi2

private theorem vk_de_rem_lo_step {stK : VkAlgArenaState} {remK : List VkAlgNumModel} {i : Nat}
    (hILt : i < remK.length) (hRIn : ∀ n ∈ remK, VkAlgNumInArena stK n)
    (hEl0 : (remK[i]'hILt).len = 0)
    (hRLo0 : ∀ idx, idx < i → vkAlgNumVal stK.limbs (remK.getD idx default) = 0) :
    ∀ idx, idx < i + 1 → vkAlgNumVal stK.limbs (remK.getD idx default) = 0 := by
  intro idx hidx
  by_cases heq : idx = i
  · subst heq; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hILt, Option.getD_some]
    exact (vkAlgNumVal_eq_zero_iff (hRIn _ (List.getElem_mem hILt)).2).mpr hEl0
  · exact hRLo0 idx (by omega)

private theorem vk_de_inner_init_val {st stK st1 : VkAlgArenaState} {pa pb : VkAlgPoly1Model}
    {remK : List VkAlgNumModel} {k : Nat} {qk : VkAlgNumModel}
    (hWfK : stK.Wf) (hWf1 : st1.Wf) (hExt1 : stK.Extends st1)
    (hRMLen : remK.length = pa.coeffs.length) (hRIn : ∀ n ∈ remK, VkAlgNumInArena stK n) :
    ∀ idx, idx < pa.coeffs.length →
      vkAlgNumVal st1.limbs (remK.getD idx default) =
        vkAlgNumVal stK.limbs (remK.getD idx default) -
        (if k - 1 ≤ idx ∧ idx < k - 1 + (0 : BitVec 64).toNat then
          vkAlgNumVal st1.limbs qk * vkAlgNumVal st.limbs (pb.coeffs.getD (idx - (k - 1)) default)
         else 0) := by
  intro idx hidx
  have hno : ¬ (k - 1 ≤ idx ∧ idx < k - 1 + (0 : BitVec 64).toNat) := by
    have : (0 : BitVec 64).toNat = 0 := rfl; omega
  simp only [hno, ↓reduceIte, Int.sub_zero]
  have hI := hRIn (remK[idx]'(by omega)) (List.getElem_mem (by omega))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact (vkAlgNumVal_extends hWfK hWf1 hExt1 hI.1 hI.2).2.2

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
  rcases vkAlgPoly1RoAt_lift (fperm% hmOpen0 : (_ ⋆ Eq mR) m) hARoR with
    ⟨aCPtr, hALenLe, hACapLe, _, hLdAC, hLdALen, _, _, _, _⟩
  rcases vkAlgPoly1RoAt_lift (fperm% hmOpen0 : (_ ⋆ Eq mR) m) hBRoR with
    ⟨bCPtr, hBLenLe, hBCapLe, _, hLdBC, hLdBLen, _, _, _, hBArr⟩
  have hSRo := vkAlgScratchHdrRoAt_lift (fperm% hmOpen0 : (_ ⋆ Eq mR) m) hSRoR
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
  apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.1; sym =>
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
    apply vkAlg_wp_load64 hLdBC
  fsteps_nogrp; ftactic =>
    rw [vkAlg_bv64_mul32, hBM1]
    apply vkAlg_wp_load64 (hBArr (pb.coeffs.length - 1) (by omega)).2.2.2.2.2.1
  fsteps_nogrp
  · ftactic => exact hRet3
  · ftactic =>
    obtain ⟨okL0, hmOk⟩ := vk_de_empty_buf_ok hRm hOutCapLe hmOpenHide.val
    have hANil := List.eq_nil_of_length_eq_zero
      (vk_p1c_bv0_nat (n := pa.coeffs.length) (by omega) (by assumption))
    have hBLcNe := vk_de_lc_ne hPbIn hBLenPos
      (vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 bTop.len ≠ 0))
    apply vkAlg_wp_store64_imm okL0
    exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
      (fun _ => ⟨[], hBLenPos, hBLcNe, by simp [VkAlgPoly1Model.toIntList, hANil, vkAlgPoly1Mul,
        vkAlgPoly1Eq], hmOk⟩) (fun h => absurd rfl h)
  · ftactic => exact hRet6
  ftactic =>
    have hBLcNe := vk_de_lc_ne hPbIn hBLenPos
      (vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 bTop.len ≠ 0))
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
  fsteps_nogrp; ftactic =>
    (try dsimp only); rw [vkAlg_bv64_idx32_0]
    floop_inv
      (inv := fun (i, ()) ml => i.toNat ≤ pa.coeffs.length ∧
        ∃ rem : List VkAlgNumModel, rem.length = i.toNat ∧ (∀ n ∈ rem, VkAlgNumInArena st n) ∧
          rem.map (vkAlgNumVal st.limbs) = (pa.toIntList st.limbs).take i.toNat ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
           VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr rem ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length))
             (4 * (33 - rem.length)) ⋆ Eq mR) ml)
      (μ := fun (i, ()) => pa.coeffs.length - i.toNat)
    · fjump; refine ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, rfl, ?_⟩
      simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, vkAlgNumArrayAt_nil, BitVec.add_zero]
      exact fperm% hmOpenHide.val
    rename_i ml ihC hILe rem hRemLen hRemIn hRemVal hmL; have hmLHide : VkAlgHide _ := ⟨hmL⟩
    clear hmL
  fsteps_nogrp
  · ftactic =>
      have hILt : i.toNat < pa.coeffs.length := by
        have hM := Nat.mod_eq_of_lt (a := pa.coeffs.length) (b := 2 ^ 64) (by omega); omega
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        change (i + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := i) (by omega)
      rcases vkAlgPoly1RoAt_lift (fperm% hmLHide.val : (_ ⋆ Eq mR) ml) hARoR with
        ⟨aCL, _, _, _, hLdACL, _, _, _, _, _⟩
      let ai := pa.coeffs[i.toNat]'hILt; apply vkAlg_wp_load64 hLdACL
    fsteps_nogrp; ftactic =>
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
        (VkAlgNumArrayAt numsPtr rem ⋆
         VkAlgNumAt (numsPtr + BitVec.ofNat 64 (32 * rem.length)) { ai with pad := 0 } ⋆ _) m2)
      exact ⟨by rw [hI1]; omega, rem ++ [{ ai with pad := 0 }], by rw [hI1]; simp [hRemLen],
        vk_de_snoc_in hRemIn (vkAlgNumInArena_zeroPad (hPaIn ai (List.getElem_mem hILt))),
        vk_de_copy_map_snoc hILt hI1 hRemVal,
        by rw [List.length_append, List.length_singleton]; exact fperm% hSnoc⟩
  ftactic =>
    have hRemFull : rem.length = pa.coeffs.length := by
      have hM := Nat.mod_eq_of_lt (a := pa.coeffs.length) (b := 2 ^ 64) (by omega); omega
    have hRemFullVal : rem.map (vkAlgNumVal st.limbs) = pa.toIntList st.limbs := by
      rw [hRemVal, List.take_of_length_le (by simp [VkAlgPoly1Model.toIntList]; omega)]
    obtain ⟨qArr0, hQ0Len, hLdTmpL, hmInit⟩ := vk_de_init_heap
      (qlen := pa.coeffs.length - pb.coeffs.length + 1) hQLeOut hmLHide.val
    have hmInitHide : VkAlgHide _ := ⟨hmInit⟩; clear hmInit hmLHide; apply vkAlg_wp_load64 hLdTmpL
    floop_inv
      (inv := fun (k, ()) mlK => k.toNat ≤ pa.coeffs.length - pb.coeffs.length + 1 ∧
        VkDeOuterState arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
          st pa pb mR k.toNat st mlK)
      (μ := fun (k, ()) => k.toNat)
    · fjump; exact ⟨by rw [hQLenBv]; omega, st, qArr0, rem, hWf, vkAlgArenaExtends_refl st, hQ0Len,
        hRemFull, fun idx h1 h2 => by rw [hQLenBv] at h1; omega, hRemIn,
        by rw [hQLenBv, ← hQ0Len]; exact vk_de_init_eq hRemFullVal,
        fun idx h1 h2 => by rw [hQLenBv] at h1; omega, hmInitHide.val⟩
    rename_i mlK ihK hKLe hOutK
    rcases hOutK with ⟨stK, qArr, remK, hWfK, hExtK, hQALen, hRMLen, hQIn, hRIn, hPolyId, hRemHi0,
      hmK⟩; have hmKHide : VkAlgHide _ := ⟨hmK⟩; clear hmK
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
      clear hmKU; let hiEl := remK[k.toNat - 1 + pb.coeffs.length - 1]'hHiIdx
      apply wp_join_group (ts := []) (P := fun () mNext =>
        VkDeOuterState arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
          st pa pb mR (k.toNat - 1) stK mNext)
      · rintro _Jk ⟨⟩ mNext
          ⟨stN, qN, remN, hWfN, hExtN, hQNL, hRNL, hQNIn, hRNIn, hPIdN, hRHiN, hmN⟩
        apply ihK; · dsimp only [vals, Arg.val]; rw [hKm1]; omega
        dsimp only [vals, Arg.val]
        exact ⟨by rw [hKm1]; omega, stN, qN, remN, hWfN, vkAlgArenaExtends_trans hExtK hExtN,
          hQNL, hRNL, by rw [hKm1]; exact hQNIn, hRNIn, by rw [hKm1]; exact hPIdN,
          by rw [hKm1]; exact hRHiN, hmN⟩
      intro Jk hJk
    fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32, hHiNat]; apply vkAlg_wp_load64 hHiRo.2.2.2.2.2.1
    fsteps_nogrp
    · ftactic =>
        have hHiVal0 : vkAlgNumVal stK.limbs hiEl = 0 :=
          (vkAlgNumVal_eq_zero_iff (hRIn hiEl (List.getElem_mem hHiIdx)).2).mpr
            (vk_p1c_bv0_nat hHiRo.2.1 (by assumption))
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
          vk_de_set_q_in hWfK hWfK (vkAlgArenaExtends_refl stK) hKPos hQIn hInZ, hRIn,
          vk_de_zero_step_eq hKPos (by omega) hPolyId,
          vk_de_hi0_step hKPos hBLenPos hHiIdx hHiVal0 hRemHi0, hmZHide.val⟩
    ftactic =>
      have hmUnf := hmKHide.val; unfold VkDeHeap at hmUnf
      rcases vkAlgPoly1RoAt_lift (fperm% hmUnf : (_ ⋆ Eq mR) mlK) hBRoR with
        ⟨bCK, _, _, _, hLdBCK, _, _, _, _, _⟩
      have hLdOCK : loadVal mlK i64 outPtr = some outCPtr := by
        simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmUnf : (array64 outPtr _ ⋆ _) mlK)
      have hSpQ' := vkAlgNumAt_to_slot_sep (fperm% (vkAlgNumArrayAt_split_elem (i := k.toNat - 1)
        (by omega) (fperm% hmUnf : (VkAlgNumArrayAt outCPtr qArr ⋆ _) mlK)) :
        (VkAlgNumAt _ _ ⋆ _) mlK)
      have hSpQHide : VkAlgHide _ := ⟨hSpQ'⟩; have hmUHide : VkAlgHide _ := ⟨hmUnf⟩
      clear hSpQ' hmUnf hmKHide
      have hInHi := hRIn _ (List.getElem_mem hHiIdx)
      obtain ⟨hInBT, hValBT⟩ := vkAlgNumInArena_extends hWf hWfK hExtK
        (hPbIn bTop (List.getElem_mem (by omega)))
      apply vkAlg_wp_load64 hLdBCK
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdOCK
    fsteps_nogrp; ftactic =>
      (try dsimp only)
      rw [vkAlg_bv64_mul32, vkAlg_bv64_mul32, vkAlg_bv64_mul32, hHiNat, hBM1, hKm1]
      apply vk_p1c_call_div_exact_ret (hDivEx := hDivEx) (hInA := hInHi) (hInB := hInBT)
      · exact fperm% hSpQHide.val
      · intro mF hmF
        exact ⟨(vkAlgNumArrayAt_to_ro (by omega)
            (fperm% hmF : (VkAlgNumArrayAt numsPtr remK ⋆ _) mF)).2 _ hHiIdx,
          vkAlg_poly1Ro_elem_at (by omega) hBRoR (fperm% hmUHide.val) hLdBCK (fperm% hmF)⟩
      · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hm1E
        exact hQ rc1 st1 m1 (vkAlg_statusOk_of_1356 hRc1) hWf1 (vkAlgArenaExtends_trans hExtK hExt1)
          (fun h => absurd h hNe1)
          (fun _ => vk_de_split_q_err hRm hOutCapLe (by omega) (by omega) (by omega) (fperm% hm1E))
      intro st1 qk m1 hWf1 hExt1 hInQk hQkMul hm1
      have hJoinQ := vkAlgNumArrayAt_join_elem (i := k.toNat - 1) (by omega) (x := qk) (fperm% hm1)
      have hm1Hide : VkAlgHide (VkDeHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap
          oldOutLen outPad st1 (qArr.set (k.toNat - 1) qk) remK mR m1) :=
        ⟨by unfold VkDeHeap; rw [List.length_set]; exact fperm% hJoinQ⟩
      obtain ⟨hRIn1, _⟩ := vkAlgListNumInArena_extends hWfK hWf1 hExt1 hRIn
      clear hm1 hJoinQ hSpQHide hmUHide
      floop_inv
        (inv := fun (_rc, j, ()) mlJ => j.toNat ≤ pb.coeffs.length ∧
          VkDeInnerState arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
            st stK st1 pa pb qArr remK k.toNat qk mR j.toNat st1 mlJ)
        (μ := fun (_, j, ()) => pb.coeffs.length - j.toNat)
      · fjump; exact ⟨Nat.zero_le _, st1, remK, hWf1, vkAlgArenaExtends_refl st1, hRMLen, hRIn1,
          vk_de_inner_init_val hWfK hWf1 hExt1 hRMLen hRIn, hm1Hide.val⟩
      rename_i mlJ ihJ hJLe hInJ
      rcases hInJ with ⟨stJ, remJ, hWfJ, hExtJ, hRJLen, hRJIn, hRJVal, hmJ⟩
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
        rcases vkAlgPoly1RoAt_lift (fperm% hmJU : (_ ⋆ Eq mR) mlJ) hBRoR with
          ⟨bCJ, _, _, _, hLdBCJ, _, _, _, _, hBArrJ⟩
        have hLdOCJ : loadVal mlJ i64 outPtr = some outCPtr := by
          simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmJU : (array64 outPtr _ ⋆ _) mlJ)
        have hmJUHide : VkAlgHide _ := ⟨hmJU⟩; clear hmJU
        let bj := pb.coeffs[j.toNat]'hJLt
        have hLdBjLen : loadVal mlJ i64 (bCJ + j * (32 : BitVec 64) + 8#64) =
            some (BitVec.ofNat 64 bj.len) := by
          rw [vkAlg_bv64_mul32]; exact (hBArrJ j.toNat hJLt).2.2.2.2.2.1
        apply wp_join_group (ts := [i64]) (P := fun (_rcOut, ()) mS =>
          VkDeInnerState arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
            st stK st1 pa pb qArr remK k.toNat qk mR (j.toNat + 1) stJ mS)
        · rintro _Js ⟨_rcOut, ⟨⟩⟩ mS ⟨stS, remS, hWfS, hExtS, hRSLen, hRSIn, hRSVal, hmS⟩
          sym =>
          fsteps_nogrp
          · ftactic => rw [hJ1]; omega
          · ftactic => exact ⟨by rw [hJ1]; omega, stS, remS, hWfS,
              vkAlgArenaExtends_trans hExtJ hExtS, hRSLen, hRSIn, by rw [hJ1]; exact hRSVal, hmS⟩
        intro Js hJs; apply vkAlg_wp_load64 hLdBCJ
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBjLen
      fsteps_nogrp
      · ftactic =>
          have hExt0J := vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExtK hExt1) hExtJ
          obtain ⟨hInQkJ, hValQkJ⟩ := vkAlgNumInArena_extends hWf1 hWfJ hExtJ hInQk
          obtain ⟨hInBjJ, hValBjJ⟩ := vkAlgNumInArena_extends hWf hWfJ hExt0J
            (hPbIn bj (List.getElem_mem hJLt))
          apply vkAlg_wp_load64 hLdOCJ
        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBCJ
        fsteps_nogrp; ftactic =>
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
            exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExt0J hExt2)
              (fun h => absurd h (by decide)) (fun _ => vk_de_heap_err
                (qArr := qArr.set (k.toNat - 1) qk) (rem := remJ) hRm hOutCapLe
                (by simp [hQALen]; omega) (by omega)
                (by unfold VkDeHeap VkAlgArenaPrefixAt; exact fperm% hm2E))
          intro st2 t4 m2 hWf2 hExt2 hInT4 hT4Val hm2; clear hmLim
          obtain ⟨hInRKJ2, hValRKJ2⟩ := vkAlgNumInArena_extends hWfJ hWf2 hExt2
            (hRJIn (remJ[k.toNat - 1 + j.toNat]'(by omega)) (List.getElem_mem (by omega)))
        fsteps_nogrp; ftactic =>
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
            exact hQ 5#64 st3 m3 vkAlg_statusOk_5 hWf3
              (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt0J hExt2) hExt3)
              (fun h => absurd h (by decide)) (fun _ => vk_de_heap_err
                (qArr := qArr.set (k.toNat - 1) qk) (rem := remJ) hRm hOutCapLe
                (by simp [hQALen]; omega) (by omega)
                (by unfold VkDeHeap VkAlgArenaPrefixAt; exact fperm% s4))
          intro st3 t5 m3 hWf3 hExt3 hInT5 hT5Val hm3
          have s4 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ _) m3)
          have hSpR := vkAlgNumArrayAt_split_elem (i := k.toNat - 1 + j.toNat) (by omega)
            (fperm% s4 : (VkAlgNumArrayAt numsPtr remJ ⋆ _) m3)
          have hSpR' := vkAlgNumAt_to_slot_sep (fperm% hSpR :
            (VkAlgNumAt (numsPtr + BitVec.ofNat 64 (32 * (k.toNat - 1 + j.toNat))) _ ⋆ _) m3)
        fsteps_nogrp; ftactic =>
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
          exact ⟨st3, remJ.set (k.toNat - 1 + j.toNat) { t5 with pad := 0 }, hWf3,
            hExtJ3, by simp [hRJLen], vk_de_set_in hRJ3 (vkAlgNumInArena_zeroPad hInT5),
            vk_de_inner_upd_val hWfJ hWf3 hExtJ3 hKPos hJLt (by omega) hRJLen hRJIn
              (by rw [hT5Val, hValRKJ2, hT4Val, hValQkJ, hValBjJ]) hRJVal,
            by unfold VkDeHeap VkAlgArenaPrefixAt; simp only [List.length_set] at hJn ⊢
               exact fperm% hJn⟩
      · ftactic =>
          exact ⟨stJ, remJ, hWfJ, vkAlgArenaExtends_refl stJ, hRJLen, hRJIn,
            vk_de_inner_skip_val hJLt ((vkAlgNumVal_eq_zero_iff
              (hPbIn bj (List.getElem_mem hJLt)).2).mpr (by
                have hM := Nat.mod_eq_of_lt (a := bj.len) (b := 2 ^ 64) (hBArrJ j.toNat hJLt).2.1
                have : (0 : BitVec 64).toNat = 0 := rfl; omega)) hRJVal, hmJHide.val⟩
    · ftactic =>
      have hJFull : j.toNat = pb.coeffs.length := by
        have hM := Nat.mod_eq_of_lt (a := pb.coeffs.length) (b := 2 ^ 64) (by omega); omega
      rw [hJFull] at hRJVal; have hExtKJ := vkAlgArenaExtends_trans hExt1 hExtJ
      exact ⟨stJ, qArr.set (k.toNat - 1) qk, remJ, hWfJ, hExtKJ, by simp [hQALen], hRJLen,
        vk_de_set_q_in hWfK hWfJ hExtKJ hKPos hQIn
          (vkAlgNumInArena_extends hWf1 hWfJ hExtJ hInQk).1,
        hRJIn, vk_de_outer_step_eq hWfK hWf1 hWfJ hExt1 hExtJ hBLenPos hBLeA hKPos
          (by omega) hQALen hRMLen hRJLen hQIn hInQk hPolyId hRJVal,
        vk_de_outer_hi0 hKPos hBLenPos hRMLen hRJLen (by omega) (by rw [← hValBT]; exact hQkMul)
          hRemHi0 hRJVal, hmJHide.val⟩
  ftactic =>
    have hK0 : k.toNat = 0 := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
    rw [hK0] at hPolyId hRemHi0
    have hQAllIn : ∀ n ∈ qArr, VkAlgNumInArena stK n := fun n hn => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hn; exact hQIn idx (by omega) hidx
    floop_inv
      (inv := fun (i, ()) mlR => mlK = mlR ∧ i.toNat ≤ pb.coeffs.length - 1 ∧
        ∀ idx, idx < i.toNat → vkAlgNumVal stK.limbs (remK.getD idx default) = 0)
      (μ := fun (i, ()) => pb.coeffs.length - 1 - i.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
    rename_i ihR hILeR hRLo0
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
    · ftactic =>
      have hEl0 := vk_p1c_bv0_nat hElRo.2.1 (by assumption)
      exact ⟨rfl, by rw [hI1]; omega,
        by rw [hI1]; exact vk_de_rem_lo_step (by omega) hRIn hEl0 hRLo0⟩
  ftactic =>
    have hIFull : i.toNat = pb.coeffs.length - 1 := by
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      have hSub : (2 ^ 64 - (1 : BitVec 64).toNat + pb.coeffs.length) % 2 ^ 64 =
          pb.coeffs.length - 1 := by
        rw [h1, show 2 ^ 64 - 1 + pb.coeffs.length = (pb.coeffs.length - 1) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hRemAll0 :
        ∀ idx, idx < remK.length → vkAlgNumVal stK.limbs (remK.getD idx default) = 0 := fun idx h =>
      if hlt : idx < pb.coeffs.length - 1 then hRLo0 idx (by omega) else hRemHi0 idx (by omega) h
    floop_inv
      (inv := fun (ql2, ()) mlT => mlK = mlT ∧ ql2.toNat ≤ qArr.length ∧
        ∀ idx, ql2.toNat ≤ idx → idx < qArr.length →
          vkAlgNumVal stK.limbs (qArr.getD idx default) = 0)
      (μ := fun (ql2, ()) => ql2.toNat)
    · fjump; exact ⟨rfl, by rw [hQLenBv]; omega, fun _ h1 h2 => by rw [hQLenBv] at h1; omega⟩
    rename_i ihT hQLeT hQTrim0
    apply wp_join_group (ts := []) (P := fun () mF =>
      mlK = mF ∧ (∀ hp : 0 < ql2.toNat, 0 < (qArr[ql2.toNat - 1]'(by omega)).len))
    · rintro _Jt ⟨⟩ mF ⟨rfl, hTop⟩; sym => fsteps_nogrp; ftactic =>
      have hQBv : ql2 = BitVec.ofNat 64 ql2.toNat :=
        BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
      obtain ⟨okLen, hmFin⟩ := vk_de_trim_pack hRm hOutCapLe hQLeT (by omega) (by omega)
        hQAllIn hTop hmKHide.val
      rw [hQBv]; apply vkAlg_wp_store64 okLen
      exact hQ 1#64 stK _ vkAlg_statusOk_1 hWfK hExtK
        (fun _ => ⟨qArr.take ql2.toNat, hBLenPos, hBLcNe,
          vk_de_finish_eq hPolyId hRemAll0 hQLeT hQTrim0, hmFin⟩) (fun h => absurd rfl h)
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
      clear hmU; apply vkAlg_wp_load64 hLdOC
    fsteps_nogrp; ftactic =>
      rw [vkAlg_bv64_mul32, hDm1]; apply vkAlg_wp_load64 hElRo.2.2.2.2.2.1
    fsteps_nogrp
    · ftactic => rw [hDm1]; omega
    · ftactic =>
      have hEl0 := vk_p1c_bv0_nat hElRo.2.1 (by assumption)
      exact ⟨rfl, by rw [hDm1]; omega,
        by rw [hDm1]; exact vk_pp_trim_step hDPos hQLeT hQAllIn hEl0 hQTrim0⟩
    · ftactic => exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0)⟩
  · ftactic => exact ⟨rfl, fun hp => by have : (0 : BitVec 64).toNat = 0 := rfl; omega⟩

#assert_std3 brep_vkalg_poly1_prim_part_wp
#assert_std3 brep_vkalg_poly1_div_exact_wp

end LeanQbe.T.Examples.BRep.Proofs
