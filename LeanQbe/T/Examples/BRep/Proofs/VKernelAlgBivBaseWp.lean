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
# Layer 3 Bivariate Polynomial Base Operation WPs (`BRep/Proofs/VKernelAlgBivBaseWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`) complete WP proofs:
1. `brep_vkalg_poly2_lc_v_wp` (fn 17: leading `v`-coefficient `lc_v(F)(u)`)
2. `brep_vkalg_poly2_deriv_uv_wp` (fn 18: partial derivatives `∂F/∂u` and `∂F/∂v`)
3. `brep_vkalg_poly2_eval_u_rat_wp` (fn 19: homogeneous fiber specialization `q^{deg_u} F(p/q, v)`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Bivariate Read-Only, Arithmetic, & Call-Combinator Helpers -/

private theorem vk_poly2Ro_elem_at {fPtr cPtr : BitVec 64} {lenU lenV strideU idx : Nat}
    {grid : List VkAlgNumModel} {mR m mF : Mem 64} {P1 P2 : Mem 64 → Prop}
    (hIdx : idx < grid.length) (hFRoR : VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR)
    (hm1 : (P1 ⋆ Eq mR) m) (hLdC : loadVal m i64 fPtr = some cPtr)
    (hmF : (P2 ⋆ Eq mR) mF) :
    VkAlgNumRoAt (cPtr + BitVec.ofNat 64 (32 * idx)) (grid[idx]'hIdx) mF := by
  have hFF := vkAlgPoly2RoAt_lift hmF hFRoR
  rcases hFF with ⟨cPtrF, _, _, _, _, hLdCF, _, _, _, _, hArrF⟩
  have hEqC : cPtrF = cPtr := by
    rcases hFRoR with ⟨c0, _, _, _, _, l0, _⟩
    have h1 := loadVal_frame (fperm% hm1 : (Eq mR ⋆ _) m) l0
    have h2 := loadVal_frame (fperm% hmF : (Eq mR ⋆ _) mF) l0
    rw [hLdC] at h1; cases h1; rw [hLdCF] at h2; cases h2; rfl
  rw [← hEqC]; exact hArrF idx hIdx

private theorem vk_bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem vk_bv64_mul_toNat {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem vk_biv_idx_toNat {j i : BitVec 64} {su : Nat}
    (hj : j.toNat ≤ 13) (hsu : su ≤ 13) (hi : i.toNat ≤ 13) :
    (j * BitVec.ofNat 64 su + i).toNat = j.toNat * su + i.toNat := by
  have hSu64 := vkAlg_bv64_ofNat_toNat (n := su) (by omega)
  have hJLe : j.toNat * su ≤ 169 := by
    have := Nat.mul_le_mul hj hsu; omega
  have hM : (j * BitVec.ofNat 64 su).toNat = j.toNat * su := by
    rw [vk_bv64_mul_toNat (by rw [hSu64]; omega), hSu64]
  rw [vk_bv64_add_toNat (by rw [hM]; omega), hM]

private theorem vk_poly1_nil_pack {outPtr outCPtr oldOutLen outPad : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64} (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hm : (array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ F) m) :
    storeOk m i64 (outPtr + 8#64) ∧
    (VkAlgPoly1BufAt outPtr outCPtr outCap st [] ⋆ F) (storeMem m i64 (outPtr + 8#64) 0#64) := by
  obtain ⟨okL0, hmL0⟩ := store_array64 0#64 (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at okL0 hmL0
  have hNilM : (VkAlgNumArrayAt outCPtr [] ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * 0)) (4 * (outCap - 0)) ⋆
      array64 outPtr [outCPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 outCap, outPad] ⋆ F)
      (storeMem m i64 (outPtr + 8#64) 0#64) := by
    rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero, emp_sep]
    exact fperm% hmL0
  have hPack := vkAlgPoly1BufSlot_pack (st := st) (xs := []) (dlen := 0)
    hOutCapLe (Nat.le_refl 0) (Nat.zero_le _) (fun _ h => by simp at h)
    (fun h => by omega) (fperm% hNilM)
  exact ⟨okL0, hPack⟩

private theorem vk_call_bi_mul_chk {Γ : Env}
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) kOk) m := by
  apply wp_call_of_spec; apply hMul
  dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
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
      exact hOk st' res m' hWf' hExt' hInRes hm'

private theorem vk_call_bi_add_chk {Γ : Env}
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm 0#64, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) kOk) m := by
  apply wp_call_of_spec; apply hAdd
  dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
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
      exact hOk st' res m' hWf' hExt' hInRes hm'

/-! ## 2. Function 17: `brep_vkalg_poly2_lc_v_wp` -/

public theorem brep_vkalg_poly2_lc_v_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec) :
    ∀ xs m Q X, brepVkAlgPoly2LcVSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_lc_v.body xs m Q X := by
  dsimp [brep_vkalg_poly2_lc_v]
  rintro ⟨fPtr, outPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_lc_v_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hFP, hOP, outCPtr, st, lenU, lenV, strideU, outCap,
      grid, R, hGridIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp hm0
    have hmEq0 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩
    have hFRoR := hRoR mR hRm
    have hFRo := vkAlgPoly2RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hFRoR
    rcases hFRo with ⟨cPtr, hLuLeSu, hSuLeBiv, hLvLeBiv, hGLen, hLdFC, hLdLu, hLdLv, hLdSu, _⟩
    obtain ⟨mB, mRestB, huB, hdjB, ⟨hOutCapLe, oldOutLen, outPad, hOutSep⟩, hRestB⟩ :=
      sep_iff.mp hmEq0
    have hmOpen0 : (array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
        VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutSep, hRestB⟩)
    have hMaxB : vkAlgMaxBivLen = 13 := rfl
    have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hLu64 := vkAlg_bv64_ofNat_toNat (n := lenU) (by omega)
    have hLv64 := vkAlg_bv64_ofNat_toNat (n := lenV) (by omega)
    have hSu64 := vkAlg_bv64_ofNat_toNat (n := strideU) (by omega)
    have hOCap64 := vkAlg_bv64_ofNat_toNat (n := outCap) (by omega)
    have hLdOCap : loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) := by
      simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmOpen0 : (array64 outPtr _ ⋆ _) m)
    have hRet5 : Q (5#64, ()) m :=
      hQ 5#64 m vkAlg_statusOk_5 (fun h => absurd h (by decide)) (fun _ => hm0)
    have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩
    clear hm0 hmEq0 hmOpen0
    sym =>
      fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := []) (P := fun () mF => mF = m)
      · rintro _Jz ⟨⟩ mF rfl
        sym => fsteps_nogrp; ftactic =>
        obtain ⟨okL0, hmPack⟩ := vk_poly1_nil_pack (st := st) hOutCapLe hmOpenHide.val
        apply vkAlg_wp_store64_imm okL0
        exact hQ 1#64 _ vkAlg_statusOk_1
          (fun _ => ⟨[], vkAlg_sep_eq_to_pred hRm hmPack⟩) (fun h => absurd rfl h)
      intro Jz hJz
      sym =>
        fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdLv; sym =>
          fsteps_nogrp
          · ftactic => exact rfl
          · ftactic =>
            apply vkAlg_wp_load64 hLdLu; sym =>
              fsteps_nogrp
              · ftactic => exact rfl
              · ftactic =>
                have hLvPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenV ≠ 0)
                have hLuPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenU ≠ 0)
                apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hLdOCap; sym =>
                  fsteps_nogrp
                  · ftactic => exact hRet5
                  · ftactic =>
                    have hLuLeOCap : lenU ≤ outCap := by omega
                    apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
                    have hRowLe : (lenV - 1) * strideU ≤ 169 := by
                      have h1 := Nat.mul_le_mul (by omega : lenV - 1 ≤ 13)
                        (by omega : strideU ≤ 13)
                      omega
                    have hRowNat : ((BitVec.ofNat 64 lenV - 1) *
                        BitVec.ofNat 64 strideU).toNat = (lenV - 1) * strideU := by
                      have hSub : (BitVec.ofNat 64 lenV - 1#64).toNat = lenV - 1 := by
                        rw [vkAlg_bv64_sub1_toNat (by omega), hLv64]
                      rw [vk_bv64_mul_toNat (by
                        change (BitVec.ofNat 64 lenV - 1#64).toNat * _ < _
                        rw [hSub, hSu64]; omega),
                        show (BitVec.ofNat 64 lenV - 1).toNat = lenV - 1 from hSub, hSu64]
                    floop_inv
                      (inv := fun (i, ()) ml =>
                        i.toNat ≤ lenU ∧
                        ∃ done : List VkAlgNumModel,
                          done.length = i.toNat ∧ (∀ n ∈ done, VkAlgNumInArena st n) ∧
                          (array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
                           VkAlgNumArrayAt outCPtr done ⋆
                           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
                             (4 * (outCap - done.length)) ⋆ Eq mR) ml)
                      (μ := fun (i, ()) => lenU - i.toNat)
                    · fjump
                      refine ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, ?_⟩
                      simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero,
                        vkAlgNumArrayAt_nil, BitVec.add_zero]
                      exact fperm% hmOpenHide.val
                    · rename_i ml ih hILe done hDoneLen hDoneIn hmL
                      have hFRoL := vkAlgPoly2RoAt_lift (fperm% hmL : (_ ⋆ Eq mR) ml) hFRoR
                      rcases hFRoL with ⟨cPtrL, _, _, _, _, hLdFCL, hLdLuL, _, _, _⟩
                      have hLdOCL : loadVal ml i64 outPtr = some outCPtr := by
                        simpa using loadVal_array64 (i := 0) (by simp)
                          (fperm% hmL : (array64 outPtr _ ⋆ _) ml)
                      have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                      apply vkAlg_wp_load64 hLdLuL; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hILt : i.toNat < lenU := by omega
                          have hIdxLt : (lenV - 1) * strideU + i.toNat < grid.length := by
                            have h1 : (lenV - 1) * strideU + strideU = lenV * strideU := by
                              rw [← Nat.succ_mul, show (lenV - 1).succ = lenV by omega]
                            omega
                          have hSumNat : (((BitVec.ofNat 64 lenV - 1) *
                              BitVec.ofNat 64 strideU) + i).toNat =
                              (lenV - 1) * strideU + i.toNat := by
                            rw [vk_bv64_add_toNat (by rw [hRowNat]; omega), hRowNat]
                          have hI1Nat : (i + 1).toNat = i.toNat + 1 := by
                            change (i + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
                          apply vkAlg_wp_load64 hLdOCL; sym => fsteps_nogrp; ftactic =>
                          apply vkAlg_wp_load64 hLdFCL; sym => fsteps_nogrp; ftactic =>
                          have hSp := vkAlgWordSlots_split_sep
                            (n := 4 * (outCap - done.length)) 4 (by omega)
                            (fperm% hmLHide.val :
                              (VkAlgWordSlots _ (4 * (outCap - done.length)) ⋆ _) ml)
                          rw [vkAlg_bv64_add_ofNat,
                            show 32 * done.length + 8 * 4 = 32 * (done.length + 1) by omega,
                            show 4 * (outCap - done.length) - 4 =
                              4 * (outCap - (done.length + 1)) by omega,
                            show VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length)) 4 =
                              VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * done.length))
                              from rfl] at hSp
                          let el := grid[(lenV - 1) * strideU + i.toNat]'hIdxLt
                          (try dsimp only); rw [vkAlg_bv64_mul32, ← hDoneLen]
                          apply wp_call_of_spec; apply hCopy
                          dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                          refine ⟨el, _, fperm% hSp, fun mF hmF => by
                            rw [vkAlg_bv64_mul32, hSumNat]
                            exact vk_poly2Ro_elem_at hIdxLt hFRoR
                              (fperm% hmLHide.val) hLdFCL (fperm% hmF), ?_⟩
                          intro m1 hm1
                          sym =>
                            fsteps_nogrp
                            · ftactic => rw [hI1Nat]; omega
                            · ftactic =>
                              have hSnoc := vkAlgNumArrayAt_snoc (xs := done)
                                (x := { el with pad := 0 })
                                (fperm% hm1 : (VkAlgNumArrayAt outCPtr done ⋆
                                  VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * done.length))
                                    { el with pad := 0 } ⋆ _) m1)
                              refine ⟨by rw [hI1Nat]; omega,
                                done ++ [{ el with pad := 0 }],
                                by rw [hI1Nat]; simp [hDoneLen], fun n hn => ?_,
                                by rw [List.length_append, List.length_singleton]
                                   exact fperm% hSnoc⟩
                              simp only [List.mem_append, List.mem_singleton] at hn
                              rcases hn with hn | rfl
                              · exact hDoneIn n hn
                              · exact vkAlgNumInArena_zeroPad
                                  (hGridIn (lenV - 1) i.toNat (by omega) hILt hIdxLt)
                        · ftactic =>
                          have hDoneFull : done.length = lenU := by omega
                          apply vkAlg_wp_load64 hLdLuL
                          floop_inv
                            (inv := fun (l, ()) mlT => ml = mlT ∧ l.toNat ≤ done.length)
                            (μ := fun (l, ()) => l.toNat)
                          · fjump; exact ⟨rfl, by rw [hLu64]; omega⟩
                          · rename_i ihT hLLe
                            apply wp_join_group (ts := []) (P := fun () mF =>
                              ml = mF ∧ (0 < l.toNat → 0 < (done[l.toNat - 1]'(by omega)).len))
                            · rintro _Jt ⟨⟩ mF ⟨rfl, hTop⟩
                              sym => fsteps_nogrp; ftactic =>
                                have hLBv : l = BitVec.ofNat 64 l.toNat :=
                                  BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                                obtain ⟨okLen, hmLen⟩ :=
                                  store_array64 (BitVec.ofNat 64 l.toNat) (i := 1) (by simp)
                                    (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                                simp only [List.set_cons_succ, List.set_cons_zero] at hmLen
                                rw [hLBv]; apply vkAlg_wp_store64 okLen
                                have hPack := vkAlgPoly1BufSlot_pack (st := st) (xs := done)
                                  (dlen := l.toNat) hOutCapLe hLLe (by omega)
                                  (fun n hn => hDoneIn n (List.mem_of_mem_take hn))
                                  (fun hp => by simpa [List.getElem_take] using hTop hp)
                                  (fperm% hmLen)
                                exact hQ 1#64 _ vkAlg_statusOk_1
                                  (fun _ => ⟨done.take l.toNat, fperm% (vkAlg_sep_eq_to_pred hRm
                                    (fperm% hPack : (_ ⋆ Eq mR) _))⟩)
                                  (fun h => absurd rfl h)
                            intro Jt hJt
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hLPos : 0 < l.toNat := by
                                  have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                have hLm1 : (l - 1).toNat = l.toNat - 1 := by
                                  change (l - 1#64).toNat = _; exact vkAlg_bv64_sub1_toNat hLPos
                                have hDoneRo := vkAlgNumArrayAt_to_ro (by omega)
                                  (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr done ⋆ _) ml)
                                have hElRo := hDoneRo.2 (l.toNat - 1) (by omega)
                                have hLdElLen : loadVal ml i64
                                    (outCPtr + (l - 1) * (32 : BitVec 64) + 8#64) =
                                    some (BitVec.ofNat 64
                                      (done[l.toNat - 1]'(by omega)).len) := by
                                  rw [vkAlg_bv64_mul32, hLm1]; exact hElRo.2.2.2.2.2.1
                                apply vkAlg_wp_load64 hLdOCL; sym => fsteps_nogrp; ftactic =>
                                apply vkAlg_wp_load64 hLdElLen; sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hLm1]; omega
                                  · ftactic => exact ⟨rfl, by rw [hLm1]; omega⟩
                                  · ftactic => exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos
                                      (by assumption : BitVec.ofNat 64 _ ≠ 0)⟩
                              · ftactic =>
                                have hL0 : l.toNat = 0 := by
                                  have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                exact ⟨rfl, fun hp => by omega⟩

/-! ## 3. Function 18: `brep_vkalg_poly2_deriv_uv_wp` -/

private theorem vk_poly2_zero_pack {outPtr outCPtr oldLu oldLv : BitVec 64} {outSu : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64} (hSuLe : outSu ≤ vkAlgMaxBivLen)
    (hm : (array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ F) m) :
    let m1 := storeMem m i64 (outPtr + 8#64) 0#64
    let m2 := storeMem m1 i64 (outPtr + 16#64) 0#64
    storeOk m i64 (outPtr + 8#64) ∧ storeOk m1 i64 (outPtr + 16#64) ∧
    (VkAlgPoly2BufAt outPtr outCPtr outSu st 0 0 ⋆ F) m2 := by
  obtain ⟨o1, hm1⟩ := store_array64 0#64 (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm1
  obtain ⟨o2, hm2⟩ := store_array64 0#64 (i := 2) (by simp) hm1
  simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm2
  have hB : ((array64 outPtr [outCPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 0,
      BitVec.ofNat 64 outSu] ⋆ VkAlgNumArrayAt outCPtr [] ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (0 * outSu)))
        (4 * ((vkAlgMaxBivLen - 0) * outSu))) ⋆ F)
      (storeMem (storeMem m i64 (outPtr + 8#64) 0#64) i64 (outPtr + 16#64) 0#64) := by
    simp only [Nat.zero_mul, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, vkAlgNumArrayAt_nil,
      sep_emp]
    exact fperm% hm2
  obtain ⟨mL, mRest, hu, hdj, hL, hRest⟩ := sep_iff.mp hB
  exact ⟨o1, o2, sep_iff.mpr ⟨mL, mRest, hu, hdj,
    ⟨Nat.zero_le _, hSuLe, Nat.zero_le _, [], by simp, fun _ _ h => by omega, hL⟩, hRest⟩⟩

private theorem vk_poly2_buf_pack {outPtr outCPtr oldLu oldLv : BitVec 64}
    {outSu maxU maxV : Nat} {st : VkAlgArenaState} {grid : List VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hMuLe : maxU ≤ outSu) (hSuLe : outSu ≤ vkAlgMaxBivLen) (hMvLe : maxV ≤ vkAlgMaxBivLen)
    (hGLen : grid.length = vkAlgMaxBivLen * outSu)
    (hIn : VkAlgPoly2GridInArena st maxU maxV outSu grid)
    (hm : (array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgNumArrayAt outCPtr grid ⋆ F) m) :
    let m1 := storeMem m i64 (outPtr + 8#64) (BitVec.ofNat 64 maxU)
    let m2 := storeMem m1 i64 (outPtr + 16#64) (BitVec.ofNat 64 maxV)
    storeOk m i64 (outPtr + 8#64) ∧ storeOk m1 i64 (outPtr + 16#64) ∧
    (VkAlgPoly2BufAt outPtr outCPtr outSu st maxU maxV ⋆ F) m2 := by
  obtain ⟨o1, hm1⟩ := store_array64 (BitVec.ofNat 64 maxU) (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm1
  obtain ⟨o2, hm2⟩ := store_array64 (BitVec.ofNat 64 maxV) (i := 2) (by simp) hm1
  simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm2
  have hMulLe : maxV * outSu ≤ grid.length := by
    rw [hGLen]; exact Nat.mul_le_mul_right outSu hMvLe
  have hSp := vkAlgNumArrayAt_split_take (k := maxV * outSu) hMulLe
    (fperm% hm2 : (VkAlgNumArrayAt outCPtr grid ⋆ _) _)
  rw [hGLen, ← Nat.sub_mul] at hSp
  have hB : ((array64 outPtr [outCPtr, BitVec.ofNat 64 maxU, BitVec.ofNat 64 maxV,
      BitVec.ofNat 64 outSu] ⋆ VkAlgNumArrayAt outCPtr (grid.take (maxV * outSu)) ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (maxV * outSu)))
        (4 * ((vkAlgMaxBivLen - maxV) * outSu))) ⋆ F)
      (storeMem (storeMem m i64 (outPtr + 8#64) (BitVec.ofNat 64 maxU))
        i64 (outPtr + 16#64) (BitVec.ofNat 64 maxV)) := fperm% hSp
  obtain ⟨mL, mRest, hu, hdj, hL, hRest⟩ := sep_iff.mp hB
  refine ⟨o1, o2, sep_iff.mpr ⟨mL, mRest, hu, hdj,
    ⟨hMuLe, hSuLe, hMvLe, grid.take (maxV * outSu), by simp [hMulLe], ?_, hL⟩, hRest⟩⟩
  intro j i hj hi hIdx
  have hIdxG : j * outSu + i < grid.length := by
    have h1 : (j + 1) * outSu ≤ maxV * outSu := Nat.mul_le_mul_right outSu (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  simpa [List.getElem_take] using hIn j i hj hi hIdxG

private theorem vk_poly2_err_from_grid {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldLu oldLv :
    BitVec 64} {outSu : Nat} {stE : VkAlgArenaState} {grid : List VkAlgNumModel}
    {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR) (hSuLe : outSu ≤ vkAlgMaxBivLen)
    (hGLen : grid.length = vkAlgMaxBivLen * outSu)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgNumArrayAt outCPtr grid ⋆ Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) mE := by
  have h12 := vkAlg_prefix12_close_limbs (fperm% hm)
  have hW := vkAlgNumArrayAt_to_wordSlots_sep
    (fperm% h12 : (VkAlgNumArrayAt outCPtr grid ⋆ _) mE)
  rw [hGLen] at hW
  have hB : ((array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu))) ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆ Eq mR)) mE := fperm% hW
  obtain ⟨mL, mRest, hu, hdj, hL, hRest⟩ := sep_iff.mp hB
  have hS : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆ Eq mR)) mE :=
    sep_iff.mpr ⟨mL, mRest, hu, hdj, ⟨hSuLe, oldLu, oldLv, hL⟩, hRest⟩
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hS : (_ ⋆ Eq mR) mE))

private theorem vk_poly2_err_from_split {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldLu oldLv :
    BitVec 64} {outSu idx : Nat} {stE : VkAlgArenaState} {grid : List VkAlgNumModel}
    {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR) (hSuLe : outSu ≤ vkAlgMaxBivLen)
    (hGLen : grid.length = vkAlgMaxBivLen * outSu) (hIdx : idx < grid.length)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * idx)) ⋆
      VkAlgNumArrayAt outCPtr (grid.take idx) ⋆
      VkAlgNumArrayAt (outCPtr + BitVec.ofNat 64 (32 * (idx + 1))) (grid.drop (idx + 1)) ⋆
      Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) mE := by
  have hmW : (VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * idx)) (4 * 1) ⋆
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 16 ⋆
       VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
       VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
       VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
       array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
       VkAlgNumArrayAt outCPtr (grid.take idx) ⋆
       VkAlgNumArrayAt (outCPtr + BitVec.ofNat 64 (32 * (idx + 1))) (grid.drop (idx + 1)) ⋆
       Eq mR)) mE := by
    change (VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * idx)) ⋆ _) mE
    exact fperm% hm
  obtain ⟨xs, hXsLen, hmXs⟩ := vkAlgWordSlots_to_numArray (n := 1) hmW
  match xs, hXsLen with
  | [x0], _ =>
    have hAt := sep_mono (P' := VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * idx)) x0)
      (fun _ ⟨hbd, hArr⟩ => by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hArr
        have h0 := hbd x0 (by simp)
        exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, hArr⟩) hmXs
    have hJ := vkAlgNumArrayAt_join_elem hIdx x0 (fperm% hAt)
    exact vk_poly2_err_from_grid hRm hSuLe (by rw [List.length_set, hGLen]) (fperm% hJ)

private theorem vk_deriv_store_val_t4 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {v : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) (hvPos : 0 < v) (hvLt : v < 2 ^ 32)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ F) m) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len v, st.len + 1, st.cap⟩
    let rv : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64))
      (BitVec.ofNat 64 v)
    let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st.len + 1))
    let m3 := storeMem m2 i64 (tmpPtr + 128#64) (BitVec.ofNat 64 st.len)
    let m4 := storeMem m3 i64 (tmpPtr + 128#64 + 8#64) 1#64
    let m5 := storeMem m4 i64 (tmpPtr + 128#64 + 16#64) 0#64
    let m6 := storeMem m5 i64 (tmpPtr + 128#64 + 24#64) 0#64
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 rv ∧
    BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧ storeOk m2 i64 (tmpPtr + 128#64) ∧
    storeOk m3 i64 (tmpPtr + 128#64 + 8#64) ∧ storeOk m4 i64 (tmpPtr + 128#64 + 16#64) ∧
    storeOk m5 i64 (tmpPtr + 128#64 + 24#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
     VkAlgNumAt (tmpPtr + 128#64) rv ⋆ F) m6 := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  obtain ⟨hWf1, hExt1, hInV, hAdd1, okL, okLen, hm2⟩ :=
    vkAlg_arena_store1_steps hWf hFit hvPos hvLt
      (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨ot0, ot1, ot2, ot3, hm6⟩ := vkAlgNumSlot_store ⟨st.len, 1, 0, 0⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (fperm% hm2 : (VkAlgNumSlot (tmpPtr + 128#64) ⋆ _) _)
  exact ⟨hWf1, hExt1, hInV, hAdd1, okL, okLen, ot0, ot1, ot2, ot3, fperm% hm6⟩

private theorem vk_deriv_scan_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {outPtr outCPtr : BitVec 64} {outSu maxULim maxVLim : Nat}
    {grid : List VkAlgNumModel} {jBv iBv mu mv : BitVec 64} {ml : Mem 64}
    {F : Mem 64 → Prop} {k : Tup Val [i64, i64] → Expr Val Cont rs}
    {hc1 hc2 hc3 : _}
    (hGLen : grid.length = vkAlgMaxBivLen * outSu)
    (hSuLe : outSu ≤ vkAlgMaxBivLen) (hMuLim : maxULim ≤ outSu) (hMvLim : maxVLim ≤ vkAlgMaxBivLen)
    (hJLt : jBv.toNat < maxVLim) (hILt : iBv.toNat < maxULim)
    (hMuLe : mu.toNat ≤ maxULim) (hMvLe : mv.toNat ≤ maxVLim)
    (hLdOC : loadVal ml i64 outPtr = some outCPtr)
    (hLdSu : loadVal ml i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu))
    (hmG : (VkAlgNumArrayAt outCPtr grid ⋆ F) ml)
    (hCont : ∀ mu' mv' : BitVec 64, mu'.toNat ≤ maxULim → mv'.toNat ≤ maxVLim →
      wp Γ Q X (k (mu', mv', ())) ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun _ => Blocks.cons (fun p => k p) Blocks.nil)
        (fun Js =>
          Expr.load i64 (Arg.var outPtr) fun c =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 24#64)) fun p24 =>
          Expr.load i64 (Arg.var p24.fst) fun su =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var su)) fun js =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var js.fst) (Arg.var iBv)) fun idx =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var idx.fst) (Arg.imm 32#64)) fun off =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var c) (Arg.var off.fst)) fun ptr =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var ptr.fst) (Arg.imm 8#64)) fun p8 =>
          Expr.load i64 (Arg.var p8.fst) fun elen =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc1) (Arg.var elen) (Arg.imm 0#64))
            fun cond =>
          Expr.jnz (Arg.var cond.fst)
            (Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p1 =>
                Expr.group (sig := [[i64]])
                  (fun _ => Blocks.cons (fun p2 =>
                    Expr.jump Js.fst (Arg.var p1.fst, Arg.var p2.fst, ())) Blocks.nil)
                  (fun Js2 =>
                    Expr.let_ (op2 (OpCode.add i64) (Arg.var jBv) (Arg.imm 1#64)) fun j1 =>
                    Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc3) (Arg.var j1.fst)
                      (Arg.var mv)) fun c2 =>
                    Expr.jnz (Arg.var c2.fst)
                      (Expr.let_ (op2 (OpCode.add i64) (Arg.var jBv) (Arg.imm 1#64)) fun j1b =>
                        Expr.jump Js2.fst (Arg.var j1b.fst, ()))
                      (Expr.jump Js2.fst (Arg.var mv, ())))) Blocks.nil)
              (fun Js1 =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var iBv) (Arg.imm 1#64)) fun i1 =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc2) (Arg.var i1.fst)
                  (Arg.var mu)) fun c1 =>
                Expr.jnz (Arg.var c1.fst)
                  (Expr.let_ (op2 (OpCode.add i64) (Arg.var iBv) (Arg.imm 1#64)) fun i1b =>
                    Expr.jump Js1.fst (Arg.var i1b.fst, ()))
                  (Expr.jump Js1.fst (Arg.var mu, ()))))
            (Expr.jump Js.fst (Arg.var mu, Arg.var mv, ())))) ml := by
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have hMulLe : vkAlgMaxBivLen * outSu ≤ 169 := by
    have := Nat.mul_le_mul (Nat.le_refl 13) (by omega : outSu ≤ 13); rw [hMaxB]; omega
  have hIdxLt : jBv.toNat * outSu + iBv.toNat < grid.length := by
    have h1 : (jBv.toNat + 1) * outSu ≤ vkAlgMaxBivLen * outSu :=
      Nat.mul_le_mul_right outSu (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hIdxNat := vk_biv_idx_toNat (j := jBv) (i := iBv) (su := outSu)
    (by omega) (by omega) (by omega)
  have hGRo := vkAlgNumArrayAt_to_ro (by omega) hmG
  have hElRo := hGRo.2 (jBv.toNat * outSu + iBv.toNat) hIdxLt
  have hLdEl : loadVal ml i64
      (outCPtr + (jBv * BitVec.ofNat 64 outSu + iBv) * (32 : BitVec 64) + 8#64) =
      some (BitVec.ofNat 64 (grid[jBv.toNat * outSu + iBv.toNat]'hIdxLt).len) := by
    rw [vkAlg_bv64_mul32, hIdxNat]; exact hElRo.2.2.2.2.2.1
  have hI1 : (iBv + 1#64).toNat = iBv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
  have hJ1 : (jBv + 1#64).toNat = jBv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
  apply wp_join_group (ts := [i64, i64])
    (P := fun (mu', mv', ()) mF => ml = mF ∧ mu'.toNat ≤ maxULim ∧ mv'.toNat ≤ maxVLim)
  · rintro _J ⟨mu', mv', ⟨⟩⟩ mF ⟨rfl, h1, h2⟩; exact hCont mu' mv' h1 h2
  intro J hJ
  apply vkAlg_wp_load64 hLdOC; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdEl; sym =>
    fsteps_nogrp
    · ftactic =>
      apply wp_join_group (ts := [i64]) (P := fun (mu', ()) mF => ml = mF ∧ mu'.toNat ≤ maxULim)
      · rintro _J1 ⟨mu', ⟨⟩⟩ mF ⟨rfl, h1⟩
        apply wp_join_group (ts := [i64]) (P := fun (mv', ()) mF => ml = mF ∧ mv'.toNat ≤ maxVLim)
        · rintro _J2 ⟨mv', ⟨⟩⟩ mF ⟨rfl, h2⟩; exact hJ (mu', mv', ()) ml ⟨rfl, h1, h2⟩
        intro J2 hJ2
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by rw [hJ1]; omega⟩
          · ftactic => exact ⟨rfl, hMvLe⟩
      intro J1 hJ1
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, by rw [hI1]; omega⟩
        · ftactic => exact ⟨rfl, hMuLe⟩
    · ftactic => exact ⟨rfl, hMuLe, hMvLe⟩

private theorem vk_deriv_axis0_wp (Γ : Env)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr fPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64}
    {st : VkAlgArenaState} {lenU lenV strideU outSu : Nat}
    {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hAP : arenaPtr ≠ 0#64) (hFP : fPtr ≠ 0#64) (hOP : outPtr ≠ 0#64)
    (hGridIn : VkAlgPoly2GridInArena st lenU lenV strideU grid)
    (hm0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ lu' lv' : Nat,
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgPoly2BufAt outPtr outCPtr outSu st' lu' lv' ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) m') → Q (rc, ()) m') :
    Func.wp Γ brep_vkalg_poly2_deriv_uv.body (arenaPtr, fPtr, 0#64, outPtr, ()) m Q X := by
  dsimp [brep_vkalg_poly2_deriv_uv]; unfold Func.wp brep_vkalg_poly2_deriv_uv_body
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hFRoR := hRoR mR hRm
  have hFRo := vkAlgPoly2RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hFRoR
  rcases hFRo with ⟨cPtr, hLuLeSu, hSuLeBiv, hLvLeBiv, hGLen, hLdFC, hLdLu, hLdLv, hLdSu, _⟩
  obtain ⟨mB, mRestB, huB, hdjB, ⟨hOutSuLe, oldLu, oldLv, hOutSep⟩, hRestB⟩ := sep_iff.mp
    (fperm% hmEq0 : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ _) m)
  have hmOpen0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutSep, hRestB⟩)
  have hP40 := vkAlg_prefix12_open_limbs (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨_, _, _, hLdTmp⟩ := vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hLdOutSu : loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := by
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmOpen0 : (array64 outPtr _ ⋆ _) m)
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have hLu64 := vkAlg_bv64_ofNat_toNat (n := lenU) (by omega)
  have hLv64 := vkAlg_bv64_ofNat_toNat (n := lenV) (by omega)
  have hSu64 := vkAlg_bv64_ofNat_toNat (n := strideU) (by omega)
  have hOSu64 := vkAlg_bv64_ofNat_toNat (n := outSu) (by omega)
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
  have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩
  have hP40Hide : VkAlgHide _ := ⟨hP40⟩
  clear hm0 hmEq0 hmOpen0 hP40 hmAr0
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdOutSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdTmp; sym => fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := []) (P := fun () mF => mF = m)
  · rintro _Jz ⟨⟩ mF rfl
    sym => fsteps_nogrp; ftactic =>
    obtain ⟨o1, o2, hmZ⟩ := vk_poly2_zero_pack (st := st) hOutSuLe (fperm% hmOpenHide.val)
    apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o2
    exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
      (fun _ => ⟨0, 0, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmZ : (_ ⋆ Eq mR) _))⟩)
      (fun h => absurd rfl h)
  intro Jz hJz
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLu; sym =>
    fsteps_nogrp
    · ftactic => exact rfl
    · ftactic =>
      apply vkAlg_wp_load64 hLdLv; sym =>
        fsteps_nogrp
        · ftactic => exact rfl
        · ftactic =>
          have hLuGe2 : 2 ≤ lenU := by have : (1 : BitVec 64).toNat = 1 := rfl; omega
          have hLvPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenV ≠ 0)
          apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdOutSu; sym =>
            fsteps_nogrp
            · ftactic => exact hRet5
            · ftactic =>
              have hNuNat : (BitVec.ofNat 64 lenU - 1).toNat = lenU - 1 := by
                change (BitVec.ofNat 64 lenU - 1#64).toNat = _
                rw [vkAlg_bv64_sub1_toNat (by omega), hLu64]
              have hNuLeOSu : lenU - 1 ≤ outSu := by
                have hSubM : (2 ^ 64 - (1 : BitVec 64).toNat + lenU) % 2 ^ 64 = lenU - 1 := by
                  rw [show (1 : BitVec 64).toNat = 1 from rfl,
                    show 2 ^ 64 - 1 + lenU = (lenU - 1) + 2 ^ 64 by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
              obtain ⟨g0, hG0Len, hmG0⟩ := vkAlgWordSlots_to_numArray
                (n := vkAlgMaxBivLen * outSu) (fperm% hP40Hide.val :
                  (VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ _) m)
              have hmG0Hide : VkAlgHide _ := ⟨hmG0⟩; clear hmG0
              floop_inv
                (inv := fun (j, ()) ml =>
                  j.toNat ≤ lenV ∧
                  ∃ (st' : VkAlgArenaState) (g : List VkAlgNumModel),
                    st'.Wf ∧ st.Extends st' ∧ g.length = vkAlgMaxBivLen * outSu ∧
                    VkAlgPoly2GridInArena st' (lenU - 1) j.toNat outSu g ∧
                    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 16 ⋆
                     VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
                     VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
                     VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                     array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
                     VkAlgNumArrayAt outCPtr g ⋆ Eq mR) ml)
                (μ := fun (j, ()) => lenV - j.toNat)
              · fjump
                exact ⟨Nat.zero_le _, st, g0, hWf, vkAlgArenaExtends_refl st, hG0Len,
                  fun _ _ hj => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at hj; omega,
                  fperm% hmG0Hide.val⟩
              · rename_i ml ihJ hJLe st' g hWf' hExt' hGLen' hGIn' hmL
                have hFRoL := vkAlgPoly2RoAt_lift (fperm% hmL : (_ ⋆ Eq mR) ml) hFRoR
                rcases hFRoL with ⟨_, _, _, _, _, _, _, hLdLvL, _, _⟩
                have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                apply vkAlg_wp_load64 hLdLvL; sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hJLt : j.toNat < lenV := by omega
                    have hJ1Nat : (j + 1).toNat = j.toNat + 1 := by
                      change (j + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
                    floop_inv
                      (inv := fun (i, ()) mlI =>
                        1 ≤ i.toNat ∧ i.toNat ≤ lenU ∧
                        ∃ (stI : VkAlgArenaState) (gI : List VkAlgNumModel),
                          stI.Wf ∧ st'.Extends stI ∧ gI.length = vkAlgMaxBivLen * outSu ∧
                          VkAlgPoly2GridInArena stI (lenU - 1) j.toNat outSu gI ∧
                          (∀ k (hk : k < i.toNat - 1) (hIdx : j.toNat * outSu + k < gI.length),
                            VkAlgNumInArena stI (gI[j.toNat * outSu + k]'hIdx)) ∧
                          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stI ⋆
                           VkAlgWordSlots tmpPtr 16 ⋆ VkAlgNumSlot (tmpPtr + 128#64) ⋆
                           VkAlgNumSlot (tmpPtr + 160#64) ⋆ VkAlgNumSlot (tmpPtr + 192#64) ⋆
                           VkAlgNumSlot (tmpPtr + 224#64) ⋆ VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                           array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
                           VkAlgNumArrayAt outCPtr gI ⋆ Eq mR) mlI)
                      (μ := fun (i, ()) => lenU - i.toNat)
                    · fjump
                      exact ⟨by decide, (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega),
                        st', g, hWf', vkAlgArenaExtends_refl st', hGLen', hGIn',
                        fun _ hk => by rw [show (1 : BitVec 64).toNat = 1 from rfl] at hk; omega,
                        fperm% hmLHide.val⟩
                    · rename_i mlI ihI hIGe1 hILe stI gI hWfI hExtI hGLenI hGInI hRowI hmI
                      have hExt0I := vkAlgArenaExtends_trans hExt' hExtI
                      have hFRoI := vkAlgPoly2RoAt_lift (fperm% hmI : (_ ⋆ Eq mR) mlI) hFRoR
                      rcases hFRoI with ⟨cPtrI, _, _, _, _, hLdFCI, hLdLuI, _, hLdSuI, _⟩
                      have hmIHide : VkAlgHide _ := ⟨hmI⟩; clear hmI
                      apply vkAlg_wp_load64 hLdLuI; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hILt : i.toNat < lenU := by omega
                          obtain ⟨_, hmArI⟩ := vkAlgArenaLimbsAt_open
                            (fperm% hmIHide.val :
                              (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stI ⋆ _) mlI)
                          obtain ⟨hLdLPI, hLdLenI, hLdCapI, _⟩ :=
                            vkAlg_arena_hdr_loads (fperm% hmArI : (array64 arenaPtr _ ⋆ _) mlI)
                          clear hmArI
                          apply vkAlg_wp_load64 hLdLenI; sym => fsteps_nogrp; ftactic =>
                          apply vkAlg_wp_load64 hLdCapI; sym =>
                            fsteps_nogrp
                            · ftactic =>
                              exact hQ 5#64 stI mlI vkAlg_statusOk_5 hWfI hExt0I
                                (fun h => absurd h (by decide))
                                (fun _ => vk_poly2_err_from_grid hRm hOutSuLe hGLenI
                                  (fperm% hmIHide.val))
                            · ftactic =>
                              have hFit1 := vkAlg_bv64_fit_of_not_ult hWfI (need := 1)
                                (by decide) (by assumption)
                              obtain ⟨hWf1, hExt1, hInV1, hAdd1, okL, okLen, ot0, ot1, ot2, ot3,
                                hm1⟩ := vk_deriv_store_val_t4 (v := i.toNat) hWfI hFit1 (by omega)
                                  (by omega) (fperm% hmIHide.val)
                              have hIBv : i = BitVec.ofNat 64 i.toNat :=
                                BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                              have hLdOCI := loadVal_array64 (i := 0) (by simp)
                                (fperm% hm1 : (array64 outPtr _ ⋆ _) _)
                              simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
                                List.getElem_cons_zero] at hLdOCI
                              have hLdOSuI := loadVal_array64 (i := 3) (by simp)
                                (fperm% hm1 : (array64 outPtr _ ⋆ _) _)
                              simp only [show 8 * 3 = 24 by decide, BitVec.ofNat_eq_ofNat,
                                List.getElem_cons_succ, List.getElem_cons_zero] at hLdOSuI
                              have hFRo1 := vkAlgPoly2RoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) _) hFRoR
                              rcases hFRo1 with ⟨cPtr1, _, _, _, _, hLdFC1, _, _, hLdSu1, _⟩
                              have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
                              apply vkAlg_wp_load64 hLdLPI; sym => fsteps_nogrp; ftactic =>
                              rw [hIBv]; apply vkAlg_wp_store64 okL; sym => fsteps_nogrp; ftactic =>
                              rw [hAdd1]; apply vkAlg_wp_store64 okLen
                              sym => fsteps_nogrp; ftactic =>
                              (try dsimp only); rw [hI4]; apply vkAlg_wp_store64 ot0
                              sym => fsteps_nogrp; ftactic =>
                              (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot1
                              sym => fsteps_nogrp; ftactic =>
                              (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot2
                              sym => fsteps_nogrp; ftactic =>
                              (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot3
                              sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdFC1; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdSu1; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdOCI; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdOSuI; sym => fsteps_nogrp; ftactic =>
                              have hSrcIdx : j.toNat * strideU + i.toNat < grid.length := by
                                have h1 : (j.toNat + 1) * strideU ≤ lenV * strideU :=
                                  Nat.mul_le_mul_right strideU (by omega)
                                rw [Nat.add_mul, Nat.one_mul] at h1; omega
                              have hDstIdx : j.toNat * outSu + (i.toNat - 1) < gI.length := by
                                have h1 : (j.toNat + 1) * outSu ≤ vkAlgMaxBivLen * outSu :=
                                  Nat.mul_le_mul_right outSu (by omega)
                                rw [Nat.add_mul, Nat.one_mul] at h1; omega
                              have hSrcNat : (j * BitVec.ofNat 64 strideU +
                                  BitVec.ofNat 64 i.toNat).toNat = j.toNat * strideU + i.toNat := by
                                rw [← hIBv]; exact vk_biv_idx_toNat (by omega) (by omega) (by omega)
                              have hIm1Nat : (BitVec.ofNat 64 i.toNat - 1).toNat = i.toNat - 1 := by
                                rw [← hIBv]; change (i - 1#64).toNat = _
                                exact vkAlg_bv64_sub1_toNat (by omega)
                              have hDstNat : (j * BitVec.ofNat 64 outSu +
                                  (BitVec.ofNat 64 i.toNat - 1)).toNat =
                                  j.toNat * outSu + (i.toNat - 1) := by
                                have h1 := vk_biv_idx_toNat (j := j)
                                  (i := BitVec.ofNat 64 i.toNat - 1) (su := outSu)
                                  (by omega) (by omega) (by rw [hIm1Nat]; omega)
                                rwa [hIm1Nat] at h1
                              have hI1Nat : (BitVec.ofNat 64 i.toNat + 1).toNat = i.toNat + 1 := by
                                rw [← hIBv]; change (i + 1#64).toNat = _
                                exact vkAlg_bv64_add1_toNat (by omega)
                              have hSp := vkAlgNumArrayAt_split_elem hDstIdx
                                (fperm% hm1Hide.val : (VkAlgNumArrayAt outCPtr gI ⋆ _) _)
                              have hSl := vkAlgNumAt_to_slot_sep (fperm% hSp :
                                (VkAlgNumAt (outCPtr + BitVec.ofNat 64
                                  (32 * (j.toNat * outSu + (i.toNat - 1)))) _ ⋆ _) _)
                              have hExt01 := vkAlgArenaExtends_trans hExt0I hExt1
                              have hInSrc1 := (vkAlgNumInArena_extends hWf hWf1 hExt01
                                (hGridIn j.toNat i.toNat hJLt hILt hSrcIdx)).1
                              (try dsimp only)
                              rw [hI4, vkAlg_bv64_mul32 (base := outCPtr), hDstNat]
                              apply vk_call_bi_mul_chk (hMul := hMul) (hInA := hInSrc1)
                                (hInB := hInV1)
                              · exact fperm% hSl
                              · intro mF hmF
                                exact ⟨by rw [vkAlg_bv64_mul32, hSrcNat]
                                          exact vk_poly2Ro_elem_at hSrcIdx hFRoR
                                            (fperm% hm1Hide.val) hLdFC1 (fperm% hmF),
                                       vkAlgNumAt_to_ro (fperm% hmF :
                                         (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) mF)⟩
                              · intro st2 m2 hWf2 hExt2 hm2
                                have s4 := vkAlgNumAt_to_slot_sep
                                  (fperm% hm2 : (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) m2)
                                exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2
                                  (vkAlgArenaExtends_trans hExt01 hExt2)
                                  (fun h => absurd h (by decide))
                                  (fun _ => vk_poly2_err_from_split hRm hOutSuLe hGLenI hDstIdx
                                    (fperm% s4))
                              · intro st2 res m2 hWf2 hExt2 hInRes hm2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hI1Nat]; omega
                                  · ftactic =>
                                    have s4 := vkAlgNumAt_to_slot_sep
                                      (fperm% hm2 : (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) m2)
                                    have hJ := vkAlgNumArrayAt_join_elem hDstIdx res (fperm% s4)
                                    have hExtI2 := vkAlgArenaExtends_trans hExt1 hExt2
                                    have hGIn2 := vkAlgPoly2GridInArena_extends hWfI hWf2 hExtI2
                                      hGInI
                                    refine ⟨by rw [hI1Nat]; omega, by rw [hI1Nat]; omega, st2,
                                      gI.set (j.toNat * outSu + (i.toNat - 1)) res, hWf2,
                                      vkAlgArenaExtends_trans hExtI hExtI2,
                                      by rw [List.length_set, hGLenI], ?_, ?_, fperm% hJ⟩
                                    · intro jr ir hjr hir hIdx
                                      have hNe : jr * outSu + ir ≠
                                          j.toNat * outSu + (i.toNat - 1) := by
                                        have h1 : (jr + 1) * outSu ≤ j.toNat * outSu :=
                                          Nat.mul_le_mul_right outSu (by omega)
                                        rw [Nat.add_mul, Nat.one_mul] at h1; omega
                                      rw [List.getElem_set_ne (Ne.symm hNe)]
                                      exact hGIn2 jr ir hjr hir
                                        (by rw [List.length_set] at hIdx; exact hIdx)
                                    · intro k hk hIdx
                                      rw [hI1Nat] at hk
                                      by_cases hke : k = i.toNat - 1
                                      · subst hke; rw [List.getElem_set_self]; exact hInRes
                                      · rw [List.getElem_set_ne (by omega)]
                                        exact (vkAlgNumInArena_extends hWfI hWf2 hExtI2
                                          (hRowI k (by omega)
                                            (by rw [List.length_set] at hIdx; exact hIdx))).1
                        · ftactic => rw [hJ1Nat]; omega
                        · ftactic =>
                          have hIEq : i.toNat = lenU := by omega
                          refine ⟨by rw [hJ1Nat]; omega, stI, gI, hWfI, hExt0I, hGLenI, ?_,
                            fperm% hmIHide.val⟩
                          intro jr ir hjr hir hIdx
                          rw [hJ1Nat] at hjr
                          by_cases hjEq : jr = j.toNat
                          · subst hjEq; exact hRowI ir (by omega) hIdx
                          · exact hGInI jr ir (by omega) hir hIdx
                  · ftactic =>
                    have hJEq : j.toNat = lenV := by omega
                    have hGInFull : VkAlgPoly2GridInArena st' (lenU - 1) lenV outSu g := by
                      rwa [← hJEq]
                    have hLdOC' : loadVal ml i64 outPtr = some outCPtr := by
                      simpa using loadVal_array64 (i := 0) (by simp)
                        (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                    have hLdOSu' : loadVal ml i64 (outPtr + 24#64) =
                        some (BitVec.ofNat 64 outSu) := by
                      simpa using loadVal_array64 (i := 3) (by simp)
                        (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                    floop_inv
                      (inv := fun (js, mu, mv, ()) mlS =>
                        ml = mlS ∧ js.toNat ≤ lenV ∧ mu.toNat ≤ lenU - 1 ∧ mv.toNat ≤ lenV)
                      (μ := fun (js, _, _, ()) => lenV - js.toNat)
                    · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
                    · rename_i ihS hJsLe hMuLe hMvLe
                      apply vkAlg_wp_load64 hLdLvL; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hJsLt : js.toNat < lenV := by omega
                          have hJs1 : (js + 1).toNat = js.toNat + 1 := by
                            change (js + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
                          floop_inv
                            (inv := fun (muI, mvI, is_, ()) mlSI =>
                              ml = mlSI ∧ is_.toNat ≤ lenU - 1 ∧
                              muI.toNat ≤ lenU - 1 ∧ mvI.toNat ≤ lenV)
                            (μ := fun (_, _, is_, ()) => (lenU - 1) - is_.toNat)
                          · fjump; exact ⟨rfl, Nat.zero_le _, hMuLe, hMvLe⟩
                          · rename_i ihSI hIsLe hMuILe hMvILe
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hIsLt : is_.toNat < lenU - 1 := by
                                  have hSubM : (2 ^ 64 - (1 : BitVec 64).toNat + lenU) % 2 ^ 64 =
                                      lenU - 1 := by
                                    rw [show (1 : BitVec 64).toNat = 1 from rfl,
                                      show 2 ^ 64 - 1 + lenU = (lenU - 1) + 2 ^ 64 by omega,
                                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                                  omega
                                have hIs1 : (is_ + 1).toNat = is_.toNat + 1 := by
                                  change (is_ + 1#64).toNat = _
                                  exact vkAlg_bv64_add1_toNat (by omega)
                                apply vk_deriv_scan_step hGLen' hOutSuLe hNuLeOSu hLvLeBiv
                                  hJsLt hIsLt hMuILe hMvILe hLdOC' hLdOSu'
                                  (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr g ⋆ _) ml)
                                intro mu' mv' h1 h2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hIs1]; omega
                                  · ftactic => exact ⟨rfl, by rw [hIs1]; omega, h1, h2⟩
                              · ftactic => rw [hJs1]; omega
                              · ftactic => exact ⟨rfl, by rw [hJs1]; omega, hMuILe, hMvILe⟩
                        · ftactic =>
                          have hMuBv : mu = BitVec.ofNat 64 mu.toNat :=
                            BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                          have hMvBv : mv = BitVec.ofNat 64 mv.toNat :=
                            BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                          obtain ⟨o1, o2, hmP⟩ := vk_poly2_buf_pack (st := st')
                            (maxU := mu.toNat) (maxV := mv.toNat) (by omega) hOutSuLe (by omega)
                            hGLen' (fun jr ir hjr hir hIdx =>
                              hGInFull jr ir (by omega) (by omega) hIdx) (fperm% hmLHide.val)
                          rw [hMuBv]; apply vkAlg_wp_store64 o1; sym => fsteps_nogrp; ftactic =>
                          rw [hMvBv]; apply vkAlg_wp_store64 o2
                          have h12 := vkAlg_prefix12_close_limbs (fperm% hmP)
                          exact hQ 1#64 st' _ vkAlg_statusOk_1 hWf' hExt'
                            (fun _ => ⟨mu.toNat, mv.toNat, fperm% (vkAlg_sep_eq_to_pred hRm
                              (fperm% h12 : (_ ⋆ Eq mR) _))⟩)
                            (fun h => absurd rfl h)

private theorem vk_deriv_axis1_wp (Γ : Env)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr fPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64}
    {st : VkAlgArenaState} {lenU lenV strideU outSu : Nat}
    {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hAP : arenaPtr ≠ 0#64) (hFP : fPtr ≠ 0#64) (hOP : outPtr ≠ 0#64)
    (hGridIn : VkAlgPoly2GridInArena st lenU lenV strideU grid)
    (hm0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ lu' lv' : Nat,
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgPoly2BufAt outPtr outCPtr outSu st' lu' lv' ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) m') → Q (rc, ()) m') :
    Func.wp Γ brep_vkalg_poly2_deriv_uv.body (arenaPtr, fPtr, 1#64, outPtr, ()) m Q X := by
  dsimp [brep_vkalg_poly2_deriv_uv]; unfold Func.wp brep_vkalg_poly2_deriv_uv_body
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hFRoR := hRoR mR hRm
  have hFRo := vkAlgPoly2RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hFRoR
  rcases hFRo with ⟨cPtr, hLuLeSu, hSuLeBiv, hLvLeBiv, hGLen, hLdFC, hLdLu, hLdLv, hLdSu, _⟩
  obtain ⟨mB, mRestB, huB, hdjB, ⟨hOutSuLe, oldLu, oldLv, hOutSep⟩, hRestB⟩ := sep_iff.mp
    (fperm% hmEq0 : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ _) m)
  have hmOpen0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutSep, hRestB⟩)
  have hP40 := vkAlg_prefix12_open_limbs (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨_, _, _, hLdTmp⟩ := vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hLdOutSu : loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := by
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmOpen0 : (array64 outPtr _ ⋆ _) m)
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have hLu64 := vkAlg_bv64_ofNat_toNat (n := lenU) (by omega)
  have hLv64 := vkAlg_bv64_ofNat_toNat (n := lenV) (by omega)
  have hSu64 := vkAlg_bv64_ofNat_toNat (n := strideU) (by omega)
  have hOSu64 := vkAlg_bv64_ofNat_toNat (n := outSu) (by omega)
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
  have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩
  have hP40Hide : VkAlgHide _ := ⟨hP40⟩
  clear hm0 hmEq0 hmOpen0 hP40 hmAr0
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdOutSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdTmp; sym => fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := []) (P := fun () mF => mF = m)
  · rintro _Jz ⟨⟩ mF rfl
    sym => fsteps_nogrp; ftactic =>
    obtain ⟨o1, o2, hmZ⟩ := vk_poly2_zero_pack (st := st) hOutSuLe (fperm% hmOpenHide.val)
    apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o2
    exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
      (fun _ => ⟨0, 0, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmZ : (_ ⋆ Eq mR) _))⟩)
      (fun h => absurd rfl h)
  intro Jz hJz
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLv; sym =>
    fsteps_nogrp
    · ftactic => exact rfl
    · ftactic =>
      apply vkAlg_wp_load64 hLdLu; sym =>
        fsteps_nogrp
        · ftactic => exact rfl
        · ftactic =>
          have hLvGe2 : 2 ≤ lenV := by have : (1 : BitVec 64).toNat = 1 := rfl; omega
          have hLuPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenU ≠ 0)
          apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdOutSu; sym =>
            fsteps_nogrp
            · ftactic => exact hRet5
            · ftactic =>
              have hLuLeOSu : lenU ≤ outSu := by omega
              have hNvNat : (BitVec.ofNat 64 lenV - 1).toNat = lenV - 1 := by
                change (BitVec.ofNat 64 lenV - 1#64).toNat = _
                rw [vkAlg_bv64_sub1_toNat (by omega), hLv64]
              apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
              obtain ⟨g0, hG0Len, hmG0⟩ := vkAlgWordSlots_to_numArray
                (n := vkAlgMaxBivLen * outSu) (fperm% hP40Hide.val :
                  (VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ _) m)
              have hmG0Hide : VkAlgHide _ := ⟨hmG0⟩; clear hmG0
              floop_inv
                (inv := fun (j, ()) ml =>
                  1 ≤ j.toNat ∧ j.toNat ≤ lenV ∧
                  ∃ (st' : VkAlgArenaState) (g : List VkAlgNumModel),
                    st'.Wf ∧ st.Extends st' ∧ g.length = vkAlgMaxBivLen * outSu ∧
                    VkAlgPoly2GridInArena st' lenU (j.toNat - 1) outSu g ∧
                    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 16 ⋆
                     VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
                     VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
                     VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                     array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
                     VkAlgNumArrayAt outCPtr g ⋆ Eq mR) ml)
                (μ := fun (j, ()) => lenV - j.toNat)
              · fjump
                exact ⟨by decide, (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega),
                  st, g0, hWf, vkAlgArenaExtends_refl st, hG0Len,
                  fun _ _ hj => by rw [show (1 : BitVec 64).toNat = 1 from rfl] at hj; omega,
                  fperm% hmG0Hide.val⟩
              · rename_i ml ihJ hJGe1 hJLe st' g hWf' hExt' hGLen' hGIn' hmL
                have hFRoL := vkAlgPoly2RoAt_lift (fperm% hmL : (_ ⋆ Eq mR) ml) hFRoR
                rcases hFRoL with ⟨_, _, _, _, _, _, hLdLuL, hLdLvL, _, _⟩
                have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                apply vkAlg_wp_load64 hLdLvL; sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hJLt : j.toNat < lenV := by omega
                    obtain ⟨_, hmAr'⟩ := vkAlgArenaLimbsAt_open (fperm% hmLHide.val :
                      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ _) ml)
                    obtain ⟨hLdLP', hLdLen', hLdCap', _⟩ :=
                      vkAlg_arena_hdr_loads (fperm% hmAr' : (array64 arenaPtr _ ⋆ _) ml)
                    clear hmAr'
                    apply vkAlg_wp_load64 hLdLen'; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLdCap'; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        exact hQ 5#64 st' ml vkAlg_statusOk_5 hWf' hExt'
                          (fun h => absurd h (by decide))
                          (fun _ => vk_poly2_err_from_grid hRm hOutSuLe hGLen' (fperm% hmLHide.val))
                      · ftactic =>
                        have hFit1 := vkAlg_bv64_fit_of_not_ult hWf' (need := 1)
                          (by decide) (by assumption)
                        obtain ⟨hWf1, hExt1, hInV1, hAdd1, okL, okLen, ot0, ot1, ot2, ot3, hm1⟩ :=
                          vk_deriv_store_val_t4 (v := j.toNat) hWf' hFit1 (by omega) (by omega)
                            (fperm% hmLHide.val)
                        have hJBv : j = BitVec.ofNat 64 j.toNat :=
                          BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                        have hJ1Nat : (BitVec.ofNat 64 j.toNat + 1).toNat = j.toNat + 1 := by
                          rw [← hJBv]; change (j + 1#64).toNat = _
                          exact vkAlg_bv64_add1_toNat (by omega)
                        have hJm1Nat : (BitVec.ofNat 64 j.toNat - 1).toNat = j.toNat - 1 := by
                          rw [← hJBv]; change (j - 1#64).toNat = _
                          exact vkAlg_bv64_sub1_toNat (by omega)
                        have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
                        apply vkAlg_wp_load64 hLdLP'; sym => fsteps_nogrp; ftactic =>
                        rw [hJBv]; apply vkAlg_wp_store64 okL; sym => fsteps_nogrp; ftactic =>
                        rw [hAdd1]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI4]; apply vkAlg_wp_store64 ot0
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot1
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot2
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot3
                        sym => fsteps_nogrp; ftactic =>
                        floop_inv
                          (inv := fun (i, ()) mlI =>
                            i.toNat ≤ lenU ∧
                            ∃ (stI : VkAlgArenaState) (gI : List VkAlgNumModel),
                              stI.Wf ∧ st'.Extends stI ∧ gI.length = vkAlgMaxBivLen * outSu ∧
                              VkAlgNumInArena stI ⟨st'.len, 1, 0, 0⟩ ∧
                              VkAlgPoly2GridInArena stI lenU (j.toNat - 1) outSu gI ∧
                              (∀ k (hk : k < i.toNat)
                                (hIdx : (j.toNat - 1) * outSu + k < gI.length),
                                VkAlgNumInArena stI (gI[(j.toNat - 1) * outSu + k]'hIdx)) ∧
                              (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stI ⋆
                               VkAlgWordSlots tmpPtr 16 ⋆
                               VkAlgNumAt (tmpPtr + 128#64) ⟨st'.len, 1, 0, 0⟩ ⋆
                               VkAlgNumSlot (tmpPtr + 160#64) ⋆ VkAlgNumSlot (tmpPtr + 192#64) ⋆
                               VkAlgNumSlot (tmpPtr + 224#64) ⋆
                               VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                               array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
                               VkAlgNumArrayAt outCPtr gI ⋆ Eq mR) mlI)
                          (μ := fun (i, ()) => lenU - i.toNat)
                        · fjump
                          exact ⟨Nat.zero_le _, _, g, hWf1, hExt1, hGLen', hInV1,
                            vkAlgPoly2GridInArena_extends hWf' hWf1 hExt1 hGIn',
                            fun _ hk => by
                              rw [show (0 : BitVec 64).toNat = 0 from rfl] at hk; omega,
                            fperm% hm1Hide.val⟩
                        · rename_i mlI ihI hILe stI gI hWfI hExtI hGLenI hInVI hGInI hRowI hmI
                          have hExt0I := vkAlgArenaExtends_trans hExt' hExtI
                          have hFRoI := vkAlgPoly2RoAt_lift (fperm% hmI : (_ ⋆ Eq mR) mlI) hFRoR
                          rcases hFRoI with ⟨cPtrI, _, _, _, _, hLdFCI, hLdLuI, _, hLdSuI, _⟩
                          have hLdOCI : loadVal mlI i64 outPtr = some outCPtr := by
                            simpa using loadVal_array64 (i := 0) (by simp)
                              (fperm% hmI : (array64 outPtr _ ⋆ _) mlI)
                          have hLdOSuI : loadVal mlI i64 (outPtr + 24#64) =
                              some (BitVec.ofNat 64 outSu) := by
                            simpa using loadVal_array64 (i := 3) (by simp)
                              (fperm% hmI : (array64 outPtr _ ⋆ _) mlI)
                          have hmIHide : VkAlgHide _ := ⟨hmI⟩; clear hmI
                          apply vkAlg_wp_load64 hLdLuI; sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hILt : i.toNat < lenU := by omega
                              have hI1Nat : (i + 1).toNat = i.toNat + 1 := by
                                change (i + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
                              have hSrcIdx : j.toNat * strideU + i.toNat < grid.length := by
                                have h1 : (j.toNat + 1) * strideU ≤ lenV * strideU :=
                                  Nat.mul_le_mul_right strideU (by omega)
                                rw [Nat.add_mul, Nat.one_mul] at h1; omega
                              have hDstIdx : (j.toNat - 1) * outSu + i.toNat < gI.length := by
                                have h1 : j.toNat * outSu ≤ vkAlgMaxBivLen * outSu :=
                                  Nat.mul_le_mul_right outSu (by omega)
                                have h2 : (j.toNat - 1) * outSu + outSu = j.toNat * outSu := by
                                  rw [← Nat.succ_mul, show (j.toNat - 1).succ = j.toNat by omega]
                                omega
                              have hSrcNat : (BitVec.ofNat 64 j.toNat *
                                  BitVec.ofNat 64 strideU + i).toNat =
                                  j.toNat * strideU + i.toNat := by
                                rw [← hJBv]; exact vk_biv_idx_toNat (by omega) (by omega) (by omega)
                              have hDstNat : ((BitVec.ofNat 64 j.toNat - 1) *
                                  BitVec.ofNat 64 outSu + i).toNat =
                                  (j.toNat - 1) * outSu + i.toNat := by
                                have h1 := vk_biv_idx_toNat (j := BitVec.ofNat 64 j.toNat - 1)
                                  (i := i) (su := outSu) (by rw [hJm1Nat]; omega)
                                  (by omega) (by omega)
                                rwa [hJm1Nat] at h1
                              apply vkAlg_wp_load64 hLdFCI; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdSuI; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdOCI; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdOSuI; sym => fsteps_nogrp; ftactic =>
                              have hSp := vkAlgNumArrayAt_split_elem hDstIdx
                                (fperm% hmIHide.val : (VkAlgNumArrayAt outCPtr gI ⋆ _) mlI)
                              have hSl := vkAlgNumAt_to_slot_sep (fperm% hSp :
                                (VkAlgNumAt (outCPtr + BitVec.ofNat 64
                                  (32 * ((j.toNat - 1) * outSu + i.toNat))) _ ⋆ _) mlI)
                              have hInSrc := (vkAlgNumInArena_extends hWf hWfI hExt0I
                                (hGridIn j.toNat i.toNat hJLt hILt hSrcIdx)).1
                              (try dsimp only)
                              rw [hI4, vkAlg_bv64_mul32 (base := outCPtr), hDstNat]
                              apply vk_call_bi_mul_chk (hMul := hMul) (hInA := hInSrc)
                                (hInB := hInVI)
                              · exact fperm% hSl
                              · intro mF hmF
                                exact ⟨by rw [vkAlg_bv64_mul32, hSrcNat]
                                          exact vk_poly2Ro_elem_at hSrcIdx hFRoR
                                            (fperm% hmIHide.val) hLdFCI (fperm% hmF),
                                       vkAlgNumAt_to_ro (fperm% hmF :
                                         (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) mF)⟩
                              · intro st2 m2 hWf2 hExt2 hm2
                                have s4 := vkAlgNumAt_to_slot_sep
                                  (fperm% hm2 : (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) m2)
                                exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2
                                  (vkAlgArenaExtends_trans hExt0I hExt2)
                                  (fun h => absurd h (by decide))
                                  (fun _ => vk_poly2_err_from_split hRm hOutSuLe hGLenI hDstIdx
                                    (fperm% s4))
                              · intro st2 res m2 hWf2 hExt2 hInRes hm2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hI1Nat]; omega
                                  · ftactic =>
                                    have hJ := vkAlgNumArrayAt_join_elem hDstIdx res (fperm% hm2)
                                    have hGIn2 := vkAlgPoly2GridInArena_extends hWfI hWf2 hExt2
                                      hGInI
                                    refine ⟨by rw [hI1Nat]; omega, st2,
                                      gI.set ((j.toNat - 1) * outSu + i.toNat) res, hWf2,
                                      vkAlgArenaExtends_trans hExtI hExt2,
                                      by rw [List.length_set, hGLenI],
                                      (vkAlgNumInArena_extends hWfI hWf2 hExt2 hInVI).1,
                                      ?_, ?_, fperm% hJ⟩
                                    · intro jr ir hjr hir hIdx
                                      have hNe : jr * outSu + ir ≠
                                          (j.toNat - 1) * outSu + i.toNat := by
                                        have h1 : (jr + 1) * outSu ≤ (j.toNat - 1) * outSu :=
                                          Nat.mul_le_mul_right outSu (by omega)
                                        rw [Nat.add_mul, Nat.one_mul] at h1; omega
                                      rw [List.getElem_set_ne (Ne.symm hNe)]
                                      exact hGIn2 jr ir hjr hir
                                        (by rw [List.length_set] at hIdx; exact hIdx)
                                    · intro k hk hIdx
                                      rw [hI1Nat] at hk
                                      by_cases hke : k = i.toNat
                                      · subst hke; rw [List.getElem_set_self]; exact hInRes
                                      · rw [List.getElem_set_ne (by omega)]
                                        exact (vkAlgNumInArena_extends hWfI hWf2 hExt2
                                          (hRowI k (by omega)
                                            (by rw [List.length_set] at hIdx; exact hIdx))).1
                            · ftactic => rw [hJ1Nat]; omega
                            · ftactic =>
                              have hIEq : i.toNat = lenU := by omega
                              have s4 := vkAlgNumAt_to_slot_sep (fperm% hmIHide.val :
                                (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) mlI)
                              refine ⟨by rw [hJ1Nat]; omega, by rw [hJ1Nat]; omega,
                                stI, gI, hWfI, hExt0I, hGLenI, ?_, fperm% s4⟩
                              intro jr ir hjr hir hIdx
                              rw [hJ1Nat] at hjr
                              by_cases hjEq : jr = j.toNat - 1
                              · subst hjEq; exact hRowI ir (by omega) hIdx
                              · exact hGInI jr ir (by omega) hir hIdx
                  · ftactic =>
                    have hJEq : j.toNat = lenV := by omega
                    have hGInFull : VkAlgPoly2GridInArena st' lenU (lenV - 1) outSu g := by
                      rwa [← hJEq]
                    have hLdOC' : loadVal ml i64 outPtr = some outCPtr := by
                      simpa using loadVal_array64 (i := 0) (by simp)
                        (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                    have hLdOSu' : loadVal ml i64 (outPtr + 24#64) =
                        some (BitVec.ofNat 64 outSu) := by
                      simpa using loadVal_array64 (i := 3) (by simp)
                        (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                    floop_inv
                      (inv := fun (js, mu, mv, ()) mlS =>
                        ml = mlS ∧ js.toNat ≤ lenV - 1 ∧ mu.toNat ≤ lenU ∧ mv.toNat ≤ lenV - 1)
                      (μ := fun (js, _, _, ()) => (lenV - 1) - js.toNat)
                    · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
                    · rename_i ihS hJsLe hMuLe hMvLe
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hJsLt : js.toNat < lenV - 1 := by
                            rw [show (BitVec.ofNat 64 lenV - 1).toNat = lenV - 1 from hNvNat] at *
                            omega
                          have hJs1 : (js + 1).toNat = js.toNat + 1 := by
                            change (js + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
                          floop_inv
                            (inv := fun (muI, mvI, is_, ()) mlSI =>
                              ml = mlSI ∧ is_.toNat ≤ lenU ∧
                              muI.toNat ≤ lenU ∧ mvI.toNat ≤ lenV - 1)
                            (μ := fun (_, _, is_, ()) => lenU - is_.toNat)
                          · fjump; exact ⟨rfl, Nat.zero_le _, hMuLe, hMvLe⟩
                          · rename_i ihSI hIsLe hMuILe hMvILe
                            apply vkAlg_wp_load64 hLdLuL; sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hIsLt : is_.toNat < lenU := by omega
                                have hIs1 : (is_ + 1).toNat = is_.toNat + 1 := by
                                  change (is_ + 1#64).toNat = _
                                  exact vkAlg_bv64_add1_toNat (by omega)
                                apply vk_deriv_scan_step hGLen' hOutSuLe hLuLeOSu (by omega)
                                  hJsLt hIsLt hMuILe hMvILe hLdOC' hLdOSu'
                                  (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr g ⋆ _) ml)
                                intro mu' mv' h1 h2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hIs1]; omega
                                  · ftactic => exact ⟨rfl, by rw [hIs1]; omega, h1, h2⟩
                              · ftactic => rw [hJs1]; omega
                              · ftactic => exact ⟨rfl, by rw [hJs1]; omega, hMuILe, hMvILe⟩
                        · ftactic =>
                          have hMuBv : mu = BitVec.ofNat 64 mu.toNat :=
                            BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                          have hMvBv : mv = BitVec.ofNat 64 mv.toNat :=
                            BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                          obtain ⟨o1, o2, hmP⟩ := vk_poly2_buf_pack (st := st')
                            (maxU := mu.toNat) (maxV := mv.toNat) (by omega) hOutSuLe (by omega)
                            hGLen' (fun jr ir hjr hir hIdx =>
                              hGInFull jr ir (by omega) (by omega) hIdx) (fperm% hmLHide.val)
                          rw [hMuBv]; apply vkAlg_wp_store64 o1; sym => fsteps_nogrp; ftactic =>
                          rw [hMvBv]; apply vkAlg_wp_store64 o2
                          have h12 := vkAlg_prefix12_close_limbs (fperm% hmP)
                          exact hQ 1#64 st' _ vkAlg_statusOk_1 hWf' hExt'
                            (fun _ => ⟨mu.toNat, mv.toNat, fperm% (vkAlg_sep_eq_to_pred hRm
                              (fperm% h12 : (_ ⋆ Eq mR) _))⟩)
                            (fun h => absurd rfl h)

public theorem brep_vkalg_poly2_deriv_uv_wp (Γ : Env)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec) :
    ∀ xs m Q X, brepVkAlgPoly2DerivUvSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_deriv_uv.body xs m Q X := by
  rintro ⟨arenaPtr, fPtr, axisBv, outPtr, ⟨⟩⟩ m Q X hSpec
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hFP, hOP, limbsPtr, tmpPtr, outCPtr, st, lenU, lenV,
      strideU, outSu, grid, R, hGridIn, hm0, hRoR, hQ⟩
  · dsimp [brep_vkalg_poly2_deriv_uv]; unfold Func.wp brep_vkalg_poly2_deriv_uv_body
    sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · by_cases hA0 : axisBv = 0#64
    · subst hA0; exact vk_deriv_axis0_wp Γ hMul hAP hFP hOP hGridIn hm0 hRoR hQ
    · by_cases hA1 : axisBv = 1#64
      · subst hA1; exact vk_deriv_axis1_wp Γ hMul hAP hFP hOP hGridIn hm0 hRoR hQ
      · have hAGt1 : (1 : BitVec 64).toNat < axisBv.toNat := by
          have h0 : axisBv.toNat ≠ 0 := fun h => hA0 (BitVec.eq_of_toNat_eq h)
          have h1 : axisBv.toNat ≠ 1 := fun h => hA1 (BitVec.eq_of_toNat_eq h)
          have h1v : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hWf := (vkAlgArenaLimbsAt_open (fperm% (vkAlg_prefix12_open_limbs
          (fperm% hm0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)) :
          (VkAlgArenaLimbsAt _ _ _ _ ⋆ _) m)).1
        dsimp [brep_vkalg_poly2_deriv_uv]; unfold Func.wp brep_vkalg_poly2_deriv_uv_body
        sym => fsteps_nogrp; ftactic =>
        exact hQ 3#64 st m vkAlg_statusOk_3 hWf (vkAlgArenaExtends_refl st)
          (fun h => absurd h (by decide)) (fun _ => hm0)

/-! ## 4. Function 19: `brep_vkalg_poly2_eval_u_rat_wp` -/

private theorem vk_eval_u_close_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap : Nat} {stE : VkAlgArenaState} {done : List VkAlgNumModel}
    {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR)
    (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hDoneLe : done.length ≤ outCap)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
        (4 * (outCap - done.length)) ⋆ Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) mE := by
  have h12 := vkAlg_prefix12_close_limbs (fperm% hm)
  have hSlot := vkAlgPoly1BufSlot_repack hOutCapLe hDoneLe
    (fperm% h12 : (array64 outPtr _ ⋆ VkAlgNumArrayAt outCPtr done ⋆ VkAlgWordSlots _ _ ⋆ _) mE)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hSlot : (_ ⋆ Eq mR) mE))

private theorem vk_eval_u_err45 {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap : Nat} {stE : VkAlgArenaState} {n4 n5 : VkAlgNumModel}
    {done : List VkAlgNumModel} {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR)
    (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hDoneLe : done.length ≤ outCap)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumAt (tmpPtr + 128#64) n4 ⋆ VkAlgNumAt (tmpPtr + 160#64) n5 ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
        (4 * (outCap - done.length)) ⋆ Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) mE := by
  have s4 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 128#64) n4 ⋆ _) mE)
  have s5 := vkAlgNumAt_to_slot_sep (fperm% s4 : (VkAlgNumAt (tmpPtr + 160#64) n5 ⋆ _) mE)
  exact vk_eval_u_close_err hRm hOutCapLe hDoneLe (fperm% s5)

private theorem vk_eval_u_err456 {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap : Nat} {stE : VkAlgArenaState} {n4 n5 n6 : VkAlgNumModel}
    {done : List VkAlgNumModel} {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR)
    (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hDoneLe : done.length ≤ outCap)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumAt (tmpPtr + 128#64) n4 ⋆ VkAlgNumAt (tmpPtr + 160#64) n5 ⋆
      VkAlgNumAt (tmpPtr + 192#64) n6 ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
        (4 * (outCap - done.length)) ⋆ Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) mE := by
  have s6 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 192#64) n6 ⋆ _) mE)
  exact vk_eval_u_err45 hRm hOutCapLe hDoneLe (fperm% s6)

private theorem vk_eval_u_err567 {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap : Nat} {stE : VkAlgArenaState} {n5 n6 n7 : VkAlgNumModel}
    {done : List VkAlgNumModel} {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR)
    (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hDoneLe : done.length ≤ outCap)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumAt (tmpPtr + 160#64) n5 ⋆
      VkAlgNumAt (tmpPtr + 192#64) n6 ⋆ VkAlgNumAt (tmpPtr + 224#64) n7 ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
        (4 * (outCap - done.length)) ⋆ Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) mE := by
  have s5 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 160#64) n5 ⋆ _) mE)
  have s6 := vkAlgNumAt_to_slot_sep (fperm% s5 : (VkAlgNumAt (tmpPtr + 192#64) n6 ⋆ _) mE)
  have s7 := vkAlgNumAt_to_slot_sep (fperm% s6 : (VkAlgNumAt (tmpPtr + 224#64) n7 ⋆ _) mE)
  exact vk_eval_u_close_err hRm hOutCapLe hDoneLe (fperm% s7)

private theorem vk_eval_u_store1_t5 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      VkAlgNumSlot (tmpPtr + 160#64) ⋆ F) m) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩
    let q1 : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) 1#64
    let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st.len + 1))
    let m3 := storeMem m2 i64 (tmpPtr + 160#64) (BitVec.ofNat 64 st.len)
    let m4 := storeMem m3 i64 (tmpPtr + 160#64 + 8#64) 1#64
    let m5 := storeMem m4 i64 (tmpPtr + 160#64 + 16#64) 0#64
    let m6 := storeMem m5 i64 (tmpPtr + 160#64 + 24#64) 0#64
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 q1 ∧
    BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧ storeOk m2 i64 (tmpPtr + 160#64) ∧
    storeOk m3 i64 (tmpPtr + 160#64 + 8#64) ∧ storeOk m4 i64 (tmpPtr + 160#64 + 16#64) ∧
    storeOk m5 i64 (tmpPtr + 160#64 + 24#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
     VkAlgNumAt (tmpPtr + 160#64) q1 ⋆ F) m6 := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  obtain ⟨hWf1, hExt1, hInQ1, hAdd1, okL, okLen, hm2⟩ :=
    vkAlg_arena_store1_steps (v := 1) hWf hFit (by decide) (by decide)
      (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨oq0, oq1, oq2, oq3, hm6⟩ := vkAlgNumSlot_store ⟨st.len, 1, 0, 0⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (fperm% hm2 : (VkAlgNumSlot (tmpPtr + 160#64) ⋆ _) _)
  exact ⟨hWf1, hExt1, hInQ1, hAdd1, okL, okLen, oq0, oq1, oq2, oq3, fperm% hm6⟩

private theorem vk_eval_u_open0 {arenaPtr limbsPtr tmpPtr fPtr uPtr outPtr outCPtr : BitVec 64}
    {st : VkAlgArenaState} {lenU lenV strideU outCap : Nat} {grid : List VkAlgNumModel}
    {uq : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR ∧ VkAlgRatRoAt uPtr uq mR) :
    ∃ (mR : Mem 64) (oldOutLen outPad : BitVec 64),
      R mR ∧ st.Wf ∧ outCap ≤ vkAlgMaxPoly1Len ∧
      VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR ∧ VkAlgRatRoAt uPtr uq mR ∧
      VkAlgPoly2RoAt fPtr lenU lenV strideU grid m ∧ VkAlgRatRoAt uPtr uq m ∧
      loadVal m i64 (arenaPtr + 24#64) = some tmpPtr ∧
      loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
       array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
       VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 16 ⋆
       VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
       VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
       VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
       array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
       VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m := by
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hFRoR, hURoR⟩ := hRoR mR hRm
  have hFRo := vkAlgPoly2RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hFRoR
  have hURo := vkAlgRatRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hURoR
  obtain ⟨mB, mRestB, huB, hdjB, ⟨hOutCapLe, oldOutLen, outPad, hOutSep⟩, hRestB⟩ := sep_iff.mp
    (fperm% hmEq0 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m)
  have hmOpen0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutSep, hRestB⟩)
  have hP40 := vkAlg_prefix12_open_limbs (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨_, _, _, hLdTmp⟩ := vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hLdOCap : loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) := by
    simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmOpen0 : (array64 outPtr _ ⋆ _) m)
  exact ⟨mR, oldOutLen, outPad, hRm, hWf, hOutCapLe, hFRoR, hURoR, hFRo, hURo, hLdTmp, hLdOCap,
    hmOpen0, fperm% hP40⟩

private theorem vk_eval_u_trim_pack {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap l : Nat} {st' : VkAlgArenaState} {done : List VkAlgNumModel}
    {R : Mem 64 → Prop} {mR ml : Mem 64} (hRm : R mR)
    (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hLLe : l ≤ done.length)
    (hDoneLe : done.length ≤ outCap)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n)
    (hTop : (hp : 0 < l) → 0 < (done[l - 1]'(by omega)).len)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
        (4 * (outCap - done.length)) ⋆ Eq mR) ml) :
    storeOk ml i64 (outPtr + 8#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
     VkAlgPoly1BufAt outPtr outCPtr outCap st' (done.take l) ⋆ R)
      (storeMem ml i64 (outPtr + 8#64) (BitVec.ofNat 64 l)) := by
  obtain ⟨okLen, hmLen⟩ := store_array64 (BitVec.ofNat 64 l) (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) ml)
  simp only [List.set_cons_succ, List.set_cons_zero] at okLen hmLen
  have h12 := vkAlg_prefix12_close_limbs (fperm% hmLen)
  have hPack := vkAlgPoly1BufSlot_pack (st := st') (xs := done) (dlen := l) hOutCapLe hLLe hDoneLe
    (fun n hn => hDoneIn n (List.mem_of_mem_take hn))
    (fun hp => by simpa [List.getElem_take] using hTop hp) (fperm% h12)
  exact ⟨okLen, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hPack : (_ ⋆ Eq mR) _))⟩

private theorem vk_eval_u_snoc_finish {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap : Nat} {st' stA : VkAlgArenaState} {acc : VkAlgNumModel}
    {done : List VkAlgNumModel} {mR m2 : Mem 64}
    (hWf' : st'.Wf) (hWfA : stA.Wf) (hExtA : st'.Extends stA)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n) (hInAcc : VkAlgNumInArena stA acc)
    (hm2 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stA ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumAt (tmpPtr + 128#64) acc ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * done.length)) { acc with pad := 0 } ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (done.length + 1)))
        (4 * (outCap - (done.length + 1))) ⋆ Eq mR) m2) :
    (∀ n ∈ done ++ [{ acc with pad := 0 }], VkAlgNumInArena stA n) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stA ⋆ VkAlgWordSlots tmpPtr 16 ⋆
     VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
     VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
     VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
     array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
     VkAlgNumArrayAt outCPtr (done ++ [{ acc with pad := 0 }]) ⋆
     VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (done ++ [{ acc with pad := 0 }]).length))
       (4 * (outCap - (done ++ [{ acc with pad := 0 }]).length)) ⋆ Eq mR) m2 := by
  have s4 := vkAlgNumAt_to_slot_sep (fperm% hm2 : (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) m2)
  have hSnoc := vkAlgNumArrayAt_snoc (xs := done) (x := { acc with pad := 0 })
    (fperm% s4 : (VkAlgNumArrayAt outCPtr done ⋆
      VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * done.length)) { acc with pad := 0 } ⋆ _) m2)
  obtain ⟨hDoneInA, _⟩ := vkAlgListNumInArena_extends hWf' hWfA hExtA hDoneIn
  refine ⟨fun n hn => ?_, by rw [List.length_append, List.length_singleton]; exact fperm% hSnoc⟩
  simp only [List.mem_append, List.mem_singleton] at hn
  rcases hn with hn | rfl
  · exact hDoneInA n hn
  · exact vkAlgNumInArena_zeroPad hInAcc

private theorem vk_eval_u_row_last {j : BitVec 64} {lenU lenV strideU gLen : Nat}
    (hLuPos : 0 < lenU) (hLuLe : lenU ≤ strideU) (hSuLe : strideU ≤ 13)
    (hLvLe : lenV ≤ 13) (hGLen : gLen = lenV * strideU) (hJLt : j.toNat < lenV) :
    j.toNat * strideU + strideU ≤ gLen ∧
    j.toNat * strideU + (lenU - 1) < gLen ∧
    (j * BitVec.ofNat 64 strideU + BitVec.ofNat 64 lenU - 1).toNat =
      j.toNat * strideU + (lenU - 1) ∧
    (j + 1).toNat = j.toNat + 1 := by
  have hRowEnd : j.toNat * strideU + strideU ≤ gLen := by
    have h1 : (j.toNat + 1) * strideU ≤ lenV * strideU := Nat.mul_le_mul_right strideU (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hLu64 := vkAlg_bv64_ofNat_toNat (n := lenU) (by omega)
  have hSum := vk_biv_idx_toNat (j := j) (i := BitVec.ofNat 64 lenU) (su := strideU)
    (by omega) (by omega) (by rw [hLu64]; omega)
  rw [hLu64] at hSum
  refine ⟨hRowEnd, by omega, ?_,
    (by change (j + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega))⟩
  change (j * BitVec.ofNat 64 strideU + BitVec.ofNat 64 lenU - 1#64).toNat = _
  rw [vkAlg_bv64_sub1_toNat (by rw [hSum]; omega), hSum]; omega

private theorem vk_eval_u_split_out {outCPtr : BitVec 64} {outCap k : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hk : k < outCap)
    (hm : (VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * k)) (4 * (outCap - k)) ⋆ F) m) :
    (VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * k)) ⋆
     VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (k + 1)))
       (4 * (outCap - (k + 1))) ⋆ F) m := by
  have hSp := vkAlgWordSlots_split_sep (n := 4 * (outCap - k)) 4 (by omega) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * k + 8 * 4 = 32 * (k + 1) by omega,
    show 4 * (outCap - k) - 4 = 4 * (outCap - (k + 1)) by omega] at hSp
  unfold VkAlgNumSlot; exact fperm% hSp

public theorem brep_vkalg_poly2_eval_u_rat_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec) :
    ∀ xs m Q X, brepVkAlgPoly2EvalURatSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_eval_u_rat.body xs m Q X := by
  dsimp [brep_vkalg_poly2_eval_u_rat]
  rintro ⟨arenaPtr, fPtr, uPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_eval_u_rat_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hFP, hUP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, st,
      lenU, lenV, strideU, outCap, grid, uq, R, hGridIn, hInUN, hInUD, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mR, oldOutLen, outPad, hRm, hWf, hOutCapLe, hFRoR, hURoR, hFRo, hURo, hLdTmp,
      hLdOCap, hmOpen0, hP40⟩ := vk_eval_u_open0 hm0 hRoR
    rcases hFRo with ⟨cPtr, hLuLeSu, hSuLeBiv, hLvLeBiv, hGLen, hLdFC, hLdLu, hLdLv, hLdSu, _⟩
    have hMaxB : vkAlgMaxBivLen = 13 := rfl; have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hLu64 := vkAlg_bv64_ofNat_toNat (n := lenU) (by omega)
    have hLv64 := vkAlg_bv64_ofNat_toNat (n := lenV) (by omega)
    have hSu64 := vkAlg_bv64_ofNat_toNat (n := strideU) (by omega)
    have hOCap64 := vkAlg_bv64_ofNat_toNat (n := outCap) (by omega)
    have hRet3 : Q (3#64, ()) m := hQ 3#64 st m vkAlg_statusOk_3 hWf (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm0)
    have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm0)
    have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
    have hI5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
    have hI6 := vkAlg_bv64_idx32_k (k := 6#64) (c := 192#64)
    have hI7 := vkAlg_bv64_idx32_k (k := 7#64) (c := 224#64)
    have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩; have hP40Hide : VkAlgHide _ := ⟨hP40⟩
    clear hm0 hmOpen0 hP40
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64_add hURo.2.2.2.2.2.2.1; sym =>
      fsteps_nogrp
      · ftactic => exact hRet3
      · ftactic =>
        apply vkAlg_wp_load64_add hURo.2.2.2.2.2.2.2.1; sym =>
          fsteps_nogrp
          · ftactic => exact hRet3
          · ftactic =>
            apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := []) (P := fun () mF => mF = m)
            · rintro _Jz ⟨⟩ mF rfl
              sym => fsteps_nogrp; ftactic =>
              obtain ⟨okL0, hmPack⟩ := vk_poly1_nil_pack (st := st) hOutCapLe
                (fperm% hmOpenHide.val)
              apply vkAlg_wp_store64_imm okL0
              exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
                (fun _ => ⟨[], fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmPack : (_ ⋆ Eq mR) _))⟩)
                (fun h => absurd rfl h)
            intro Jz hJz
            sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdLv; sym =>
              fsteps_nogrp
              · ftactic => exact rfl
              · ftactic =>
                apply vkAlg_wp_load64 hLdLu; sym =>
                  fsteps_nogrp
                  · ftactic => exact rfl
                  · ftactic =>
                    have hLvPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenV ≠ 0)
                    have hLuPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenU ≠ 0)
                    apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLdOCap; sym =>
                      fsteps_nogrp
                      · ftactic => exact hRet5
                      · ftactic =>
                        have hLvLeOCap : lenV ≤ outCap := by omega
                        apply vkAlg_wp_load64 hLdTmp
                        floop_inv
                          (inv := fun (j, ()) ml =>
                            j.toNat ≤ lenV ∧
                            ∃ (st' : VkAlgArenaState) (done : List VkAlgNumModel),
                              st'.Wf ∧ st.Extends st' ∧ done.length = j.toNat ∧
                              (∀ n ∈ done, VkAlgNumInArena st' n) ∧
                              (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
                               VkAlgWordSlots tmpPtr 16 ⋆ VkAlgNumSlot (tmpPtr + 128#64) ⋆
                               VkAlgNumSlot (tmpPtr + 160#64) ⋆ VkAlgNumSlot (tmpPtr + 192#64) ⋆
                               VkAlgNumSlot (tmpPtr + 224#64) ⋆
                               VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                               array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
                               VkAlgNumArrayAt outCPtr done ⋆
                               VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
                                 (4 * (outCap - done.length)) ⋆ Eq mR) ml)
                          (μ := fun (j, ()) => lenV - j.toNat)
                        · fjump
                          refine ⟨Nat.zero_le _, st, [], hWf, vkAlgArenaExtends_refl st,
                            rfl, fun _ h => by simp at h, ?_⟩
                          simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero,
                            vkAlgNumArrayAt_nil, BitVec.add_zero]
                          exact fperm% hP40Hide.val
                        · rename_i ml ihJ hJLe st' done hWf' hExt' hDoneLen hDoneIn hmL
                          have hFRoL := vkAlgPoly2RoAt_lift (fperm% hmL : (_ ⋆ Eq mR) ml) hFRoR
                          rcases hFRoL with ⟨cPtrL, _, _, _, _, hLdFCL, hLdLuL, hLdLvL, hLdSuL, _⟩
                          have hLdOCL : loadVal ml i64 outPtr = some outCPtr := by
                            simpa using loadVal_array64 (i := 0) (by simp)
                              (fperm% hmL : (array64 outPtr _ ⋆ _) ml)
                          have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                          apply vkAlg_wp_load64 hLdLvL; sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hJLt : j.toNat < lenV := by omega
                              obtain ⟨hRowEnd, hLastIdx, hLastNat, hJ1Nat⟩ := vk_eval_u_row_last
                                hLuPos hLuLeSu (by omega) (by omega) hGLen hJLt
                              apply vkAlg_wp_load64 hLdSuL; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdFCL; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdLuL; sym => fsteps_nogrp; ftactic =>
                              let cLast := grid[j.toNat * strideU + (lenU - 1)]'hLastIdx
                              let cLast0 : VkAlgNumModel := { cLast with pad := 0 }
                              (try dsimp only); rw [hI4]
                              apply wp_call_of_spec; apply hCopy
                              dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                              refine ⟨cLast, _, fperm% hmLHide.val, fun mF hmF => by
                                rw [vkAlg_bv64_mul32, hLastNat]
                                exact vk_poly2Ro_elem_at hLastIdx hFRoR
                                  (fperm% hmLHide.val) hLdFCL (fperm% hmF), ?_⟩
                              intro m1 hm1
                              have hLast0In : VkAlgNumInArena st' cLast0 :=
                                vkAlgNumInArena_zeroPad (vkAlgNumInArena_extends hWf hWf' hExt'
                                  (hGridIn j.toNat (lenU - 1) hJLt (by omega) hLastIdx)).1
                              have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
                              apply wp_join_group (ts := []) (P := fun () mF =>
                                ∃ (stA : VkAlgArenaState) (acc : VkAlgNumModel),
                                  stA.Wf ∧ st'.Extends stA ∧ VkAlgNumInArena stA acc ∧
                                  (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stA ⋆
                                   VkAlgWordSlots tmpPtr 16 ⋆ VkAlgNumAt (tmpPtr + 128#64) acc ⋆
                                   VkAlgNumSlot (tmpPtr + 160#64) ⋆ VkAlgNumSlot (tmpPtr + 192#64) ⋆
                                   VkAlgNumSlot (tmpPtr + 224#64) ⋆
                                   VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                                   array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap,
                                     outPad] ⋆ VkAlgNumArrayAt outCPtr done ⋆
                                   VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
                                     (4 * (outCap - done.length)) ⋆ Eq mR) mF)
                              · rintro _Ja ⟨⟩ mF ⟨stA, acc, hWfA, hExtA, hInAcc, hmF⟩
                                have hLdOCF : loadVal mF i64 outPtr = some outCPtr := by
                                  simpa using loadVal_array64 (i := 0) (by simp)
                                    (fperm% hmF : (array64 outPtr _ ⋆ _) mF)
                                have hSp := vk_eval_u_split_out (by omega) (fperm% hmF :
                                  (VkAlgWordSlots _ (4 * (outCap - done.length)) ⋆ _) mF)
                                have hSpHide : VkAlgHide _ := ⟨hSp⟩; clear hmF hSp
                                sym => fsteps_nogrp; ftactic =>
                                apply vkAlg_wp_load64 hLdOCF; sym => fsteps_nogrp; ftactic =>
                                (try dsimp only); rw [hI4, vkAlg_bv64_mul32, ← hDoneLen]
                                apply wp_call_of_spec; apply hCopy
                                dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                                refine ⟨acc, _, fperm% hSpHide.val, fun mC hmC =>
                                  vkAlgNumAt_to_ro (fperm% hmC :
                                    (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) mC), ?_⟩
                                intro m2 hm2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hJ1Nat]; omega
                                  · ftactic =>
                                    obtain ⟨hInNext, hmNext⟩ := vk_eval_u_snoc_finish hWf' hWfA
                                      hExtA hDoneIn hInAcc (fperm% hm2)
                                    exact ⟨by rw [hJ1Nat]; omega, stA,
                                      done ++ [{ acc with pad := 0 }], hWfA,
                                      vkAlgArenaExtends_trans hExt' hExtA,
                                      by rw [hJ1Nat]; simp [hDoneLen], hInNext, hmNext⟩
                              intro Ja hJa
                              have hFRo1 := vkAlgPoly2RoAt_lift
                                (fperm% hm1Hide.val : (_ ⋆ Eq mR) m1) hFRoR
                              rcases hFRo1 with ⟨_, _, _, _, _, _, hLdLu1, _, _, _⟩
                              sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdLu1; sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  obtain ⟨_, hmAr1⟩ := vkAlgArenaLimbsAt_open
                                    (fperm% hm1Hide.val :
                                      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ _) m1)
                                  obtain ⟨hLdLP1, hLdLen1, hLdCap1, _⟩ := vkAlg_arena_hdr_loads
                                    (fperm% hmAr1 : (array64 arenaPtr _ ⋆ _) m1)
                                  clear hmAr1
                                  apply vkAlg_wp_load64 hLdLen1; sym => fsteps_nogrp; ftactic =>
                                  apply vkAlg_wp_load64 hLdCap1; sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      have s4 := vkAlgNumAt_to_slot_sep (fperm% hm1Hide.val :
                                        (VkAlgNumAt (tmpPtr + 128#64) cLast0 ⋆ _) m1)
                                      exact hQ 5#64 st' m1 vkAlg_statusOk_5 hWf' hExt'
                                        (fun h => absurd h (by decide))
                                        (fun _ => vk_eval_u_close_err hRm hOutCapLe (by omega)
                                          (fperm% s4))
                                    · ftactic =>
                                      have hFit1 := vkAlg_bv64_fit_of_not_ult hWf' (need := 1)
                                        (by decide) (by assumption)
                                      obtain ⟨hWf1, hExt1, hInQ1, hAdd1, okL, okLen, oq0, oq1, oq2,
                                        oq3, hmQ1⟩ := vk_eval_u_store1_t5 hWf' hFit1
                                          (fperm% hm1Hide.val)
                                      have hFRoQ := vkAlgPoly2RoAt_lift
                                        (fperm% hmQ1 : (_ ⋆ Eq mR) _) hFRoR
                                      rcases hFRoQ with ⟨_, _, _, _, _, _, hLdLuQ, _, _, _⟩
                                      have hmQ1Hide : VkAlgHide _ := ⟨hmQ1⟩; clear hmQ1
                                      apply vkAlg_wp_load64 hLdLP1; sym => fsteps_nogrp; ftactic =>
                                      apply vkAlg_wp_store64_imm okL
                                      sym => fsteps_nogrp; ftactic =>
                                      rw [hAdd1]; apply vkAlg_wp_store64 okLen
                                      sym => fsteps_nogrp; ftactic =>
                                      (try dsimp only); rw [hI5]; apply vkAlg_wp_store64 oq0
                                      sym => fsteps_nogrp; ftactic =>
                                      (try dsimp only); rw [hI5]; apply vkAlg_wp_store64_imm oq1
                                      sym => fsteps_nogrp; ftactic =>
                                      (try dsimp only); rw [hI5]; apply vkAlg_wp_store64_imm oq2
                                      sym => fsteps_nogrp; ftactic =>
                                      (try dsimp only); rw [hI5]; apply vkAlg_wp_store64_imm oq3
                                      sym => fsteps_nogrp; ftactic =>
                                      apply vkAlg_wp_load64 hLdLuQ; sym => fsteps_nogrp; ftactic =>
                                      have hLuM1 : (BitVec.ofNat 64 lenU - 1).toNat = lenU - 1 := by
                                        change (BitVec.ofNat 64 lenU - 1#64).toNat = _
                                        rw [vkAlg_bv64_sub1_toNat (by omega), hLu64]
                                      floop_inv
                                        (inv := fun (k, ()) mlI =>
                                          k.toNat < lenU ∧
                                          ∃ (stI : VkAlgArenaState) (acc qpow : VkAlgNumModel),
                                            stI.Wf ∧ st'.Extends stI ∧
                                            VkAlgNumInArena stI acc ∧ VkAlgNumInArena stI qpow ∧
                                            (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stI ⋆
                                             VkAlgWordSlots tmpPtr 16 ⋆
                                             VkAlgNumAt (tmpPtr + 128#64) acc ⋆
                                             VkAlgNumAt (tmpPtr + 160#64) qpow ⋆
                                             VkAlgNumSlot (tmpPtr + 192#64) ⋆
                                             VkAlgNumSlot (tmpPtr + 224#64) ⋆
                                             VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                                             array64 outPtr [outCPtr, oldOutLen,
                                               BitVec.ofNat 64 outCap, outPad] ⋆
                                             VkAlgNumArrayAt outCPtr done ⋆
                                             VkAlgWordSlots
                                               (outCPtr + BitVec.ofNat 64 (32 * done.length))
                                               (4 * (outCap - done.length)) ⋆ Eq mR) mlI)
                                        (μ := fun (k, ()) => k.toNat)
                                      · fjump
                                        exact ⟨by rw [hLuM1]; omega, _, cLast0,
                                          ⟨st'.len, 1, 0, 0⟩, hWf1, hExt1,
                                          (vkAlgNumInArena_extends hWf' hWf1 hExt1 hLast0In).1,
                                          hInQ1, fperm% hmQ1Hide.val⟩
                                      · rename_i mlI ihI hKLt stI acc qpow hWfI hExtI hInAccI
                                          hInQpI hmI
                                        have hExt0I := vkAlgArenaExtends_trans hExt' hExtI
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                            have hKPos : 0 < k.toNat := by
                                              have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                            have hKm1 : (k - 1).toNat = k.toNat - 1 :=
                                              vkAlg_bv64_sub1_toNat hKPos
                                            have hInUD_I :=
                                              (vkAlgNumInArena_extends hWf hWfI hExt0I hInUD).1
                                            have hInUN_I :=
                                              (vkAlgNumInArena_extends hWf hWfI hExt0I hInUN).1
                                            (try dsimp only); rw [hI5, hI6]
                                            apply vk_call_bi_mul_chk (hMul := hMul)
                                              (hInA := hInQpI) (hInB := hInUD_I)
                                            · exact fperm% hmI
                                            · intro mF hmF
                                              exact ⟨vkAlgNumAt_to_ro (fperm% hmF :
                                                  (VkAlgNumAt (tmpPtr + 160#64) qpow ⋆ _) mF),
                                                vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF)
                                                  hURoR.2⟩
                                            · intro st1 mA hWfA hExtA hmA
                                              exact hQ 5#64 st1 mA vkAlg_statusOk_5 hWfA
                                                (vkAlgArenaExtends_trans hExt0I hExtA)
                                                (fun h => absurd h (by decide))
                                                (fun _ => vk_eval_u_err45 hRm hOutCapLe (by omega)
                                                  (fperm% hmA))
                                            · intro st1 qp1 mA hWfA hExtA hInQp1 hmA
                                              let qp1c : VkAlgNumModel := { qp1 with pad := 0 }
                                              have hInQp1c := vkAlgNumInArena_zeroPad hInQp1
                                              have hmA' := vkAlgNumAt_to_slot_sep (fperm% hmA :
                                                (VkAlgNumAt (tmpPtr + 160#64) qpow ⋆ _) mA)
                                              sym => fsteps_nogrp; ftactic =>
                                              (try dsimp only); rw [hI5, hI6]
                                              apply wp_call_of_spec; apply hCopy
                                              dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                                              refine ⟨qp1, _, fperm% hmA', fun mF hmF =>
                                                vkAlgNumAt_to_ro (fperm% hmF :
                                                  (VkAlgNumAt (tmpPtr + 192#64) qp1 ⋆ _) mF), ?_⟩
                                              intro mB hmB
                                              have hmB' := vkAlgNumAt_to_slot_sep (fperm% hmB :
                                                (VkAlgNumAt (tmpPtr + 192#64) qp1 ⋆ _) mB)
                                              have hInAccA := (vkAlgNumInArena_extends hWfI hWfA
                                                hExtA hInAccI).1
                                              have hInUNA := (vkAlgNumInArena_extends hWfI hWfA
                                                hExtA hInUN_I).1
                                              sym => fsteps_nogrp; ftactic =>
                                              (try dsimp only); rw [hI4, hI6]
                                              apply vk_call_bi_mul_chk (hMul := hMul)
                                                (hInA := hInAccA) (hInB := hInUNA)
                                              · exact fperm% hmB'
                                              · intro mF hmF
                                                exact ⟨vkAlgNumAt_to_ro (fperm% hmF :
                                                    (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) mF),
                                                  vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF)
                                                    hURoR.1⟩
                                              · intro st2 mC hWfB hExtB hmC
                                                exact hQ 5#64 st2 mC vkAlg_statusOk_5 hWfB
                                                  (vkAlgArenaExtends_trans hExt0I
                                                    (vkAlgArenaExtends_trans hExtA hExtB))
                                                  (fun h => absurd h (by decide))
                                                  (fun _ => vk_eval_u_err45 hRm hOutCapLe
                                                    (by omega) (fperm% hmC))
                                              · intro st2 t6 mC hWfB hExtB hInT6 hmC
                                                have hExt0B := vkAlgArenaExtends_trans hExt0I
                                                  (vkAlgArenaExtends_trans hExtA hExtB)
                                                have hIdxK : j.toNat * strideU + (k.toNat - 1) <
                                                    grid.length := by omega
                                                have hSumK : (j * BitVec.ofNat 64 strideU +
                                                    (k - 1)).toNat =
                                                    j.toNat * strideU + (k.toNat - 1) := by
                                                  have h1 := vk_biv_idx_toNat (j := j) (i := k - 1)
                                                    (su := strideU) (by omega) (by omega)
                                                    (by rw [hKm1]; omega)
                                                  rwa [hKm1] at h1
                                                have hInCkB := (vkAlgNumInArena_extends hWf hWfB
                                                  hExt0B (hGridIn j.toNat (k.toNat - 1) hJLt
                                                    (by omega) hIdxK)).1
                                                have hInQpB := (vkAlgNumInArena_extends hWfA hWfB
                                                  hExtB hInQp1c).1
                                                have hFRoC := vkAlgPoly2RoAt_lift
                                                  (fperm% hmC : (_ ⋆ Eq mR) mC) hFRoR
                                                rcases hFRoC with ⟨cPtrC, _, _, _, _, hLdFCC, _,
                                                  _, _, _⟩
                                                apply vkAlg_wp_load64 hLdFCC
                                                sym => fsteps_nogrp; ftactic =>
                                                (try dsimp only); rw [hI5, hI7]
                                                apply vk_call_bi_mul_chk (hMul := hMul)
                                                  (hInA := hInCkB) (hInB := hInQpB)
                                                · exact fperm% hmC
                                                · intro mF hmF
                                                  exact ⟨by rw [vkAlg_bv64_mul32, hSumK]
                                                            exact vk_poly2Ro_elem_at hIdxK hFRoR
                                                              (fperm% hmC) hLdFCC (fperm% hmF),
                                                    vkAlgNumAt_to_ro (fperm% hmF :
                                                      (VkAlgNumAt (tmpPtr + 160#64) qp1c ⋆ _) mF)⟩
                                                · intro st3 mD hWfC hExtC hmD
                                                  exact hQ 5#64 st3 mD vkAlg_statusOk_5 hWfC
                                                    (vkAlgArenaExtends_trans hExt0B hExtC)
                                                    (fun h => absurd h (by decide))
                                                    (fun _ => vk_eval_u_err456 hRm hOutCapLe
                                                      (by omega) (fperm% hmD))
                                                · intro st3 t7 mD hWfC hExtC hInT7 hmD
                                                  have hExt0C :=
                                                    vkAlgArenaExtends_trans hExt0B hExtC
                                                  have hmD' := vkAlgNumAt_to_slot_sep (fperm% hmD :
                                                    (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) mD)
                                                  have hInT6C := (vkAlgNumInArena_extends hWfB hWfC
                                                    hExtC hInT6).1
                                                  sym => fsteps_nogrp; ftactic =>
                                                  (try dsimp only); rw [hI4, hI6, hI7]
                                                  apply vk_call_bi_add_chk (hAdd := hAdd)
                                                    (hInA := hInT6C) (hInB := hInT7)
                                                  · exact fperm% hmD'
                                                  · intro mF hmF
                                                    exact ⟨vkAlgNumAt_to_ro (fperm% hmF :
                                                        (VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ _) mF),
                                                      vkAlgNumAt_to_ro (fperm% hmF :
                                                        (VkAlgNumAt (tmpPtr + 224#64) t7 ⋆ _) mF)⟩
                                                  · intro st4 mE hWfD hExtD hmE
                                                    exact hQ 5#64 st4 mE vkAlg_statusOk_5 hWfD
                                                      (vkAlgArenaExtends_trans hExt0C hExtD)
                                                      (fun h => absurd h (by decide))
                                                      (fun _ => vk_eval_u_err567 hRm hOutCapLe
                                                        (by omega) (fperm% hmE))
                                                  · intro st4 acc4 mE hWfD hExtD hInAcc4 hmE
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => rw [hKm1]; omega
                                                      · ftactic =>
                                                        have s6 := vkAlgNumAt_to_slot_sep
                                                          (fperm% hmE :
                                                            (VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ _)
                                                              mE)
                                                        have s7 := vkAlgNumAt_to_slot_sep
                                                          (fperm% s6 :
                                                            (VkAlgNumAt (tmpPtr + 224#64) t7 ⋆ _)
                                                              mE)
                                                        have hInQpD := (vkAlgNumInArena_extends
                                                          hWfB hWfD (vkAlgArenaExtends_trans hExtC
                                                            hExtD) hInQpB).1
                                                        exact ⟨by rw [hKm1]; omega, st4, acc4, qp1c,
                                                          hWfD, vkAlgArenaExtends_trans hExtI
                                                            (vkAlgArenaExtends_trans hExtA
                                                              (vkAlgArenaExtends_trans hExtB
                                                                (vkAlgArenaExtends_trans hExtC
                                                                  hExtD))),
                                                          hInAcc4, hInQpD, fperm% s7⟩
                                          · ftactic =>
                                            have s5 := vkAlgNumAt_to_slot_sep (fperm% hmI :
                                              (VkAlgNumAt (tmpPtr + 160#64) qpow ⋆ _) mlI)
                                            exact ⟨stI, acc, hWfI, hExtI, hInAccI, fperm% s5⟩
                                · ftactic =>
                                  exact ⟨st', cLast0, hWf', vkAlgArenaExtends_refl st', hLast0In,
                                    fperm% hm1Hide.val⟩
                            · ftactic =>
                              have hDoneFull : done.length = lenV := by omega
                              apply vkAlg_wp_load64 hLdLvL
                              floop_inv
                                (inv := fun (l, ()) mlT => ml = mlT ∧ l.toNat ≤ done.length)
                                (μ := fun (l, ()) => l.toNat)
                              · fjump; exact ⟨rfl, by rw [hLv64]; omega⟩
                              · rename_i ihT hLLe
                                apply wp_join_group (ts := []) (P := fun () mF =>
                                  ml = mF ∧ (0 < l.toNat → 0 < (done[l.toNat - 1]'(by omega)).len))
                                · rintro _Jt ⟨⟩ mF ⟨rfl, hTop⟩
                                  sym => fsteps_nogrp; ftactic =>
                                    have hLBv : l = BitVec.ofNat 64 l.toNat :=
                                      BitVec.eq_of_toNat_eq
                                        (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                                    obtain ⟨okLen, hmFin⟩ := vk_eval_u_trim_pack hRm hOutCapLe hLLe
                                      (by omega) hDoneIn hTop (fperm% hmLHide.val)
                                    rw [hLBv]; apply vkAlg_wp_store64 okLen
                                    exact hQ 1#64 st' _ vkAlg_statusOk_1 hWf' hExt'
                                      (fun _ => ⟨done.take l.toNat, hmFin⟩) (fun h => absurd rfl h)
                                intro Jt hJt
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have hLPos : 0 < l.toNat := by
                                      have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                    have hLm1 : (l - 1).toNat = l.toNat - 1 := by
                                      change (l - 1#64).toNat = _; exact vkAlg_bv64_sub1_toNat hLPos
                                    have hDoneRo := vkAlgNumArrayAt_to_ro (by omega)
                                      (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr done ⋆ _) ml)
                                    have hElRo := hDoneRo.2 (l.toNat - 1) (by omega)
                                    have hLdElLen : loadVal ml i64
                                        (outCPtr + (l - 1) * (32 : BitVec 64) + 8#64) =
                                        some (BitVec.ofNat 64
                                          (done[l.toNat - 1]'(by omega)).len) := by
                                      rw [vkAlg_bv64_mul32, hLm1]; exact hElRo.2.2.2.2.2.1
                                    apply vkAlg_wp_load64 hLdOCL; sym => fsteps_nogrp; ftactic =>
                                    apply vkAlg_wp_load64 hLdElLen; sym =>
                                      fsteps_nogrp
                                      · ftactic => rw [hLm1]; omega
                                      · ftactic => exact ⟨rfl, by rw [hLm1]; omega⟩
                                      · ftactic => exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos
                                          (by assumption : BitVec.ofNat 64 _ ≠ 0)⟩
                                  · ftactic =>
                                    have hL0 : l.toNat = 0 := by
                                      have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                    exact ⟨rfl, fun hp => by omega⟩

#assert_std3 brep_vkalg_poly2_lc_v_wp
#assert_std3 brep_vkalg_poly2_deriv_uv_wp
#assert_std3 brep_vkalg_poly2_eval_u_rat_wp

end LeanQbe.T.Examples.BRep.Proofs
