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
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivVsfCoreHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMathBase
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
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
# Bivariate `v`-Squarefree Core Helpers WPs
  (`BRep/Proofs/VKernelAlgBivVsfCoreWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_poly2_vsf_interp_wp` (Newton-interpolate sampled `v`-slices into `scr->bivs[1]`)
2. `brep_vkalg_poly2_vsf_ucontent_wp` (strip `u`-content from `scr->bivs[1]` into `out_sf`)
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

/-! ## 2. `brep_vkalg_poly2_vsf_interp_wp` -/

private theorem vk_vc_interp_fill_row_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {hPtr pvPtr hCPtr : BitVec 64} {jBv z0Bv : BitVec 64} {dMax z0 : Nat}
    {st : VkAlgArenaState} {hGrid pvCs : List VkAlgNumModel} {pvPad : Nat}
    {F : Mem 64 → Prop} {mP m0 : Mem 64} {kExit : Expr Val Cont [i64]} {hc1 hc2 : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hDMax : dMax ≤ 13) (hJLt : jBv.toNat < dMax) (hGLen : hGrid.length = dMax * 13)
    (hZ0Eq : z0Bv = BitVec.ofNat 64 z0) (hZ0Le : z0 ≤ st.len)
    (hPvIn : ∀ x ∈ pvCs, VkAlgNumInArena st x)
    (hPvRo : VkAlgPoly1RoAt pvPtr ⟨pvCs, 33, pvPad⟩ mP)
    (hPrev : ∀ jj kk, jj < jBv.toNat → kk < 13 → ∀ h : jj * 13 + kk < hGrid.length,
      VkAlgNumInArena st (hGrid[jj * 13 + kk]'h))
    (hHdrRo : ∀ mF, F mF → loadVal mF i64 hPtr = some hCPtr)
    (hm0 : (VkAlgNumArrayAt hCPtr hGrid ⋆ Eq mP ⋆ F) m0)
    (hAfter : ∀ (hGrid' : List VkAlgNumModel) (m' : Mem 64),
      hGrid'.length = dMax * 13 →
      (∀ jj kk, jj < jBv.toNat + 1 → kk < 13 → ∀ h : jj * 13 + kk < hGrid'.length,
        VkAlgNumInArena st (hGrid'[jj * 13 + kk]'h)) →
      (∀ jj kk, jj < jBv.toNat → kk < 13 →
        hGrid'.getD (jj * 13 + kk) default = hGrid.getD (jj * 13 + kk) default) →
      (∀ kk, kk < 13 →
        vkAlgNumVal st.limbs (hGrid'.getD (jBv.toNat * 13 + kk) default) =
          (pvCs.map (vkAlgNumVal st.limbs)).getD kk 0) →
      (VkAlgNumArrayAt hCPtr hGrid' ⋆ Eq mP ⋆ F) m' → wp Γ Q X kExit m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pk =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pk.fst) (Arg.imm 13))
            fun ck => Expr.jnz (Arg.var ck.fst)
            (Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ =>
                eCAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 =>
                Expr.jump Js.fst (Arg.var k1, ())) Blocks.nil)
              (fun Jif =>
                eCAdd (Arg.var pvPtr) (Arg.imm 8) fun p8 =>
                Expr.load i64 (Arg.var p8) fun pvLen =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc2) (Arg.var pk.fst)
                  (Arg.var pvLen)) fun clt => Expr.jnz (Arg.var clt.fst)
                  (Expr.load i64 (Arg.var hPtr) fun hc1v =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm =>
                   eCAdd (Arg.var jm.fst) (Arg.var pk.fst) fun idx =>
                   eCIdx32 (Arg.var hc1v) (Arg.var idx) fun pDst =>
                   Expr.load i64 (Arg.var pvPtr) fun pvc =>
                   eCIdx32 (Arg.var pvc) (Arg.var pk.fst) fun pSrc =>
                   Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                     (Arg.var pDst, Arg.var pSrc, ()) fun _ => Expr.jump Jif.fst ())
                  (Expr.load i64 (Arg.var hPtr) fun hc0 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm0 =>
                   eCAdd (Arg.var jm0.fst) (Arg.var pk.fst) fun idx0 =>
                   eCIdx32 (Arg.var hc0) (Arg.var idx0) fun pd0 =>
                   Expr.store (t := i64) (Arg.var z0Bv) (Arg.var pd0)
                     (Expr.load i64 (Arg.var hPtr) fun hc1v =>
                      Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm1 =>
                      eCAdd (Arg.var jm1.fst) (Arg.var pk.fst) fun idx1 =>
                      eCIdx32 (Arg.var hc1v) (Arg.var idx1) fun pd1 =>
                      eCAdd (Arg.var pd1) (Arg.imm 8) fun pd18 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var pd18)
                        (Expr.load i64 (Arg.var hPtr) fun hc2v =>
                         Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm2 =>
                         eCAdd (Arg.var jm2.fst) (Arg.var pk.fst) fun idx2 =>
                         eCIdx32 (Arg.var hc2v) (Arg.var idx2) fun pd2 =>
                         eCAdd (Arg.var pd2) (Arg.imm 16) fun pd216 =>
                         Expr.store (t := i64) (Arg.imm 0) (Arg.var pd216)
                           (Expr.load i64 (Arg.var hPtr) fun hc3v =>
                            Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm3 =>
                            eCAdd (Arg.var jm3.fst) (Arg.var pk.fst) fun idx3 =>
                            eCIdx32 (Arg.var hc3v) (Arg.var idx3) fun pd3 =>
                            eCAdd (Arg.var pd3) (Arg.imm 24) fun pd324 =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var pd324)
                              (Expr.jump Jif.fst ())))))))
            kExit) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m0 := by
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  have hLdF : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (F ⋆ P) mx → loadVal mx i64 hPtr = some hCPtr :=
    fun h => by
      obtain ⟨m1, m2, hu, hdj, h1, _⟩ := sep_iff.mp h
      exact loadVal_frame (F := Eq m2) (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩) (hHdrRo m1 h1)
  have h13 : (13 : BitVec 64).toNat = 13 := rfl
  floop_inv
    (inv := fun (k, ()) mlK =>
      k.toNat ≤ 13 ∧ ∃ hG : List VkAlgNumModel, hG.length = dMax * 13 ∧
        (∀ jj kk, (jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat)) → kk < 13 →
          ∀ h : jj * 13 + kk < hG.length, VkAlgNumInArena st (hG[jj * 13 + kk]'h)) ∧
        VkAlgHide ((∀ jj kk, jj < jBv.toNat → kk < 13 →
          hG.getD (jj * 13 + kk) default = hGrid.getD (jj * 13 + kk) default) ∧
          (∀ kk, kk < k.toNat →
            vkAlgNumVal st.limbs (hG.getD (jBv.toNat * 13 + kk) default) =
              (pvCs.map (vkAlgNumVal st.limbs)).getD kk 0)) ∧
        (VkAlgNumArrayAt hCPtr hG ⋆ Eq mP ⋆ F) mlK)
    (μ := fun (k, ()) => 13 - k.toNat)
  · fjump
    exact ⟨Nat.zero_le _, hGrid, hGLen, fun jj kk hjk hkk h => match hjk with
      | Or.inl hlt => hPrev jj kk hlt hkk h
      | Or.inr ⟨_, h0⟩ => by simp at h0,
      ⟨fun _ _ _ _ => rfl, fun _ h0 => by simp at h0⟩, hm0H.val⟩
  rename_i mlK ihK hKLe hG hGLenK hGInK hGValK hmK
  have hPvRoK := vkAlgPoly1RoAt_lift (fperm% hmK : (_ ⋆ Eq mP) mlK) hPvRo
  rcases hPvRoK with ⟨pvCK, hPvLenCap, _, _, hLdPvCK, hLdPvLenK, _, _, _⟩
  dsimp only at hPvLenCap hLdPvLenK
  have hLdHCK : loadVal mlK i64 hPtr = some hCPtr := hLdF (fperm% hmK : (F ⋆ _) mlK)
  have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hKLt : k.toNat < 13 := by omega
      have hK1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hIdxLt : jBv.toNat * 13 + k.toNat < hG.length := by rw [hGLenK]; omega
      have hIdxBv : (jBv * 13 + k).toNat = jBv.toNat * 13 + k.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, show (13 : BitVec 64).toNat = 13 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      apply wp_join_group (ts := []) (P := fun () mA =>
        ∃ hG' : List VkAlgNumModel, hG'.length = dMax * 13 ∧
          (∀ jj kk, (jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat + 1)) → kk < 13 →
            ∀ h : jj * 13 + kk < hG'.length, VkAlgNumInArena st (hG'[jj * 13 + kk]'h)) ∧
          VkAlgHide ((∀ jj kk, jj < jBv.toNat → kk < 13 →
            hG'.getD (jj * 13 + kk) default = hGrid.getD (jj * 13 + kk) default) ∧
            (∀ kk, kk < k.toNat + 1 →
              vkAlgNumVal st.limbs (hG'.getD (jBv.toNat * 13 + kk) default) =
                (pvCs.map (vkAlgNumVal st.limbs)).getD kk 0)) ∧
          (VkAlgNumArrayAt hCPtr hG' ⋆ Eq mP ⋆ F) mA)
      · rintro _Jif ⟨⟩ mA ⟨hG', hGLen', hGIn', hGVal', hmA⟩
        have hmAH : VkAlgHide _ := ⟨hmA⟩; clear hmA
        sym =>
          fsteps_nogrp
          · ftactic => rw [hK1]; omega
          · ftactic => exact ⟨by rw [hK1]; omega, hG', hGLen',
              fun jj kk hjk hkk h => hGIn' jj kk (by rw [hK1] at hjk; exact hjk) hkk h,
              ⟨hGVal'.val.1, fun kk hkk => hGVal'.val.2 kk (by rw [hK1] at hkk; exact hkk)⟩,
              hmAH.val⟩
      intro Jif hJif
      sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdPvLenK; sym =>
        fsteps_nogrp
        · ftactic =>
          have hKLtPv : k.toNat < pvCs.length := by
            have := vkAlg_bv64_ofNat_toNat (n := pvCs.length) (by omega); omega
          apply vkAlg_wp_load64 hLdHCK; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdPvCK; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv]
          apply vk_vc_wp_copy_into_arr hCopy (src := pvCs[k.toNat]'hKLtPv) hIdxLt (fperm% hmKH.val)
            (fun mF hmF => by
              have hPvF := vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mP) mF) hPvRo
              rcases hPvF with ⟨pvCF, _, _, _, hLdF', _, _, _, hArrF⟩
              have hCEq : pvCF = pvCK := by
                rcases hPvRo with ⟨pvC0, _, _, _, l0, _⟩
                have h1 := loadVal_frame (fperm% hmKH.val : (Eq mP ⋆ _) mlK) l0
                have h2 := loadVal_frame (fperm% hmF : (Eq mP ⋆ _) mF) l0
                exact (Option.some.inj (hLdF'.symm.trans h2)).trans
                  (Option.some.inj (hLdPvCK.symm.trans h1)).symm
              rw [← hCEq, vkAlg_bv64_mul32 (i := k)]
              exact hArrF.2 k.toNat hKLtPv)
          intro m1 hm1
          sym => fsteps_nogrp; ftactic =>
          refine ⟨hG.set (jBv.toNat * 13 + k.toNat) { pvCs[k.toNat]'hKLtPv with pad := 0 },
            by simp [hGLenK], fun jj kk hjk hkk h => ?_,
            ⟨fun jj kk hjj hkk => ?_, fun kk hkk => ?_⟩, fperm% hm1⟩
          · by_cases hEq : jj * 13 + kk = jBv.toNat * 13 + k.toNat
            · simp only [hEq, List.getElem_set_self]
              exact vkAlgNumInArena_zeroPad (hPvIn _ (List.getElem_mem hKLtPv))
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              have hPrevK : jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat) := by
                rcases hjk with h1 | ⟨rfl, h2⟩
                · exact Or.inl h1
                · by_cases hkE : kk = k.toNat
                  · subst hkE; exact absurd rfl hEq
                  · exact Or.inr ⟨rfl, by omega⟩
              exact hGInK jj kk hPrevK hkk (by simp at h; exact h)
          · have hLt : jj * 13 + kk < hG.length := by rw [hGLenK]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
              Option.getD_some, List.getElem_set_ne (by omega),
              ← Option.getD_some (a := hG[jj * 13 + kk]'hLt) (b := default),
              ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
            exact hGValK.val.1 jj kk hjj hkk
          · have hLt : jBv.toNat * 13 + kk < hG.length := by rw [hGLenK]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
              Option.getD_some]
            by_cases hkE : kk = k.toNat
            · subst hkE; rw [List.getElem_set_self, vkAlgNumVal_zeroPad,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hKLtPv]),
                Option.getD_some, List.getElem_map]
            · rw [List.getElem_set_ne (by omega),
                ← Option.getD_some (a := hG[jBv.toNat * 13 + kk]'hLt) (b := default),
                ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
              exact hGValK.val.2 kk (by omega)
        · ftactic =>
          have hKGePv : pvCs.length ≤ k.toNat := by
            have := vkAlg_bv64_ofNat_toNat (n := pvCs.length) (by omega); omega
          have hZ064 : z0 < 2 ^ 64 := by
            have := hWf.1; have := hWf.2.1; have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
          obtain ⟨o0, o1, o2, o3, ⟨_, _, _, hM1⟩, ⟨_, _, hM2⟩, ⟨_, hM3⟩, hm4⟩ :=
            vk_vc_store_zero_elem_steps (off := z0) hIdxLt hZ064
              (fperm% hmKH.val : (VkAlgNumArrayAt hCPtr hG ⋆ (Eq mP ⋆ F)) mlK)
          have hLd1 : loadVal _ i64 hPtr = some hCPtr := hLdF (fperm% hM1 : (F ⋆ _) _)
          have hLd2 : loadVal _ i64 hPtr = some hCPtr := hLdF (fperm% hM2 : (F ⋆ _) _)
          have hLd3 : loadVal _ i64 hPtr = some hCPtr := hLdF (fperm% hM3 : (F ⋆ _) _)
          have hm4H : VkAlgHide _ := ⟨hm4⟩; clear hm4 hM1 hM2 hM3
          apply vkAlg_wp_load64 hLdHCK; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv, hZ0Eq]
          apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLd1; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv]
          apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLd2; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv]
          apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLd3; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv]
          apply vkAlg_wp_store64_imm o3
          apply hJif
          refine ⟨hG.set (jBv.toNat * 13 + k.toNat) ⟨z0, 0, 0, 0⟩, by simp [hGLenK],
            fun jj kk hjk hkk h => ?_,
            ⟨fun jj kk hjj hkk => ?_, fun kk hkk => ?_⟩, fperm% hm4H.val⟩
          · by_cases hEq : jj * 13 + kk = jBv.toNat * 13 + k.toNat
            · simp only [hEq, List.getElem_set_self]
              exact vk_vc_zero_in_arena hWf hZ0Le
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              have hPrevK : jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat) := by
                rcases hjk with h1 | ⟨rfl, h2⟩
                · exact Or.inl h1
                · by_cases hkE : kk = k.toNat
                  · subst hkE; exact absurd rfl hEq
                  · exact Or.inr ⟨rfl, by omega⟩
              exact hGInK jj kk hPrevK hkk (by simp at h; exact h)
          · have hLt : jj * 13 + kk < hG.length := by rw [hGLenK]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
              Option.getD_some, List.getElem_set_ne (by omega),
              ← Option.getD_some (a := hG[jj * 13 + kk]'hLt) (b := default),
              ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
            exact hGValK.val.1 jj kk hjj hkk
          · have hLt : jBv.toNat * 13 + kk < hG.length := by rw [hGLenK]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
              Option.getD_some]
            by_cases hkE : kk = k.toNat
            · subst hkE; rw [List.getElem_set_self,
                (vkAlgNumVal_eq_zero_iff (vk_vc_zero_in_arena hWf hZ0Le).2).mpr rfl,
                List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by simp; omega), Option.getD_none]
            · rw [List.getElem_set_ne (by omega),
                ← Option.getD_some (a := hG[jBv.toNat * 13 + kk]'hLt) (b := default),
                ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
              exact hGValK.val.2 kk (by omega)
    ftactic =>
    exact hAfter hG mlK hGLenK (fun jj kk hjj hkk h =>
      hGInK jj kk (if hE : jj = jBv.toNat then Or.inr ⟨hE, by omega⟩
        else Or.inl (by omega)) hkk h) hGValK.val.1
      (fun kk hkk => hGValK.val.2 kk (by omega)) hmKH.val

public theorem brep_vkalg_poly2_vsf_interp_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hNewt : Γ.Has "brep_vkalg_newton_interp" brepVkAlgNewtonInterpSpec) :
    ∀ xs m Q X, brepVkAlgPoly2VsfInterpSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_vsf_interp.body xs m Q X := by
  dsimp [brep_vkalg_poly2_vsf_interp]
  rintro ⟨arenaPtr, degHBv, x0Bv, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_vsf_interp_body
  rcases hSpec with ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, hC, hSu,
    nCap, pCap, bCap, rCap, dMax, x0H, st, samp, R,
    hDegLe, hX0Lt, hDLo, hDHi, hSampLen, hSampIn, hm0, hRoR, hQ⟩
  have hMaxBD : vkAlgMaxBivDeg = 12 := rfl
  have hMaxBL : vkAlgMaxBivLen = 13 := rfl
  have hMaxD : vkAlgMaxDeg = 32 := rfl
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp (fperm% hm0 : (_ ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
      VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
      array64 (bivsPtr + 32#64) [hC, BitVec.ofNat 64 x0H, BitVec.ofNat 64 dMax, hSu] ⋆
      Eq mR) m := fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hScrR := hRoR mR hRm
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hmEq0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hScr0 := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hScrR
  have hLdDMax0 : loadVal m i64 (bivsPtr + 32#64 + 16#64) = some (BitVec.ofNat 64 dMax) := by
    simpa using loadVal_array64 (i := 2) (by simp)
      (fperm% hmEq0 : (array64 (bivsPtr + 32#64) _ ⋆ _) m)
  obtain ⟨mSamp, hSampM, hSampRo, hmFrS⟩ := vk_vc_numArr_freeze (by omega)
    (fperm% hmEq0 : (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆ _) m)
  have hSp99 := vk_vc_pair_split_off (base := numsPtr) (off := 1104) (a := 66) (b := 33)
    (fperm% hmFrS)
  have hSp169 := vkAlgWordSlots_split_sep (n := 4 * 169) (4 * (dMax * 13)) (by omega)
    (fperm% hSp99 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) _ ⋆ _) m)
  rw [show 8 * (4 * (dMax * 13)) = 32 * (dMax * 13) by omega,
    show 4 * 169 - 4 * (dMax * 13) = 4 * ((13 - dMax) * 13) by omega] at hSp169
  obtain ⟨hG0, hG0Len, hmG0⟩ := vkAlgWordSlots_to_numArray
    (fperm% hSp169 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372))
      (4 * (dMax * 13)) ⋆ _) m)
  obtain ⟨okHC, hmHC⟩ := store_array64 (numsPtr + BitVec.ofNat 64 (32 * 1372)) (i := 0) (by simp)
    (fperm% hmG0 : (array64 (bivsPtr + 32#64) _ ⋆ _) m)
  simp only [List.set_cons_zero, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    at okHC hmHC
  obtain ⟨okHSu, hmHSu⟩ := store_array64 13#64 (i := 3) (by simp) (fperm% hmHC)
  simp only [List.set_cons_succ, List.set_cons_zero, show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl]
    at okHSu hmHSu
  have hScrHSu := vkAlgScratchHdrRoAt_lift (fperm% hmHSu : (_ ⋆ Eq mR) _) hScrR
  have hmHSuH : VkAlgHide _ := ⟨hmHSu⟩
  clear hm0 hmEq0 hmAr0 hmFrS hSp99 hSp169 hmG0 hmHC hmHSu hOwn0
  have hIB1 := vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)
  have hI1372 := vkAlg_bv64_idx32_k (k := 1372#64) (c := BitVec.ofNat 64 (32 * 1372))
  have hI1541 := vkAlg_bv64_idx32_k (k := 1541#64) (c := BitVec.ofNat 64 (32 * 1541))
  have hI1170 := vkAlg_bv64_idx32_k (k := 1170#64) (c := BitVec.ofNat 64 (32 * 1170))
  have hI2588 := vkAlg_bv64_idx32_k (k := 2588#64) (c := BitVec.ofNat 64 (32 * 2588))
  have hIP19 := vkAlg_bv64_idx32_k (k := 19#64) (c := BitVec.ofNat 64 (32 * 19))
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_bivs hScr0); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hIB1]
  apply vkAlg_wp_load64 hLdDMax0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr0); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hI1372]
  apply vkAlg_wp_store64 okHC; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm okHSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_polys hScrHSu); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScrHSu); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hIP19, hI2588]
  apply vk_vc_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
    (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (cap := 33) (Nat.le_refl _)
    (fperm% hmHSuH.val)
  intro m1 hm1
  have hScr1 := vkAlgScratchHdrRoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) m1) hScrR
  obtain ⟨_, hmAr1⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hm1 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m1)
  obtain ⟨_, hLdZ0, _, _⟩ := vkAlg_arena_hdr_loads (fperm% hmAr1 : (array64 arenaPtr _ ⋆ _) m1)
  have hm1H : VkAlgHide _ := ⟨hm1⟩; clear hm1 hmAr1 hmHSuH hScrHSu hScr0
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr1); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr1); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdZ0; sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hI1541, hI1170]
  -- Helper to close error postcondition
  have hCloseErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {hGE : List VkAlgNumModel}
      {mE : Mem 64}, vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
      hGE.length = dMax * 13 →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) (4 * 33) ⋆
       VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1372)) hGE ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372) + BitVec.ofNat 64 (32 * (dMax * 13)))
         (4 * ((13 - dMax) * 13)) ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
         (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
       array64 (bivsPtr + 32#64)
         [numsPtr + BitVec.ofNat 64 (32 * 1372), BitVec.ofNat 64 x0H, BitVec.ofNat 64 dMax, 13#64] ⋆
       Eq mSamp ⋆ Eq mR) mE → Q (rcE, ()) mE :=
    fun {rcE stE hGE mE} hRcE hNeE hWfE hExtE hGLenE hmE => by
      have hJ99 := vk_vc_pair_join_off (base := numsPtr) (off := 1104) (a := 66) (b := 33)
        (fperm% hmE)
      have hGW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hJ99 :
        (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1372)) hGE ⋆ _) mE)
      rw [hGLenE] at hGW
      have hJ169 := vkAlgWordSlots_join_sep (n := 4 * 169) (4 * (dMax * 13)) (by omega)
        (by rw [show 8 * (4 * (dMax * 13)) = 32 * (dMax * 13) by omega,
              show 4 * 169 - 4 * (dMax * 13) = 4 * ((13 - dMax) * 13) by omega]; exact fperm% hGW)
      have hUnS := vkAlg_sep_eq_to_pred hSampM (fperm% hJ169 : (_ ⋆ Eq mSamp) mE)
      have hSW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hUnS :
        (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆ _) mE)
      rw [hSampLen] at hSW
      have hJ338 := vk_vc_pair_join_off (base := numsPtr) (off := 1372) (a := 169) (b := 169)
        (fperm% hSW)
      have hPvW := vkAlgPoly1BufSlot_to_words (fperm% hJ338 :
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 ⋆ _) mE)
      have hBW := vk_vc_arr4_to_wordSlots (fperm% hPvW : (array64 (bivsPtr + 32#64) _ ⋆ _) mE)
      exact hQ rcE stE mE hRcE hWfE hExtE (fun h => absurd h hNeE)
        (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hBW : (_ ⋆ Eq mR) mE)))
  floop_inv
    (inv := fun (j, hMaxU, ()) mlJ =>
      j.toNat ≤ dMax ∧ hMaxU.toNat ≤ 13 ∧
      ∃ (stJ : VkAlgArenaState) (hG : List VkAlgNumModel),
        stJ.Wf ∧ st.Extends stJ ∧ hG.length = dMax * 13 ∧
        (∀ jj kk, jj < j.toNat → kk < 13 → ∀ h : jj * 13 + kk < hG.length,
          VkAlgNumInArena stJ (hG[jj * 13 + kk]'h)) ∧
        VkAlgHide (
          (∀ jj kk, jj < j.toNat → hMaxU.toNat ≤ kk → kk < 13 →
            vkAlgNumVal stJ.limbs (hG.getD (jj * 13 + kk) default) = 0) ∧
          (∀ jj k, jj < j.toNat → k ≤ degHBv.toNat →
            vkAlgEvalPoly1Int
              ((List.range 13).map fun kk => vkAlgNumVal stJ.limbs (hG.getD (jj * 13 + kk) default))
              ((x0Bv.toNat + k : Nat) : Int) =
            vkAlgNumVal st.limbs (samp.getD (jj * 13 + k) default))) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 16 ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) (4 * 33) ⋆
         VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1372)) hG ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372) + BitVec.ofNat 64 (32 * (dMax * 13)))
           (4 * ((13 - dMax) * 13)) ⋆
         VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
           (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
         array64 (bivsPtr + 32#64)
           [numsPtr + BitVec.ofNat 64 (32 * 1372), BitVec.ofNat 64 x0H,
            BitVec.ofNat 64 dMax, 13#64] ⋆
         Eq mSamp ⋆ Eq mR) mlJ)
    (μ := fun (j, _, ()) => dMax - j.toNat)
  · fjump
    exact ⟨Nat.zero_le _, Nat.zero_le _, st, hG0, hWf, vkAlgArenaExtends_refl st, hG0Len,
      fun _ _ h0 => by simp at h0,
      ⟨fun _ _ h0 => by simp at h0, fun _ _ h0 => by simp at h0⟩, fperm% hm1H.val⟩
  rename_i mlJ ihJ hJLe hHMaxLe stJ hG hWfJ hExtJ hGLenJ hGInJ hGValJ hmJ
  have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hJLt : j.toNat < dMax := by
        have := vkAlg_bv64_ofNat_toNat (n := dMax) (by omega); omega
      have hJ1 : (j + 1).toNat = j.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      -- Split y_row (33) into (degH + 1) + (33 - (degH + 1)) and turn prefix into NumArrayAt
      have hSpY := vkAlgWordSlots_split_sep (n := 4 * 33) (4 * (degHBv.toNat + 1)) (by omega)
        (fperm% hmJH.val : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) _ ⋆ _) mlJ)
      rw [show 8 * (4 * (degHBv.toNat + 1)) = 32 * (degHBv.toNat + 1) by omega,
        show 4 * 33 - 4 * (degHBv.toNat + 1) = 4 * (33 - (degHBv.toNat + 1)) by omega] at hSpY
      obtain ⟨y0, hY0Len, hmY0⟩ := vkAlgWordSlots_to_numArray
        (fperm% hSpY : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170))
          (4 * (degHBv.toNat + 1)) ⋆ _) mlJ)
      have hmY0H : VkAlgHide _ := ⟨hmY0⟩; clear hSpY hmY0
      -- Inner loop: copy k = 0..degH from samp[j*13+k] to y_row[k]
      floop_inv
        (inv := fun (k, ()) mlK =>
          k.toNat ≤ degHBv.toNat + 1 ∧ ∃ ys : List VkAlgNumModel, ys.length = degHBv.toNat + 1 ∧
            (∀ ii, ii < k.toNat → ∀ h : ii < ys.length, VkAlgNumInArena stJ (ys[ii]'h)) ∧
            VkAlgHide (∀ ii, ii < k.toNat →
              vkAlgNumVal stJ.limbs (ys.getD ii default) =
                vkAlgNumVal st.limbs (samp.getD (j.toNat * 13 + ii) default)) ∧
            (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1170)) ys ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170) +
               BitVec.ofNat 64 (32 * (degHBv.toNat + 1))) (4 * (33 - (degHBv.toNat + 1))) ⋆
             VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 16 ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
             VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1372)) hG ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372) +
               BitVec.ofNat 64 (32 * (dMax * 13))) (4 * ((13 - dMax) * 13)) ⋆
             VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
               (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
             array64 (bivsPtr + 32#64)
               [numsPtr + BitVec.ofNat 64 (32 * 1372), BitVec.ofNat 64 x0H,
                BitVec.ofNat 64 dMax, 13#64] ⋆ Eq mSamp ⋆ Eq mR) mlK)
        (μ := fun (k, ()) => degHBv.toNat + 1 - k.toNat)
      · fjump
        exact ⟨Nat.zero_le _, y0, hY0Len, fun _ h0 => by simp at h0,
          ⟨fun _ h0 => by simp at h0⟩, fperm% hmY0H.val⟩
      rename_i mlK ihK hKLe ys hYLenK hYInK hYValK hmK
      have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hKLeD : k.toNat ≤ degHBv.toNat := by omega
          have hK1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
          have hKLtY : k.toNat < ys.length := by omega
          have hSIdxLt : j.toNat * 13 + k.toNat < samp.length := by rw [hSampLen]; omega
          have hSIdxBv : (j * 13 + k).toNat = j.toNat * 13 + k.toNat := by
            rw [BitVec.toNat_add, BitVec.toNat_mul, show (13 : BitVec 64).toNat = 13 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := k)]
          apply vk_vc_wp_copy_into_arr hCopy (src := samp[j.toNat * 13 + k.toNat]'hSIdxLt)
            hKLtY (fperm% hmKH.val) (fun mF hmF => by
              have hSRoF := vk_vc_numRoArr_lift (fperm% hmF : (_ ⋆ Eq mSamp) mF) hSampRo
              rw [vkAlg_bv64_mul32 (i := j * 13 + k), hSIdxBv]
              exact hSRoF.2 (j.toNat * 13 + k.toNat) hSIdxLt)
          intro m2 hm2
          sym =>
            fsteps_nogrp
            · ftactic => rw [hK1]; omega
            · ftactic =>
              refine ⟨by rw [hK1]; omega,
                ys.set k.toNat { samp[j.toNat * 13 + k.toNat]'hSIdxLt with pad := 0 },
                by simp [hYLenK], fun ii hii h => ?_, ⟨fun ii hii => ?_⟩, fperm% hm2⟩
              · by_cases hEq : ii = k.toNat
                · subst hEq; rw [List.getElem_set_self]
                  exact vkAlgNumInArena_zeroPad
                    (vkAlgNumInArena_extends hWf hWfJ hExtJ
                      (hSampIn j.toNat k.toNat hJLt hKLeD hSIdxLt)).1
                · rw [List.getElem_set_ne (Ne.symm hEq)]
                  exact hYInK ii (by rw [hK1] at hii; omega) (by simp at h; exact h)
              · rw [hK1] at hii
                have hLt : ii < ys.length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
                  Option.getD_some]
                by_cases hEq : ii = k.toNat
                · subst hEq; rw [List.getElem_set_self, vkAlgNumVal_zeroPad,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSIdxLt, Option.getD_some]
                  exact (vkAlgNumInArena_extends hWf hWfJ hExtJ
                    (hSampIn j.toNat k.toNat hJLt hKLeD hSIdxLt)).2
                · rw [List.getElem_set_ne (Ne.symm hEq),
                    ← Option.getD_some (a := ys[ii]'hLt) (b := default),
                    ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
                  exact hYValK.val ii (by omega)
        ftactic =>
        have hYAllIn : ∀ x ∈ ys, VkAlgNumInArena stJ x := by
          intro x hx; obtain ⟨ii, hii, rfl⟩ := List.getElem_of_mem hx
          exact hYInK ii (by omega) hii
        -- Call newton_interp(arena, y_row, deg_h, x0, pv, scr)
        apply vk_vc_call_newton_chk hNewt (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
          (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (numsPtr := numsPtr)
          (polysPtr := polysPtr) (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (outCap := 33)
          (by omega) hX0Lt hYLenK hYAllIn (fperm% hmKH.val)
          (fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR)
          (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
            have hJY := vkAlgWordSlots_join_sep (n := 4 * 33) (4 * (degHBv.toNat + 1)) (by omega)
              (by rw [show 8 * (4 * (degHBv.toNat + 1)) = 32 * (degHBv.toNat + 1) by omega,
                    show 4 * 33 - 4 * (degHBv.toNat + 1) = 4 * (33 - (degHBv.toNat + 1)) by omega]
                  exact fperm% hmE)
            exact hCloseErr hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtJ hExtE) hGLenJ
              (fperm% hJY))
        intro st2 pvCs m2 hWf2 hExt2 _ hPvEval2 hm2
        have hExt02 := vkAlgArenaExtends_trans hExtJ hExt2
        have hJY2 := vkAlgWordSlots_join_sep (n := 4 * 33) (4 * (degHBv.toNat + 1)) (by omega)
          (by rw [show 8 * (4 * (degHBv.toNat + 1)) = 32 * (degHBv.toNat + 1) by omega,
                show 4 * 33 - 4 * (degHBv.toNat + 1) = 4 * (33 - (degHBv.toNat + 1)) by omega]
              exact fperm% hm2)
        obtain ⟨mPv, pvPad, hPvM2, hPvIn2, _, hPvRo2, hm2Fr⟩ := vk_vc_poly1_freeze
          (fperm% hJY2 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33
            st2 pvCs ⋆ _) m2)
        have hPvRo2L := vkAlgPoly1RoAt_lift (fperm% hm2Fr : (_ ⋆ Eq mPv) m2) hPvRo2
        rcases hPvRo2L with ⟨_, hPvCap, _, _, _, hLdPvLen2, _, _, _⟩
        dsimp only at hPvCap hLdPvLen2
        have hm2FrH : VkAlgHide _ := ⟨hm2Fr⟩; clear hm2 hJY2 hm2Fr
        sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdPvLen2; sym =>
          fsteps_nogrp
          ftactic =>
          have hPvLe13 : pvCs.length ≤ 13 := by omega
          apply wp_join_group (ts := [i64]) (P := fun (hmu', ()) mA =>
            mA = m2 ∧ hmu'.toNat ≤ 13 ∧ hMaxU.toNat ≤ hmu'.toNat ∧ pvCs.length ≤ hmu'.toNat)
          · rintro _Jmu ⟨hmu', ⟨⟩⟩ _ ⟨rfl, hHmuLe', hHmuGeOld, hHmuGePv⟩
            have hGIn2 : ∀ jj kk, jj < j.toNat → kk < 13 → ∀ h : jj * 13 + kk < hG.length,
                VkAlgNumInArena st2 (hG[jj * 13 + kk]'h) := fun jj kk hjj hkk h =>
              (vkAlgNumInArena_extends hWfJ hWf2 hExt2 (hGInJ jj kk hjj hkk h)).1
            have hHdrRo : ∀ mF,
                (array64 (bivsPtr + 32#64) [numsPtr + BitVec.ofNat 64 (32 * 1372),
                  BitVec.ofNat 64 x0H, BitVec.ofNat 64 dMax, 13#64] ⋆
                 VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st2 16 ⋆
                 VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
                 VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) (4 * 33) ⋆
                 VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372) +
                   BitVec.ofNat 64 (32 * (dMax * 13))) (4 * ((13 - dMax) * 13)) ⋆
                 Eq mSamp ⋆ Eq mR) mF →
                loadVal mF i64 (bivsPtr + 32#64) = some (numsPtr + BitVec.ofNat 64 (32 * 1372)) :=
              fun mF hmF => by
                simpa using loadVal_array64 (i := 0) (by simp)
                  (fperm% hmF : (array64 (bivsPtr + 32#64) _ ⋆ _) mF)
            sym => fsteps_nogrp; ftactic =>
            apply vk_vc_interp_fill_row_wp hCopy (hPtr := bivsPtr + 32#64)
              (pvPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
              (hCPtr := numsPtr + BitVec.ofNat 64 (32 * 1372)) (jBv := j) (z0 := st.len)
              hWf2 (by omega) hJLt hGLenJ rfl (by have := hExt02.2.1; omega) hPvIn2 hPvRo2 hGIn2
              hHdrRo (fperm% hm2FrH.val)
            intro hG3 m3 hGLen3 hGIn3 hG3Old hG3New hm3
            have hUnP3 := vkAlg_sep_eq_to_pred hPvM2 (fperm% hm3 : (_ ⋆ Eq mPv) m3)
            have hSlP3 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnP3 :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st2 pvCs ⋆ _) m3)
            have hSlP3H : VkAlgHide _ := ⟨hSlP3⟩; clear hm3 hUnP3 hSlP3
            have hValNext : VkAlgHide (
                (∀ jj kk, jj < (j + 1).toNat → hmu'.toNat ≤ kk → kk < 13 →
                  vkAlgNumVal st2.limbs (hG3.getD (jj * 13 + kk) default) = 0) ∧
                (∀ jj k, jj < (j + 1).toNat → k ≤ degHBv.toNat →
                  vkAlgEvalPoly1Int ((List.range 13).map fun kk =>
                    vkAlgNumVal st2.limbs (hG3.getD (jj * 13 + kk) default))
                    ((x0Bv.toNat + k : Nat) : Int) =
                  vkAlgNumVal st.limbs (samp.getD (jj * 13 + k) default))) :=
              ⟨fun jj kk hjj hkk1 hkk2 => by
                rw [hJ1] at hjj
                by_cases hjE : jj = j.toNat
                · subst hjE; rw [hG3New kk hkk2, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (by simp; omega), Option.getD_none]
                · rw [hG3Old jj kk (by omega) hkk2]
                  have hLt : jj * 13 + kk < hG.length := by rw [hGLenJ]; omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some,
                    (vkAlgNumInArena_extends hWfJ hWf2 hExt2 (hGInJ jj kk (by omega) hkk2 hLt)).2,
                    ← Option.getD_some (a := hG[jj * 13 + kk]'hLt) (b := default),
                    ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
                  exact hGValJ.val.1 jj kk (by omega) (by omega) hkk2,
              fun jj k hjj hk => by
                rw [hJ1] at hjj
                by_cases hjE : jj = j.toNat
                · subst hjE
                  have hRowEq : vkAlgPoly1Eq
                      ((List.range 13).map fun kk =>
                        vkAlgNumVal st2.limbs (hG3.getD (j.toNat * 13 + kk) default))
                      (pvCs.map (vkAlgNumVal st2.limbs)) := by
                    rw [vkAlgPoly1Eq_iff_getD]; intro i
                    by_cases hi : i < 13
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
                        Option.getD_some, List.getElem_map, List.getElem_range, hG3New i hi]
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
                        Option.getD_none, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_none (by simp; omega), Option.getD_none]
                  rw [vkAlgPoly1Eq_evalInt hRowEq, hPvEval2 k hk, hYValK.val k (by omega)]
                · have hMapEq : (List.range 13).map (fun kk =>
                      vkAlgNumVal st2.limbs (hG3.getD (jj * 13 + kk) default)) =
                      (List.range 13).map (fun kk =>
                        vkAlgNumVal stJ.limbs (hG.getD (jj * 13 + kk) default)) := by
                    apply List.map_congr_left; intro kk hkk
                    have hkk13 : kk < 13 := List.mem_range.mp hkk
                    rw [hG3Old jj kk (by omega) hkk13]
                    have hLt : jj * 13 + kk < hG.length := by rw [hGLenJ]; omega
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some]
                    exact (vkAlgNumInArena_extends hWfJ hWf2 hExt2
                      (hGInJ jj kk (by omega) hkk13 hLt)).2
                  rw [hMapEq]; exact hGValJ.val.2 jj k (by omega) hk⟩
            sym =>
              fsteps_nogrp
              · ftactic => rw [hJ1]; omega
              · ftactic =>
                exact ⟨by rw [hJ1]; omega, hHmuLe', st2, hG3, hWf2, hExt02, hGLen3,
                  fun jj kk hjj hkk h => hGIn3 jj kk (by rw [hJ1] at hjj; exact hjj) hkk h,
                  hValNext, fperm% hSlP3H.val⟩
          intro Jmu hJmu
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdPvLen2; sym =>
            fsteps_nogrp
            · ftactic =>
              have hPvGt : hMaxU.toNat < pvCs.length := by
                have := vkAlg_bv64_ofNat_toNat (n := pvCs.length) (by omega); omega
              apply vkAlg_wp_load64 hLdPvLen2; sym => fsteps_nogrp; ftactic =>
              exact ⟨rfl, by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact hPvLe13,
                by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega,
                by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact Nat.le_refl _⟩
            · ftactic =>
              have hPvLeOld : pvCs.length ≤ hMaxU.toNat := by
                have := vkAlg_bv64_ofNat_toNat (n := pvCs.length) (by omega); omega
              exact ⟨rfl, hHMaxLe, Nat.le_refl _, hPvLeOld⟩
    ftactic =>
    have hJEq : j.toNat = dMax := by
      have := vkAlg_bv64_ofNat_toNat (n := dMax) (by omega); omega
    obtain ⟨okHMu, hmHMu⟩ := store_array64 hMaxU (i := 1) (by simp)
      (fperm% hmJH.val : (array64 (bivsPtr + 32#64) _ ⋆ _) mlJ)
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at okHMu hmHMu
    have hHMuBv : hMaxU = BitVec.ofNat 64 hMaxU.toNat :=
      BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
    have hmHMuH : VkAlgHide _ := ⟨hmHMu⟩; clear hmHMu
    apply vkAlg_wp_store64 okHMu; sym => fsteps_nogrp; ftactic =>
    have hJ99 := vk_vc_pair_join_off (base := numsPtr) (off := 1104) (a := 66) (b := 33)
      (fperm% hmHMuH.val)
    have hUnS := vkAlg_sep_eq_to_pred hSampM (fperm% hJ99 : (_ ⋆ Eq mSamp) _)
    have hSW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hUnS :
      (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆ _) _)
    rw [hSampLen] at hSW
    have hPvW := vkAlgPoly1BufSlot_to_words (fperm% hSW :
      (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 ⋆ _) _)
    have hPack : (VkAlgPoly2BufGridAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372)) 13
        stJ hMaxU.toNat dMax hG ⋆
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 16 ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆ Eq mR))
        (storeMem mlJ i64 (bivsPtr + 32#64 + 8#64) hMaxU) := by
      rw [hHMuBv] at hPvW
      obtain ⟨mA, mB, huA, hdjA, hA, hB⟩ := sep_iff.mp (fperm% hPvW :
        ((array64 (bivsPtr + 32#64) [numsPtr + BitVec.ofNat 64 (32 * 1372),
            BitVec.ofNat 64 hMaxU.toNat, BitVec.ofNat 64 dMax, 13#64] ⋆
          VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1372)) hG ⋆
          VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372) +
            BitVec.ofNat 64 (32 * (dMax * 13))) (4 * ((13 - dMax) * 13))) ⋆
         (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 16 ⋆
          VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
          VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
          VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
          VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆ Eq mR)) _)
      rw [← hHMuBv] at huA
      have hP2 : VkAlgPoly2BufGridAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372)) 13
          stJ hMaxU.toNat dMax hG mA :=
        ⟨hHMaxLe, Nat.le_refl _, by omega, hGLenJ,
         fun jj ii hjj hii h => hGInJ jj ii (by omega) (by omega) h, hA⟩
      exact sep_iff.mpr ⟨mA, mB, huA, hdjA, hP2, hB⟩
    have hInterpOk : ∀ jj k, jj < dMax → k ≤ degHBv.toNat →
        vkAlgEvalPoly1Int
          ((vkAlgGridToPoly2 stJ.limbs hMaxU.toNat dMax vkAlgMaxBivLen hG).getD jj [])
          ((x0Bv.toNat + k : Nat) : Int) =
        vkAlgNumVal st.limbs (samp.getD (jj * 13 + k) default) := fun jj k hjj hk => by
      have hRow : (vkAlgGridToPoly2 stJ.limbs hMaxU.toNat dMax vkAlgMaxBivLen hG).getD jj [] =
          (List.range hMaxU.toNat).map fun kk =>
            vkAlgNumVal stJ.limbs (hG.getD (jj * 13 + kk) default) := by
        unfold vkAlgGridToPoly2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjj]), Option.getD_some,
          List.getElem_map, List.getElem_range, hMaxBL]
      rw [hRow, vkAlgPoly1Eq_evalInt (vk_vc_row_eq_range hHMaxLe
        (fun kk hk1 hk2 => hGValJ.val.1 jj kk (by omega) hk1 hk2))]
      exact hGValJ.val.2 jj k (by omega) hk
    exact hQ 1#64 stJ _ vkAlg_statusOk_1 hWfJ hExtJ
      (fun _ => ⟨hMaxU.toNat, hG, hHMaxLe, hInterpOk,
        fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hPack : (_ ⋆ Eq mR) _))⟩)
      (fun h => absurd rfl h)

/-! ## 3. `brep_vkalg_poly2_vsf_ucontent_wp` -/

private abbrev VkUcontLoop1State (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr
    polysPtr : BitVec 64) (outSu : Nat) (st : VkAlgArenaState)
    (ucCs : List VkAlgNumModel) (mH mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
  VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆
  VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
  VkAlgWordSlots numsPtr (4 * 165) ⋆
  VkAlgWordSlots polysPtr (4 * 5) ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
    (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
    (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
  VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21))
    (numsPtr + BitVec.ofNat 64 (32 * 2654)) 33 st ucCs ⋆
  Eq mH ⋆ Eq mR

private theorem vk_vc_ucont_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    {arenaPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap hMaxU dMax outSu : Nat} {st : VkAlgArenaState}
    {hGrid : List VkAlgNumModel} {mH mR m0 : Mem 64} {kExit : Expr Val Cont [i64]}
    {hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hHIn : VkAlgPoly2GridInArena st hMaxU dMax 13 hGrid)
    (hHRo : VkAlgPoly2RoAt (bivsPtr + 32#64) hMaxU dMax 13 hGrid mH)
    (hScrR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hm0 : VkUcontLoop1State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
      outSu st [] mH mR m0)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
         (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
         (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 21))
         (numsPtr + BitVec.ofNat 64 (32 * 2654)) 33 ⋆ Eq mH ⋆ Eq mR) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (ucCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      ((∃ jj ii, jj < dMax ∧ ii < hMaxU ∧
        ((vkAlgGridToPoly2 st.limbs hMaxU dMax 13 hGrid).getD jj []).getD ii 0 ≠ 0) →
        0 < ucCs.length) →
      VkUcontLoop1State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
        outSu st' ucCs mH mR m' → wp Γ Q X kExit m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pj =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pj.fst)
            (Arg.var (BitVec.ofNat 64 dMax))) fun cj => Expr.jnz (Arg.var cj.fst)
            (eCTrimRow (hc1 := hc2) (hc2 := hc3) (bivsPtr + 32#64) pj.fst (BitVec.ofNat 64 hMaxU)
              fun prl =>
                Expr.group (sig := [[]])
                  (fun _ => Blocks.cons (fun _ =>
                    eCAdd (Arg.var pj.fst) (Arg.imm 1) fun j1 =>
                    Expr.jump Js.fst (Arg.var j1, ())) Blocks.nil)
                  (fun Jif =>
                    Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc4) (Arg.var prl.fst)
                      (Arg.imm 0)) fun crl => Expr.jnz (Arg.var crl.fst)
                      (eCCopyRowToPv (hc := hc5) (bivsPtr + 32#64)
                        (polysPtr + BitVec.ofNat 64 (32 * 19)) pj.fst prl.fst fun pk =>
                        Expr.group (sig := [[i64]])
                          (fun _ => Blocks.cons (fun _ => Expr.jump Jif.fst ()) Blocks.nil)
                          (fun Juc =>
                            eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 21)))
                              (Arg.imm 8) fun pu8 =>
                            Expr.load i64 (Arg.var pu8) fun uLen =>
                            Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc6)
                              (Arg.var uLen) (Arg.imm 0)) fun cu0 =>
                            Expr.jnz (Arg.var cu0.fst)
                              (Expr.call (as := [i64, i64, i64]) (bs := [i64])
                                "brep_vkalg_poly1_prim_part"
                                (Arg.var arenaPtr,
                                 Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19)),
                                 Arg.var (polysPtr + BitVec.ofNat 64 (32 * 21)), ())
                                fun rc => eCChkRc (hc := hc7) rc.fst
                                  (Expr.jump Juc.fst (Arg.var pk.fst, ())))
                              (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                "brep_vkalg_poly1_gcd_prs"
                                (Arg.var arenaPtr,
                                 Arg.var (polysPtr + BitVec.ofNat 64 (32 * 21)),
                                 Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19)),
                                 Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20)),
                                 Arg.var scrPtr, ()) fun rc =>
                               eCChkRc (hc := hc8) rc.fst
                                 (eCCopySfvToUc (hc := hc9)
                                   (polysPtr + BitVec.ofNat 64 (32 * 21))
                                   (polysPtr + BitVec.ofNat 64 (32 * 20))
                                   fun pk2 => Expr.jump Juc.fst (Arg.var pk2.fst, ())))))
                      (Expr.jump Jif.fst ())))
            kExit) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m0 := by
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have ⟨_, hHMax13, _, hDMax13, hGLenH, _⟩ := hHRo
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (j, ()) mlJ =>
      j.toNat ≤ dMax ∧ ∃ (stJ : VkAlgArenaState) (ucCs : List VkAlgNumModel),
        stJ.Wf ∧ st.Extends stJ ∧
        VkAlgHide ((∃ jj ii, jj < j.toNat ∧ ii < hMaxU ∧
          ((vkAlgGridToPoly2 st.limbs hMaxU dMax 13 hGrid).getD jj []).getD ii 0 ≠ 0) →
          0 < ucCs.length) ∧
        VkUcontLoop1State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
          outSu stJ ucCs mH mR mlJ)
    (μ := fun (j, ()) => dMax - j.toNat)
  · fjump
    exact ⟨Nat.zero_le _, st, [], hWf, vkAlgArenaExtends_refl st,
      ⟨fun ⟨_, _, h0, _⟩ => by simp at h0⟩, hm0H.val⟩
  rename_i mlJ ihJ hJLe stJ ucCs hWfJ hExtJ hUcPosJ hmJ
  have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hJLt : j.toNat < dMax := by
        have := vkAlg_bv64_ofNat_toNat (n := dMax) (by omega); omega
      have hJ1 : (j + 1).toNat = j.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      (try dsimp only)
      apply vk_vc_ucont_trim_row_wp rfl hJLt hHRo (fperm% hmJH.val)
      intro rl hRlLe hTopPos hZeroR
      apply wp_join_group (ts := []) (P := fun () mA =>
        ∃ (stA : VkAlgArenaState) (ucA : List VkAlgNumModel), stA.Wf ∧ stJ.Extends stA ∧
          VkAlgHide ((∃ jj ii, jj < j.toNat + 1 ∧ ii < hMaxU ∧
            ((vkAlgGridToPoly2 st.limbs hMaxU dMax 13 hGrid).getD jj []).getD ii 0 ≠ 0) →
            0 < ucA.length) ∧
          VkUcontLoop1State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
            outSu stA ucA mH mR mA)
      · rintro _Jif ⟨⟩ mA ⟨stA, ucA, hWfA, hExtA, hUcPosA, hmA⟩
        have hmAH : VkAlgHide _ := ⟨hmA⟩; clear hmA
        sym =>
          fsteps_nogrp
          · ftactic => rw [hJ1]; omega
          · ftactic =>
            exact ⟨by rw [hJ1]; omega, stA, ucA, hWfA, vkAlgArenaExtends_trans hExtJ hExtA,
              ⟨fun hex => hUcPosA.val (by rwa [← hJ1])⟩, hmAH.val⟩
      intro Jif hJif
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hRlPos : 0 < rl.toNat := by omega
          have hHInJ := vkAlgPoly2GridInArena_extends hWf hWfJ hExtJ hHIn
          (try dsimp only)
          apply vk_vc_ucont_copy_row_to_pv_wp hCopy
            (pvPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
            (pvCPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) hJLt hRlLe hRlPos hHRo hHInJ
            (hTopPos hRlPos) (fperm% hmJH.val)
          intro _kEnd pvCs m1 hPvLen1 _ hm1
          apply wp_join_group (ts := [i64]) (P := fun _ mA =>
            ∃ (stA : VkAlgArenaState) (ucA : List VkAlgNumModel), stA.Wf ∧ stJ.Extends stA ∧
              0 < ucA.length ∧
              VkUcontLoop1State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
                outSu stA ucA mH mR mA)
          · rintro _Juc ⟨_, ⟨⟩⟩ mA ⟨stA, ucA, hWfA, hExtA, hPosA, hmA⟩
            apply hJif; exact ⟨stA, ucA, hWfA, hExtA, ⟨fun _ => hPosA⟩, hmA⟩
          intro Juc hJuc
          obtain ⟨mPv, pvPad, hPvM1, hPvIn1, hPvTop1, hPvRo1, hm1Fr⟩ := vk_vc_poly1_freeze
            (fperm% hm1 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33
              stJ pvCs ⋆ _) m1)
          obtain ⟨mUc, ucPad, hUcM1, hUcIn1, hUcTop1, hUcRo1, hm1Fr2⟩ := vk_vc_poly1_freeze
            (fperm% hm1Fr : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33
              stJ ucCs ⋆ _) m1)
          have hUcRo1L := vkAlgPoly1RoAt_lift (fperm% hm1Fr2 : (_ ⋆ Eq mUc) m1) hUcRo1
          rcases hUcRo1L with ⟨_, _, _, _, _, hLdUcLen1, _, _, _⟩
          dsimp only at hLdUcLen1
          have hm1H : VkAlgHide _ := ⟨hm1Fr2⟩; clear hm1 hm1Fr hm1Fr2
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdUcLen1; sym =>
            fsteps_nogrp
            · ftactic =>
              have hUnUc := vkAlg_sep_eq_to_pred hUcM1 (fperm% hm1H.val : (_ ⋆ Eq mUc) m1)
              have hSlUc := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnUc :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 stJ ucCs ⋆ _) m1)
              apply vk_vc_call_prim_chk hPrim (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2654)) (outCap := 33)
                (poly := ⟨pvCs, 33, pvPad⟩) hPvIn1 (fperm% hSlUc)
                (fun mF hmF => vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mPv) mF) hPvRo1)
                (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                  have hUnPv := vkAlg_sep_eq_to_pred hPvM1 (fperm% hmE : (_ ⋆ Eq mPv) mE)
                  have hSlPv := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnPv :
                    (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) mE)
                  exact hErr rcE stE mE hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtJ hExtE)
                    (fperm% hSlPv))
              intro st2 uc2 m2 hWf2 hExt2 hPrimEq hm2
              have hUc2Pos : 0 < uc2.length := by
                have hNe := vk_vc_prim_ne_nil (vk_vc_poly1_norm_ne_of_top hPvIn1 (by omega)
                  (hPvTop1 (by omega)))
                cases huc : uc2 with
                | nil => rw [huc] at hPrimEq; exact absurd hPrimEq.symm hNe
                | cons _ _ => simp
              have hUnPv2 := vkAlg_sep_eq_to_pred hPvM1 (fperm% hm2 : (_ ⋆ Eq mPv) m2)
              have hSlPv2 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnPv2 :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) m2)
              sym => fsteps_nogrp; ftactic => exact ⟨st2, uc2, hWf2, hExt2, hUc2Pos, fperm% hSlPv2⟩
            · ftactic =>
              have hUcPos : 0 < ucCs.length := vkAlg_bv64_ne0_pos
                (by assumption : BitVec.ofNat 64 ucCs.length ≠ 0)
              apply vk_vc_call_gcd_chk hGcd (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2621)) (numsPtr := numsPtr)
                (polysPtr := polysPtr) (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (outCap := 33)
                (pa := ⟨ucCs, 33, ucPad⟩) (pb := ⟨pvCs, 33, pvPad⟩) hWfJ hUcIn1 hPvIn1
                (fperm% hm1H.val) (fun mF hmF =>
                  ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mUc) mF) hUcRo1,
                   vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mPv) mF) hPvRo1,
                   vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
                (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                  have hUnPv := vkAlg_sep_eq_to_pred hPvM1 (fperm% hmE : (_ ⋆ Eq mPv) mE)
                  have hUnUc := vkAlg_sep_eq_to_pred hUcM1 (fperm% hUnPv : (_ ⋆ Eq mUc) mE)
                  have hSlPv := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnUc :
                    (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) mE)
                  have hSlUc := vkAlgPoly1BufAt_to_slot_sep (fperm% hSlPv :
                    (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 stJ ucCs ⋆ _) mE)
                  exact hErr rcE stE mE hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtJ hExtE)
                    (fperm% hSlUc))
              intro st2 sfvCs m2 hWf2 hExt2 hGcdQ hm2
              have hSfvPos : 0 < sfvCs.length := by
                have hNe := vk_vc_gcd_ne_nil hGcdQ
                  (vk_vc_poly1_norm_ne_of_top hUcIn1 hUcPos (hUcTop1 hUcPos))
                cases hsf : sfvCs with
                | nil => rw [hsf] at hNe; exact absurd rfl hNe
                | cons _ _ => simp
              have hUnUc2 := vkAlg_sep_eq_to_pred hUcM1 (fperm% hm2 : (_ ⋆ Eq mUc) m2)
              have hSlUc2 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnUc2 :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 stJ ucCs ⋆ _) m2)
              obtain ⟨mSfv, sfvPad, hSfvM2, hSfvIn2, hSfvTop2, hSfvRo2, hm2Fr⟩ := vk_vc_poly1_freeze
                (fperm% hSlUc2 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33
                  st2 sfvCs ⋆ _) m2)
              apply vk_vc_ucont_copy_sfv_to_uc_wp hCopy hSfvIn2 hSfvTop2 hSfvRo2 (fperm% hm2Fr)
              intro _k2 uc2 m3 hUc2Len hm3
              have hUnPv3 := vkAlg_sep_eq_to_pred hPvM1 (fperm% hm3 : (_ ⋆ Eq mPv) m3)
              have hUnSfv3 := vkAlg_sep_eq_to_pred hSfvM2 (fperm% hUnPv3 : (_ ⋆ Eq mSfv) m3)
              have hSlPv3 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnSfv3 :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) m3)
              have hSlSfv3 := vkAlgPoly1BufAt_to_slot_sep (fperm% hSlPv3 :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 st2 sfvCs ⋆ _) m3)
              apply hJuc
              exact ⟨st2, uc2, hWf2, hExt2, by omega, fperm% hSlSfv3⟩
        · ftactic =>
          have hRl0 : rl.toNat = 0 := by
            have : (0 : BitVec 64).toNat = 0 := rfl; omega
          refine ⟨stJ, ucCs, hWfJ, vkAlgArenaExtends_refl stJ, ⟨fun ⟨jj, ii, hjj, hii, hne⟩ => ?_⟩,
            hmJH.val⟩
          by_cases hjE : jj = j.toNat
          · subst hjE; exfalso; apply hne
            rw [vkAlgGridToPoly2_getD, ite_eq_left ⟨hJLt, hii⟩]
            have hLt : j.toNat * 13 + ii < hGrid.length := by rw [hGLenH]; omega
            have hIn := hHIn j.toNat ii hJLt hii hLt
            have hL0 := hZeroR ii (by omega) hii
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some] at hL0 ⊢
            exact (vkAlgNumVal_eq_zero_iff hIn.2).mpr hL0
          · exact hUcPosJ.val ⟨jj, ii, by omega, hii, hne⟩
    ftactic =>
    have hJEq : j.toNat = dMax := by
      have := vkAlg_bv64_ofNat_toNat (n := dMax) (by omega); omega
    exact hOk stJ ucCs mlJ hWfJ hExtJ (fun hex => hUcPosJ.val (by rwa [hJEq])) hmJH.val

private abbrev VkUcontLoop2State (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr
    polysPtr : BitVec 64) (dMax outSu : Nat) (olu olv : BitVec 64) (st : VkAlgArenaState)
    (outG : List VkAlgNumModel) (mH mUc mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
  VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆
  array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
  VkAlgNumArrayAt outCPtr outG ⋆
  VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (dMax * outSu)))
    (4 * ((vkAlgMaxBivLen - dMax) * outSu)) ⋆
  VkAlgWordSlots numsPtr (4 * 33) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 132) ⋆
  VkAlgWordSlots polysPtr (4 * 5) ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
    (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
    (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
  Eq mH ⋆ Eq mUc ⋆ Eq mR

private theorem vk_vc_ucont_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hDiv : Γ.Has "brep_vkalg_poly1_div_exact" brepVkAlgPoly1DivExactSpec)
    {arenaPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr
     olu olv : BitVec 64} {nCap pCap bCap rCap hMaxU dMax outSu ucPad : Nat}
    {st1 : VkAlgArenaState} {hGrid ucCs outG0 : List VkAlgNumModel} {mH mUc mR m0 : Mem 64}
    {hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 : Ty.bool = Ty.bool}
    (hWf1 : st1.Wf) (hOutSuLe : outSu ≤ 13) (hG0Len : outG0.length = dMax * outSu)
    (hHIn1 : VkAlgPoly2GridInArena st1 hMaxU dMax 13 hGrid)
    (hHRo : VkAlgPoly2RoAt (bivsPtr + 32#64) hMaxU dMax 13 hGrid mH)
    (hUcIn1 : ∀ x ∈ ucCs, VkAlgNumInArena st1 x)
    (hUcRo : VkAlgPoly1RoAt (polysPtr + BitVec.ofNat 64 (32 * 21)) ⟨ucCs, 33, ucPad⟩ mUc)
    (hScrR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hm0 : VkUcontLoop2State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
      dMax outSu olu olv st1 outG0 mH mUc mR m0)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (outG : List VkAlgNumModel) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st1.Extends st' → outG.length = dMax * outSu →
      VkUcontLoop2State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
        dMax outSu olu olv st' outG mH mUc mR m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outMaxU : BitVec 64) (outG : List VkAlgNumModel)
      (m' : Mem 64), st'.Wf → st1.Extends st' → outMaxU.toNat ≤ outSu →
      outG.length = dMax * outSu → VkAlgPoly2GridInArena st' outMaxU.toNat dMax outSu outG →
      (∀ jj, jj < dMax →
        vkAlgPoly1Eq
          (vkAlgPoly1Mul
            ((vkAlgGridToPoly2 st'.limbs outMaxU.toNat dMax outSu outG).getD jj [])
            (ucCs.map (vkAlgNumVal st1.limbs)))
          ((vkAlgGridToPoly2 st1.limbs hMaxU dMax 13 hGrid).getD jj [])) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆
       array64 outPtr [outCPtr, outMaxU, BitVec.ofNat 64 dMax, BitVec.ofNat 64 outSu] ⋆
       VkAlgNumArrayAt outCPtr outG ⋆
       VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (dMax * outSu)))
         (4 * ((vkAlgMaxBivLen - dMax) * outSu)) ⋆
       VkAlgWordSlots numsPtr (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 132) ⋆
       VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
         (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
         (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
       Eq mH ⋆ Eq mUc ⋆ Eq mR) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js => Blocks.cons (fun pj =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pj.fst)
            (Arg.var (BitVec.ofNat 64 dMax))) fun cj => Expr.jnz (Arg.var cj.fst)
            (eCTrimRow (hc1 := hc2) (hc2 := hc3) (bivsPtr + 32#64) pj.fst (BitVec.ofNat 64 hMaxU)
              fun prl =>
                Expr.group (sig := [[]])
                  (fun _ => Blocks.cons (fun _ =>
                    eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20))) (Arg.imm 8) fun ps8 =>
                    Expr.load i64 (Arg.var ps8) fun sLen =>
                    eCAdd (Arg.var outPtr) (Arg.imm 24) fun po24 =>
                    Expr.load i64 (Arg.var po24) fun oSu =>
                    Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc7) (Arg.var sLen)
                      (Arg.var oSu)) fun cgt => Expr.jnz (Arg.var cgt.fst)
                      (Expr.ret (Arg.imm 5, ()))
                      (Expr.group (sig := [[i64]])
                        (fun _ => Blocks.cons (fun pmu =>
                          eCFillRowOut (hc1 := hc9) (hc2 := hc10) outPtr
                            (polysPtr + BitVec.ofNat 64 (32 * 20)) pj.fst
                            (BitVec.ofNat 64 st1.len)
                            (eCAdd (Arg.var pj.fst) (Arg.imm 1) fun j1 =>
                             Expr.jump Js.fst (Arg.var j1, Arg.var pmu.fst, ()))) Blocks.nil)
                        (fun Jmu =>
                          eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20))) (Arg.imm 8)
                            fun ps8c =>
                          Expr.load i64 (Arg.var ps8c) fun sLenC =>
                          Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc8) (Arg.var sLenC)
                            (Arg.var pj.snd.fst)) fun cmu => Expr.jnz (Arg.var cmu.fst)
                            (eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20))) (Arg.imm 8)
                               fun ps8d =>
                             Expr.load i64 (Arg.var ps8d) fun sLenD =>
                             Expr.jump Jmu.fst (Arg.var sLenD, ()))
                            (Expr.jump Jmu.fst (Arg.var pj.snd.fst, ()))))) Blocks.nil)
                  (fun Jdv =>
                    Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc4) (Arg.var prl.fst)
                      (Arg.imm 0)) fun cr0 => Expr.jnz (Arg.var cr0.fst)
                      (eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20))) (Arg.imm 8)
                         fun ps8z =>
                       Expr.store (t := i64) (Arg.imm 0) (Arg.var ps8z) (Expr.jump Jdv.fst ()))
                      (eCCopyRowToPv (hc := hc5) (bivsPtr + 32#64)
                        (polysPtr + BitVec.ofNat 64 (32 * 19)) pj.fst prl.fst fun _ =>
                        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                          "brep_vkalg_poly1_div_exact"
                          (Arg.var arenaPtr,
                           Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19)),
                           Arg.var (polysPtr + BitVec.ofNat 64 (32 * 21)),
                           Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20)),
                           Arg.var scrPtr, ()) fun rc =>
                        eCChkRc (hc := hc6) rc.fst (Expr.jump Jdv.fst ()))))
            (eCAdd (Arg.var outPtr) (Arg.imm 8) fun po8 =>
             Expr.store (t := i64) (Arg.var pj.snd.fst) (Arg.var po8)
               (eCAdd (Arg.var outPtr) (Arg.imm 16) fun po16 =>
                Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 dMax)) (Arg.var po16)
                  (Expr.ret (Arg.imm 1, ()))))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ()))) m0 := by
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have ⟨_, hHMax13, _, hDMax13, hGLenH, _⟩ := hHRo
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (j, outMaxU, ()) mlJ =>
      j.toNat ≤ dMax ∧ outMaxU.toNat ≤ outSu ∧
      ∃ (stJ : VkAlgArenaState) (outG : List VkAlgNumModel),
        stJ.Wf ∧ st1.Extends stJ ∧ outG.length = dMax * outSu ∧
        (∀ jj kk, jj < j.toNat → kk < outSu → ∀ h : jj * outSu + kk < outG.length,
          VkAlgNumInArena stJ (outG[jj * outSu + kk]'h)) ∧
        VkAlgHide (
          (∀ jj kk, jj < j.toNat → outMaxU.toNat ≤ kk → kk < outSu →
            vkAlgNumVal stJ.limbs (outG.getD (jj * outSu + kk) default) = 0) ∧
          (∀ jj, jj < j.toNat →
            vkAlgPoly1Eq
              (vkAlgPoly1Mul
                ((List.range outSu).map fun kk =>
                  vkAlgNumVal stJ.limbs (outG.getD (jj * outSu + kk) default))
                (ucCs.map (vkAlgNumVal st1.limbs)))
              ((vkAlgGridToPoly2 st1.limbs hMaxU dMax 13 hGrid).getD jj []))) ∧
        VkUcontLoop2State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
          dMax outSu olu olv stJ outG mH mUc mR mlJ)
    (μ := fun (j, _, ()) => dMax - j.toNat)
  · fjump
    exact ⟨Nat.zero_le _, Nat.zero_le _, st1, outG0, hWf1, vkAlgArenaExtends_refl st1, hG0Len,
      fun _ _ h0 => by simp at h0,
      ⟨fun _ _ h0 => by simp at h0, fun _ h0 => by simp at h0⟩, hm0H.val⟩
  rename_i mlJ ihJ hJLe hOMaxLe stJ outG hWfJ hExtJ hGLenJ hGInJ hGValJ hmJ
  have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hJLt : j.toNat < dMax := by
        have := vkAlg_bv64_ofNat_toNat (n := dMax) (by omega); omega
      have hJ1 : (j + 1).toNat = j.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      (try dsimp only)
      apply vk_vc_ucont_trim_row_wp rfl hJLt hHRo (fperm% hmJH.val)
      intro rl hRlLe hTopPos hZeroR
      apply wp_join_group (ts := []) (P := fun () mA =>
        ∃ (stA : VkAlgArenaState) (sfvCs : List VkAlgNumModel), stA.Wf ∧ stJ.Extends stA ∧
          VkAlgHide (vkAlgPoly1Eq
            (vkAlgPoly1Mul (sfvCs.map (vkAlgNumVal stA.limbs)) (ucCs.map (vkAlgNumVal st1.limbs)))
            ((vkAlgGridToPoly2 st1.limbs hMaxU dMax 13 hGrid).getD j.toNat [])) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆
           VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆
           array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
           VkAlgNumArrayAt outCPtr outG ⋆
           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (dMax * outSu)))
             (4 * ((vkAlgMaxBivLen - dMax) * outSu)) ⋆
           VkAlgWordSlots numsPtr (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 132) ⋆
           VkAlgWordSlots polysPtr (4 * 5) ⋆
           VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
             (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
           VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20))
             (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 stA sfvCs ⋆
           Eq mH ⋆ Eq mUc ⋆ Eq mR) mA)
      · rintro _Jdv ⟨⟩ mA ⟨stA, sfvCs, hWfA, hExtA, hDivRowH, hmA⟩
        have hExt1A := vkAlgArenaExtends_trans hExtJ hExtA
        obtain ⟨mSfv, sfvPad, hSfvMA, hSfvInA, _, hSfvRoA, hmAFr⟩ := vk_vc_poly1_freeze
          (fperm% hmA : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33
            stA sfvCs ⋆ _) mA)
        have hSfvRoAL := vkAlgPoly1RoAt_lift (fperm% hmAFr : (_ ⋆ Eq mSfv) mA) hSfvRoA
        rcases hSfvRoAL with ⟨_, hSfvCap, _, _, _, hLdSfvLenA, _, _, _⟩
        dsimp only at hSfvCap hLdSfvLenA
        have hLdOSuA : loadVal mA i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := by
          simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAFr : (array64 outPtr _ ⋆ _) mA)
        have hmAFrH : VkAlgHide _ := ⟨hmAFr⟩; clear hmA hmAFr
        sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdSfvLenA; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdOSuA; sym =>
          fsteps_nogrp
          · ftactic =>
            have hUnS := vkAlg_sep_eq_to_pred hSfvMA (fperm% hmAFrH.val : (_ ⋆ Eq mSfv) mA)
            have hSlS := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnS :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 stA sfvCs ⋆ _) mA)
            exact hErr 5#64 stA outG mA vkAlg_statusOk_5 (by decide) hWfA hExt1A hGLenJ
              (fperm% hSlS)
          ftactic =>
          have hSfvLeSu : sfvCs.length ≤ outSu := by
            have := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega)
            have := vkAlg_bv64_ofNat_toNat (n := outSu) (by omega); omega
          apply wp_join_group (ts := [i64]) (P := fun (omu', ()) mB =>
            mB = mA ∧ omu'.toNat ≤ outSu ∧ outMaxU.toNat ≤ omu'.toNat ∧ sfvCs.length ≤ omu'.toNat)
          · rintro _Jmu ⟨omu', ⟨⟩⟩ _ ⟨rfl, hOmuLe', hOmuGeOld, hOmuGeS⟩
            have hGInA : ∀ jj kk, jj < j.toNat → kk < outSu → ∀ h : jj * outSu + kk < outG.length,
                VkAlgNumInArena stA (outG[jj * outSu + kk]'h) := fun jj kk hjj hkk h =>
              (vkAlgNumInArena_extends hWfJ hWfA hExtA (hGInJ jj kk hjj hkk h)).1
            have hOutRo : ∀ mF,
                (array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
                 VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆
                 VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆
                 VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (dMax * outSu)))
                   (4 * ((vkAlgMaxBivLen - dMax) * outSu)) ⋆
                 VkAlgWordSlots numsPtr (4 * 33) ⋆
                 VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 132) ⋆
                 VkAlgWordSlots polysPtr (4 * 5) ⋆
                 VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
                   (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
                 Eq mH ⋆ Eq mUc ⋆ Eq mR) mF →
                loadVal mF i64 outPtr = some outCPtr ∧
                loadVal mF i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := fun mF hmF =>
              ⟨by simpa using loadVal_array64 (i := 0) (by simp)
                    (fperm% hmF : (array64 outPtr _ ⋆ _) mF),
               by simpa using loadVal_array64 (i := 3) (by simp)
                    (fperm% hmF : (array64 outPtr _ ⋆ _) mF)⟩
            sym => fsteps_nogrp; ftactic =>
            apply vk_vc_ucont_fill_row_wp hCopy (outPtr := outPtr) (outCPtr := outCPtr)
              (sfvPtr := polysPtr + BitVec.ofNat 64 (32 * 20)) (jBv := j) (z0 := st1.len)
              hWfA (by omega) hOutSuLe hJLt hGLenJ rfl (by have := hExt1A.2.1; omega) hSfvInA
              hSfvRoA hGInA hOutRo (fperm% hmAFrH.val)
            intro outG' m3 hGLen3 hGIn3 hG3Old hG3New hm3
            have hUnS3 := vkAlg_sep_eq_to_pred hSfvMA (fperm% hm3 : (_ ⋆ Eq mSfv) m3)
            have hSlS3 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnS3 :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 stA sfvCs ⋆ _) m3)
            have hSlS3H : VkAlgHide _ := ⟨hSlS3⟩; clear hm3 hUnS3 hSlS3
            have hValNext : VkAlgHide (
                (∀ jj kk, jj < (j + 1).toNat → omu'.toNat ≤ kk → kk < outSu →
                  vkAlgNumVal stA.limbs (outG'.getD (jj * outSu + kk) default) = 0) ∧
                (∀ jj, jj < (j + 1).toNat →
                  vkAlgPoly1Eq
                    (vkAlgPoly1Mul
                      ((List.range outSu).map fun kk =>
                        vkAlgNumVal stA.limbs (outG'.getD (jj * outSu + kk) default))
                      (ucCs.map (vkAlgNumVal st1.limbs)))
                    ((vkAlgGridToPoly2 st1.limbs hMaxU dMax 13 hGrid).getD jj []))) :=
              ⟨fun jj kk hjj hkk1 hkk2 => by
                rw [hJ1] at hjj
                by_cases hjE : jj = j.toNat
                · subst hjE; rw [hG3New kk hkk2, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (by simp; omega), Option.getD_none]
                · rw [hG3Old jj kk (by omega) hkk2]
                  have hLt : jj * outSu + kk < outG.length := by
                    rw [hGLenJ]
                    have h1 : jj * outSu + kk < (jj + 1) * outSu := by
                      rw [Nat.add_mul, Nat.one_mul]; omega
                    have h2 : (jj + 1) * outSu ≤ dMax * outSu := Nat.mul_le_mul_right _ (by omega)
                    omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some,
                    (vkAlgNumInArena_extends hWfJ hWfA hExtA (hGInJ jj kk (by omega) hkk2 hLt)).2,
                    ← Option.getD_some (a := outG[jj * outSu + kk]'hLt) (b := default),
                    ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
                  exact hGValJ.val.1 jj kk (by omega) (by omega) hkk2,
              fun jj hjj => by
                rw [hJ1] at hjj
                by_cases hjE : jj = j.toNat
                · subst hjE
                  have hRowEq : vkAlgPoly1Eq
                      ((List.range outSu).map fun kk =>
                        vkAlgNumVal stA.limbs (outG'.getD (j.toNat * outSu + kk) default))
                      (sfvCs.map (vkAlgNumVal stA.limbs)) := by
                    rw [vkAlgPoly1Eq_iff_getD]; intro i
                    by_cases hi : i < outSu
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
                        Option.getD_some, List.getElem_map, List.getElem_range, hG3New i hi]
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
                        Option.getD_none, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_none (by simp; omega), Option.getD_none]
                  exact vkAlgPoly1Eq_trans (vk_vc_mul_congr_left hRowEq) hDivRowH.val
                · have hMapEq : (List.range outSu).map (fun kk =>
                      vkAlgNumVal stA.limbs (outG'.getD (jj * outSu + kk) default)) =
                      (List.range outSu).map (fun kk =>
                        vkAlgNumVal stJ.limbs (outG.getD (jj * outSu + kk) default)) := by
                    apply List.map_congr_left; intro kk hkk
                    have hkkO : kk < outSu := List.mem_range.mp hkk
                    rw [hG3Old jj kk (by omega) hkkO]
                    have hLt : jj * outSu + kk < outG.length := by
                      rw [hGLenJ]
                      have h1 : jj * outSu + kk < (jj + 1) * outSu := by
                        rw [Nat.add_mul, Nat.one_mul]; omega
                      have h2 : (jj + 1) * outSu ≤ dMax * outSu := Nat.mul_le_mul_right _ (by omega)
                      omega
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some]
                    exact (vkAlgNumInArena_extends hWfJ hWfA hExtA
                      (hGInJ jj kk (by omega) hkkO hLt)).2
                  rw [hMapEq]; exact hGValJ.val.2 jj (by omega)⟩
            sym =>
              fsteps_nogrp
              · ftactic => rw [hJ1]; omega
              · ftactic =>
                exact ⟨by rw [hJ1]; omega, hOmuLe', stA, outG', hWfA, hExt1A, hGLen3,
                  fun jj kk hjj hkk h => hGIn3 jj kk (by rw [hJ1] at hjj; exact hjj) hkk h,
                  hValNext, fperm% hSlS3H.val⟩
          intro Jmu hJmu
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSfvLenA; sym =>
            fsteps_nogrp
            · ftactic =>
              have hSGt : outMaxU.toNat < sfvCs.length := by
                have := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega); omega
              apply vkAlg_wp_load64 hLdSfvLenA; sym => fsteps_nogrp; ftactic =>
              exact ⟨rfl, by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact hSfvLeSu,
                by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega,
                by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact Nat.le_refl _⟩
            · ftactic =>
              have hSLe : sfvCs.length ≤ outMaxU.toNat := by
                have := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega); omega
              exact ⟨rfl, hOMaxLe, Nat.le_refl _, hSLe⟩
      intro Jdv hJdv
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hRl0 : rl = 0 := by assumption
          have hRl0N : rl.toNat = 0 := by rw [hRl0]; rfl
          obtain ⟨okZ, hmZ⟩ := vk_vc_poly1_zero_ok (st := stJ) (fperm% hmJH.val :
            (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 ⋆ _) mlJ)
          have hmZH : VkAlgHide _ := ⟨hmZ⟩; clear hmZ
          apply vkAlg_wp_store64_imm okZ
          apply hJdv
          have hRow0 : vkAlgPoly1Eq []
              ((vkAlgGridToPoly2 st1.limbs hMaxU dMax 13 hGrid).getD j.toNat []) :=
            vk_vc_pv_eq_hrow (pvCs := []) (rl := 0) hJLt hHMax13 (Nat.zero_le _) hGLenH hHIn1 rfl
              (fun _ h0 => by omega) (fun ii _ hii => hZeroR ii (by omega) hii)
          exact ⟨stJ, [], hWfJ, vkAlgArenaExtends_refl stJ, ⟨hRow0⟩, fperm% hmZH.val⟩
        · ftactic =>
          have hRlPos : 0 < rl.toNat := by
            have hNe : rl ≠ 0 := by assumption
            exact Nat.pos_of_ne_zero (fun h0 => hNe (BitVec.eq_of_toNat_eq (by simpa using h0)))
          have hHInJ := vkAlgPoly2GridInArena_extends hWf1 hWfJ hExtJ hHIn1
          (try dsimp only)
          apply vk_vc_ucont_copy_row_to_pv_wp hCopy
            (pvPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
            (pvCPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) hJLt hRlLe hRlPos hHRo hHInJ
            (hTopPos hRlPos) (fperm% hmJH.val)
          intro _kEnd pvCs m1 hPvLen1 hPvVals1 hm1
          obtain ⟨mPv, pvPad, hPvM1, hPvIn1, _, hPvRo1, hm1Fr⟩ := vk_vc_poly1_freeze
            (fperm% hm1 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33
              stJ pvCs ⋆ _) m1)
          have hUcInJ := (vkAlgListNumInArena_extends hWf1 hWfJ hExtJ hUcIn1).1
          apply vk_vc_call_divex_chk hDiv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
            (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2621)) (numsPtr := numsPtr)
            (polysPtr := polysPtr) (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (outCap := 33)
            (pa := ⟨pvCs, 33, pvPad⟩) (pb := ⟨ucCs, 33, ucPad⟩) hPvIn1 hUcInJ (fperm% hm1Fr)
            (fun mF hmF =>
              ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mPv) mF) hPvRo1,
               vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mUc) mF) hUcRo,
               vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
            (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
              have hUnPv := vkAlg_sep_eq_to_pred hPvM1 (fperm% hmE : (_ ⋆ Eq mPv) mE)
              have hSlPv := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnPv :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) mE)
              exact hErr rcE stE outG mE hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtJ hExtE)
                hGLenJ (fperm% hSlPv))
          intro st2 sfvCs m2 hWf2 hExt2 hDivEq2 hm2
          have hUnPv2 := vkAlg_sep_eq_to_pred hPvM1 (fperm% hm2 : (_ ⋆ Eq mPv) m2)
          have hSlPv2 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnPv2 :
            (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) m2)
          have hRowEq : vkAlgPoly1Eq (pvCs.map (vkAlgNumVal stJ.limbs))
              ((vkAlgGridToPoly2 st1.limbs hMaxU dMax 13 hGrid).getD j.toNat []) := by
            have hGExt := vkAlgGridToPoly2_extends hWf1 hWfJ hExtJ hHMax13 hGLenH hHIn1
            rw [← hGExt]
            exact vk_vc_pv_eq_hrow hJLt hHMax13 hRlLe hGLenH hHInJ hPvLen1 hPvVals1 hZeroR
          have hDivRow : vkAlgPoly1Eq
              (vkAlgPoly1Mul (sfvCs.map (vkAlgNumVal st2.limbs)) (ucCs.map (vkAlgNumVal st1.limbs)))
              ((vkAlgGridToPoly2 st1.limbs hMaxU dMax 13 hGrid).getD j.toNat []) := by
            have hUcExt := vkAlgNumVal_map_extends hWf1 hWfJ hExtJ hUcIn1
            dsimp only [VkAlgPoly1Model.toIntList] at hDivEq2
            rw [hUcExt] at hDivEq2
            exact vkAlgPoly1Eq_trans hDivEq2 hRowEq
          sym => fsteps_nogrp; ftactic => exact ⟨st2, sfvCs, hWf2, hExt2, ⟨hDivRow⟩, fperm% hSlPv2⟩
    ftactic =>
    have hJEq : j.toNat = dMax := by
      have := vkAlg_bv64_ofNat_toNat (n := dMax) (by omega); omega
    obtain ⟨okLu, hmLu⟩ := store_array64 outMaxU (i := 1) (by simp)
      (fperm% hmJH.val : (array64 outPtr _ ⋆ _) mlJ)
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at okLu hmLu
    obtain ⟨okLv, hmLv⟩ := store_array64 (BitVec.ofNat 64 dMax) (i := 2) (by simp) hmLu
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] at okLv hmLv
    have hmLvH : VkAlgHide _ := ⟨hmLv⟩; clear hmLu hmLv
    have hOkH : VkAlgHide _ := ⟨hOk⟩; clear hOk
    apply vkAlg_wp_store64 okLu; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64 okLv; sym => fsteps_nogrp; ftactic =>
    have hFinalEq : ∀ jj, jj < dMax →
        vkAlgPoly1Eq
          (vkAlgPoly1Mul
            ((vkAlgGridToPoly2 stJ.limbs outMaxU.toNat dMax outSu outG).getD jj [])
            (ucCs.map (vkAlgNumVal st1.limbs)))
          ((vkAlgGridToPoly2 st1.limbs hMaxU dMax 13 hGrid).getD jj []) := fun jj hjj => by
      have hRow : (vkAlgGridToPoly2 stJ.limbs outMaxU.toNat dMax outSu outG).getD jj [] =
          (List.range outMaxU.toNat).map fun kk =>
            vkAlgNumVal stJ.limbs (outG.getD (jj * outSu + kk) default) := by
        unfold vkAlgGridToPoly2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjj]), Option.getD_some,
          List.getElem_map, List.getElem_range]
      rw [hRow]
      exact vkAlgPoly1Eq_trans
        (vk_vc_mul_congr_left (vk_vc_row_eq_range hOMaxLe
          (fun kk hk1 hk2 => hGValJ.val.1 jj kk (by omega) hk1 hk2)))
        (hGValJ.val.2 jj (by omega))
    exact hOkH.val stJ outMaxU outG _ hWfJ hExtJ hOMaxLe hGLenJ
      (fun jj ii hjj hii h => hGInJ jj ii (by omega) (by omega) h) hFinalEq (fperm% hmLvH.val)

public theorem brep_vkalg_poly2_vsf_ucontent_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    (hDiv : Γ.Has "brep_vkalg_poly1_div_exact" brepVkAlgPoly1DivExactSpec) :
    ∀ xs m Q X, brepVkAlgPoly2VsfUcontentSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_vsf_ucontent.body xs m Q X := by
  dsimp [brep_vkalg_poly2_vsf_ucontent]
  rintro ⟨arenaPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_vsf_ucontent_body
  rcases hSpec with ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, hMaxU, dMax, outSu, st, hGrid, R, hm0, hRoR, hQ⟩
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp (fperm% hm0 : (_ ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
      VkAlgPoly2BufGridAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372)) 13
        st hMaxU dMax hGrid ⋆
      VkAlgWordSlots numsPtr (4 * 165) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
      VkAlgWordSlots polysPtr (4 * 5) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hScrR := hRoR mR hRm
  obtain ⟨hWf, _⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hmEq0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hSp16 := vk_vc_p16_split
    (fperm% hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ _) m)
  obtain ⟨mH, hHM, hHIn, hHRo, hmFrH⟩ := vk_vc_poly2_grid_freeze
    (fperm% hSp16 : (VkAlgPoly2BufGridAt (bivsPtr + 32#64) _ 13 st hMaxU dMax hGrid ⋆ _) m)
  have hSpN1 := vk_vc_pair_split_off (base := numsPtr) (off := 2588) (a := 33) (b := 66)
    (fperm% hmFrH)
  have hSpN2 := vk_vc_pair_split_off (base := numsPtr) (off := 2621) (a := 33) (b := 33)
    (fperm% hSpN1)
  have hSpP1 := vk_vc_pair_split_off (base := polysPtr) (off := 19) (a := 1) (b := 2) (fperm% hSpN2)
  have hSpP2 := vk_vc_pair_split_off (base := polysPtr) (off := 20) (a := 1) (b := 1) (fperm% hSpP1)
  have hScr0 := vkAlgScratchHdrRoAt_lift (fperm% hSpP2 : (_ ⋆ Eq mR) m) hScrR
  have hHRo0 := vkAlgPoly2RoAt_lift (fperm% hSpP2 : (_ ⋆ Eq mH) m) hHRo
  rcases hHRo0 with ⟨_, hHMax13, _, hDMax13, hGLenH, _, hLdHMax0, hLdDMax0, _, _⟩
  have hSpP2H : VkAlgHide _ := ⟨hSpP2⟩
  clear hm0 hmEq0 hOwn0 hSp16 hmFrH hSpN1 hSpN2 hSpP1 hSpP2
  have hIB1 := vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)
  have hIP19 := vkAlg_bv64_idx32_k (k := 19#64) (c := BitVec.ofNat 64 (32 * 19))
  have hIP20 := vkAlg_bv64_idx32_k (k := 20#64) (c := BitVec.ofNat 64 (32 * 20))
  have hIP21 := vkAlg_bv64_idx32_k (k := 21#64) (c := BitVec.ofNat 64 (32 * 21))
  have hI2588 := vkAlg_bv64_idx32_k (k := 2588#64) (c := BitVec.ofNat 64 (32 * 2588))
  have hI2621 := vkAlg_bv64_idx32_k (k := 2621#64) (c := BitVec.ofNat 64 (32 * 2621))
  have hI2654 := vkAlg_bv64_idx32_k (k := 2654#64) (c := BitVec.ofNat 64 (32 * 2654))
  -- Helper to close all scratch slots on error/exit
  have hCloseSlots : ∀ {stE : VkAlgArenaState} {P : Mem 64 → Prop} {mE : Mem 64},
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
       VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ P ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
         (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
         (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 21))
         (numsPtr + BitVec.ofNat 64 (32 * 2654)) 33 ⋆ Eq mH ⋆ Eq mR) mE →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆ P ⋆
       VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
       VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ R) mE :=
    fun {stE P mE} hmE => by
      have h16 := vk_vc_p12_join (fperm% hmE :
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
         VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) mE)
      have hUnH := vkAlg_sep_eq_to_pred hHM (fperm% h16 : (_ ⋆ Eq mH) mE)
      have hHW := vkAlgPoly2BufGridAt_to_words (fperm% hUnH :
        (VkAlgPoly2BufGridAt (bivsPtr + 32#64) _ 13 st hMaxU dMax hGrid ⋆ _) mE)
      rw [show vkAlgMaxBivLen * 13 = 169 by decide] at hHW
      have w1 := vkAlgPoly1BufSlot_to_words (fperm% hHW :
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 ⋆ _) mE)
      have w2 := vkAlgPoly1BufSlot_to_words (fperm% w1 :
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 ⋆ _) mE)
      have w3 := vkAlgPoly1BufSlot_to_words (fperm% w2 :
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 ⋆ _) mE)
      have jn1 := vk_vc_pair_join_off (base := numsPtr) (off := 2621) (a := 33) (b := 33)
        (fperm% w3)
      have jn2 := vk_vc_pair_join_off (base := numsPtr) (off := 2588) (a := 33) (b := 66)
        (fperm% jn1)
      have jp1 := vk_vc_pair_join_off (base := polysPtr) (off := 20) (a := 1) (b := 1) (fperm% jn2)
      have jp2 := vk_vc_pair_join_off (base := polysPtr) (off := 19) (a := 1) (b := 2) (fperm% jp1)
      exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% jp2 : (_ ⋆ Eq mR) mE))
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_bivs hScr0); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hIB1]
  apply vkAlg_wp_load64 hLdDMax0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdHMax0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_polys hScr0); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_polys hScr0); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_polys hScr0); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr0); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hIP19, hIP20, hIP21, hI2588]
  apply vk_vc_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
    (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (cap := 33) (Nat.le_refl _)
    (fperm% hSpP2H.val)
  intro m1 hm1
  have hScr1 := vkAlgScratchHdrRoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) m1) hScrR
  have hm1H : VkAlgHide _ := ⟨hm1⟩; clear hm1 hSpP2H hScr0
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr1); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hI2621]
  apply vk_vc_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 20))
    (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2621)) (cap := 33) (Nat.le_refl _) (fperm% hm1H.val)
  intro m2 hm2
  have hScr2 := vkAlgScratchHdrRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) m2) hScrR
  have hm2H : VkAlgHide _ := ⟨hm2⟩; clear hm2 hm1H hScr1
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr2); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hI2654]
  apply vk_vc_wp_init3_poly1_nil (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 21))
    (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2654)) (cap := 33) (st := st) (Nat.le_refl _)
    (fperm% hm2H.val)
  intro m3 hm3
  clear hm2H hScr2
  apply vk_vc_ucont_loop1_wp hCopy hPrim hGcd (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
    (outCPtr := outCPtr) (numsPtr := numsPtr) (polysPtr := polysPtr) (bivsPtr := bivsPtr)
    (ratsPtr := ratsPtr) (outSu := outSu) hWf hHIn hHRo hScrR (fperm% hm3)
    (fun rcE stE mE hRcE hNeE hWfE hExtE hmE =>
      hQ rcE stE mE hRcE hWfE hExtE (fun h => absurd h hNeE) (fun _ => hCloseSlots (fperm% hmE)))
  intro st1 ucCs m4 hWf1 hExt1 hUcPos1 hm4
  dsimp only [VkUcontLoop1State] at hm4
  obtain ⟨_, hmAr4⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hm4 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆ _) m4)
  obtain ⟨_, hLdZ0, _, _⟩ := vkAlg_arena_hdr_loads (fperm% hmAr4 : (array64 arenaPtr _ ⋆ _) m4)
  obtain ⟨mUc, ucPad, hUcM4, hUcIn4, hUcTop4, hUcRo4, hm4Fr⟩ := vk_vc_poly1_freeze
    (fperm% hm4 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 st1 ucCs ⋆ _) m4)
  have hSp165 := vk_vc_pair_split (base := numsPtr) (a := 33) (b := 132) (fperm% hm4Fr)
  obtain ⟨mO1, mO2, huO, hdjO, ⟨hOutSuLe, olu, olv, hOSep⟩, hO2⟩ := sep_iff.mp
    (fperm% hSp165 : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ _) m4)
  have hmOpenO : (array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
      VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ _) m4 :=
    fperm% (sep_iff.mpr ⟨mO1, mO2, huO, hdjO, hOSep, hO2⟩)
  have hSpOut := vkAlgWordSlots_split_sep (n := 4 * (vkAlgMaxBivLen * outSu)) (4 * (dMax * outSu))
    (by have := Nat.mul_le_mul_right outSu hDMax13; omega)
    (fperm% hmOpenO : (VkAlgWordSlots outCPtr _ ⋆ _) m4)
  rw [show 8 * (4 * (dMax * outSu)) = 32 * (dMax * outSu) by omega,
    show 4 * (vkAlgMaxBivLen * outSu) - 4 * (dMax * outSu) =
      4 * ((vkAlgMaxBivLen - dMax) * outSu) by rw [Nat.sub_mul, Nat.mul_sub]] at hSpOut
  obtain ⟨outG0, hOutG0Len, hmOut0⟩ := vkAlgWordSlots_to_numArray
    (fperm% hSpOut : (VkAlgWordSlots outCPtr (4 * (dMax * outSu)) ⋆ _) m4)
  have hHIn1 := vkAlgPoly2GridInArena_extends hWf hWf1 hExt1 hHIn
  have hmOut0H : VkAlgHide _ := ⟨hmOut0⟩
  clear hm4 hm4Fr hSp165 hmOpenO hSpOut hmOut0 hOSep hO2
  sym => fsteps_nogrp; ftactic =>
  apply vk_vc_ucont_loop2_wp hCopy hDiv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
    (outCPtr := outCPtr) (numsPtr := numsPtr) (polysPtr := polysPtr) (bivsPtr := bivsPtr)
    (ratsPtr := ratsPtr) (olu := olu) (olv := olv) hWf1 (by omega) hOutG0Len hHIn1 hHRo hUcIn4
    hUcRo4 hScrR (fperm% hmOut0H.val)
    (fun rcE stE outGE mE hRcE hNeE hWfE hExtE hGLenE hmE => by
      have hJ165 := vk_vc_pair_join (base := numsPtr) (a := 33) (b := 132) (fperm% hmE)
      have hUnUc := vkAlg_sep_eq_to_pred hUcM4 (fperm% hJ165 : (_ ⋆ Eq mUc) mE)
      have hSlUc := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnUc :
        (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 st1 ucCs ⋆ _) mE)
      have hGW := vkAlgNumArrayAt_to_wordSlots_sep
        (fperm% hSlUc : (VkAlgNumArrayAt outCPtr outGE ⋆ _) mE)
      rw [hGLenE] at hGW
      have hJOut := vkAlgWordSlots_join_sep (n := 4 * (vkAlgMaxBivLen * outSu))
        (4 * (dMax * outSu)) (by have := Nat.mul_le_mul_right outSu hDMax13; omega)
        (by rw [show 8 * (4 * (dMax * outSu)) = 32 * (dMax * outSu) by omega,
              show 4 * (vkAlgMaxBivLen * outSu) - 4 * (dMax * outSu) =
                4 * ((vkAlgMaxBivLen - dMax) * outSu) by rw [Nat.sub_mul, Nat.mul_sub]]
            exact fperm% hGW)
      obtain ⟨mA, mB, huA, hdjA, hA, hB⟩ := sep_iff.mp (fperm% hJOut :
        ((array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
          VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu))) ⋆ _) mE)
      have hSlotO : VkAlgPoly2BufSlot outPtr outCPtr outSu mA := ⟨hOutSuLe, olu, olv, hA⟩
      have hPackE := sep_iff.mpr ⟨mA, mB, huA, hdjA, hSlotO, hB⟩
      exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt1 hExtE) (fun h => absurd h hNeE)
        (fun _ => hCloseSlots (fperm% hPackE)))
    (fun st2 outMaxU outG2 m5 hWf2 hExt2 hOMaxLe hGLen2 hGIn2 hDivFinal hm5 => by
      have hJ165 := vk_vc_pair_join (base := numsPtr) (a := 33) (b := 132) (fperm% hm5)
      have hUnUc := vkAlg_sep_eq_to_pred hUcM4 (fperm% hJ165 : (_ ⋆ Eq mUc) m5)
      have hSlUc := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnUc :
        (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 st1 ucCs ⋆ _) m5)
      have hOMBv : outMaxU = BitVec.ofNat 64 outMaxU.toNat :=
        BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
      rw [hOMBv] at hSlUc
      obtain ⟨mA, mB, huA, hdjA, hA, hB⟩ := sep_iff.mp (fperm% hSlUc :
        ((array64 outPtr [outCPtr, BitVec.ofNat 64 outMaxU.toNat, BitVec.ofNat 64 dMax,
            BitVec.ofNat 64 outSu] ⋆
          VkAlgNumArrayAt outCPtr outG2 ⋆
          VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (dMax * outSu)))
            (4 * ((vkAlgMaxBivLen - dMax) * outSu))) ⋆ _) m5)
      have hP2O : VkAlgPoly2BufGridAt outPtr outCPtr outSu st2 outMaxU.toNat dMax outG2 mA :=
        ⟨hOMaxLe, hOutSuLe, hDMax13, hGLen2, hGIn2, hA⟩
      have hPackO := sep_iff.mpr ⟨mA, mB, huA, hdjA, hP2O, hB⟩
      have hGExt := vkAlgGridToPoly2_extends hWf hWf1 hExt1 hHMax13 hGLenH hHIn
      exact hQ 1#64 st2 m5 vkAlg_statusOk_1 hWf2 (vkAlgArenaExtends_trans hExt1 hExt2)
        (fun _ => ⟨outMaxU.toNat, dMax, outG2, ucCs.map (vkAlgNumVal st1.limbs), rfl,
          fun hex => ⟨vk_vc_poly1_norm_ne_of_top hUcIn4 (hUcPos1 hex) (hUcTop4 (hUcPos1 hex)),
            fun jj hjj => by rw [hMaxB, ← hGExt]; exact hDivFinal jj hjj⟩,
          hCloseSlots (fperm% hPackO)⟩) (fun h => absurd rfl h))

#assert_std3 brep_vkalg_poly2_vsf_interp_wp
#assert_std3 brep_vkalg_poly2_vsf_ucontent_wp

end LeanQbe.T.Examples.BRep.Proofs
