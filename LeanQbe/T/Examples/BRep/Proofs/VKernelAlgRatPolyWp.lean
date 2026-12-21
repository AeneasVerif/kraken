/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgDivWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgGcdBallWp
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
# Rational Comparison, Homogeneous Horner Eval, & Formal Derivative WPs
  (`BRep/Proofs/VKernelAlgRatPolyWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_rat_cmp_wp` (exact cross-multiplied rational comparison)
2. `brep_vkalg_poly1_eval_rat_sgn_wp` (exact homogeneous Horner evaluation sign)
3. `brep_vkalg_poly1_deriv_wp` (exact formal polynomial derivative with trailing-zero trim)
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

/-! ## 1. Reusable `Poly1RoAt` & `Prefix12` Helpers -/

public theorem vkAlg_poly1Ro_elem_at {pPtr cPtr : BitVec 64} {poly : VkAlgPoly1Model}
    {mR m mF : Mem 64} {P1 P2 : Mem 64 → Prop} {i : Nat} (hi : i < poly.coeffs.length)
    (hPRoR : VkAlgPoly1RoAt pPtr poly mR)
    (hm1 : (P1 ⋆ Eq mR) m) (hLdC : loadVal m i64 pPtr = some cPtr)
    (hmF : (P2 ⋆ Eq mR) mF) :
    VkAlgNumRoAt (cPtr + BitVec.ofNat 64 (32 * i)) (poly.coeffs[i]'hi) mF := by
  have hPF := vkAlgPoly1RoAt_lift hmF hPRoR
  rcases hPF with ⟨cPtrF, _, _, _, hLdCF, _, _, _, _, hArrF⟩
  have hEqC : cPtrF = cPtr := by
    rcases hPRoR with ⟨c0, _, _, _, l0, _⟩
    have h1 := loadVal_frame (fperm% hm1 : (Eq mR ⋆ _) m) l0
    have h2 := loadVal_frame (fperm% hmF : (Eq mR ⋆ _) mF) l0
    rw [hLdC] at h1; cases h1; rw [hLdCF] at h2; cases h2; rfl
  rw [← hEqC]; exact hArrF i hi

public theorem vkAlg_prefix12_open_limbs {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 16 ⋆
     VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
     VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
     VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ R) m := by
  have h := vkAlg_prefix12_open4 hm
  unfold VkAlgArenaPrefixAt at h; exact fperm% h

public theorem vkAlg_prefix12_close_limbs {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 16 ⋆
           VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
           VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
           VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m := by
  have h4 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ R) m := by
    unfold VkAlgArenaPrefixAt; exact fperm% hm
  exact vkAlg_prefix12_close4 h4

public theorem vkAlgNumInArena_zeroPad {st : VkAlgArenaState} {n : VkAlgNumModel}
    (h : VkAlgNumInArena st n) : VkAlgNumInArena st ⟨n.off, n.len, n.neg, 0⟩ :=
  ⟨h.1, vkAlgNumWf_mk h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩

private structure VkRatHide (P : Prop) : Prop where
  val : P

/-! ## 2. Function 9a: `brep_vkalg_rat_cmp_wp` -/

public theorem brep_vkalg_rat_cmp_wp (Γ : Env)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hCmp : Γ.Has "brep_vkalg_bi_cmp" brepVkAlgBiCmpSpec) :
    ∀ xs m Q X, brepVkAlgRatCmpSpec xs m Q X →
      Func.wp Γ brep_vkalg_rat_cmp.body xs m Q X := by
  dsimp [brep_vkalg_rat_cmp]
  rintro ⟨arenaPtr, aPtr, bPtr, cmpOutPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, oldCmp, R, hInAN, hInAD, hInBN, hInBD, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      cell64 cmpOutPtr oldCmp) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      cell64 cmpOutPtr oldCmp ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  have hARo := vkAlgRatRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hARoR
  have hBRo := vkAlgRatRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hBRoR
  have hP40 := vkAlg_prefix12_open_limbs
    (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hRet3 : Q (3#64, ()) m :=
    hQ 3#64 st m (Or.inr (Or.inl rfl)) hWf (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm0)
  have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
  have hI5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
  unfold Func.wp brep_vkalg_rat_cmp_body
  apply vkAlg_wp_load64_add hARo.2.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic => exact hRet3
    · ftactic =>
      apply vkAlg_wp_load64_add hARo.2.2.2.2.2.2.2.1; sym =>
        fsteps_nogrp
        · ftactic => exact hRet3
        · ftactic =>
          apply vkAlg_wp_load64_add hBRo.2.2.2.2.2.2.1; sym =>
            fsteps_nogrp
            · ftactic => exact hRet3
            · ftactic =>
              apply vkAlg_wp_load64_add hBRo.2.2.2.2.2.2.2.1; sym =>
                fsteps_nogrp
                · ftactic => exact hRet3
                · ftactic =>
                  have haDPos := vkAlg_bv64_ne0_pos
                    (by assumption : BitVec.ofNat 64 a.den.len ≠ 0#64)
                  have haDNeg := vkAlg_bv64_eq0_nat hARo.2.2.2.1 (by assumption)
                  have hbDPos := vkAlg_bv64_ne0_pos
                    (by assumption : BitVec.ofNat 64 b.den.len ≠ 0#64)
                  have hbDNeg := vkAlg_bv64_eq0_nat hBRo.2.2.2.1 (by assumption)
                  clear hmAr0 hm0 hmEq0 hARo hBRo
                  (try dsimp only); rw [hI4]
                  apply wp_call_of_spec; apply hMul
                  dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
                  refine ⟨limbsPtr, tmpPtr, st, a.num, b.den, _, hInAN, hInBD, fperm% hP40,
                    fun mF hmF => ⟨vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hARoR.1,
                      vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hBRoR.2⟩, ?_⟩
                  intro rc1 st1 m1 hRc1 hWf1 hExt1 h1Ok h1Err
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hNe1 : rc1 ≠ 1#64 := by assumption
                      have h5 : rc1 = 5#64 := by
                        rcases hRc1 with rfl | rfl; exact absurd rfl hNe1; rfl
                      have h12 := vkAlg_prefix12_close_limbs (fperm% (h1Err h5))
                      exact hQ rc1 st1 m1 (Or.inr (Or.inr h5)) hWf1 hExt1
                        (fun h => absurd h hNe1)
                        (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm
                          (fperm% h12 : (_ ⋆ Eq mR) m1)))
                    · ftactic =>
                      obtain ⟨p1, hInP1, hValP1, hm1⟩ := h1Ok (by assumption)
                      obtain ⟨hInBN1, hVBN1⟩ := vkAlgNumInArena_extends hWf hWf1 hExt1 hInBN
                      obtain ⟨hInAD1, hVAD1⟩ := vkAlgNumInArena_extends hWf hWf1 hExt1 hInAD
                      (try dsimp only); rw [hI5]
                      apply wp_call_of_spec; apply hMul
                      dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
                      refine ⟨limbsPtr, tmpPtr, st1, b.num, a.den, _, hInBN1, hInAD1,
                        fperm% hm1,
                        fun mF hmF => ⟨vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hBRoR.1,
                          vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hARoR.2⟩, ?_⟩
                      intro rc2 st2 m2 hRc2 hWf2 hExt2 h2Ok h2Err
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hNe2 : rc2 ≠ 1#64 := by assumption
                          have h5 : rc2 = 5#64 := by
                            rcases hRc2 with rfl | rfl; exact absurd rfl hNe2; rfl
                          have hS1 := vkAlgNumAt_to_slot_sep
                            (fperm% (h2Err h5) : (VkAlgNumAt (tmpPtr + 128#64) p1 ⋆ _) m2)
                          have h12 := vkAlg_prefix12_close_limbs (fperm% hS1)
                          exact hQ rc2 st2 m2 (Or.inr (Or.inr h5))
                            hWf2 (vkAlgArenaExtends_trans hExt1 hExt2) (fun h => absurd h hNe2)
                            (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm
                              (fperm% h12 : (_ ⋆ Eq mR) m2)))
                        · ftactic =>
                          obtain ⟨p2, hInP2, hValP2, hm2⟩ := h2Ok (by assumption)
                          obtain ⟨hInP12, hVP12⟩ := vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInP1
                          obtain ⟨_, hmAr2⟩ := vkAlgArenaLimbsAt_open
                            (fperm% hm2 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st2 ⋆ _) m2)
                          have hLdLP2 : loadVal m2 i64 arenaPtr = some limbsPtr := by
                            simpa using loadVal_array64 (i := 0) (by simp)
                              (fperm% hmAr2 : (array64 arenaPtr _ ⋆ _) m2)
                          have hCap2 := hWf2.2.1; have hLLen2 := hWf2.2.2.1
                          have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
                          have hArrRo2 := vkAlgU64ArrayAt_to_ro (by omega)
                            (fperm% hmAr2 : (VkAlgU64ArrayAt limbsPtr st2.limbs ⋆ _) m2)
                          have hP1Ro := vkAlgNumAt_to_ro
                            (fperm% hm2 : (VkAlgNumAt (tmpPtr + 128#64) p1 ⋆ _) m2)
                          have hP2Ro := vkAlgNumAt_to_ro
                            (fperm% hm2 : (VkAlgNumAt (tmpPtr + 160#64) p2 ⋆ _) m2)
                          apply vkAlg_wp_load64 hLdLP2; sym => fsteps_nogrp; ftactic =>
                          (try dsimp only); rw [hI4, hI5]
                          apply wp_call_of_spec; apply hCmp
                          dsimp only [vals, Arg.val, brepVkAlgBiCmpSpec]
                          refine ⟨st2.limbs, p1, p2, hArrRo2, hP1Ro, hP2Ro, hInP12.2, hInP2.2, ?_⟩
                          obtain ⟨okC, hmC⟩ := store_cell64
                            (BitVec.ofInt 64 (vkAlgIntSign
                              (vkAlgNumVal st2.limbs p1 - vkAlgNumVal st2.limbs p2)))
                            (fperm% hm2 : (cell64 cmpOutPtr oldCmp ⋆ _) m2)
                          clear hmAr2 hm2
                          apply vkAlg_wp_store64 okC
                          have hS1 := vkAlgNumAt_to_slot_sep
                            (fperm% hmC : (VkAlgNumAt (tmpPtr + 128#64) p1 ⋆ _) _)
                          have hS2 := vkAlgNumAt_to_slot_sep
                            (fperm% hS1 : (VkAlgNumAt (tmpPtr + 160#64) p2 ⋆ _) _)
                          have h12 := vkAlg_prefix12_close_limbs (fperm% hS2)
                          have hCmpEq : vkAlgIntSign
                              (vkAlgNumVal st2.limbs p1 - vkAlgNumVal st2.limbs p2) =
                              vkAlgRatCmp (a.toRat st.limbs) (b.toRat st.limbs) := by
                            rw [hVP12, hValP1, hValP2, hVBN1, hVAD1]; rfl
                          rw [hCmpEq] at h12
                          exact hQ 1#64 st2 _ (Or.inl rfl) hWf2
                            (vkAlgArenaExtends_trans hExt1 hExt2)
                            (fun _ => ⟨haDPos, haDNeg, hbDPos, hbDNeg, by
                              dsimp only; rw [hCmpEq]
                              exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h12 : (_ ⋆ Eq mR) _))⟩)
                            (fun h => absurd rfl h)

/-! ## 3. Function 9: `brep_vkalg_poly1_eval_rat_sgn_wp` -/

private theorem vk_eval_one_in_arena {st : VkAlgArenaState}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩
    let r1 : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 r1 ∧ vkAlgNumVal st1.limbs r1 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := vkAlg_store_u64_1_wf hWf hFit (v := 1) (by decide) (by decide)
  exact ⟨h1, h2, h3, by unfold vkAlgNumVal; simp [h4]⟩

private theorem vk_eval_num_sign_of_fields {limbs : List Nat} {n : VkAlgNumModel}
    (hWf : VkAlgNumWf limbs n) :
    (n.len = 0 → vkAlgIntSign (vkAlgNumVal limbs n) = 0) ∧
    (0 < n.len → n.neg = 1 → vkAlgIntSign (vkAlgNumVal limbs n) = -1) ∧
    (0 < n.len → n.neg ≠ 1 → vkAlgIntSign (vkAlgNumVal limbs n) = 1) := by
  refine ⟨fun h0 => ?_, fun hp hn1 => ?_, fun hp hne1 => ?_⟩
  · rw [(vkAlgNumVal_eq_zero_iff hWf).mpr h0]; rfl
  · have hlt := (vkAlgNumVal_lt_zero_iff hWf).mpr ⟨hp, hn1⟩
    unfold vkAlgIntSign; split <;> omega
  · have hn0 : n.neg = 0 := by have := hWf.2.2.1; omega
    have hgt := (vkAlgNumVal_gt_zero_iff hWf).mpr ⟨hp, hn0⟩
    unfold vkAlgIntSign; split <;> (try split) <;> omega

private theorem vk_eval_homAux_cons {p q c : Int} {rest : List Int} (hne : rest ≠ []) :
    vkAlgEvalPoly1HomAux p q (c :: rest) =
      let (acc, qpow) := vkAlgEvalPoly1HomAux p q rest
      (acc * p + c * (qpow * q), qpow * q) := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem vk_eval_store_sgn_pack {arenaPtr limbsPtr tmpPtr sgnOutPtr : BitVec 64}
    {st' : VkAlgArenaState} {acc : VkAlgNumModel} {oldSgn : BitVec 64} {s : Int}
    {mR ml : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 16 ⋆
           VkAlgNumAt (tmpPtr + 128#64) acc ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
           VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
           VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ cell64 sgnOutPtr oldSgn ⋆ Eq mR) ml) :
    storeOk ml i64 sgnOutPtr ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
     cell64 sgnOutPtr (BitVec.ofInt 64 s) ⋆ R)
      (storeMem ml i64 sgnOutPtr (BitVec.ofInt 64 s)) := by
  obtain ⟨okS, hmS⟩ := store_cell64 (BitVec.ofInt 64 s)
    (fperm% hm : (cell64 sgnOutPtr oldSgn ⋆ _) ml)
  have hS0 := vkAlgNumAt_to_slot_sep (fperm% hmS : (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) _)
  have h12 := vkAlg_prefix12_close_limbs (fperm% hS0)
  exact ⟨okS, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h12 : (_ ⋆ Eq mR) _))⟩

private theorem vk_eval_rc_ok {rc : BitVec 64} (h : rc = 1#64 ∨ rc = 5#64) (hne : rc ≠ 1#64) :
    rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64 :=
  Or.inr (Or.inr (Or.inl (by rcases h with rfl | rfl; exact absurd rfl hne; rfl)))

private theorem vk_eval_close_err2 {arenaPtr limbsPtr tmpPtr sgnOutPtr : BitVec 64}
    {st' : VkAlgArenaState} {n4 n5 : VkAlgNumModel} {oldSgn : BitVec 64}
    {mR m' : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumAt (tmpPtr + 128#64) n4 ⋆ VkAlgNumAt (tmpPtr + 160#64) n5 ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ cell64 sgnOutPtr oldSgn ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 sgnOutPtr oldSgn ⋆ R) m' := by
  have s0 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 128#64) n4 ⋆ _) m')
  have s1 := vkAlgNumAt_to_slot_sep (fperm% s0 : (VkAlgNumAt (tmpPtr + 160#64) n5 ⋆ _) m')
  have h12 := vkAlg_prefix12_close_limbs (fperm% s1)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h12 : (_ ⋆ Eq mR) m'))

private theorem vk_eval_close_err3 {arenaPtr limbsPtr tmpPtr sgnOutPtr : BitVec 64}
    {st' : VkAlgArenaState} {n4 n5 n6 : VkAlgNumModel} {oldSgn : BitVec 64}
    {mR m' : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumAt (tmpPtr + 128#64) n4 ⋆ VkAlgNumAt (tmpPtr + 160#64) n5 ⋆
      VkAlgNumAt (tmpPtr + 192#64) n6 ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ cell64 sgnOutPtr oldSgn ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 sgnOutPtr oldSgn ⋆ R) m' := by
  have s0 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 128#64) n4 ⋆ _) m')
  have s1 := vkAlgNumAt_to_slot_sep (fperm% s0 : (VkAlgNumAt (tmpPtr + 160#64) n5 ⋆ _) m')
  have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 192#64) n6 ⋆ _) m')
  have h12 := vkAlg_prefix12_close_limbs (fperm% s2)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h12 : (_ ⋆ Eq mR) m'))

private theorem vk_eval_close_err4 {arenaPtr limbsPtr tmpPtr sgnOutPtr : BitVec 64}
    {st' : VkAlgArenaState} {n5 n6 n7 : VkAlgNumModel} {oldSgn : BitVec 64}
    {mR m' : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumAt (tmpPtr + 160#64) n5 ⋆
      VkAlgNumAt (tmpPtr + 192#64) n6 ⋆ VkAlgNumAt (tmpPtr + 224#64) n7 ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ cell64 sgnOutPtr oldSgn ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 sgnOutPtr oldSgn ⋆ R) m' := by
  have s1 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 160#64) n5 ⋆ _) m')
  have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 192#64) n6 ⋆ _) m')
  have s3 := vkAlgNumAt_to_slot_sep (fperm% s2 : (VkAlgNumAt (tmpPtr + 224#64) n7 ⋆ _) m')
  have h12 := vkAlg_prefix12_close_limbs (fperm% s3)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h12 : (_ ⋆ Eq mR) m'))

private theorem vk_eval_store_one_prep {arenaPtr limbsPtr tmpPtr sgnOutPtr : BitVec 64}
    {st : VkAlgArenaState} {cLast0 : VkAlgNumModel} {oldSgn : BitVec 64} {mR m1 : Mem 64}
    (hWf : st.Wf) (hFit1 : 1 ≤ st.cap - st.len)
    (hmAr1 : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      VkAlgU64ArrayAt limbsPtr st.limbs ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumAt (tmpPtr + 128#64) cLast0 ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ cell64 sgnOutPtr oldSgn ⋆ Eq mR) m1) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩
    let q1 : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    let ml1 := storeMem m1 i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) 1#64
    let ml2 := storeMem ml1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st.len + 1))
    let ml3 := storeMem ml2 i64 (tmpPtr + 160#64) (BitVec.ofNat 64 st.len)
    let ml4 := storeMem ml3 i64 (tmpPtr + 160#64 + 8#64) 1#64
    let ml5 := storeMem ml4 i64 (tmpPtr + 160#64 + 16#64) 0#64
    let ml6 := storeMem ml5 i64 (tmpPtr + 160#64 + 24#64) 0#64
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 q1 ∧ vkAlgNumVal st1.limbs q1 = 1 ∧
    BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) ∧
    storeOk m1 i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) ∧
    storeOk ml1 i64 (arenaPtr + 8#64) ∧ storeOk ml2 i64 (tmpPtr + 160#64) ∧
    storeOk ml3 i64 (tmpPtr + 160#64 + 8#64) ∧ storeOk ml4 i64 (tmpPtr + 160#64 + 16#64) ∧
    storeOk ml5 i64 (tmpPtr + 160#64 + 24#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆ VkAlgWordSlots tmpPtr 16 ⋆
     VkAlgNumAt (tmpPtr + 128#64) cLast0 ⋆ VkAlgNumAt (tmpPtr + 160#64) q1 ⋆
     VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
     VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ cell64 sgnOutPtr oldSgn ⋆ Eq mR) ml6 := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hLLen := hWf.2.2.1
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hStLen64 := vkAlg_bv64_ofNat_toNat (n := st.len) (by omega)
  obtain ⟨hWf1, hExt1, hInQ1, hVQ1⟩ := vk_eval_one_in_arena hWf hFit1
  let q1 : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
  obtain ⟨okL, hmL⟩ := vkAlgU64ArrayAt_store 1 (by decide) (i := st.len) (by omega)
    (fperm% hmAr1 : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) m1)
  rw [show limbsPtr + BitVec.ofNat 64 (8 * st.len) =
    limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64) by
      rw [vkAlg_bv64_mul8, hStLen64]] at okL hmL
  obtain ⟨okLen, hmLen⟩ := vkAlgArenaLimbsAt_store_len
    (st := ⟨st.limbs.set st.len 1, st.len, st.cap⟩) (st.len + 1) hWf1 (by fperm hmL)
  obtain ⟨oq0, oq1, oq2, oq3, hmQ1⟩ := vkAlgNumSlot_store q1 (by dsimp [q1]; omega)
    (by dsimp [q1]; omega) (by dsimp [q1]; omega) (by dsimp [q1]; omega)
    (fperm% hmLen : (VkAlgNumSlot (tmpPtr + 160#64) ⋆ _) _)
  have hAdd1 : BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) :=
    BitVec.eq_of_toNat_eq (by
      change (BitVec.ofNat 64 st.len + 1#64).toNat = _
      rw [vkAlg_bv64_add1_toNat (by omega), hStLen64, vkAlg_bv64_ofNat_toNat (by omega)])
  exact ⟨hWf1, hExt1, hInQ1, hVQ1, hAdd1, okL, okLen, oq0, oq1, oq2, oq3, fperm% hmQ1⟩

private theorem vk_eval_drop_last {limbs : List Nat} {poly : VkAlgPoly1Model}
    (hPos : 0 < poly.coeffs.length) :
    (poly.toIntList limbs).drop (poly.coeffs.length - 1) =
      [vkAlgNumVal limbs (poly.coeffs[poly.coeffs.length - 1]'(by omega))] := by
  unfold VkAlgPoly1Model.toIntList
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp only [List.getElem_map, show poly.coeffs.length - 1 + 1 = poly.coeffs.length by omega]
  rw [List.drop_eq_nil_of_le (by simp)]

private theorem vk_eval_drop_cons {limbs : List Nat} {poly : VkAlgPoly1Model} {k : Nat}
    (hPos : 0 < k) (hLt : k < poly.coeffs.length) :
    (poly.toIntList limbs).drop (k - 1) =
      vkAlgNumVal limbs (poly.coeffs[k - 1]'(by omega)) :: (poly.toIntList limbs).drop k ∧
    (poly.toIntList limbs).drop k ≠ [] := by
  refine ⟨?_, fun hNil => by
    have hL := congrArg List.length hNil; simp [VkAlgPoly1Model.toIntList] at hL; omega⟩
  unfold VkAlgPoly1Model.toIntList
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp only [List.getElem_map, show k - 1 + 1 = k by omega]

private theorem vk_eval_fit1 {st : VkAlgArenaState} (hWf : st.Wf)
    (hNotLt : ¬ (2 ^ 64 - st.len % 2 ^ 64 + st.cap) % 2 ^ 64 < (1 : BitVec 64).toNat) :
    1 ≤ st.cap - st.len := by
  have h1 := hWf.1; have h2 := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hModL : st.len % 2 ^ 64 = st.len := Nat.mod_eq_of_lt (by omega)
  have hSubM : (2 ^ 64 - st.len + st.cap) % 2 ^ 64 = st.cap - st.len := by
    rw [show 2 ^ 64 - st.len + st.cap = (st.cap - st.len) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have : (1 : BitVec 64).toNat = 1 := rfl
  rw [hModL, hSubM] at hNotLt; omega

private theorem vk_eval_rc5 {rc : BitVec 64} (h : rc = 1#64 ∨ rc = 5#64) (hne : rc ≠ 1#64) :
    rc = 5#64 := by rcases h with rfl | rfl; exact absurd rfl hne; rfl

private theorem vk_eval_hdr_loads {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      F) m) :
    loadVal m i64 arenaPtr = some limbsPtr ∧
    loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 st.len) ∧
    loadVal m i64 (arenaPtr + 16#64) = some (BitVec.ofNat 64 st.cap) :=
  ⟨by simpa using loadVal_array64 (i := 0) (by simp) hm,
   by simpa using loadVal_array64 (i := 1) (by simp) hm,
   by simpa using loadVal_array64 (i := 2) (by simp) hm⟩

public theorem brep_vkalg_poly1_eval_rat_sgn_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec) :
    ∀ xs m Q X, brepVkAlgPoly1EvalRatSgnSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly1_eval_rat_sgn.body xs m Q X := by
  dsimp [brep_vkalg_poly1_eval_rat_sgn]
  rintro ⟨arenaPtr, pPtr, xPtr, sgnOutPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly1_eval_rat_sgn_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hPP, hXP, hSP, limbsPtr, tmpPtr, st, poly, x, oldSgn,
      R, hCoeffsIn, hInXN, hInXD, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
      (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        cell64 sgnOutPtr oldSgn) ⋆ R) m)
    have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        cell64 sgnOutPtr oldSgn ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
    obtain ⟨hPRoR, hXRoR⟩ := hRoR mR hRm
    have hPRo := vkAlgPoly1RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hPRoR
    have hXRo := vkAlgRatRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hXRoR
    have hP40 := vkAlg_prefix12_open_limbs (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
    obtain ⟨hWf, hmAr0⟩ :=
      vkAlgArenaLimbsAt_open (fperm% hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
    rcases hPRo with ⟨cPtr, hPLenLeCap, hPCapLeMax, _, hLdC, hLdPLen, hLdPCap, _, _, _⟩
    have hMaxP : vkAlgMaxPoly1Len = 33 := rfl; have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
    have hRet3 : Q (3#64, ()) m := hQ 3#64 st m (Or.inr (Or.inl rfl)) hWf
      (vkAlgArenaExtends_refl st) (fun h => absurd h (by decide)) (fun _ => hm0)
    have hLdTmp : loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
      simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
    have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
    have hI5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
    have hI6 := vkAlg_bv64_idx32_k (k := 6#64) (c := 192#64)
    have hI7 := vkAlg_bv64_idx32_k (k := 7#64) (c := 224#64)
    have hmEqHide : VkRatHide _ := ⟨hmEq0⟩; have hP40Hide : VkRatHide _ := ⟨hP40⟩
    clear hmAr0 hmEq0 hP40 hm0
    sym =>
      fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64_add hXRo.2.2.2.2.2.2.1; sym =>
        fsteps_nogrp
        · ftactic => exact hRet3
        · ftactic =>
          apply vkAlg_wp_load64_add hXRo.2.2.2.2.2.2.2.1; sym =>
            fsteps_nogrp
            · ftactic => exact hRet3
            · ftactic =>
              have hxDPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 x.den.len ≠ 0#64)
              have hxDNeg := vkAlg_bv64_eq0_nat hXRo.2.2.2.1 (by assumption)
              apply vkAlg_wp_load64 hLdPLen; sym => fsteps_nogrp; ftactic =>
              apply vkAlg_wp_load64 hLdPCap; sym =>
                fsteps_nogrp
                · ftactic =>
                    have hPLen0 := vkAlg_bv64_eq0_nat (by omega)
                      (by assumption : BitVec.ofNat 64 poly.coeffs.length = 0)
                    obtain ⟨okS, hmS⟩ := store_cell64 0#64
                      (fperm% hmEqHide.val : (cell64 sgnOutPtr oldSgn ⋆ _) m)
                    apply vkAlg_wp_store64_imm okS
                    have hNil : poly.toIntList st.limbs = [] := by
                      unfold VkAlgPoly1Model.toIntList
                      cases hcs : poly.coeffs with
                      | nil => rfl | cons _ _ => rw [hcs] at hPLen0; simp at hPLen0
                    exact hQ 1#64 st _ (Or.inl rfl) hWf (vkAlgArenaExtends_refl st)
                      (fun _ => ⟨hxDPos, hxDNeg, by
                        dsimp only; rw [hNil]
                        exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmS : (_ ⋆ Eq mR) _))⟩)
                      (fun h => absurd rfl h)
                · ftactic =>
                    have hPLen64 := vkAlg_bv64_ofNat_toNat (n := poly.coeffs.length) (by omega)
                    have hPLenPos := vkAlg_bv64_ne0_pos
                      (by assumption : BitVec.ofNat 64 poly.coeffs.length ≠ 0)
                    have hLastIdx : poly.coeffs.length - 1 < poly.coeffs.length := by omega
                    let cLast := poly.coeffs[poly.coeffs.length - 1]'hLastIdx
                    let cLast0 : VkAlgNumModel := ⟨cLast.off, cLast.len, cLast.neg, 0⟩
                    have hLast0In := vkAlgNumInArena_zeroPad
                      (hCoeffsIn cLast (List.getElem_mem hLastIdx))
                    have hLastSub : (BitVec.ofNat 64 poly.coeffs.length - 1).toNat =
                        poly.coeffs.length - 1 := by
                      change (BitVec.ofNat 64 poly.coeffs.length - 1#64).toNat = _
                      rw [vkAlg_bv64_sub1_toNat (by omega), hPLen64]
                    apply vkAlg_wp_load64 hLdTmp; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLdC; sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI4]
                    apply wp_call_of_spec; apply hCopy
                    dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                    refine ⟨cLast, _, fperm% hP40Hide.val, fun mF hmF => by
                      rw [vkAlg_bv64_mul32, hLastSub]
                      exact vkAlg_poly1Ro_elem_at hLastIdx hPRoR (fperm% hmEqHide.val) hLdC
                        (fperm% hmF), ?_⟩
                    intro m1 hm1
                    have hAccRo1 := vkAlgNumAt_to_ro
                      (fperm% hm1 : (VkAlgNumAt (tmpPtr + 128#64) cLast0 ⋆ _) m1)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hPLen1 := vkAlg_bv64_eq1_nat (by omega)
                          (by assumption : BitVec.ofNat 64 poly.coeffs.length = 1)
                        have hHom1 : vkAlgEvalPoly1Hom (poly.toIntList st.limbs)
                            (vkAlgNumVal st.limbs x.num) (vkAlgNumVal st.limbs x.den) =
                            vkAlgNumVal st.limbs cLast0 := by
                          unfold VkAlgPoly1Model.toIntList
                          cases hcs : poly.coeffs with
                          | nil => rw [hcs] at hPLen1; simp at hPLen1
                          | cons c0 rest =>
                            cases rest with
                            | nil => dsimp [cLast0, cLast]; simp [hcs]; rfl
                            | cons _ _ => rw [hcs] at hPLen1; simp at hPLen1
                        have hSgn := vk_eval_num_sign_of_fields hLast0In.2
                        have hm1Hide : VkRatHide _ := ⟨hm1⟩; clear hm1
                        apply wp_join_group (ts := []) (P := fun () mF => Q (1#64, ()) mF)
                        · rintro _Jf ⟨⟩ mF hFin; exact hFin
                        intro Jf hJf
                        sym =>
                          fsteps_nogrp; ftactic =>
                            (try dsimp only); rw [hI4]; apply vkAlg_wp_load64 hAccRo1.2.2.2.2.2.1
                          fsteps_nogrp
                          · ftactic =>
                            have h0 := vkAlg_bv64_eq0_nat hAccRo1.2.1
                              (by assumption : BitVec.ofNat 64 _ = 0)
                            obtain ⟨okS, hmS⟩ :=
                              vk_eval_store_sgn_pack (s := 0) hRm (fperm% hm1Hide.val)
                            apply vkAlg_wp_store64_imm okS; apply hJf
                            exact hQ 1#64 st _ (Or.inl rfl) hWf (vkAlgArenaExtends_refl st)
                              (fun _ => ⟨hxDPos, hxDNeg, by
                                dsimp only; rw [hHom1, hSgn.1 h0]; exact hmS⟩)
                              (fun h => absurd rfl h)
                          · ftactic =>
                            have hPos := vkAlg_bv64_ne0_pos
                              (by assumption : BitVec.ofNat 64 cLast0.len ≠ 0)
                            apply wp_join_group (ts := []) (P := fun () mF => Q (1#64, ()) mF)
                            · rintro _Jf2 ⟨⟩ mF hFin; apply hJf; exact hFin
                            intro Jf2 hJf2
                            sym =>
                              fsteps_nogrp; ftactic =>
                                (try dsimp only); rw [hI4]
                                apply vkAlg_wp_load64 hAccRo1.2.2.2.2.2.2.1
                              fsteps_nogrp
                              · ftactic =>
                                have hN1 := vkAlg_bv64_eq1_nat hAccRo1.2.2.1
                                  (by assumption : BitVec.ofNat 64 _ = 1)
                                obtain ⟨okS, hmS⟩ :=
                                  vk_eval_store_sgn_pack (s := -1) hRm (fperm% hm1Hide.val)
                                rw [vkAlg_bv64_neg1_eq]; apply vkAlg_wp_store64 okS; apply hJf2
                                exact hQ 1#64 st _ (Or.inl rfl) hWf (vkAlgArenaExtends_refl st)
                                  (fun _ => ⟨hxDPos, hxDNeg,
                                    by dsimp only; rw [hHom1, hSgn.2.1 hPos hN1]; exact hmS⟩)
                                  (fun h => absurd rfl h)
                              · ftactic =>
                                have hN0 := vkAlg_bv64_ne1_zero_of_le1 hLast0In.2.2.2.1
                                  (by assumption : BitVec.ofNat 64 _ ≠ 1)
                                obtain ⟨okS, hmS⟩ :=
                                  vk_eval_store_sgn_pack (s := 1) hRm (fperm% hm1Hide.val)
                                apply vkAlg_wp_store64_imm okS; apply hJf2
                                exact hQ 1#64 st _ (Or.inl rfl) hWf (vkAlgArenaExtends_refl st)
                                  (fun _ => ⟨hxDPos, hxDNeg, by
                                    dsimp only; rw [hHom1, hSgn.2.2 hPos (by omega)]; exact hmS⟩)
                                  (fun h => absurd rfl h)
                      · ftactic =>
                          obtain ⟨_, hmAr1⟩ := vkAlgArenaLimbsAt_open
                            (fperm% hm1 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m1)
                          obtain ⟨hLdLP1, hLdLen1, hLdCap1⟩ :=
                            vk_eval_hdr_loads (fperm% hmAr1 : (array64 arenaPtr _ ⋆ _) m1)
                          have hm1Hide : VkRatHide _ := ⟨hm1⟩
                          have hmAr1Hide : VkRatHide _ := ⟨hmAr1⟩
                          clear hm1 hmAr1
                          apply vkAlg_wp_load64 hLdLen1; sym => fsteps_nogrp; ftactic =>
                          apply vkAlg_wp_load64 hLdCap1; sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hS0 := vkAlgNumAt_to_slot_sep
                                (fperm% hm1Hide.val : (VkAlgNumAt (tmpPtr + 128#64) cLast0 ⋆ _) m1)
                              have h12 := vkAlg_prefix12_close_limbs (fperm% hS0)
                              exact hQ 5#64 st m1 (Or.inr (Or.inr (Or.inl rfl))) hWf
                                (vkAlgArenaExtends_refl st) (fun h => absurd h (by decide))
                                (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm
                                  (fperm% h12 : (_ ⋆ Eq mR) m1)))
                            · ftactic =>
                              have hFit1 := vk_eval_fit1 hWf (by assumption)
                              obtain ⟨hWf1, hExt1, hInQ1, hVQ1, hAdd1, okL, okLen, oq0, oq1, oq2,
                                oq3, hmQ1⟩ :=
                                vk_eval_store_one_prep hWf hFit1 (fperm% hmAr1Hide.val)
                              have hmQ1Hide : VkRatHide _ := ⟨hmQ1⟩
                              clear hmQ1 hm1Hide hmAr1Hide hXRo
                              apply vkAlg_wp_load64 hLdLP1; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_store64_imm okL; sym => fsteps_nogrp; ftactic =>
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
                              floop_inv
                                (inv := fun (k, ()) ml =>
                                  k.toNat < poly.coeffs.length ∧
                                  ∃ (st' : VkAlgArenaState) (acc qpow : VkAlgNumModel),
                                    st'.Wf ∧ st.Extends st' ∧
                                    VkAlgNumInArena st' acc ∧ VkAlgNumInArena st' qpow ∧
                                    (vkAlgNumVal st'.limbs acc, vkAlgNumVal st'.limbs qpow) =
                                      vkAlgEvalPoly1HomAux (vkAlgNumVal st.limbs x.num)
                                        (vkAlgNumVal st.limbs x.den)
                                        ((poly.toIntList st.limbs).drop k.toNat) ∧
                                    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
                                     VkAlgWordSlots tmpPtr 16 ⋆
                                     VkAlgNumAt (tmpPtr + 128#64) acc ⋆
                                     VkAlgNumAt (tmpPtr + 160#64) qpow ⋆
                                     VkAlgNumSlot (tmpPtr + 192#64) ⋆
                                     VkAlgNumSlot (tmpPtr + 224#64) ⋆
                                     VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                                     cell64 sgnOutPtr oldSgn ⋆ Eq mR) ml)
                                (μ := fun (k, ()) => k.toNat)
                              · fjump
                                obtain ⟨hInL1, hVL1⟩ :=
                                  vkAlgNumInArena_extends hWf hWf1 hExt1 hLast0In
                                refine ⟨by rw [hLastSub]; omega, _, cLast0, ⟨st.len, 1, 0, 0⟩,
                                  hWf1, hExt1, hInL1, hInQ1, ?_, fperm% hmQ1Hide.val⟩
                                rw [hLastSub, hVL1, hVQ1, vk_eval_drop_last hPLenPos]; rfl
                              rename_i ml ih hKLt st' acc qpow hWf' hExt' hInAcc hInQp hHomEq hmL
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hKPos : 0 < k.toNat := by
                                    have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                  have hKm1 : (k - 1).toNat = k.toNat - 1 :=
                                    vkAlg_bv64_sub1_toNat hKPos
                                  obtain ⟨hInXN', hVXN'⟩ :=
                                    vkAlgNumInArena_extends hWf hWf' hExt' hInXN
                                  obtain ⟨hInXD', hVXD'⟩ :=
                                    vkAlgNumInArena_extends hWf hWf' hExt' hInXD
                                  let ck := poly.coeffs[k.toNat - 1]'(by omega)
                                  have hInCk0 := hCoeffsIn ck (List.getElem_mem (by omega))
                                  (try dsimp only); rw [hI5, hI6]
                                  apply wp_call_of_spec; apply hMul
                                  dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
                                  refine ⟨limbsPtr, tmpPtr, st', qpow, x.den, _, hInQp, hInXD',
                                    fperm% hmL, fun mF hmF =>
                                      ⟨vkAlgNumAt_to_ro (fperm% hmF :
                                         (VkAlgNumAt (tmpPtr + 160#64) qpow ⋆ _) mF),
                                       vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hXRoR.2⟩,
                                    ?_⟩
                                  intro rc1 st1 m1 hRc1 hWf1 hExt1 h1Ok h1Err
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      have hNe1 : rc1 ≠ 1#64 := by assumption
                                      exact hQ rc1 st1 m1 (vk_eval_rc_ok hRc1 hNe1)
                                        hWf1 (vkAlgArenaExtends_trans hExt' hExt1)
                                        (fun h => absurd h hNe1)
                                        (fun _ => vk_eval_close_err2 hRm
                                          (fperm% (h1Err (vk_eval_rc5 hRc1 hNe1))))
                                    · ftactic =>
                                      obtain ⟨qp1, hInQp1, hVQp1, hm1⟩ := h1Ok (by assumption)
                                      let qp1c : VkAlgNumModel := ⟨qp1.off, qp1.len, qp1.neg, 0⟩
                                      have hInQp1c := vkAlgNumInArena_zeroPad hInQp1
                                      have hm1' := vkAlgNumAt_to_slot_sep
                                        (fperm% hm1 : (VkAlgNumAt (tmpPtr + 160#64) qpow ⋆ _) m1)
                                      (try dsimp only); rw [hI5, hI6]
                                      apply wp_call_of_spec; apply hCopy
                                      dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                                      refine ⟨qp1, _, fperm% hm1', fun mF hmF =>
                                        vkAlgNumAt_to_ro (fperm% hmF :
                                          (VkAlgNumAt (tmpPtr + 192#64) qp1 ⋆ _) mF), ?_⟩
                                      intro m2 hm2
                                      have hm2' := vkAlgNumAt_to_slot_sep
                                        (fperm% hm2 : (VkAlgNumAt (tmpPtr + 192#64) qp1 ⋆ _) m2)
                                      obtain ⟨hInAcc1, hVAcc1⟩ :=
                                        vkAlgNumInArena_extends hWf' hWf1 hExt1 hInAcc
                                      obtain ⟨hInXN1, hVXN1⟩ :=
                                        vkAlgNumInArena_extends hWf' hWf1 hExt1 hInXN'
                                      sym => fsteps_nogrp; ftactic =>
                                      (try dsimp only); rw [hI4, hI6]
                                      apply wp_call_of_spec; apply hMul
                                      dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
                                      refine ⟨limbsPtr, tmpPtr, st1, acc, x.num, _, hInAcc1,
                                        hInXN1, fperm% hm2', fun mF hmF =>
                                          ⟨vkAlgNumAt_to_ro (fperm% hmF :
                                             (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) mF),
                                           vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF)
                                             hXRoR.1⟩, ?_⟩
                                      intro rc2 st2 m3 hRc2 hWf2 hExt2 h2Ok h2Err
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          have hNe2 : rc2 ≠ 1#64 := by assumption
                                          exact hQ rc2 st2 m3 (vk_eval_rc_ok hRc2 hNe2) hWf2
                                            (vkAlgArenaExtends_trans hExt'
                                              (vkAlgArenaExtends_trans hExt1 hExt2))
                                            (fun h => absurd h hNe2)
                                            (fun _ => vk_eval_close_err2 hRm
                                              (fperm% (h2Err (vk_eval_rc5 hRc2 hNe2))))
                                        · ftactic =>
                                          obtain ⟨t6, hInT6, hVT6, hm3⟩ := h2Ok (by assumption)
                                          have hExt02 := vkAlgArenaExtends_trans hExt'
                                            (vkAlgArenaExtends_trans hExt1 hExt2)
                                          obtain ⟨hInCk2, hVCk2⟩ :=
                                            vkAlgNumInArena_extends hWf hWf2 hExt02 hInCk0
                                          obtain ⟨hInQp2, hVQp2⟩ :=
                                            vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInQp1c
                                          have hPRo3 := vkAlgPoly1RoAt_lift
                                            (fperm% hm3 : (_ ⋆ Eq mR) m3) hPRoR
                                          rcases hPRo3 with ⟨cPtr3, _, _, _, hLdC3, _, _, _, _, _⟩
                                          apply vkAlg_wp_load64 hLdC3
                                          sym => fsteps_nogrp; ftactic =>
                                          (try dsimp only); rw [hI5, hI7]
                                          apply wp_call_of_spec; apply hMul
                                          dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
                                          refine ⟨limbsPtr, tmpPtr, st2, ck, qp1c, _, hInCk2,
                                            hInQp2, fperm% hm3, fun mF hmF => ⟨by
                                              rw [vkAlg_bv64_mul32, hKm1]
                                              exact vkAlg_poly1Ro_elem_at (by omega) hPRoR
                                                (fperm% hm3) hLdC3 (fperm% hmF),
                                              vkAlgNumAt_to_ro (fperm% hmF :
                                                (VkAlgNumAt (tmpPtr + 160#64) qp1c ⋆ _) mF)⟩, ?_⟩
                                          intro rc3 st3 m4 hRc3 hWf3 hExt3 h3Ok h3Err
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                              have hNe3 : rc3 ≠ 1#64 := by assumption
                                              exact hQ rc3 st3 m4 (vk_eval_rc_ok hRc3 hNe3) hWf3
                                                (vkAlgArenaExtends_trans hExt02 hExt3)
                                                (fun h => absurd h hNe3)
                                                (fun _ => vk_eval_close_err3 hRm
                                                  (fperm% (h3Err (vk_eval_rc5 hRc3 hNe3))))
                                            · ftactic =>
                                              obtain ⟨t7, hInT7, hVT7, hm4⟩ := h3Ok (by assumption)
                                              have hm4' := vkAlgNumAt_to_slot_sep
                                                (fperm% hm4 :
                                                  (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) m4)
                                              obtain ⟨hInT63, hVT63⟩ :=
                                                vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInT6
                                              (try dsimp only); rw [hI4, hI6, hI7]
                                              apply wp_call_of_spec; apply hAdd
                                              dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
                                              refine ⟨limbsPtr, tmpPtr, st3, t6, t7, _, hInT63,
                                                hInT7, fperm% hm4', fun mF hmF =>
                                                  ⟨vkAlgNumAt_to_ro (fperm% hmF :
                                                     (VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ _) mF),
                                                   vkAlgNumAt_to_ro (fperm% hmF :
                                                     (VkAlgNumAt (tmpPtr + 224#64) t7 ⋆ _) mF)⟩,
                                                ?_⟩
                                              intro rc4 st4 m5 hRc4 hWf4 hExt4 h4Ok h4Err
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                  have hNe4 : rc4 ≠ 1#64 := by assumption
                                                  exact hQ rc4 st4 m5 (vk_eval_rc_ok hRc4 hNe4) hWf4
                                                    (vkAlgArenaExtends_trans
                                                      (vkAlgArenaExtends_trans hExt02 hExt3) hExt4)
                                                    (fun h => absurd h hNe4)
                                                    (fun _ => vk_eval_close_err4 hRm
                                                      (fperm% (h4Err (vk_eval_rc5 hRc4 hNe4))))
                                                · ftactic => rw [hKm1]; omega
                                                · ftactic =>
                                                  obtain ⟨acc4, hInAcc4, hVAcc4, hm5⟩ :=
                                                    h4Ok (by assumption)
                                                  have s2 := vkAlgNumAt_to_slot_sep (fperm% hm5 :
                                                    (VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ _) m5)
                                                  have s3 := vkAlgNumAt_to_slot_sep (fperm% s2 :
                                                    (VkAlgNumAt (tmpPtr + 224#64) t7 ⋆ _) m5)
                                                  obtain ⟨hInQp4, hVQp4⟩ :=
                                                    vkAlgNumInArena_extends hWf2 hWf4
                                                      (vkAlgArenaExtends_trans hExt3 hExt4) hInQp2
                                                  refine ⟨by rw [hKm1]; omega, st4, acc4, qp1c,
                                                    hWf4, vkAlgArenaExtends_trans
                                                      (vkAlgArenaExtends_trans hExt02 hExt3) hExt4,
                                                    hInAcc4, hInQp4, ?_, fperm% s3⟩
                                                  obtain ⟨hDC, hDNe⟩ :=
                                                    vk_eval_drop_cons hKPos hKLt
                                                  rw [hKm1, hDC, vk_eval_homAux_cons hDNe, ← hHomEq]
                                                  simp only [show (0 : BitVec 64).toNat % 2 ≠ 1
                                                    by decide, ↓reduceIte] at hVAcc4
                                                  have hQp1cEq : vkAlgNumVal st1.limbs qp1c =
                                                      vkAlgNumVal st1.limbs qp1 := rfl
                                                  rw [hVAcc4, hVT63, hVT6, hVAcc1, hVXN1, hVXN',
                                                    hVT7, hVCk2, hVQp4, hVQp2, hQp1cEq, hVQp1,
                                                    hVXD']
                                · ftactic =>
                                  have hK0 : k.toNat = 0 := by
                                    have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                  have hAccRo := vkAlgNumAt_to_ro
                                    (fperm% hmL : (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) _)
                                  have hmL' := vkAlgNumAt_to_slot_sep
                                    (fperm% hmL : (VkAlgNumAt (tmpPtr + 160#64) qpow ⋆ _) _)
                                  have hHomFin : vkAlgEvalPoly1Hom (poly.toIntList st.limbs)
                                      (vkAlgNumVal st.limbs x.num) (vkAlgNumVal st.limbs x.den) =
                                      vkAlgNumVal st'.limbs acc := by
                                    unfold vkAlgEvalPoly1Hom
                                    have := congrArg Prod.fst hHomEq
                                    rw [hK0, List.drop_zero] at this; exact this.symm
                                  have hSgn := vk_eval_num_sign_of_fields hInAcc.2
                                  have hmL'Hide : VkRatHide _ := ⟨hmL'⟩; clear hmL hmL'
                                  apply wp_join_group (ts := []) (P := fun () mF => Q (1#64, ()) mF)
                                  · rintro _Jf ⟨⟩ mF hFin; exact hFin
                                  intro Jf hJf
                                  sym =>
                                    fsteps_nogrp; ftactic =>
                                      (try dsimp only); rw [hI4]
                                      apply vkAlg_wp_load64 hAccRo.2.2.2.2.2.1
                                    fsteps_nogrp
                                    · ftactic =>
                                      have h0 := vkAlg_bv64_eq0_nat hAccRo.2.1
                                        (by assumption : BitVec.ofNat 64 _ = 0)
                                      obtain ⟨okS, hmS⟩ := vk_eval_store_sgn_pack (s := 0) hRm
                                        (fperm% hmL'Hide.val)
                                      apply vkAlg_wp_store64_imm okS; apply hJf
                                      exact hQ 1#64 st' _ (Or.inl rfl) hWf' hExt'
                                        (fun _ => ⟨hxDPos, hxDNeg, by
                                          dsimp only; rw [hHomFin, hSgn.1 h0]; exact hmS⟩)
                                        (fun h => absurd rfl h)
                                    · ftactic =>
                                      have hPos := vkAlg_bv64_ne0_pos
                                        (by assumption : BitVec.ofNat 64 acc.len ≠ 0)
                                      apply wp_join_group (ts := [])
                                        (P := fun () mF => Q (1#64, ()) mF)
                                      · rintro _Jf2 ⟨⟩ mF hFin; apply hJf; exact hFin
                                      intro Jf2 hJf2
                                      sym =>
                                        fsteps_nogrp; ftactic =>
                                          (try dsimp only); rw [hI4]
                                          apply vkAlg_wp_load64 hAccRo.2.2.2.2.2.2.1
                                        fsteps_nogrp
                                        · ftactic =>
                                          have hN1 := vkAlg_bv64_eq1_nat hAccRo.2.2.1
                                            (by assumption : BitVec.ofNat 64 _ = 1)
                                          obtain ⟨okS, hmS⟩ := vk_eval_store_sgn_pack (s := -1)
                                            hRm (fperm% hmL'Hide.val)
                                          rw [vkAlg_bv64_neg1_eq]; apply vkAlg_wp_store64 okS
                                          apply hJf2
                                          exact hQ 1#64 st' _ (Or.inl rfl) hWf' hExt'
                                            (fun _ => ⟨hxDPos, hxDNeg, by
                                              dsimp only; rw [hHomFin, hSgn.2.1 hPos hN1]
                                              exact hmS⟩)
                                            (fun h => absurd rfl h)
                                        · ftactic =>
                                          have hN0 := vkAlg_bv64_ne1_zero_of_le1 hInAcc.2.2.2.1
                                            (by assumption : BitVec.ofNat 64 _ ≠ 1)
                                          obtain ⟨okS, hmS⟩ := vk_eval_store_sgn_pack (s := 1)
                                            hRm (fperm% hmL'Hide.val)
                                          apply vkAlg_wp_store64_imm okS; apply hJf2
                                          exact hQ 1#64 st' _ (Or.inl rfl) hWf' hExt'
                                            (fun _ => ⟨hxDPos, hxDNeg, by
                                              dsimp only; rw [hHomFin, hSgn.2.2 hPos (by omega)]
                                              exact hmS⟩)
                                            (fun h => absurd rfl h)

/-! ## 4. Function 10: `brep_vkalg_poly1_deriv_wp` -/

private theorem vk_deriv_store_k {st : VkAlgArenaState} {k : Nat}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) (hkPos : 0 < k) (hkLt : k < 2 ^ 32) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len k, st.len + 1, st.cap⟩
    let rk : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 rk ∧ vkAlgNumVal st1.limbs rk = (k : Int) := by
  obtain ⟨h1, h2, h3, h4⟩ := vkAlg_store_u64_1_wf hWf hFit hkPos hkLt
  exact ⟨h1, h2, h3, by unfold vkAlgNumVal; simp [h4]⟩

private theorem vk_deriv_aux_len (idx : Nat) (cs : List Int) :
    (vkAlgPoly1DerivAux idx cs).length = cs.length := by
  induction cs generalizing idx with
  | nil => rfl
  | cons _ _ ih => simp [vkAlgPoly1DerivAux, ih]

private theorem vk_deriv_aux_getElem (idx : Nat) (cs : List Int) (j : Nat) (hj : j < cs.length) :
    (vkAlgPoly1DerivAux idx cs)[j]'(by rw [vk_deriv_aux_len]; exact hj) =
      (((idx + j : Nat) : Int) * cs[j]'hj) := by
  induction cs generalizing idx j with
  | nil => simp at hj
  | cons c rest ih =>
    cases j with
    | zero => simp [vkAlgPoly1DerivAux]
    | succ j' =>
      simp only [vkAlgPoly1DerivAux, List.getElem_cons_succ, ih (idx + 1) j' (by simp at hj; omega)]
      congr 1; omega

private theorem vk_deriv_map_eq {st st' : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {done : List VkAlgNumModel} {dlen : Nat}
    (hGe2 : 2 ≤ poly.coeffs.length) (hDoneFull : done.length = poly.coeffs.length - 1)
    (hDLe : dlen ≤ done.length) (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n)
    (hDoneVal : ∀ j (hj : j < done.length),
      vkAlgNumVal st'.limbs (done[j]'hj) =
        (((j + 1 : Nat) : Int) * vkAlgNumVal st.limbs (poly.coeffs[j + 1]'(by omega))))
    (hTrail0 : ∀ i, dlen ≤ i → ∀ hiL : i < done.length, (done[i]'hiL).len = 0)
    (hTop : 0 < dlen → 0 < (done[dlen - 1]'(by omega)).len) :
    (done.take dlen).map (vkAlgNumVal st'.limbs) = vkAlgPoly1Deriv (poly.toIntList st.limbs) := by
  rw [List.map_take]
  have hRawEq : done.map (vkAlgNumVal st'.limbs) =
      vkAlgPoly1DerivAux 1 ((poly.toIntList st.limbs).drop 1) := by
    apply List.ext_getElem
    · simp [VkAlgPoly1Model.toIntList, vk_deriv_aux_len, hDoneFull]
    · intro j hj1 hj2
      have hjD : j < done.length := by simp at hj1; exact hj1
      rw [List.getElem_map, hDoneVal j hjD]
      have hjDrop : j < ((poly.toIntList st.limbs).drop 1).length := by
        simp [VkAlgPoly1Model.toIntList]; omega
      rw [vk_deriv_aux_getElem 1 _ j hjDrop]
      simp only [VkAlgPoly1Model.toIntList, List.getElem_drop, List.getElem_map, Nat.add_comm 1 j]
  have hDerivUnf : vkAlgPoly1Deriv (poly.toIntList st.limbs) =
      vkAlgPoly1Norm (done.map (vkAlgNumVal st'.limbs)) := by
    rw [hRawEq]; unfold VkAlgPoly1Model.toIntList
    cases hcs : poly.coeffs with
    | nil => rw [hcs] at hGe2; simp at hGe2
    | cons _ _ => rfl
  rw [hDerivUnf]; symm
  apply vkAlgPoly1Norm_eq_take (by simp; exact hDLe)
  · intro i hi1 hi2
    have hiD : i < done.length := by simp at hi2; exact hi2
    rw [List.getElem_map]
    exact (vkAlgNumVal_eq_zero_iff (hDoneIn _ (List.getElem_mem hiD)).2).mpr (hTrail0 i hi1 hiD)
  · intro hp; rw [List.getElem_map]; intro h0
    have hLen0 := (vkAlgNumVal_eq_zero_iff
      (hDoneIn _ (List.getElem_mem (by omega : dlen - 1 < done.length))).2).mp h0
    have := hTop hp; omega

public theorem brep_vkalg_poly1_deriv_wp (Γ : Env)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec) :
    ∀ xs m Q X, brepVkAlgPoly1DerivSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly1_deriv.body xs m Q X := by
  dsimp [brep_vkalg_poly1_deriv]
  rintro ⟨arenaPtr, pPtr, outPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly1_deriv_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hPP, hOP, limbsPtr, tmpPtr, outCPtr, st, poly, outCap,
      R, hCoeffsIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
      (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap) ⋆ R) m)
    have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
    have hPRoR := hRoR mR hRm
    have hPRo := vkAlgPoly1RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hPRoR
    rcases hPRo with ⟨cPtr, hPLenLeCap, hPCapLeMax, _, hLdC, hLdPLen, hLdPCap, _, _, _⟩
    obtain ⟨mB, mRestB, huB, hdjB, ⟨hOutCapLe, oldOutLen, outPad, hOutSep⟩, hRestB⟩ := sep_iff.mp
      (fperm% hmEq0 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m)
    have hmOpen0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
        VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutSep, hRestB⟩)
    have hP40 := vkAlg_prefix12_open_limbs
      (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
    obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
      (fperm% hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
    have hMaxP : vkAlgMaxPoly1Len = 33 := rfl; have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
    have hRet5 : Q (5#64, ()) m :=
      hQ 5#64 st m (Or.inr (Or.inr (Or.inl rfl))) hWf (vkAlgArenaExtends_refl st)
        (fun h => absurd h (by decide)) (fun _ => hm0)
    have hLdOCap : loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) := by
      simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmOpen0 : (array64 outPtr _ ⋆ _) m)
    have hLdTmp : loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
      simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
    have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
    have hPLen64 := vkAlg_bv64_ofNat_toNat (n := poly.coeffs.length) (by omega)
    have hOutCap64 := vkAlg_bv64_ofNat_toNat (n := outCap) (by omega)
    have hmOpenHide : VkRatHide _ := ⟨hmOpen0⟩
    have hP40Hide : VkRatHide _ := ⟨hP40⟩
    clear hmAr0 hmOpen0 hP40 hm0 hmEq0
    sym =>
      fsteps_nogrp
      ftactic =>
      apply vkAlg_wp_load64 hLdPLen; sym =>
        fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdPCap; sym =>
          fsteps_nogrp
          · ftactic =>
                  have hPLenLe1 : poly.coeffs.length ≤ 1 := by
                    have h1Bv : (1 : BitVec 64).toNat = 1 := rfl; omega
                  obtain ⟨okL0, hmL0⟩ := store_array64 0#64 (i := 1) (by simp)
                    (fperm% hmOpenHide.val : (array64 outPtr _ ⋆ _) m)
                  simp only [List.set_cons_succ, List.set_cons_zero] at hmL0
                  apply vkAlg_wp_store64_imm okL0
                  have hNilM : (VkAlgNumArrayAt outCPtr [] ⋆
                      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * 0)) (4 * (outCap - 0)) ⋆
                      array64 outPtr [outCPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 outCap, outPad] ⋆
                      VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ Eq mR)
                      (storeMem m i64 (outPtr + 8#64) 0#64) := by
                    rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero,
                      emp_sep]; exact fperm% hmL0
                  have hPack := vkAlgPoly1BufSlot_pack (st := st) (xs := []) (dlen := 0)
                    hOutCapLe (Nat.le_refl 0) (Nat.zero_le _) (fun _ h => by simp at h)
                    (fun h => by omega) (fperm% hNilM)
                  have hDeriv0 : vkAlgPoly1Deriv (poly.toIntList st.limbs) = [] := by
                    unfold VkAlgPoly1Model.toIntList
                    cases hcs : poly.coeffs with
                    | nil => rfl
                    | cons _ rest =>
                      cases rest with
                      | nil => rfl
                      | cons _ _ => rw [hcs] at hPLenLe1; simp at hPLenLe1
                  exact hQ 1#64 st _ (Or.inl rfl) hWf (vkAlgArenaExtends_refl st)
                    (fun _ => ⟨[], by rw [hDeriv0]; rfl,
                      fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hPack : (_ ⋆ Eq mR) _))⟩)
                    (fun h => absurd rfl h)
          · ftactic =>
                  have hPLenGe2 : 2 ≤ poly.coeffs.length := by
                    have h1Bv : (1 : BitVec 64).toNat = 1 := rfl; omega
                  apply vkAlg_wp_load64 hLdOCap; sym =>
                    fsteps_nogrp
                    · ftactic => exact hRet5
                    · ftactic =>
                      have hDlenSub : (BitVec.ofNat 64 poly.coeffs.length - 1).toNat =
                          poly.coeffs.length - 1 := by
                        change (BitVec.ofNat 64 poly.coeffs.length - 1#64).toNat = _
                        rw [vkAlg_bv64_sub1_toNat (by omega), hPLen64]
                      have hDlenLeCap : poly.coeffs.length - 1 ≤ outCap := by
                        have hModC : outCap % 2 ^ 64 = outCap := Nat.mod_eq_of_lt (by omega)
                        have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
                        have hSubM : (2 ^ 64 - (1 : BitVec 64).toNat + poly.coeffs.length) %
                            2 ^ 64 = poly.coeffs.length - 1 := by
                          rw [h1Bv, show 2 ^ 64 - 1 + poly.coeffs.length =
                              (poly.coeffs.length - 1) + 2 ^ 64 by omega,
                            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                        omega
                      apply vkAlg_wp_load64 hLdTmp
                      floop_inv
                        (inv := fun (k, ()) ml =>
                          1 ≤ k.toNat ∧ k.toNat ≤ poly.coeffs.length ∧
                          ∃ (st' : VkAlgArenaState) (done : List VkAlgNumModel),
                            st'.Wf ∧ st.Extends st' ∧ done.length = k.toNat - 1 ∧
                            (∀ n ∈ done, VkAlgNumInArena st' n) ∧
                            (∀ j (hj : j < done.length) (hjp : j + 1 < poly.coeffs.length),
                              vkAlgNumVal st'.limbs (done[j]'hj) =
                                (((j + 1 : Nat) : Int) *
                                  vkAlgNumVal st.limbs (poly.coeffs[j + 1]'hjp))) ∧
                            (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
                             VkAlgWordSlots tmpPtr 16 ⋆
                             VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
                             VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
                             VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                             array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
                             VkAlgNumArrayAt outCPtr done ⋆
                             VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
                               (4 * (outCap - done.length)) ⋆ Eq mR) ml)
                        (μ := fun (k, ()) => poly.coeffs.length - k.toNat)
                      · fjump
                        refine ⟨by decide, by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega,
                          st, [], hWf, vkAlgArenaExtends_refl st, rfl, fun _ h => by simp at h,
                          fun _ hj _ => by simp at hj, ?_⟩
                        simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero,
                          vkAlgNumArrayAt_nil, BitVec.add_zero]
                        exact fperm% hP40Hide.val
                      · rename_i ml ih hKGe1 hKLe st' done hWf' hExt' hDoneLen hDoneIn hDoneVal hmL
                        have hCloseErr : ∀ {sE : VkAlgArenaState} {mE : Mem 64},
                            (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr sE ⋆
                              VkAlgWordSlots tmpPtr 16 ⋆
                              VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
                              VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
                              VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                              array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
                              VkAlgNumArrayAt outCPtr done ⋆
                              VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
                                (4 * (outCap - done.length)) ⋆ Eq mR) mE →
                            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr sE 12 ⋆
                             VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) mE := fun hP => by
                          have h12 := vkAlg_prefix12_close_limbs (fperm% hP)
                          have hSlot := vkAlgPoly1BufSlot_repack hOutCapLe (by omega)
                            (fperm% h12 : (array64 outPtr _ ⋆ VkAlgNumArrayAt outCPtr done ⋆
                              VkAlgWordSlots _ _ ⋆ _) _)
                          exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hSlot : (_ ⋆ Eq mR) _))
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have hKLt : k.toNat < poly.coeffs.length := by omega
                            obtain ⟨_, hmAr'⟩ := vkAlgArenaLimbsAt_open
                              (fperm% hmL : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ _) ml)
                            have hLen' := hWf'.1; have hCap' := hWf'.2.1; have hLLen' := hWf'.2.2.1
                            have hStLen64' := vkAlg_bv64_ofNat_toNat (n := st'.len) (by omega)
                            have hStCap64' := vkAlg_bv64_ofNat_toNat (n := st'.cap) (by omega)
                            have hLdLen' : loadVal ml i64 (arenaPtr + 8#64) =
                                some (BitVec.ofNat 64 st'.len) := by
                              simpa using loadVal_array64 (i := 1) (by simp)
                                (fperm% hmAr' : (array64 arenaPtr _ ⋆ _) ml)
                            have hLdCap' : loadVal ml i64 (arenaPtr + 16#64) =
                                some (BitVec.ofNat 64 st'.cap) := by
                              simpa using loadVal_array64 (i := 2) (by simp)
                                (fperm% hmAr' : (array64 arenaPtr _ ⋆ _) ml)
                            have hLdLP' : loadVal ml i64 arenaPtr = some limbsPtr := by
                              simpa using loadVal_array64 (i := 0) (by simp)
                                (fperm% hmAr' : (array64 arenaPtr _ ⋆ _) ml)
                            have hmLHide : VkRatHide _ := ⟨hmL⟩
                            have hmArHide : VkRatHide _ := ⟨hmAr'⟩
                            clear hmL hmAr'
                            apply vkAlg_wp_load64 hLdLen'; sym => fsteps_nogrp; ftactic =>
                            apply vkAlg_wp_load64 hLdCap'; sym =>
                              fsteps_nogrp
                              · ftactic =>
                                exact hQ 5#64 st' ml (Or.inr (Or.inr (Or.inl rfl))) hWf' hExt'
                                  (fun h => absurd h (by decide)) (fun _ => hCloseErr hmLHide.val)
                              · ftactic =>
                                have hFit1 : 1 ≤ st'.cap - st'.len := by
                                  have hModL : st'.len % 2 ^ 64 = st'.len :=
                                    Nat.mod_eq_of_lt (by omega)
                                  have hSubM : (2 ^ 64 - st'.len + st'.cap) % 2 ^ 64 =
                                      st'.cap - st'.len := by
                                    rw [show 2 ^ 64 - st'.len + st'.cap =
                                      (st'.cap - st'.len) + 2 ^ 64 by omega,
                                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                                  have : (1 : BitVec 64).toNat = 1 := rfl; omega
                                obtain ⟨hWf1, hExt1, hInK1, hVK1⟩ := vk_deriv_store_k hWf' hFit1
                                  (k := k.toNat) (by omega) (by omega)
                                let st1 : VkAlgArenaState :=
                                  ⟨st'.limbs.set st'.len k.toNat, st'.len + 1, st'.cap⟩
                                let rk : VkAlgNumModel := ⟨st'.len, 1, 0, 0⟩
                                have hKBvEq : k = BitVec.ofNat 64 k.toNat :=
                                  BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                                obtain ⟨okL, hmL1⟩ := vkAlgU64ArrayAt_store k.toNat (by omega)
                                  (i := st'.len) (by omega)
                                  (fperm% hmArHide.val :
                                    (VkAlgU64ArrayAt limbsPtr st'.limbs ⋆ _) ml)
                                rw [show limbsPtr + BitVec.ofNat 64 (8 * st'.len) =
                                  limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64) by
                                    rw [vkAlg_bv64_mul8, hStLen64']] at okL hmL1
                                obtain ⟨okLen, hmLen⟩ := vkAlgArenaLimbsAt_store_len
                                  (st := ⟨st'.limbs.set st'.len k.toNat, st'.len, st'.cap⟩)
                                  (st'.len + 1) hWf1 (by fperm hmL1)
                                obtain ⟨ot0, ot1, ot2, ot3, hmT4⟩ := vkAlgNumSlot_store rk
                                  (by dsimp [rk]; omega) (by dsimp [rk]; omega)
                                  (by dsimp [rk]; omega) (by dsimp [rk]; omega)
                                  (fperm% hmLen : (VkAlgNumSlot (tmpPtr + 128#64) ⋆ _) _)
                                have hAdd1 : BitVec.ofNat 64 st'.len + 1 =
                                    BitVec.ofNat 64 (st'.len + 1) :=
                                  BitVec.eq_of_toNat_eq (by
                                    change (BitVec.ofNat 64 st'.len + 1#64).toNat = _
                                    rw [vkAlg_bv64_add1_toNat (by omega), hStLen64',
                                      vkAlg_bv64_ofNat_toNat (by omega)])
                                have hLdOC := loadVal_array64 (i := 0) (by simp)
                                  (fperm% hmT4 : (array64 outPtr _ ⋆ _) _)
                                simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
                                  List.getElem_cons_zero] at hLdOC
                                have hPRoT :=
                                  vkAlgPoly1RoAt_lift (fperm% hmT4 : (_ ⋆ Eq mR) _) hPRoR
                                rcases hPRoT with ⟨cPtrT, _, _, _, hLdCT, _, _, _, _, _⟩
                                have hmT4Hide : VkRatHide _ := ⟨hmT4⟩
                                clear hmL1 hmLen hmT4 hmLHide hmArHide
                                apply vkAlg_wp_load64 hLdLP'; sym => fsteps_nogrp; ftactic =>
                                rw [hKBvEq]; apply vkAlg_wp_store64 okL
                                sym => fsteps_nogrp; ftactic =>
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
                                apply vkAlg_wp_load64 hLdCT; sym => fsteps_nogrp; ftactic =>
                                apply vkAlg_wp_load64 hLdOC; sym => fsteps_nogrp; ftactic =>
                                have hSpOut := vkAlgWordSlots_split_sep
                                  (n := 4 * (outCap - done.length)) 4 (by omega)
                                  (fperm% hmT4Hide.val :
                                    (VkAlgWordSlots _ (4 * (outCap - done.length)) ⋆ _) _)
                                rw [vkAlg_bv64_add_ofNat,
                                  show 32 * done.length + 8 * 4 = 32 * (done.length + 1) by omega,
                                  show 4 * (outCap - done.length) - 4 =
                                    4 * (outCap - (done.length + 1)) by omega] at hSpOut
                                have hKm1Sub :
                                    (BitVec.ofNat 64 k.toNat - 1).toNat = done.length := by
                                  rw [← hKBvEq]; change (k - 1#64).toNat = _
                                  rw [vkAlg_bv64_sub1_toNat (by omega)]; omega
                                have hK1Nat :
                                    (BitVec.ofNat 64 k.toNat + 1).toNat = k.toNat + 1 := by
                                  rw [← hKBvEq]; change (k + 1#64).toNat = _
                                  exact vkAlg_bv64_add1_toNat (x := k) (by omega)
                                let ck := poly.coeffs[k.toNat]'hKLt
                                have hExt01 := vkAlgArenaExtends_trans hExt' hExt1
                                obtain ⟨hInCk1, hVCk1⟩ := vkAlgNumInArena_extends hWf hWf1 hExt01
                                  (hCoeffsIn ck (List.getElem_mem hKLt))
                                (try dsimp only); rw [hI4]
                                apply wp_call_of_spec; apply hMul
                                dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
                                rw [vkAlg_bv64_mul32, hKm1Sub]
                                rw [show VkAlgWordSlots
                                  (outCPtr + BitVec.ofNat 64 (32 * done.length)) 4 =
                                  VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * done.length))
                                  from rfl] at hSpOut
                                refine ⟨limbsPtr, tmpPtr, st1, ck, rk, _, hInCk1, hInK1,
                                  fperm% hSpOut,
                                  fun mF hmF => ⟨by
                                    rw [vkAlg_bv64_mul32, vkAlg_bv64_ofNat_toNat (by omega)]
                                    exact vkAlg_poly1Ro_elem_at hKLt hPRoR (fperm% hmT4Hide.val)
                                      hLdCT (fperm% hmF),
                                    vkAlgNumAt_to_ro (fperm% hmF :
                                      (VkAlgNumAt (tmpPtr + 128#64) rk ⋆ _) mF)⟩, ?_⟩
                                intro rc2 st2 m2 hRc2 hWf2 hExt2 h2Ok h2Err
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have hNe2 : rc2 ≠ 1#64 := by assumption
                                    have h5 : rc2 = 5#64 := by
                                      rcases hRc2 with rfl | rfl; exact absurd rfl hNe2; rfl
                                    have s0 := vkAlgNumAt_to_slot_sep (fperm% (h2Err h5) :
                                      (VkAlgNumAt (tmpPtr + 128#64) rk ⋆ _) m2)
                                    rw [show VkAlgNumSlot
                                      (outCPtr + BitVec.ofNat 64 (32 * done.length)) =
                                      VkAlgWordSlots
                                        (outCPtr + BitVec.ofNat 64 (32 * done.length)) 4
                                      from rfl,
                                      show 32 * (done.length + 1) =
                                        32 * done.length + 8 * 4 by omega,
                                      ← vkAlg_bv64_add_ofNat,
                                      show 4 * (outCap - (done.length + 1)) =
                                        4 * (outCap - done.length) - 4 by omega] at s0
                                    have hTailJ := vkAlgWordSlots_join_sep
                                      (base := outCPtr + BitVec.ofNat 64 (32 * done.length))
                                      (n := 4 * (outCap - done.length)) 4 (by omega)
                                      (fperm% s0)
                                    exact hQ rc2 st2 m2 (vk_eval_rc_ok hRc2 hNe2)
                                      hWf2 (vkAlgArenaExtends_trans hExt01 hExt2)
                                      (fun h => absurd h hNe2) (fun _ => hCloseErr (fperm% hTailJ))
                                  · ftactic => rw [hK1Nat]; omega
                                  · ftactic =>
                                    obtain ⟨dEl, hInEl, hVEl, hm2⟩ := h2Ok (by assumption)
                                    have s0 := vkAlgNumAt_to_slot_sep
                                      (fperm% hm2 : (VkAlgNumAt (tmpPtr + 128#64) rk ⋆ _) m2)
                                    have hSnoc := vkAlgNumArrayAt_snoc (xs := done) (x := dEl)
                                      (fperm% s0 : (VkAlgNumArrayAt outCPtr done ⋆
                                        VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * done.length))
                                          dEl ⋆ _) m2)
                                    have hExt'2 := vkAlgArenaExtends_trans hExt1 hExt2
                                    obtain ⟨hDoneIn2, _⟩ :=
                                      vkAlgListNumInArena_extends hWf' hWf2 hExt'2 hDoneIn
                                    refine ⟨by rw [hK1Nat]; omega, by rw [hK1Nat]; omega, st2,
                                      done ++ [dEl], hWf2, vkAlgArenaExtends_trans hExt01 hExt2,
                                      by rw [hK1Nat]; simp [hDoneLen]; omega,
                                      fun n hn => by
                                        simp only [List.mem_append, List.mem_singleton] at hn
                                        rcases hn with hn | rfl
                                        · exact hDoneIn2 n hn
                                        · exact hInEl,
                                      fun j hj hjp => ?_,
                                      by rw [List.length_append, List.length_singleton]
                                         exact fperm% hSnoc⟩
                                    by_cases hjLt : j < done.length
                                    · rw [List.getElem_append_left hjLt]
                                      have hEq := (vkAlgNumInArena_extends hWf' hWf2 hExt'2
                                        (hDoneIn _ (List.getElem_mem hjLt))).2
                                      rw [hEq]; exact hDoneVal j hjLt hjp
                                    · have hjEq : j = done.length := by simp at hj; omega
                                      subst hjEq
                                      simp only [List.getElem_append_right (Nat.le_refl _),
                                        Nat.sub_self, List.getElem_singleton]
                                      rw [hVEl, hVCk1, hVK1, Int.mul_comm]
                                      have hKEqD : k.toNat = done.length + 1 := by omega
                                      simp only [ck, hKEqD]
                          · ftactic =>
                            have hKEq : k.toNat = poly.coeffs.length := by omega
                            have hDoneFull : done.length = poly.coeffs.length - 1 := by omega
                            have hmLHide : VkRatHide _ := ⟨hmL⟩; clear hmL
                            floop_inv
                              (inv := fun (dlen, ()) mlT =>
                                ml = mlT ∧ dlen.toNat ≤ done.length ∧
                                ∀ i (hi : dlen.toNat ≤ i) (hiL : i < done.length),
                                  (done[i]'hiL).len = 0)
                              (μ := fun (dlen, ()) => dlen.toNat)
                            · fjump; exact ⟨rfl, by rw [hDlenSub]; omega, fun _ hi hiL => by omega⟩
                            · rename_i ihT hDLe hTrail0
                              apply wp_join_group (ts := []) (P := fun () mF =>
                                ml = mF ∧
                                (0 < dlen.toNat → 0 < (done[dlen.toNat - 1]'(by omega)).len))
                              · rintro _Jt ⟨⟩ mF ⟨rfl, hTop⟩
                                sym => fsteps_nogrp; ftactic =>
                                  have hDlenBv : dlen = BitVec.ofNat 64 dlen.toNat :=
                                    BitVec.eq_of_toNat_eq
                                      (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                                  obtain ⟨okLen, hmLen⟩ :=
                                    store_array64 (BitVec.ofNat 64 dlen.toNat) (i := 1) (by simp)
                                      (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                                  simp only [List.set_cons_succ, List.set_cons_zero] at hmLen
                                  rw [hDlenBv]; apply vkAlg_wp_store64 okLen
                                  have h12 := vkAlg_prefix12_close_limbs (fperm% hmLen)
                                  have hPack := vkAlgPoly1BufSlot_pack (st := st') (xs := done)
                                    (dlen := dlen.toNat) hOutCapLe hDLe (by omega)
                                    (fun n hn => hDoneIn n (List.mem_of_mem_take hn))
                                    (fun hp => by simpa [List.getElem_take] using hTop hp)
                                    (fperm% h12)
                                  have hMapEq := vk_deriv_map_eq hPLenGe2 hDoneFull hDLe hDoneIn
                                    (fun j hj => hDoneVal j hj (by omega)) hTrail0 hTop
                                  exact hQ 1#64 st' _ (Or.inl rfl) hWf' hExt'
                                    (fun _ => ⟨done.take dlen.toNat, hMapEq,
                                      fperm% (vkAlg_sep_eq_to_pred hRm
                                        (fperm% hPack : (_ ⋆ Eq mR) _))⟩)
                                    (fun h => absurd rfl h)
                              intro Jt hJt
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hDPos : 0 < dlen.toNat := by
                                    have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                  have hDm1 : (dlen - 1).toNat = dlen.toNat - 1 := by
                                    change (dlen - 1#64).toNat = _
                                    exact vkAlg_bv64_sub1_toNat hDPos
                                  have hLdOC : loadVal ml i64 outPtr = some outCPtr := by
                                    simpa using loadVal_array64 (i := 0) (by simp)
                                      (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                                  have hDoneRo := vkAlgNumArrayAt_to_ro (by omega)
                                    (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr done ⋆ _) ml)
                                  have hElRo := hDoneRo.2 (dlen.toNat - 1) (by omega)
                                  have hLdElLen : loadVal ml i64
                                      (outCPtr + (dlen - 1) * (32 : BitVec 64) + 8#64) =
                                      some (BitVec.ofNat 64
                                        (done[dlen.toNat - 1]'(by omega)).len) := by
                                    rw [vkAlg_bv64_mul32, hDm1]; exact hElRo.2.2.2.2.2.1
                                  apply vkAlg_wp_load64 hLdOC; sym => fsteps_nogrp; ftactic =>
                                  apply vkAlg_wp_load64 hLdElLen; sym =>
                                    fsteps_nogrp
                                    · ftactic => rw [hDm1]; omega
                                    · ftactic =>
                                      have hEl0 := vkAlg_bv64_eq0_nat hElRo.2.1
                                        (by assumption : BitVec.ofNat 64 _ = 0)
                                      refine ⟨rfl, by rw [hDm1]; omega, fun i hi1 hi2 => ?_⟩
                                      rw [hDm1] at hi1
                                      by_cases hEq : i = dlen.toNat - 1
                                      · subst hEq; exact hEl0
                                      · exact hTrail0 i (by omega) hi2
                                    · ftactic =>
                                      exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos
                                        (by assumption : BitVec.ofNat 64 _ ≠ 0)⟩
                                · ftactic =>
                                  have hD0 : dlen.toNat = 0 := by
                                    have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                  exact ⟨rfl, fun hp => by omega⟩

#assert_std3 vkAlg_poly1Ro_elem_at
#assert_std3 vkAlg_prefix12_open_limbs
#assert_std3 vkAlg_prefix12_close_limbs
#assert_std3 vkAlgNumInArena_zeroPad
#assert_std3 brep_vkalg_rat_cmp_wp
#assert_std3 brep_vkalg_poly1_eval_rat_sgn_wp
#assert_std3 brep_vkalg_poly1_deriv_wp

end LeanQbe.T.Examples.BRep.Proofs
