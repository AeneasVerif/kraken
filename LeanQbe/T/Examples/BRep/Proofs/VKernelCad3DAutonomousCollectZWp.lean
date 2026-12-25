/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCollectYWp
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
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# VKernelCad3DAutonomousCollectZWp — Tier-1 WP Proof for Function `28` (`collect_cell_z`)

100% Tier-1 full functional `Γ`-parametric FrameCalc V2.10 (`framecalc.check true`,
`framecalc.foldPk true`, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
WP proof for `28. brep_vkcad3d_collect_cell_z` (`vkCad3d_collect_cell_z_wp`), including
fail-closed `-2` rejection on tori or tilted cones (`uz != 0 || vz != 0`).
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
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Separation-Logic & Arithmetic Helpers -/

private theorem cz_in_zroot_bv_iff {v : Int} (hv : vkCad3dInI64 v) :
    ((BitVec.ofInt 64 v).toNat + 16383) % 2 ^ 64 ≤ 32766 ↔
      (-vkCad3dZRootBound ≤ v ∧ v ≤ vkCad3dZRootBound) := by
  have h := vkCad3d_bv64_shift_le_iff hv (B := 16383) (by decide)
  simpa [vkCad3dZRootBound] using h

private theorem cz_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem cz_step_ok {zOutPtr cntBv : BitVec 64} {acc : List VkCad3dZRootModel}
    (r : VkCad3dZRootModel) {zCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hCnt : cntBv.toNat = acc.length) (hLt : acc.length < zCap) (hCap59 : zCap < 2 ^ 59)
    (hm : (VkCad3dZRootArrayAt zOutPtr (acc ++ [r]) ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * (acc.length + 1)))
             (zCap - (acc.length + 1)) ⋆ R) m) :
    (cntBv + 1#64).toNat = (acc ++ [r]).length ∧ (acc ++ [r]).length ≤ zCap ∧
    (VkCad3dZRootArrayAt zOutPtr (acc ++ [r]) ⋆
     VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ [r]).length))
       (zCap - (acc ++ [r]).length) ⋆ R) m := by
  have h1 := vkCad3d_bv64_add1_toNat (x := cntBv) (by omega)
  refine ⟨by rw [show (1#64 : BitVec 64) = 1 from rfl, h1, hCnt]; simp, by simp; omega,
    by simpa only [List.length_append, List.length_singleton] using hm⟩

private theorem cz_ovf_ret {zOutPtr : BitVec 64} {pref zs acc tail : List VkCad3dZRootModel}
    {zCap : Nat} {supp : Prop} {R : Mem 64 → Prop} {m m0 : Mem 64} {Q : Post [i64]}
    (hSupp : supp)
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64),
      (¬ supp → rc = 18446744073709551614#64 → m' = m0 → Q (rc, ()) m') ∧
      (supp → pref.length + zs.length ≤ zCap → rc = BitVec.ofNat 64 (pref.length + zs.length) →
        (VkCad3dZRootArrayAt zOutPtr (pref ++ zs) ⋆
         VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * (pref.length + zs.length)))
           (zCap - (pref.length + zs.length)) ⋆ R) m' → Q (rc, ()) m') ∧
      (supp → zCap < pref.length + zs.length → rc = 18446744073709551615#64 →
        (VkCad3dZRootSlots zOutPtr zCap ⋆ R) m' → Q (rc, ()) m'))
    (hEq : acc ++ tail = pref ++ zs) (hLenPos : 0 < tail.length)
    (hFull : acc.length = zCap)
    (hm : (VkCad3dZRootArrayAt zOutPtr acc ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length))
             (zCap - acc.length) ⋆ R) m) :
    Q (18446744073709551615#64, ()) m := by
  have hTot : acc.length + tail.length = pref.length + zs.length := by
    have := congrArg List.length hEq; simpa using this
  have hOvf : zCap < pref.length + zs.length := by omega
  have hmS := vkCad3d_zArr_slots_join hm
  rw [Nat.add_sub_of_le (by omega)] at hmS
  exact (hQ 18446744073709551615#64 m).2.2 hSupp hOvf rfl hmS

private theorem cz_surf_loads {sPtr : BitVec 64} {s : VkabSurfModel} {m : Mem 64}
    (hs : VkCad3dSurfRoAt sPtr s m) :
    VkCad3dSurfInRange s ∧
    loadVal m i32 sPtr = some (BitVec.ofNat 32 s.surfId) ∧
    loadVal m i32 (sPtr + 4#64) = some (BitVec.ofNat 32 s.kind) ∧
    loadVal m i64 (sPtr + 8#64) = some (BitVec.ofNat 64 s.frameScale) ∧
    loadVal m i64 (sPtr + 16#64) = some (BitVec.ofInt 64 s.cx) ∧
    loadVal m i64 (sPtr + 24#64) = some (BitVec.ofInt 64 s.cy) ∧
    loadVal m i64 (sPtr + 32#64) = some (BitVec.ofInt 64 s.cz) ∧
    loadVal m i64 (sPtr + 40#64) = some (BitVec.ofInt 64 s.ux) ∧
    loadVal m i64 (sPtr + 48#64) = some (BitVec.ofInt 64 s.uy) ∧
    loadVal m i64 (sPtr + 56#64) = some (BitVec.ofInt 64 s.uz) ∧
    loadVal m i64 (sPtr + 64#64) = some (BitVec.ofInt 64 s.vx) ∧
    loadVal m i64 (sPtr + 72#64) = some (BitVec.ofInt 64 s.vy) ∧
    loadVal m i64 (sPtr + 80#64) = some (BitVec.ofInt 64 s.vz) ∧
    loadVal m i64 (sPtr + 88#64) = some (BitVec.ofInt 64 s.wx) ∧
    loadVal m i64 (sPtr + 96#64) = some (BitVec.ofInt 64 s.wy) ∧
    loadVal m i64 (sPtr + 104#64) = some (BitVec.ofInt 64 s.wz) ∧
    loadVal m i64 (sPtr + 112#64) = some (BitVec.ofInt 64 s.r1) ∧
    loadVal m i64 (sPtr + 120#64) = some (BitVec.ofInt 64 s.r2) := hs

private theorem cz_surfRo_frame {m m' : Mem 64} {F : Mem 64 → Prop} {p : Val i64}
    {s : VkabSurfModel} (hFr : (Eq m ⋆ F) m') (h : VkCad3dSurfRoAt p s m) :
    VkCad3dSurfRoAt p s m' := by
  obtain ⟨hr, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := h
  exact ⟨hr, loadVal_frame hFr l0, loadVal_frame hFr l1, loadVal_frame hFr l2,
    loadVal_frame hFr l3, loadVal_frame hFr l4, loadVal_frame hFr l5, loadVal_frame hFr l6,
    loadVal_frame hFr l7, loadVal_frame hFr l8, loadVal_frame hFr l9, loadVal_frame hFr l10,
    loadVal_frame hFr l11, loadVal_frame hFr l12, loadVal_frame hFr l13, loadVal_frame hFr l14,
    loadVal_frame hFr l15, loadVal_frame hFr l16⟩

private theorem cz_nodeRo_frame {m m' : Mem 64} {F : Mem 64 → Prop} {p : Val i64}
    {nd : VkabCsgNodeModel} (hFr : (Eq m ⋆ F) m') (h : VkCad3dCsgNodeRoAt p nd m) :
    VkCad3dCsgNodeRoAt p nd m' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, l0, l1, l2, l3, l4, l5⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, loadVal_frame hFr l0, loadVal_frame hFr l1,
    loadVal_frame hFr l2, loadVal_frame hFr l3, loadVal_frame hFr l4, loadVal_frame hFr l5⟩

private theorem cz_fdiv_spec {n : Int} {d : Nat} {m : Mem 64}
    (hnB : -(2 ^ 60 : Int) ≤ n ∧ n ≤ 2 ^ 60) (hdLt : d < 2 ^ 60) :
    vkCad3dFloorDivSpec (BitVec.ofInt 64 n, BitVec.ofNat 64 d, ()) m
      (fun (zBv, ()) m1 => m = m1 ∧ zBv = BitVec.ofInt 64 (vkCad3dFloorDiv n d))
      (fun _ _ _ _ => False) := by
  have hnRg : vkCad3dInI64 n := by unfold vkCad3dInI64; omega
  refine ⟨by rw [vkCad3d_bv64_ofInt_toInt hnRg]; omega,
    by rw [vkCad3d_bv64_ofInt_toInt hnRg]; omega, rfl, ?_⟩
  rw [vkCad3d_bv64_ofInt_toInt hnRg, vkCad3d_bv64_ofNat_toNat (by omega)]

/-! ## 2. Reusable C0 Sub-Expression WP Helpers -/

private def czPushExpr (zv sidBv zOutPtr zCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .add i64, args := (.var zv, .imm 16383, ()) } fun p1 =>
    .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool hc,
            args := (.var p1.1, .imm 32766, ()) } fun p2 =>
    .jnz (.var p2.1)
      (.let_ { sig := [i64, i64], code := .cmp .uge i64 .bool hc,
               args := (.var cntBv, .var zCapBv, ()) } fun p3 =>
       .jnz (.var p3.1) (.ret (.imm 18446744073709551615, ()))
         (.let_ { sig := [i64, i64], code := .mul i64,
                  args := (.var cntBv, .imm 16, ()) } fun p4 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var zOutPtr, .var p4.1, ()) } fun p5 =>
          .store (.var zv) (.var p5.1)
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var cntBv, .imm 16, ()) } fun p6 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var zOutPtr, .var p6.1, ()) } fun p7 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var p7.1, .imm 8, ()) } fun p8 =>
             .store (.var sidBv) (.var p8.1)
               (.let_ { sig := [i64, i64], code := .add i64,
                        args := (.var cntBv, .imm 1, ()) } fun p9 =>
                .jump Js.1 (.var p9.1, ())))))
      (.jump Js.1 (.var cntBv, ()))

private theorem cz_push_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {zOutPtr zCapBv cntBv : Val i64} {zv : Int} {sid : Nat}
    {acc : List VkCad3dZRootModel} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hvRg : vkCad3dInI64 zv) (hSid64 : sid < 2 ^ 64)
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ zCapBv.toNat) (hCap59 : zCapBv.toNat < 2 ^ 59)
    (hm : (VkCad3dZRootArrayAt zOutPtr acc ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length))
             (zCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : -vkCad3dZRootBound ≤ zv ∧ zv ≤ vkCad3dZRootBound →
      acc.length = zCapBv.toNat → Q (18446744073709551615#64, ()) m)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ vkCad3dPushZRootIfIn zv sid).length →
      (acc ++ vkCad3dPushZRootIfIn zv sid).length ≤ zCapBv.toNat →
      (VkCad3dZRootArrayAt zOutPtr (acc ++ vkCad3dPushZRootIfIn zv sid) ⋆
       VkCad3dZRootSlots
         (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ vkCad3dPushZRootIfIn zv sid).length))
         (zCapBv.toNat - (acc ++ vkCad3dPushZRootIfIn zv sid).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (czPushExpr (BitVec.ofInt 64 zv) (BitVec.ofNat 64 sid)
      zOutPtr zCapBv cntBv k) m := by
  dsimp only [czPushExpr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    let acc' := acc ++ vkCad3dPushZRootIfIn zv sid
    c'.toNat = acc'.length ∧ acc'.length ≤ zCapBv.toNat ∧
    (VkCad3dZRootArrayAt zOutPtr acc' ⋆
     VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc'.length))
       (zCapBv.toNat - acc'.length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp
    · rename_i hcIn; exact hOvf ((cz_in_zroot_bv_iff hvRg).mp hcIn) (by omega)
    · rename_i hcIn
      have hIn := (cz_in_zroot_bv_iff hvRg).mp hcIn
      have hPush : vkCad3dPushZRootIfIn zv sid = [{ zVal := zv, surfId := sid }] := by
        unfold vkCad3dPushZRootIfIn; simp only [hIn, and_self, ↓reduceIte]
      have hLt : acc.length < zCapBv.toNat := by omega
      obtain ⟨s0, s1, _, hm'⟩ := vkCad3d_zArr_push_slot
        { zVal := zv, surfId := sid } hCnt hLt ⟨hvRg, hSid64⟩ hm
      apply vkCad3d_wp_store64 s0; c0_hfast_nogrp
      apply vkCad3d_wp_store64 s1; c0_hfast_nogrp
      exact hJ (cntBv + 1#64, ()) _
        (by dsimp only; rw [hPush]; exact cz_step_ok _ hCnt hLt hCap59 hm')
    · have hOut : ¬ (-vkCad3dZRootBound ≤ zv ∧ zv ≤ vkCad3dZRootBound) :=
        fun hb => hc ((cz_in_zroot_bv_iff hvRg).mpr hb)
      have hPush : vkCad3dPushZRootIfIn zv sid = [] := by
        unfold vkCad3dPushZRootIfIn; simp only [hOut, ↓reduceIte]
      exact hJ (cntBv, ()) m ⟨by rw [hPush]; simpa using hCnt,
        by rw [hPush]; simpa using hAccLe, by rw [hPush]; simpa using hm⟩

private def czPushCzExpr (sPtr sidBv zOutPtr zCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 32, ()) } fun p1 =>
    .load i64 (.var p1.1) fun ld1 =>
    .let_ { sig := [i64, i64], code := .add i64, args := (.var ld1, .imm 16383, ()) } fun p2 =>
    .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool hc,
            args := (.var p2.1, .imm 32766, ()) } fun p3 =>
    .jnz (.var p3.1)
      (.let_ { sig := [i64, i64], code := .cmp .uge i64 .bool hc,
               args := (.var cntBv, .var zCapBv, ()) } fun p4 =>
       .jnz (.var p4.1) (.ret (.imm 18446744073709551615, ()))
         (.let_ { sig := [i64, i64], code := .mul i64,
                  args := (.var cntBv, .imm 16, ()) } fun p5 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var zOutPtr, .var p5.1, ()) } fun p6 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var sPtr, .imm 32, ()) } fun p7 =>
          .load i64 (.var p7.1) fun ld2 =>
          .store (.var ld2) (.var p6.1)
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var cntBv, .imm 16, ()) } fun p8 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var zOutPtr, .var p8.1, ()) } fun p9 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var p9.1, .imm 8, ()) } fun p10 =>
             .store (.var sidBv) (.var p10.1)
               (.let_ { sig := [i64, i64], code := .add i64,
                        args := (.var cntBv, .imm 1, ()) } fun p11 =>
                .jump Js.1 (.var p11.1, ())))))
      (.jump Js.1 (.var cntBv, ()))

private theorem cz_push_cz_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {sPtr zOutPtr zCapBv cntBv : Val i64} {cz : Int} {sid : Nat}
    {acc : List VkCad3dZRootModel} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (lCz : loadVal m i64 (sPtr + 32#64) = some (BitVec.ofInt 64 cz))
    (hCzRg : vkCad3dInI64 cz) (hSid64 : sid < 2 ^ 64)
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ zCapBv.toNat) (hCap59 : zCapBv.toNat < 2 ^ 59)
    (hm : (VkCad3dZRootArrayAt zOutPtr acc ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length))
             (zCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : -vkCad3dZRootBound ≤ cz ∧ cz ≤ vkCad3dZRootBound →
      acc.length = zCapBv.toNat → Q (18446744073709551615#64, ()) m)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ vkCad3dPushZRootIfIn cz sid).length →
      (acc ++ vkCad3dPushZRootIfIn cz sid).length ≤ zCapBv.toNat →
      (VkCad3dZRootArrayAt zOutPtr (acc ++ vkCad3dPushZRootIfIn cz sid) ⋆
       VkCad3dZRootSlots
         (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ vkCad3dPushZRootIfIn cz sid).length))
         (zCapBv.toNat - (acc ++ vkCad3dPushZRootIfIn cz sid).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (czPushCzExpr sPtr (BitVec.ofNat 64 sid) zOutPtr zCapBv cntBv k) m := by
  dsimp only [czPushCzExpr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    let acc' := acc ++ vkCad3dPushZRootIfIn cz sid
    c'.toNat = acc'.length ∧ acc'.length ≤ zCapBv.toNat ∧
    (VkCad3dZRootArrayAt zOutPtr acc' ⋆
     VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc'.length))
       (zCapBv.toNat - acc'.length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lCz; c0_hfast_nogrp
    · rename_i hcIn; exact hOvf ((cz_in_zroot_bv_iff hCzRg).mp hcIn) (by omega)
    · rename_i hcIn
      have hIn := (cz_in_zroot_bv_iff hCzRg).mp hcIn
      have hPush : vkCad3dPushZRootIfIn cz sid = [{ zVal := cz, surfId := sid }] := by
        unfold vkCad3dPushZRootIfIn; simp only [hIn, and_self, ↓reduceIte]
      have hLt : acc.length < zCapBv.toNat := by omega
      apply vkCad3d_wp_load64 lCz
      obtain ⟨s0, s1, _, hm'⟩ := vkCad3d_zArr_push_slot
        { zVal := cz, surfId := sid } hCnt hLt ⟨hCzRg, hSid64⟩ hm
      apply vkCad3d_wp_store64 s0; c0_hfast_nogrp
      apply vkCad3d_wp_store64 s1; c0_hfast_nogrp
      exact hJ (cntBv + 1#64, ()) _
        (by dsimp only; rw [hPush]; exact cz_step_ok _ hCnt hLt hCap59 hm')
    · have hOut : ¬ (-vkCad3dZRootBound ≤ cz ∧ cz ≤ vkCad3dZRootBound) :=
        fun hb => hc ((cz_in_zroot_bv_iff hCzRg).mpr hb)
      have hPush : vkCad3dPushZRootIfIn cz sid = [] := by
        unfold vkCad3dPushZRootIfIn; simp only [hOut, ↓reduceIte]
      exact hJ (cntBv, ()) m ⟨by rw [hPush]; simpa using hCnt,
        by rw [hPush]; simpa using hAccLe, by rw [hPush]; simpa using hm⟩

private def czSphereQuadRes (cz d : Int) (sid : Nat) : List VkCad3dZRootModel :=
  if d < 0 then [] else if d = 0 then vkCad3dPushZRootIfIn cz sid
  else let h : Int := (vkCad3dQuadCeilHalf d.natAbs : Int)
    vkCad3dPushZRootIfIn (cz - h) sid ++ vkCad3dPushZRootIfIn (cz + h) sid

private def czSphereQuadExpr (sPtr dBv sidBv zOutPtr zCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
            args := (.var dBv, .imm 0, ()) } fun p7 =>
    .jnz (.var p7.1)
      (czPushCzExpr sPtr sidBv zOutPtr zCapBv cntBv fun c => .jump Js.1 (.var c.1, ()))
      (.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.1 (.var p.1, ()))
         Blocks.nil) fun Js2 =>
       .let_ { sig := [i64, i64], code := .cmp .sgt i64 .bool hc,
               args := (.var dBv, .imm 0, ()) } fun p8 =>
       .jnz (.var p8.1)
         (.call (as := [i64]) (bs := [i64]) "brep_vkcad3d_isqrt64" (.var dBv, ()) fun p9 =>
          .let_ { sig := [i64, i64], code := .lshr i64,
                  args := (.var p9.1, .imm 1, ()) } fun p10 =>
          .group (fun _ => Blocks.cons (fun (p11 : Tup Val [i64]) =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 32, ()) } fun p12 =>
            .load i64 (.var p12.1) fun ld1 =>
            .let_ { sig := [i64, i64], code := .sub i64,
                    args := (.var ld1, .var p11.1, ()) } fun p13 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 32, ()) } fun p14 =>
            .load i64 (.var p14.1) fun ld2 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var ld2, .var p11.1, ()) } fun p15 =>
            czPushExpr p13.1 sidBv zOutPtr zCapBv cntBv fun c1 =>
              czPushExpr p15.1 sidBv zOutPtr zCapBv c1.1 fun c2 =>
                .jump Js2.1 (.var c2.1, ())) Blocks.nil) fun Jh =>
            .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var p9.1, .imm 2, ()) } fun pa =>
              .let_ { sig := [i64, i64], code := .lshr i64,
                      args := (.var pa.1, .imm 1, ()) } fun pb =>
              .jump Jh.1 (.var pb.1, ())) Blocks.nil) fun Js3 =>
              .let_ { sig := [i64, i64], code := .mul i64,
                      args := (.var p9.1, .var p9.1, ()) } fun pm =>
              .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
                      args := (.var pm.1, .var dBv, ()) } fun pn =>
              .jnz (.var pn.1) (.jump Js3.1 ())
                (.let_ { sig := [i64, i64], code := .and i64,
                         args := (.var p9.1, .imm 1, ()) } fun po =>
                 .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
                         args := (.var po.1, .imm 0, ()) } fun pq =>
                 .jnz (.var pq.1) (.jump Js3.1 ()) (.jump Jh.1 (.var p10.1, ()))))
         (.jump Js2.1 (.var cntBv, ())))

private theorem cz_sphere_quad_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hSqrt : Γ.Has "brep_vkcad3d_isqrt64" vkCad3dIsqrt64Spec)
    {sPtr zOutPtr zCapBv cntBv : Val i64} {cz d : Int} {sid : Nat}
    {acc : List VkCad3dZRootModel} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (lCz : loadVal m i64 (sPtr + 32#64) = some (BitVec.ofInt 64 cz))
    (hCzB : (-16384 : Int) ≤ cz ∧ cz ≤ 16384)
    (hDB : -(2 ^ 36 : Int) ≤ d ∧ d ≤ 2 ^ 36) (hSid64 : sid < 2 ^ 64)
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ zCapBv.toNat) (hCap59 : zCapBv.toNat < 2 ^ 59)
    (hm : (VkCad3dZRootArrayAt zOutPtr acc ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length))
             (zCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : ∀ (cur : List VkCad3dZRootModel) (mC : Mem 64) (extra : List VkCad3dZRootModel),
      cur ++ extra = acc ++ czSphereQuadRes cz d sid →
      0 < extra.length → cur.length = zCapBv.toNat →
      (VkCad3dZRootArrayAt zOutPtr cur ⋆
       VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * cur.length))
         (zCapBv.toNat - cur.length) ⋆ R) mC → Q (18446744073709551615#64, ()) mC)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ czSphereQuadRes cz d sid).length →
      (acc ++ czSphereQuadRes cz d sid).length ≤ zCapBv.toNat →
      (VkCad3dZRootArrayAt zOutPtr (acc ++ czSphereQuadRes cz d sid) ⋆
       VkCad3dZRootSlots
         (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ czSphereQuadRes cz d sid).length))
         (zCapBv.toNat - (acc ++ czSphereQuadRes cz d sid).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (czSphereQuadExpr sPtr (BitVec.ofInt 64 d) (BitVec.ofNat 64 sid)
      zOutPtr zCapBv cntBv k) m := by
  dsimp only [czSphereQuadExpr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    c'.toNat = (acc ++ czSphereQuadRes cz d sid).length ∧
    (acc ++ czSphereQuadRes cz d sid).length ≤ zCapBv.toNat ∧
    (VkCad3dZRootArrayAt zOutPtr (acc ++ czSphereQuadRes cz d sid) ⋆
     VkCad3dZRootSlots
       (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ czSphereQuadRes cz d sid).length))
       (zCapBv.toNat - (acc ++ czSphereQuadRes cz d sid).length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp
    · have hd0 : d = 0 := (vkCad3d_bv64_ofInt_eq_iff (by unfold vkCad3dInI64; omega)
        (by unfold vkCad3dInI64; omega)).mp hc
      have hRes0 : czSphereQuadRes cz d sid = vkCad3dPushZRootIfIn cz sid := by
        simp [czSphereQuadRes, hd0]
      exact cz_push_cz_wp lCz (by unfold vkCad3dInI64; omega) hSid64 hCnt hAccLe hCap59 hm
        (fun hIn hFull => by
          have hP : vkCad3dPushZRootIfIn cz sid = [{ zVal := cz, surfId := sid }] := by
            unfold vkCad3dPushZRootIfIn; simp only [hIn, and_self, ↓reduceIte]
          exact hOvf acc m [{ zVal := cz, surfId := sid }] (by rw [hRes0, hP]) (by simp) hFull hm)
        (fun c' m' hC' hL' hm' => by
          c0_hfast_nogrp; exact hJ (c', ()) m' (by rw [hRes0]; exact ⟨hC', hL', hm'⟩))
    · have hdNe : d ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
      apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
        c'.toNat = (acc ++ czSphereQuadRes cz d sid).length ∧
        (acc ++ czSphereQuadRes cz d sid).length ≤ zCapBv.toNat ∧
        (VkCad3dZRootArrayAt zOutPtr (acc ++ czSphereQuadRes cz d sid) ⋆
         VkCad3dZRootSlots
           (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ czSphereQuadRes cz d sid).length))
           (zCapBv.toNat - (acc ++ czSphereQuadRes cz d sid).length) ⋆ R) m')
      · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
      intro _J hJ; c0_hfast_nogrp
      · have hdPos : 0 < d := (vkCad3d_bv64_slt_iff (by unfold vkCad3dInI64; omega)
          (by unfold vkCad3dInI64; omega)).mp hc
        have hDToNat : (BitVec.ofInt 64 d).toNat = d.natAbs := by
          rw [show d = (d.natAbs : Int) by omega, BitVec.ofInt_natCast,
            vkCad3d_bv64_ofNat_toNat (by omega)]; simp only [Int.natAbs_natCast]
        refine ⟨(fun (rtBv, ()) m1 =>
            m = m1 ∧ rtBv = BitVec.ofNat 64 (vkCad3dIsqrt64 d.natAbs)),
          (fun _ _ _ _ => False),
          hSqrt _ _ _ _ (by
            dsimp only [vals, Arg.val, vkCad3dIsqrt64Spec]; rw [hDToNat]; exact ⟨rfl, rfl⟩),
          ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨rtBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        obtain ⟨hHVal, hHBnd⟩ := vkCad3d_bv64_quadCeilHalf hdPos (by omega)
        let h : Int := (vkCad3dQuadCeilHalf d.natAbs : Int)
        have hResP : czSphereQuadRes cz d sid = vkCad3dPushZRootIfIn (cz - h) sid ++
            vkCad3dPushZRootIfIn (cz + h) sid := by
          unfold czSphereQuadRes; simp only [show ¬ d < 0 by omega, hdNe, ↓reduceIte]; rfl
        have hHBvInt : BitVec.ofNat 64 (vkCad3dQuadCeilHalf d.natAbs) = BitVec.ofInt 64 h :=
          (BitVec.ofInt_natCast 64 _).symm
        apply wp_join_group (ts := [i64])
          (P := fun (hBv, ()) m2 => m = m2 ∧ hBv = BitVec.ofInt 64 h)
        · rintro _Jh ⟨hBv, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
          dsimp only [Blocks.get_here]
          apply vkCad3d_wp_load64 lCz; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lCz; c0_hfast_nogrp
          rw [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_add]
          exact cz_push_wp (by unfold vkCad3dInI64; omega) hSid64 hCnt hAccLe hCap59 hm
            (fun hIn0 hFull => by
              have hP0 : vkCad3dPushZRootIfIn (cz - h) sid =
                  [{ zVal := cz - h, surfId := sid }] := by
                unfold vkCad3dPushZRootIfIn; simp only [hIn0, and_self, ↓reduceIte]
              exact hOvf acc m ([{ zVal := cz - h, surfId := sid }] ++
                vkCad3dPushZRootIfIn (cz + h) sid) (by rw [hResP, hP0]) (by simp) hFull hm)
            (fun c1 m3 hc1 hl1 hm3 =>
              cz_push_wp (by unfold vkCad3dInI64; omega) hSid64 hc1 hl1 hCap59 hm3
                (fun hIn1 hFull => by
                  have hP1 : vkCad3dPushZRootIfIn (cz + h) sid =
                      [{ zVal := cz + h, surfId := sid }] := by
                    unfold vkCad3dPushZRootIfIn; simp only [hIn1, and_self, ↓reduceIte]
                  exact hOvf (acc ++ vkCad3dPushZRootIfIn (cz - h) sid) m3
                    [{ zVal := cz + h, surfId := sid }]
                    (by rw [hResP, hP1, List.append_assoc]) (by simp) hFull hm3)
                (fun c2 m4 hc2 hl2 hm4 => by
                  c0_hfast_nogrp
                  exact hJ (c2, ()) m4 (by rw [hResP, ← List.append_assoc]; exact ⟨hc2, hl2, hm4⟩)))
        · intro _Jh hJh; c0_hfast_nogrp
          apply wp_join_group (ts := [])
            (P := fun () m2 => m = m2 ∧
              (BitVec.ofNat 64 (vkCad3dIsqrt64 d.natAbs) *
               BitVec.ofNat 64 (vkCad3dIsqrt64 d.natAbs) ≠ BitVec.ofInt 64 d ∨
               (BitVec.ofNat 64 (vkCad3dIsqrt64 d.natAbs) &&& 1#64) ≠ 0#64))
          · rintro _Js ⟨⟩ m2 ⟨rfl, hOr⟩
            dsimp only [Blocks.get_here]; c0_hfast_nogrp
            simp only [hOr, ↓reduceIte] at hHVal
            exact hJh _ m ⟨rfl, hHVal.trans hHBvInt⟩
          · intro _Js hJs; c0_hfast_nogrp
            · exact hJs () m ⟨rfl, Or.inl hc⟩
            · exact hJs () m ⟨rfl, Or.inr hc⟩
            · rename_i hEqSq
              have hNotOr : ¬ (BitVec.ofNat 64 (vkCad3dIsqrt64 d.natAbs) *
                  BitVec.ofNat 64 (vkCad3dIsqrt64 d.natAbs) ≠ BitVec.ofInt 64 d ∨
                  (BitVec.ofNat 64 (vkCad3dIsqrt64 d.natAbs) &&& 1#64) ≠ 0#64) :=
                fun h => h.elim (fun a => a hEqSq) (fun b => b hc)
              simp only [hNotOr, ↓reduceIte] at hHVal
              exact hJh _ m ⟨rfl, hHVal.trans hHBvInt⟩
      · have hdNeg : d < 0 := by
          have := vkCad3d_bv64_slt_false (a := 0) (b := d)
            (by unfold vkCad3dInI64; omega) (by unfold vkCad3dInI64; omega) hc; omega
        have hResN : czSphereQuadRes cz d sid = [] := by simp [czSphereQuadRes, hdNeg]
        exact hJ (cntBv, ()) m ⟨by rw [hResN]; simpa using hCnt,
          by rw [hResN]; simpa using hAccLe, by rw [hResN]; simpa using hm⟩

private def czCylDiscRes (s : VkabSurfModel) (a bHalf dCyl : Int) : List VkCad3dZRootModel :=
  let den := (2 * a).natAbs
  if dCyl < 0 then []
  else if dCyl = 0 then vkCad3dPushZRootIfIn (vkCad3dFloorDiv (2 * a * s.cz - bHalf) den) s.surfId
  else let rt : Int := (vkCad3dIsqrt64 dCyl.natAbs : Int)
    let rAdj : Int := if rt * rt = dCyl then rt else rt + 1
    let scRt := (s.frameScale : Int) * rAdj
    let zLo := vkCad3dFloorDiv (2 * a * s.cz - bHalf - scRt) den
    let nHi := 2 * a * s.cz - bHalf + scRt
    let qHi := vkCad3dFloorDiv nHi den
    let zHi := if qHi * (den : Int) = nHi then qHi else qHi + 1
    vkCad3dPushZRootIfIn zLo s.surfId ++ vkCad3dPushZRootIfIn zHi s.surfId

private def czCylDiscExpr (sPtr aBv bHalfBv dCylBv denBv sidBv zOutPtr zCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
            args := (.var dCylBv, .imm 0, ()) } fun p1 =>
    .jnz (.var p1.1)
      (.let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var aBv, ()) } fun q1 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 32, ()) } fun q2 =>
       .load i64 (.var q2.1) fun lCz =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var q1.1, .var lCz, ()) } fun q3 =>
       .let_ { sig := [i64, i64], code := .sub i64,
               args := (.var q3.1, .var bHalfBv, ()) } fun q4 =>
       .call (as := [i64, i64]) (bs := [i64]) "brep_vkcad3d_floor_div"
         (.var q4.1, .var denBv, ()) fun zv =>
       czPushExpr zv.1 sidBv zOutPtr zCapBv cntBv fun c => .jump Js.1 (.var c.1, ()))
      (.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.1 (.var p.1, ()))
         Blocks.nil) fun Js2 =>
       .let_ { sig := [i64, i64], code := .cmp .sgt i64 .bool hc,
               args := (.var dCylBv, .imm 0, ()) } fun p2 =>
       .jnz (.var p2.1)
         (.call (as := [i64]) (bs := [i64]) "brep_vkcad3d_isqrt64" (.var dCylBv, ()) fun rt =>
          .group (fun _ => Blocks.cons (fun (ra : Tup Val [i64]) =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 8, ()) } fun s1 =>
            .load i64 (.var s1.1) fun lSc =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.var lSc, .var ra.1, ()) } fun scRt =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.imm 2, .var aBv, ()) } fun s2 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 32, ()) } fun s3 =>
            .load i64 (.var s3.1) fun lCz1 =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.var s2.1, .var lCz1, ()) } fun s4 =>
            .let_ { sig := [i64, i64], code := .sub i64,
                    args := (.var s4.1, .var bHalfBv, ()) } fun s5 =>
            .let_ { sig := [i64, i64], code := .sub i64,
                    args := (.var s5.1, .var scRt.1, ()) } fun nLo =>
            .call (as := [i64, i64]) (bs := [i64]) "brep_vkcad3d_floor_div"
              (.var nLo.1, .var denBv, ()) fun zLo =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.imm 2, .var aBv, ()) } fun t1 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var sPtr, .imm 32, ()) } fun t2 =>
            .load i64 (.var t2.1) fun lCz2 =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.var t1.1, .var lCz2, ()) } fun t3 =>
            .let_ { sig := [i64, i64], code := .sub i64,
                    args := (.var t3.1, .var bHalfBv, ()) } fun t4 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var t4.1, .var scRt.1, ()) } fun nHi =>
            .call (as := [i64, i64]) (bs := [i64]) "brep_vkcad3d_floor_div"
              (.var nHi.1, .var denBv, ()) fun qHi =>
            .group (fun _ => Blocks.cons (fun (zHi : Tup Val [i64]) =>
              czPushExpr zLo.1 sidBv zOutPtr zCapBv cntBv fun c1 =>
                czPushExpr zHi.1 sidBv zOutPtr zCapBv c1.1 fun c2 =>
                  .jump Js2.1 (.var c2.1, ())) Blocks.nil) fun Jzh =>
              .let_ { sig := [i64, i64], code := .mul i64,
                      args := (.var qHi.1, .var denBv, ()) } fun u1 =>
              .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
                      args := (.var u1.1, .var nHi.1, ()) } fun u2 =>
              .jnz (.var u2.1)
                (.let_ { sig := [i64, i64], code := .add i64,
                         args := (.var qHi.1, .imm 1, ()) } fun u3 =>
                 .jump Jzh.1 (.var u3.1, ()))
                (.jump Jzh.1 (.var qHi.1, ()))) Blocks.nil) fun Jra =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (.var rt.1, .var rt.1, ()) } fun v1 =>
            .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
                    args := (.var v1.1, .var dCylBv, ()) } fun v2 =>
            .jnz (.var v2.1)
              (.let_ { sig := [i64, i64], code := .add i64,
                       args := (.var rt.1, .imm 1, ()) } fun v3 =>
               .jump Jra.1 (.var v3.1, ()))
              (.jump Jra.1 (.var rt.1, ())))
         (.jump Js2.1 (.var cntBv, ())))

private theorem cz_cyl_disc_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hSqrt : Γ.Has "brep_vkcad3d_isqrt64" vkCad3dIsqrt64Spec)
    (hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec)
    {sPtr zOutPtr zCapBv cntBv : Val i64} {s : VkabSurfModel} {a bHalf dCyl : Int}
    {acc : List VkCad3dZRootModel} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (lSc : loadVal m i64 (sPtr + 8#64) = some (BitVec.ofNat 64 s.frameScale))
    (lCz : loadVal m i64 (sPtr + 32#64) = some (BitVec.ofInt 64 s.cz))
    (hScB : 1 ≤ s.frameScale ∧ s.frameScale ≤ 1024)
    (hCzB : (-16384 : Int) ≤ s.cz ∧ s.cz ≤ 16384)
    (hSid64 : s.surfId < 2 ^ 64)
    (hAB : (0 : Int) < a ∧ a ≤ 2097152)
    (hBhB : -(2 ^ 40 : Int) ≤ bHalf ∧ bHalf ≤ 2 ^ 40)
    (hDcB : -(2 ^ 58 : Int) ≤ dCyl ∧ dCyl ≤ 2 ^ 58)
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ zCapBv.toNat) (hCap59 : zCapBv.toNat < 2 ^ 59)
    (hm : (VkCad3dZRootArrayAt zOutPtr acc ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length))
             (zCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : ∀ (cur : List VkCad3dZRootModel) (mC : Mem 64) (extra : List VkCad3dZRootModel),
      cur ++ extra = acc ++ czCylDiscRes s a bHalf dCyl →
      0 < extra.length → cur.length = zCapBv.toNat →
      (VkCad3dZRootArrayAt zOutPtr cur ⋆
       VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * cur.length))
         (zCapBv.toNat - cur.length) ⋆ R) mC → Q (18446744073709551615#64, ()) mC)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ czCylDiscRes s a bHalf dCyl).length →
      (acc ++ czCylDiscRes s a bHalf dCyl).length ≤ zCapBv.toNat →
      (VkCad3dZRootArrayAt zOutPtr (acc ++ czCylDiscRes s a bHalf dCyl) ⋆
       VkCad3dZRootSlots
         (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ czCylDiscRes s a bHalf dCyl).length))
         (zCapBv.toNat - (acc ++ czCylDiscRes s a bHalf dCyl).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (czCylDiscExpr sPtr (BitVec.ofInt 64 a) (BitVec.ofInt 64 bHalf)
      (BitVec.ofInt 64 dCyl) (BitVec.ofNat 64 (2 * a).natAbs) (BitVec.ofNat 64 s.surfId)
      zOutPtr zCapBv cntBv k) m := by
  let den := (2 * a).natAbs
  have hDenPos : 0 < den := by omega
  have hDenLt : den < 2 ^ 60 := by omega
  have h2aCzB : -(2 ^ 40 : Int) ≤ 2 * a * s.cz ∧ 2 * a * s.cz ≤ 2 ^ 40 := by
    have := vkCad3d_int_abs_mul_le (A := 4194304) (B := 16384) (a := 2 * a) (b := s.cz)
      (by omega) hCzB; omega
  dsimp only [czCylDiscExpr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    c'.toNat = (acc ++ czCylDiscRes s a bHalf dCyl).length ∧
    (acc ++ czCylDiscRes s a bHalf dCyl).length ≤ zCapBv.toNat ∧
    (VkCad3dZRootArrayAt zOutPtr (acc ++ czCylDiscRes s a bHalf dCyl) ⋆
     VkCad3dZRootSlots
       (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ czCylDiscRes s a bHalf dCyl).length))
       (zCapBv.toNat - (acc ++ czCylDiscRes s a bHalf dCyl).length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp
    · have hdc0 : dCyl = 0 := (vkCad3d_bv64_ofInt_eq_iff (by unfold vkCad3dInI64; omega)
        (by unfold vkCad3dInI64; omega)).mp hc
      apply vkCad3d_wp_load64 lCz; c0_hfast_nogrp
      have hNBv : 2 * BitVec.ofInt 64 a * BitVec.ofInt 64 s.cz - BitVec.ofInt 64 bHalf =
          BitVec.ofInt 64 (2 * a * s.cz - bHalf) := by
        rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
          vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
      rw [hNBv]
      refine ⟨_, (fun _ _ _ _ => False),
        hFdiv _ _ _ _ (by dsimp only [vals, Arg.val]; exact cz_fdiv_spec (by omega) hDenLt),
        ?_, fun _ _ _ _ h => h.elim⟩
      rintro ⟨zvB, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      let zv := vkCad3dFloorDiv (2 * a * s.cz - bHalf) den
      have hZvRg : vkCad3dInI64 zv := by
        have := vkCad3d_floorDiv_abs_le (2 * a * s.cz - bHalf) hDenPos (by omega) (by omega)
        unfold vkCad3dInI64; omega
      have hRes0 : czCylDiscRes s a bHalf dCyl = vkCad3dPushZRootIfIn zv s.surfId := by
        unfold czCylDiscRes; simp [hdc0, zv, den]
      exact cz_push_wp hZvRg hSid64 hCnt hAccLe hCap59 hm
        (fun hIn hFull => by
          have hP : vkCad3dPushZRootIfIn zv s.surfId = [{ zVal := zv, surfId := s.surfId }] := by
            unfold vkCad3dPushZRootIfIn; exact ite_eq_left_iff.mpr fun h => absurd hIn h
          exact hOvf acc m [{ zVal := zv, surfId := s.surfId }]
            (by rw [hRes0, hP]) (by simp) hFull hm)
        (fun c' m' hC' hL' hm' => by
          c0_hfast_nogrp; exact hJ (c', ()) m' (by rw [hRes0]; exact ⟨hC', hL', hm'⟩))
    · have hdcNe : dCyl ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
      apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
        c'.toNat = (acc ++ czCylDiscRes s a bHalf dCyl).length ∧
        (acc ++ czCylDiscRes s a bHalf dCyl).length ≤ zCapBv.toNat ∧
        (VkCad3dZRootArrayAt zOutPtr (acc ++ czCylDiscRes s a bHalf dCyl) ⋆
         VkCad3dZRootSlots
           (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ czCylDiscRes s a bHalf dCyl).length))
           (zCapBv.toNat - (acc ++ czCylDiscRes s a bHalf dCyl).length) ⋆ R) m')
      · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
      intro _J hJ; c0_hfast_nogrp
      · have hdcPos : 0 < dCyl := (vkCad3d_bv64_slt_iff (by unfold vkCad3dInI64; omega)
          (by unfold vkCad3dInI64; omega)).mp hc
        have hDcN : (BitVec.ofInt 64 dCyl).toNat = dCyl.natAbs := by
          rw [show dCyl = (dCyl.natAbs : Int) by omega, BitVec.ofInt_natCast,
            vkCad3d_bv64_ofNat_toNat (by omega)]; simp only [Int.natAbs_natCast]
        refine ⟨(fun (rtBv, ()) m1 =>
            m = m1 ∧ rtBv = BitVec.ofNat 64 (vkCad3dIsqrt64 dCyl.natAbs)),
          (fun _ _ _ _ => False),
          hSqrt _ _ _ _ (by
            dsimp only [vals, Arg.val, vkCad3dIsqrt64Spec]; rw [hDcN]; exact ⟨rfl, rfl⟩),
          ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨rtBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        let rt : Int := (vkCad3dIsqrt64 dCyl.natAbs : Int)
        let rAdj : Int := if rt * rt = dCyl then rt else rt + 1
        have hSqD := vkCad3d_isqrt64_exact (show dCyl.natAbs < 2 ^ 64 by omega)
        have hRtB : (0 : Int) ≤ rt ∧ rt < 2 ^ 30 := by
          have hlt : vkCad3dIsqrt64 dCyl.natAbs < 2 ^ 30 := by
            apply Classical.byContradiction; intro hge
            have h1 : 2 ^ 30 ≤ vkCad3dIsqrt64 dCyl.natAbs := by omega
            have := Nat.mul_le_mul h1 h1; omega
          omega
        have hRadjB : (0 : Int) ≤ rAdj ∧ rAdj ≤ 2 ^ 30 := by dsimp only [rAdj]; split <;> omega
        have hSqIff : (BitVec.ofNat 64 (vkCad3dIsqrt64 dCyl.natAbs) *
            BitVec.ofNat 64 (vkCad3dIsqrt64 dCyl.natAbs) = BitVec.ofInt 64 dCyl) ↔
            rt * rt = dCyl := by
          have hM : BitVec.ofNat 64 (vkCad3dIsqrt64 dCyl.natAbs) *
              BitVec.ofNat 64 (vkCad3dIsqrt64 dCyl.natAbs) =
              BitVec.ofNat 64 (vkCad3dIsqrt64 dCyl.natAbs * vkCad3dIsqrt64 dCyl.natAbs) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, vkCad3d_bv64_ofNat_toNat (by omega),
              vkCad3d_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
          have hDcEq : BitVec.ofInt 64 dCyl = BitVec.ofNat 64 dCyl.natAbs := by
            have h := BitVec.ofInt_natCast 64 dCyl.natAbs
            rwa [Int.natAbs_of_nonneg (by omega)] at h
          rw [hM, hDcEq]
          constructor
          · intro h; have hN := congrArg BitVec.toNat h
            rw [vkCad3d_bv64_ofNat_toNat (by omega), vkCad3d_bv64_ofNat_toNat (by omega)] at hN
            dsimp only [rt]; rw [← Int.natCast_mul, hN, Int.natAbs_of_nonneg (by omega)]
          · intro h; apply BitVec.eq_of_toNat_eq
            rw [vkCad3d_bv64_ofNat_toNat (by omega), vkCad3d_bv64_ofNat_toNat (by omega)]
            dsimp only [rt] at h; omega
        apply wp_join_group (ts := [i64])
          (P := fun (raB, ()) m2 => m = m2 ∧ raB = BitVec.ofInt 64 rAdj)
        · rintro _Jra ⟨raB, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
          dsimp only [Blocks.get_here]
          apply vkCad3d_wp_load64 lSc; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lCz; c0_hfast_nogrp
          let scRt := (s.frameScale : Int) * rAdj
          have hScRtB : (0 : Int) ≤ scRt ∧ scRt ≤ 2 ^ 41 := by
            have := vkCad3d_int_abs_mul_le (A := 1024) (B := 2 ^ 30)
              (a := (s.frameScale : Int)) (b := rAdj) (by omega) (by omega)
            have := Int.mul_nonneg (show (0 : Int) ≤ (s.frameScale : Int) by omega) hRadjB.1; omega
          have hScRtBv : BitVec.ofNat 64 s.frameScale * BitVec.ofInt 64 rAdj =
              BitVec.ofInt 64 scRt := by
            rw [← BitVec.ofInt_natCast 64 s.frameScale, vkCad3d_bv64_ofInt_mul]
          have hNloBv : 2 * BitVec.ofInt 64 a * BitVec.ofInt 64 s.cz - BitVec.ofInt 64 bHalf -
              BitVec.ofInt 64 scRt = BitVec.ofInt 64 (2 * a * s.cz - bHalf - scRt) := by
            rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
              vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_sub]
          rw [hScRtBv, hNloBv]
          refine ⟨_, (fun _ _ _ _ => False),
            hFdiv _ _ _ _ (by dsimp only [vals, Arg.val]; exact cz_fdiv_spec (by omega) hDenLt),
            ?_, fun _ _ _ _ h => h.elim⟩
          rintro ⟨z0B, ⟨⟩⟩ m3 ⟨rfl, rfl⟩
          apply vkCad3d_wp_load64 lCz; c0_hfast_nogrp
          dsimp only [lift2, Arg.val]
          let nHi := 2 * a * s.cz - bHalf + scRt
          have hNhiBv : 2 * BitVec.ofInt 64 a * BitVec.ofInt 64 s.cz - BitVec.ofInt 64 bHalf +
              BitVec.ofInt 64 scRt = BitVec.ofInt 64 nHi := by
            rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
              vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_add]
          rw [hNhiBv]
          refine ⟨_, (fun _ _ _ _ => False),
            hFdiv _ _ _ _ (by dsimp only [vals, Arg.val]; exact cz_fdiv_spec (by omega) hDenLt),
            ?_, fun _ _ _ _ h => h.elim⟩
          rintro ⟨qB, ⟨⟩⟩ m4 ⟨rfl, rfl⟩
          let zLo := vkCad3dFloorDiv (2 * a * s.cz - bHalf - scRt) den
          let qHi := vkCad3dFloorDiv nHi den
          let zHi := if qHi * (den : Int) = nHi then qHi else qHi + 1
          have hZLoB := vkCad3d_floorDiv_abs_le (2 * a * s.cz - bHalf - scRt) hDenPos
            (by omega) (by omega)
          have hQHiB := vkCad3d_floorDiv_abs_le nHi hDenPos (by omega) (by omega)
          have hZLoRg : vkCad3dInI64 zLo := by unfold vkCad3dInI64; omega
          have hZHiRg : vkCad3dInI64 zHi := by
            dsimp only [zHi]; unfold vkCad3dInI64; split <;> omega
          have hQMulRg : vkCad3dInI64 (qHi * (den : Int)) := by
            have hEx := vkCad3d_floor_div_exact nHi hDenPos
            have h1 : (vkCad3dFloorDiv nHi den + 1) * (den : Int) =
                vkCad3dFloorDiv nHi den * (den : Int) + (den : Int) := by
              rw [Int.add_mul, Int.one_mul]
            have := hEx.2.1; have := hEx.2.2; unfold vkCad3dInI64; dsimp only [qHi]; omega
          have hResP : czCylDiscRes s a bHalf dCyl = vkCad3dPushZRootIfIn zLo s.surfId ++
              vkCad3dPushZRootIfIn zHi s.surfId := by
            unfold czCylDiscRes; simp only [show ¬ dCyl < 0 by omega, hdcNe, ↓reduceIte]; rfl
          apply wp_join_group (ts := [i64])
            (P := fun (zhB, ()) m5 => m = m5 ∧ zhB = BitVec.ofInt 64 zHi)
          · rintro _Jzh ⟨zhB, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
            dsimp only [Blocks.get_here]
            exact cz_push_wp hZLoRg hSid64 hCnt hAccLe hCap59 hm
              (fun hIn0 hFull => by
                have hP0 : vkCad3dPushZRootIfIn zLo s.surfId =
                    [{ zVal := zLo, surfId := s.surfId }] := by
                  unfold vkCad3dPushZRootIfIn; exact ite_eq_left_iff.mpr fun h => absurd hIn0 h
                exact hOvf acc m ([{ zVal := zLo, surfId := s.surfId }] ++
                  vkCad3dPushZRootIfIn zHi s.surfId) (by rw [hResP, hP0]) (by simp) hFull hm)
              (fun c1 m6 hc1 hl1 hm6 =>
                cz_push_wp hZHiRg hSid64 hc1 hl1 hCap59 hm6
                  (fun hIn1 hFull => by
                    have hP1 : vkCad3dPushZRootIfIn zHi s.surfId =
                        [{ zVal := zHi, surfId := s.surfId }] := by
                      unfold vkCad3dPushZRootIfIn; exact ite_eq_left_iff.mpr fun h => absurd hIn1 h
                    exact hOvf (acc ++ vkCad3dPushZRootIfIn zLo s.surfId) m6
                      [{ zVal := zHi, surfId := s.surfId }]
                      (by rw [hResP, hP1, List.append_assoc]) (by simp) hFull hm6)
                  (fun c2 m7 hc2 hl2 hm7 => by
                    c0_hfast_nogrp
                    exact hJ (c2, ()) m7
                      (by rw [hResP, ← List.append_assoc]; exact ⟨hc2, hl2, hm7⟩)))
          · intro _Jzh hJzh; c0_hfast_nogrp
            · have hMBv : BitVec.ofInt 64 qHi * BitVec.ofNat 64 den =
                  BitVec.ofInt 64 (qHi * (den : Int)) := by
                rw [← BitVec.ofInt_natCast 64 den, vkCad3d_bv64_ofInt_mul]
              rw [hMBv] at hc
              have hNe : qHi * (den : Int) ≠ nHi := fun h => hc (by rw [h])
              refine hJzh _ m ⟨rfl, ?_⟩; simp only [zHi, hNe, ↓reduceIte]
              rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl, vkCad3d_bv64_ofInt_add]
            · have hMBv : BitVec.ofInt 64 qHi * BitVec.ofNat 64 den =
                  BitVec.ofInt 64 (qHi * (den : Int)) := by
                rw [← BitVec.ofInt_natCast 64 den, vkCad3d_bv64_ofInt_mul]
              rw [hMBv] at hc
              have hEq := (vkCad3d_bv64_ofInt_eq_iff hQMulRg (by unfold vkCad3dInI64; omega)).mp hc
              exact hJzh _ m ⟨rfl, by
                dsimp only [zHi]; rw [ite_eq_left_iff.mpr fun h => absurd hEq h]⟩
        · intro _Jra hJra; c0_hfast_nogrp
          · have hNe : rt * rt ≠ dCyl := fun h => hc (hSqIff.mpr h)
            refine hJra _ m ⟨rfl, ?_⟩; simp only [rAdj, hNe, ↓reduceIte]
            rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
              show BitVec.ofNat 64 (vkCad3dIsqrt64 dCyl.natAbs) = BitVec.ofInt 64 rt from
                (BitVec.ofInt_natCast 64 _).symm, vkCad3d_bv64_ofInt_add]
          · have hEq : rt * rt = dCyl := hSqIff.mp hc
            refine hJra _ m ⟨rfl, ?_⟩; simp only [rAdj, hEq, ↓reduceIte]
            exact (BitVec.ofInt_natCast 64 _).symm
      · have hdcNeg : dCyl < 0 := by
          have := vkCad3d_bv64_slt_false (a := 0) (b := dCyl)
            (by unfold vkCad3dInI64; omega) (by unfold vkCad3dInI64; omega) hc; omega
        have hResN : czCylDiscRes s a bHalf dCyl = [] := by simp [czCylDiscRes, hdcNeg]
        exact hJ (cntBv, ()) m ⟨by rw [hResN]; simpa using hCnt,
          by rw [hResN]; simpa using hAccLe, by rw [hResN]; simpa using hm⟩

private def czConeDiscRes (s : VkabSurfModel) (dCone : Int) : List VkCad3dZRootModel :=
  if dCone = 0 then vkCad3dPushZRootIfIn s.cz s.surfId
  else let rt := vkCad3dIsqrt64 dCone.natAbs
    let rAdj := if rt * rt = dCone.natAbs then rt else rt + 1
    let den := (2 * s.r1).natAbs
    let q : Int := (((rAdj + den - 1) / den : Nat) : Int)
    vkCad3dPushZRootIfIn (s.cz - q) s.surfId ++ vkCad3dPushZRootIfIn (s.cz + q) s.surfId

private def czConeDiscExpr (sPtr dConeBv sidBv zOutPtr zCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hc,
            args := (.var dConeBv, .imm 0, ()) } fun p1 =>
    .jnz (.var p1.1)
      (czPushCzExpr sPtr sidBv zOutPtr zCapBv cntBv fun c => .jump Js.1 (.var c.1, ()))
      (.call (as := [i64]) (bs := [i64]) "brep_vkcad3d_isqrt64" (.var dConeBv, ()) fun rt =>
       .group (fun _ => Blocks.cons (fun (ra : Tup Val [i64]) =>
         .let_ { sig := [i64, i64], code := .add i64,
                 args := (.var sPtr, .imm 112, ()) } fun q1 =>
         .load i64 (.var q1.1) fun lR1 =>
         .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lR1, ()) } fun den =>
         .let_ { sig := [i64, i64], code := .add i64,
                 args := (.var ra.1, .var den.1, ()) } fun q2 =>
         .let_ { sig := [i64, i64], code := .sub i64, args := (.var q2.1, .imm 1, ()) } fun q3 =>
         .let_ { sig := [i64, i64], code := .udiv 64,
                 args := (.var q3.1, .var den.1, ()) } fun q =>
         .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 32, ()) } fun q4 =>
         .load i64 (.var q4.1) fun lCz1 =>
         .let_ { sig := [i64, i64], code := .sub i64, args := (.var lCz1, .var q.1, ()) } fun z0 =>
         .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 32, ()) } fun q5 =>
         .load i64 (.var q5.1) fun lCz2 =>
         .let_ { sig := [i64, i64], code := .add i64, args := (.var lCz2, .var q.1, ()) } fun z1 =>
         czPushExpr z0.1 sidBv zOutPtr zCapBv cntBv fun c1 =>
           czPushExpr z1.1 sidBv zOutPtr zCapBv c1.1 fun c2 =>
             .jump Js.1 (.var c2.1, ())) Blocks.nil) fun Jra =>
         .let_ { sig := [i64, i64], code := .mul i64,
                 args := (.var rt.1, .var rt.1, ()) } fun v1 =>
         .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
                 args := (.var v1.1, .var dConeBv, ()) } fun v2 =>
         .jnz (.var v2.1)
           (.let_ { sig := [i64, i64], code := .add i64,
                    args := (.var rt.1, .imm 1, ()) } fun v3 =>
            .jump Jra.1 (.var v3.1, ()))
           (.jump Jra.1 (.var rt.1, ())))

private theorem cz_cone_disc_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hSqrt : Γ.Has "brep_vkcad3d_isqrt64" vkCad3dIsqrt64Spec)
    {sPtr zOutPtr zCapBv cntBv : Val i64} {s : VkabSurfModel} {dCone : Int}
    {acc : List VkCad3dZRootModel} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (lCz : loadVal m i64 (sPtr + 32#64) = some (BitVec.ofInt 64 s.cz))
    (lR1 : loadVal m i64 (sPtr + 112#64) = some (BitVec.ofInt 64 s.r1))
    (hCzB : (-16384 : Int) ≤ s.cz ∧ s.cz ≤ 16384)
    (hR1B : (0 : Int) < s.r1 ∧ s.r1 ≤ 16384) (hSid64 : s.surfId < 2 ^ 64)
    (hDCB : (0 : Int) ≤ dCone ∧ dCone ≤ 2 ^ 61)
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ zCapBv.toNat) (hCap59 : zCapBv.toNat < 2 ^ 59)
    (hm : (VkCad3dZRootArrayAt zOutPtr acc ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length))
             (zCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : ∀ (cur : List VkCad3dZRootModel) (mC : Mem 64) (extra : List VkCad3dZRootModel),
      cur ++ extra = acc ++ czConeDiscRes s dCone →
      0 < extra.length → cur.length = zCapBv.toNat →
      (VkCad3dZRootArrayAt zOutPtr cur ⋆
       VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * cur.length))
         (zCapBv.toNat - cur.length) ⋆ R) mC → Q (18446744073709551615#64, ()) mC)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ czConeDiscRes s dCone).length →
      (acc ++ czConeDiscRes s dCone).length ≤ zCapBv.toNat →
      (VkCad3dZRootArrayAt zOutPtr (acc ++ czConeDiscRes s dCone) ⋆
       VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ czConeDiscRes s dCone).length))
         (zCapBv.toNat - (acc ++ czConeDiscRes s dCone).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (czConeDiscExpr sPtr (BitVec.ofInt 64 dCone) (BitVec.ofNat 64 s.surfId)
      zOutPtr zCapBv cntBv k) m := by
  dsimp only [czConeDiscExpr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    c'.toNat = (acc ++ czConeDiscRes s dCone).length ∧
    (acc ++ czConeDiscRes s dCone).length ≤ zCapBv.toNat ∧
    (VkCad3dZRootArrayAt zOutPtr (acc ++ czConeDiscRes s dCone) ⋆
     VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ czConeDiscRes s dCone).length))
       (zCapBv.toNat - (acc ++ czConeDiscRes s dCone).length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp
    · have hdc0 : dCone = 0 := (vkCad3d_bv64_ofInt_eq_iff (by unfold vkCad3dInI64; omega)
        (by unfold vkCad3dInI64; omega)).mp hc
      have hRes0 : czConeDiscRes s dCone = vkCad3dPushZRootIfIn s.cz s.surfId := by
        simp [czConeDiscRes, hdc0]
      exact cz_push_cz_wp lCz (by unfold vkCad3dInI64; omega) hSid64 hCnt hAccLe hCap59 hm
        (fun hIn hFull => by
          have hP : vkCad3dPushZRootIfIn s.cz s.surfId =
              [{ zVal := s.cz, surfId := s.surfId }] := by
            unfold vkCad3dPushZRootIfIn; exact ite_eq_left_iff.mpr fun h => absurd hIn h
          exact hOvf acc m [{ zVal := s.cz, surfId := s.surfId }]
            (by rw [hRes0, hP]) (by simp) hFull hm)
        (fun c' m' hC' hL' hm' => by
          c0_hfast_nogrp; exact hJ (c', ()) m' (by rw [hRes0]; exact ⟨hC', hL', hm'⟩))
    · have hdcNe : dCone ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
      have hDCN : (BitVec.ofInt 64 dCone).toNat = dCone.natAbs := by
        rw [show dCone = (dCone.natAbs : Int) by omega, BitVec.ofInt_natCast,
          vkCad3d_bv64_ofNat_toNat (by omega)]; simp only [Int.natAbs_natCast]
      refine ⟨(fun (rtBv, ()) m1 =>
          m = m1 ∧ rtBv = BitVec.ofNat 64 (vkCad3dIsqrt64 dCone.natAbs)),
        (fun _ _ _ _ => False),
        hSqrt _ _ _ _ (by
          dsimp only [vals, Arg.val, vkCad3dIsqrt64Spec]; rw [hDCN]; exact ⟨rfl, rfl⟩),
        ?_, fun _ _ _ _ h => h.elim⟩
      rintro ⟨rtBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      let rt := vkCad3dIsqrt64 dCone.natAbs
      let rAdj := if rt * rt = dCone.natAbs then rt else rt + 1
      have hSqD := vkCad3d_isqrt64_exact (show dCone.natAbs < 2 ^ 64 by omega)
      have hRt32 : rt < 2 ^ 32 := hSqD.2.2
      have hRadjB : rAdj ≤ 2 ^ 32 := by dsimp only [rAdj]; split <;> omega
      have hSqIff : (BitVec.ofNat 64 rt * BitVec.ofNat 64 rt = BitVec.ofInt 64 dCone) ↔
          rt * rt = dCone.natAbs := by
        have hRtSq64 : rt * rt < 2 ^ 64 := Nat.lt_of_le_of_lt hSqD.1 (by omega)
        have hM : BitVec.ofNat 64 rt * BitVec.ofNat 64 rt = BitVec.ofNat 64 (rt * rt) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, vkCad3d_bv64_ofNat_toNat (by omega),
            vkCad3d_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt hRtSq64]
        have hDcEq : BitVec.ofInt 64 dCone = BitVec.ofNat 64 dCone.natAbs := by
          have h := BitVec.ofInt_natCast 64 dCone.natAbs; rwa [Int.natAbs_of_nonneg (by omega)] at h
        rw [hM, hDcEq]
        constructor
        · intro h; have hN := congrArg BitVec.toNat h
          rw [vkCad3d_bv64_ofNat_toNat hRtSq64, vkCad3d_bv64_ofNat_toNat (by omega)] at hN; exact hN
        · intro h; rw [h]
      apply wp_join_group (ts := [i64])
        (P := fun (raB, ()) m2 => m = m2 ∧ raB = BitVec.ofNat 64 rAdj)
      · rintro _Jra ⟨raB, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
        dsimp only [Blocks.get_here]
        apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lCz; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lCz; c0_hfast_nogrp
        let den := (2 * s.r1).natAbs
        have hDenPos : 0 < den := by omega
        have hDenBv : 2 * BitVec.ofInt 64 s.r1 = BitVec.ofNat 64 den := by
          rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
            show 2 * s.r1 = (den : Int) by omega, BitVec.ofInt_natCast]
        let qNat := (rAdj + den - 1) / den; let qI : Int := (qNat : Int)
        have hQNatLe : qNat ≤ 2 ^ 33 := by
          have := Nat.div_le_self (rAdj + den - 1) den; omega
        have hQBv : (BitVec.ofNat 64 rAdj + BitVec.ofNat 64 den - 1) / BitVec.ofNat 64 den =
            BitVec.ofInt 64 qI := by
          apply BitVec.eq_of_toNat_eq
          have hAdd : (BitVec.ofNat 64 rAdj + BitVec.ofNat 64 den).toNat = rAdj + den := by
            rw [BitVec.toNat_add, vkCad3d_bv64_ofNat_toNat (by omega),
              vkCad3d_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
          have hSub : (BitVec.ofNat 64 rAdj + BitVec.ofNat 64 den - 1).toNat = rAdj + den - 1 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
              (by rw [hAdd]; change 1 ≤ rAdj + den; omega)), hAdd]; rfl
          rw [BitVec.toNat_udiv, hSub, vkCad3d_bv64_ofNat_toNat (by omega),
            BitVec.ofInt_natCast, vkCad3d_bv64_ofNat_toNat (by omega)]
        rw [hDenBv, hQBv, vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_add]
        have hQILe : (0 : Int) ≤ qI ∧ qI ≤ 2 ^ 33 :=
          ⟨Int.natCast_nonneg qNat, Int.ofNat_le.mpr hQNatLe⟩
        have hResP : czConeDiscRes s dCone = vkCad3dPushZRootIfIn (s.cz - qI) s.surfId ++
            vkCad3dPushZRootIfIn (s.cz + qI) s.surfId := by
          unfold czConeDiscRes; simp only [hdcNe, ↓reduceIte]; rfl
        exact cz_push_wp (by unfold vkCad3dInI64; omega) hSid64 hCnt hAccLe hCap59 hm
          (fun hIn0 hFull => by
            have hP0 : vkCad3dPushZRootIfIn (s.cz - qI) s.surfId =
                [{ zVal := s.cz - qI, surfId := s.surfId }] := by
              unfold vkCad3dPushZRootIfIn; exact ite_eq_left_iff.mpr fun h => absurd hIn0 h
            exact hOvf acc m ([{ zVal := s.cz - qI, surfId := s.surfId }] ++
              vkCad3dPushZRootIfIn (s.cz + qI) s.surfId) (by rw [hResP, hP0]) (by simp) hFull hm)
          (fun c1 m3 hc1 hl1 hm3 =>
            cz_push_wp (by unfold vkCad3dInI64; omega) hSid64 hc1 hl1 hCap59 hm3
              (fun hIn1 hFull => by
                have hP1 : vkCad3dPushZRootIfIn (s.cz + qI) s.surfId =
                    [{ zVal := s.cz + qI, surfId := s.surfId }] := by
                  unfold vkCad3dPushZRootIfIn; exact ite_eq_left_iff.mpr fun h => absurd hIn1 h
                exact hOvf (acc ++ vkCad3dPushZRootIfIn (s.cz - qI) s.surfId) m3
                  [{ zVal := s.cz + qI, surfId := s.surfId }]
                  (by rw [hResP, hP1, List.append_assoc]) (by simp) hFull hm3)
              (fun c2 m4 hc2 hl2 hm4 => by
                c0_hfast_nogrp
                exact hJ (c2, ()) m4
                  (by rw [hResP, ← List.append_assoc]; exact ⟨hc2, hl2, hm4⟩)))
      · intro _Jra hJra; c0_hfast_nogrp
        · have hNe : rt * rt ≠ dCone.natAbs := fun h => hc (hSqIff.mpr h)
          refine hJra _ m ⟨rfl, ?_⟩; simp only [rAdj, hNe, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, vkCad3d_bv64_ofNat_toNat (by omega),
            show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
            vkCad3d_bv64_ofNat_toNat (by omega)]
        · have hEq : rt * rt = dCone.natAbs := hSqIff.mp hc
          exact hJra _ m ⟨rfl, by simp only [rAdj, hEq, ↓reduceIte]; rfl⟩

private def czPlaneWzExpr (sPtr lz0Bv sidBv zOutPtr zCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 104, ()) } fun p1 =>
    .load i64 (.var p1.1) fun lWz0 =>
    .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
            args := (.var lWz0, .imm 0, ()) } fun p2 =>
    .jnz (.var p2.1)
      (.let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 32, ()) } fun p3 =>
       .load i64 (.var p3.1) fun lCz =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lCz, ()) } fun p4 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 104, ()) } fun p5 =>
       .load i64 (.var p5.1) fun lWz1 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var p4.1, .var lWz1, ()) } fun p6 =>
       .let_ { sig := [i64, i64], code := .sub i64, args := (.var p6.1, .var lz0Bv, ()) } fun rn =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 104, ()) } fun p7 =>
       .load i64 (.var p7.1) fun lWz2 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lWz2, ()) } fun rd =>
       .group (fun _ => Blocks.cons (fun (p : Tup Val [i64, i64]) =>
         .call (as := [i64, i64]) (bs := [i64]) "brep_vkcad3d_floor_div"
           (.var p.1, .var p.2.1, ()) fun zv =>
         czPushExpr zv.1 sidBv zOutPtr zCapBv cntBv fun c => .jump Js.1 (.var c.1, ()))
         Blocks.nil) fun Jn =>
         .let_ { sig := [i64, i64], code := .cmp .slt i64 .bool hc,
                 args := (.var rd.1, .imm 0, ()) } fun q1 =>
         .jnz (.var q1.1)
           (.let_ { sig := [i64, i64], code := .sub i64, args := (.imm 0, .var rn.1, ()) } fun q2 =>
            .let_ { sig := [i64, i64], code := .sub i64, args := (.imm 0, .var rd.1, ()) } fun q3 =>
            .jump Jn.1 (.var q2.1, .var q3.1, ()))
           (.jump Jn.1 (.var rn.1, .var rd.1, ())))
      (.jump Js.1 (.var cntBv, ()))

private theorem cz_plane_wz_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec)
    {sPtr zOutPtr zCapBv cntBv : Val i64} {s : VkabSurfModel} {sx sy : Int}
    {acc : List VkCad3dZRootModel} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hK0 : s.kind = vkabSurfPlane) (hsVal : VkabSurfValid s) (hSid64 : s.surfId < 2 ^ 64)
    (hSxB : -(32768 : Int) ≤ sx ∧ sx ≤ 32768) (hSyB : -(32768 : Int) ≤ sy ∧ sy ≤ 32768)
    (hsRo : VkCad3dSurfRoAt sPtr s m)
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ zCapBv.toNat) (hCap59 : zCapBv.toNat < 2 ^ 59)
    (hm : (VkCad3dZRootArrayAt zOutPtr acc ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length))
             (zCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : ∀ r, vkCad3dSurfCellZ s sx sy = [r] → acc.length = zCapBv.toNat →
      Q (18446744073709551615#64, ()) m)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ vkCad3dSurfCellZ s sx sy).length →
      (acc ++ vkCad3dSurfCellZ s sx sy).length ≤ zCapBv.toNat →
      (VkCad3dZRootArrayAt zOutPtr (acc ++ vkCad3dSurfCellZ s sx sy) ⋆
       VkCad3dZRootSlots
         (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ vkCad3dSurfCellZ s sx sy).length))
         (zCapBv.toNat - (acc ++ vkCad3dSurfCellZ s sx sy).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    let lz0 := (sx - 2 * s.cx) * s.wx + (sy - 2 * s.cy) * s.wy
    wp Γ Q X (czPlaneWzExpr sPtr (BitVec.ofInt 64 lz0) (BitVec.ofNat 64 s.surfId)
      zOutPtr zCapBv cntBv k) m := by
  have hB := vkCad3d_surfValid_bounds hsVal
  obtain ⟨hSrRg, _, _, _, _, _, lCz, _, _, _, _, _, _, _, _, lWz, _, _⟩ := cz_surf_loads hsRo
  let dx := sx - 2 * s.cx; let dy := sy - 2 * s.cy; let lz0 := dx * s.wx + dy * s.wy
  have hLz0B : -(2 ^ 28 : Int) ≤ lz0 ∧ lz0 ≤ 2 ^ 28 := by
    have h1 := vkCad3d_int_abs_mul_le (A := 65536) (B := 1024) (a := dx) (b := s.wx)
      (by omega) (by omega)
    have h2 := vkCad3d_int_abs_mul_le (A := 65536) (B := 1024) (a := dy) (b := s.wy)
      (by omega) (by omega)
    omega
  have hScz : vkCad3dSurfCellZ s sx sy =
      if s.wz ≠ 0 then
        let rn := 2 * s.cz * s.wz - lz0; let rd := 2 * s.wz
        vkCad3dPushZRootIfIn (vkCad3dFloorDiv (if rd < 0 then -rn else rn)
          (if rd < 0 then (-rd).natAbs else rd.natAbs)) s.surfId else [] := by
    unfold vkCad3dSurfCellZ; dsimp only; simp only [hK0, ↓reduceIte]; rfl
  dsimp only [czPlaneWzExpr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    let acc' := acc ++ vkCad3dSurfCellZ s sx sy
    c'.toNat = acc'.length ∧ acc'.length ≤ zCapBv.toNat ∧
    (VkCad3dZRootArrayAt zOutPtr acc' ⋆
     VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc'.length))
       (zCapBv.toNat - acc'.length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp; apply vkCad3d_wp_load64 lWz; c0_hfast_nogrp
    · have hwzNe : s.wz ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
      apply vkCad3d_wp_load64 lCz; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lWz; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lWz; c0_hfast_nogrp
      let rn := 2 * s.cz * s.wz - lz0; let rd := 2 * s.wz
      let numN := if rd < 0 then -rn else rn
      let denN := if rd < 0 then (-rd).natAbs else rd.natAbs
      have hRnB : -(2 ^ 50 : Int) ≤ rn ∧ rn ≤ 2 ^ 50 := by
        have := vkCad3d_int_abs_mul_le (A := 32768) (B := 1024) (a := 2 * s.cz) (b := s.wz)
          (by omega) (by omega); omega
      have hNumB : -(2 ^ 60 : Int) ≤ numN ∧ numN ≤ 2 ^ 60 := by dsimp only [numN]; split <;> omega
      have hDenPos : 0 < denN := by dsimp only [denN]; split <;> omega
      have hDenLt : denN < 2 ^ 60 := by dsimp only [denN]; split <;> omega
      have hRnBv : 2 * BitVec.ofInt 64 s.cz * BitVec.ofInt 64 s.wz - BitVec.ofInt 64 lz0 =
          BitVec.ofInt 64 rn := by
        rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
          vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
      have hRdBv : 2 * BitVec.ofInt 64 s.wz = BitVec.ofInt 64 rd := by
        rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul]
      have hScz' : vkCad3dSurfCellZ s sx sy =
          vkCad3dPushZRootIfIn (vkCad3dFloorDiv numN denN) s.surfId := by
        rw [hScz]; simp only [iff_true_intro hwzNe, ↓reduceIte]; rfl
      apply wp_join_group (ts := [i64, i64])
        (P := fun (nB, dB, ()) m1 => m = m1 ∧ nB = BitVec.ofInt 64 numN ∧ dB = BitVec.ofNat 64 denN)
      · rintro _J2 ⟨nB, dB, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl⟩
        dsimp only [Blocks.get_here]; c0_hfast_nogrp
        refine ⟨_, (fun _ _ _ _ => False),
          hFdiv _ _ _ _ (by dsimp only [vals, Arg.val]; exact cz_fdiv_spec hNumB hDenLt),
          ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨zvB, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
        have hZvRg : vkCad3dInI64 (vkCad3dFloorDiv numN denN) := by
          have := vkCad3d_floorDiv_abs_le numN hDenPos hNumB.1 hNumB.2; unfold vkCad3dInI64; omega
        exact cz_push_wp hZvRg hSid64 hCnt hAccLe hCap59 hm
          (fun hIn hFull => by
            have hP : vkCad3dSurfCellZ s sx sy =
                [{ zVal := vkCad3dFloorDiv numN denN, surfId := s.surfId }] := by
              rw [hScz']; unfold vkCad3dPushZRootIfIn
              exact ite_eq_left_iff.mpr fun h => absurd hIn h
            exact hOvf _ hP hFull)
          (fun c' m' hC' hL' hm' => by
            c0_hfast_nogrp; exact hJ (c', ()) m' (by rw [hScz']; exact ⟨hC', hL', hm'⟩))
      · intro _J2 hJ2; rw [hRnBv, hRdBv]; c0_hfast_nogrp
        · have hNeg : rd < 0 := (vkCad3d_bv64_slt_iff (by unfold vkCad3dInI64; omega)
            (by unfold vkCad3dInI64; omega)).mp hc
          refine hJ2 _ m ⟨rfl, ?_, ?_⟩
          · simp only [numN, hNeg, ↓reduceIte]; exact vkCad3d_bv64_neg_ofInt rn
          · simp only [denN, hNeg, ↓reduceIte]
            rw [vkCad3d_bv64_neg_ofInt rd, show -rd = ((-rd).natAbs : Int) by omega,
              BitVec.ofInt_natCast]; simp only [Int.natAbs_natCast]
        · have hNn : ¬ rd < 0 := vkCad3d_bv64_slt_false (by unfold vkCad3dInI64; omega)
            (by unfold vkCad3dInI64; omega) hc
          refine hJ2 _ m ⟨rfl, by simp [numN, hNn], ?_⟩
          simp only [denN, hNn, ↓reduceIte]
          rw [show rd = (rd.natAbs : Int) by omega, BitVec.ofInt_natCast]
          simp only [Int.natAbs_natCast]
    · have hwz0 : s.wz = 0 := (vkCad3d_bv64_ofInt_eq_iff
        hSrRg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by unfold vkCad3dInI64; omega)).mp hc
      have hE : vkCad3dSurfCellZ s sx sy = [] := by rw [hScz]; simp [hwz0]
      exact hJ (cntBv, ()) m ⟨by rw [hE]; simpa using hCnt,
        by rw [hE]; simpa using hAccLe, by rw [hE]; simpa using hm⟩

private def czSlabWzExpr (sPtr nPtr kBv sxBv syBv zOutPtr zCapBv cntBv : Val i64)
    (k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]) : Expr Val (fun ts => Cont ts) [i64] :=
  let hc : Ty.bool = i64.mask := rfl
  .group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 104, ()) } fun p1 =>
    .load i64 (.var p1.1) fun lWz0 =>
    .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool hc,
            args := (.var lWz0, .imm 0, ()) } fun p2 =>
    .jnz (.var p2.1)
      (.load i32 (.var sPtr) fun lSid =>
       .let_ { sig := [i32], code := .zext 32 64, args := (.var lSid, ()) } fun sid =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 16, ()) } fun q1 =>
       .load i64 (.var q1.1) fun lCx =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lCx, ()) } fun q2 =>
       .let_ { sig := [i64, i64], code := .sub i64, args := (.var sxBv, .var q2.1, ()) } fun dx =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 24, ()) } fun q3 =>
       .load i64 (.var q3.1) fun lCy =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lCy, ()) } fun q4 =>
       .let_ { sig := [i64, i64], code := .sub i64, args := (.var syBv, .var q4.1, ()) } fun dy =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 88, ()) } fun q5 =>
       .load i64 (.var q5.1) fun lWx =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var dx.1, .var lWx, ()) } fun q6 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 96, ()) } fun q7 =>
       .load i64 (.var q7.1) fun lWy =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var dy.1, .var lWy, ()) } fun q8 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var q6.1, .var q8.1, ()) } fun lz0 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var sPtr, .imm 104, ()) } fun q9 =>
       .load i64 (.var q9.1) fun lWz1 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lWz1, ()) } fun rd =>
       .group (fun _ => Blocks.cons (fun (den : Tup Val [i64]) =>
         .let_ { sig := [i64, i64], code := .add i64,
                 args := (.var sPtr, .imm 32, ()) } fun r1 =>
         .load i64 (.var r1.1) fun lCz0 =>
         .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lCz0, ()) } fun r2 =>
         .let_ { sig := [i64, i64], code := .add i64,
                 args := (.var sPtr, .imm 104, ()) } fun r3 =>
         .load i64 (.var r3.1) fun lWz2 =>
         .let_ { sig := [i64, i64], code := .mul i64,
                 args := (.var r2.1, .var lWz2, ()) } fun r4 =>
         .let_ { sig := [i64, i64], code := .mul i64, args := (.var kBv, .imm 64, ()) } fun r5 =>
         .let_ { sig := [i64, i64], code := .add i64,
                 args := (.var nPtr, .var r5.1, ()) } fun r6 =>
         .let_ { sig := [i64, i64], code := .add i64, args := (.var r6.1, .imm 32, ()) } fun r7 =>
         .load i64 (.var r7.1) fun lZlo =>
         .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lZlo, ()) } fun r8 =>
         .let_ { sig := [i64, i64], code := .add i64, args := (.var r4.1, .var r8.1, ()) } fun r9 =>
         .let_ { sig := [i64, i64], code := .sub i64,
                 args := (.var r9.1, .var lz0.1, ()) } fun n0 =>
         .let_ { sig := [i64, i64], code := .add i64,
                 args := (.var sPtr, .imm 32, ()) } fun t1 =>
         .load i64 (.var t1.1) fun lCz1 =>
         .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lCz1, ()) } fun t2 =>
         .let_ { sig := [i64, i64], code := .add i64,
                 args := (.var sPtr, .imm 104, ()) } fun t3 =>
         .load i64 (.var t3.1) fun lWz3 =>
         .let_ { sig := [i64, i64], code := .mul i64,
                 args := (.var t2.1, .var lWz3, ()) } fun t4 =>
         .let_ { sig := [i64, i64], code := .mul i64, args := (.var kBv, .imm 64, ()) } fun t5 =>
         .let_ { sig := [i64, i64], code := .add i64,
                 args := (.var nPtr, .var t5.1, ()) } fun t6 =>
         .let_ { sig := [i64, i64], code := .add i64, args := (.var t6.1, .imm 40, ()) } fun t7 =>
         .load i64 (.var t7.1) fun lZhi =>
         .let_ { sig := [i64, i64], code := .mul i64, args := (.imm 2, .var lZhi, ()) } fun t8 =>
         .let_ { sig := [i64, i64], code := .add i64, args := (.var t4.1, .var t8.1, ()) } fun t9 =>
         .let_ { sig := [i64, i64], code := .sub i64,
                 args := (.var t9.1, .var lz0.1, ()) } fun n1 =>
         .group (fun _ => Blocks.cons (fun (p : Tup Val [i64, i64]) =>
           .call (as := [i64, i64]) (bs := [i64]) "brep_vkcad3d_floor_div"
             (.var p.1, .var den.1, ()) fun z0 =>
           .call (as := [i64, i64]) (bs := [i64]) "brep_vkcad3d_floor_div"
             (.var p.2.1, .var den.1, ()) fun z1 =>
           czPushExpr z0.1 sid.1 zOutPtr zCapBv cntBv fun c1 =>
             czPushExpr z1.1 sid.1 zOutPtr zCapBv c1.1 fun c2 =>
               .jump Js.1 (.var c2.1, ())) Blocks.nil) fun Jnn =>
           .let_ { sig := [i64, i64], code := .cmp .slt i64 .bool hc,
                   args := (.var rd.1, .imm 0, ()) } fun u1 =>
           .jnz (.var u1.1)
             (.let_ { sig := [i64, i64], code := .sub i64,
                      args := (.imm 0, .var n0.1, ()) } fun u2 =>
              .let_ { sig := [i64, i64], code := .sub i64,
                      args := (.imm 0, .var n1.1, ()) } fun u3 =>
              .jump Jnn.1 (.var u2.1, .var u3.1, ()))
             (.jump Jnn.1 (.var n0.1, .var n1.1, ()))) Blocks.nil) fun Jd =>
         .let_ { sig := [i64, i64], code := .cmp .slt i64 .bool hc,
                 args := (.var rd.1, .imm 0, ()) } fun v1 =>
         .jnz (.var v1.1)
           (.let_ { sig := [i64, i64], code := .sub i64, args := (.imm 0, .var rd.1, ()) } fun v2 =>
            .jump Jd.1 (.var v2.1, ()))
           (.jump Jd.1 (.var rd.1, ())))
      (.jump Js.1 (.var cntBv, ()))

private theorem cz_slab_wz_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec)
    {sPtr nPtr kBv sxBv syBv zOutPtr zCapBv cntBv : Val i64}
    {surfs : List VkabSurfModel} {nd : VkabCsgNodeModel} {sx sy : Int}
    {acc : List VkCad3dZRootModel} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val (fun ts => Cont ts) [i64]}
    (hop0 : nd.op = vkabCsgLeaf) (hhs1 : nd.hasSlab = 1) (hliLt : nd.leftIdx < surfs.length)
    (hsVal : VkabSurfValid (surfs[nd.leftIdx]'hliLt))
    (hSid32 : (surfs[nd.leftIdx]'hliLt).surfId < 2 ^ 32)
    (hSlB : vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi)
    (hSxEq : sxBv = BitVec.ofInt 64 sx) (hSyEq : syBv = BitVec.ofInt 64 sy)
    (hSxB : -(32768 : Int) ≤ sx ∧ sx ≤ 32768) (hSyB : -(32768 : Int) ≤ sy ∧ sy ≤ 32768)
    (hsRo : VkCad3dSurfRoAt sPtr (surfs[nd.leftIdx]'hliLt) m)
    (lZlo : loadVal m i64 (nPtr + kBv * 64#64 + 32#64) = some (BitVec.ofInt 64 nd.zLo))
    (lZhi : loadVal m i64 (nPtr + kBv * 64#64 + 40#64) = some (BitVec.ofInt 64 nd.zHi))
    (hCnt : cntBv.toNat = acc.length)
    (hAccLe : acc.length ≤ zCapBv.toNat) (hCap59 : zCapBv.toNat < 2 ^ 59)
    (hm : (VkCad3dZRootArrayAt zOutPtr acc ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length))
             (zCapBv.toNat - acc.length) ⋆ R) m)
    (hOvf : ∀ (cur : List VkCad3dZRootModel) (mC : Mem 64) (extra : List VkCad3dZRootModel),
      cur ++ extra = acc ++ vkCad3dNodeSlabCellZ surfs nd sx sy →
      0 < extra.length → cur.length = zCapBv.toNat →
      (VkCad3dZRootArrayAt zOutPtr cur ⋆
       VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * cur.length))
         (zCapBv.toNat - cur.length) ⋆ R) mC → Q (18446744073709551615#64, ()) mC)
    (hCont : ∀ (c' : Val i64) (m' : Mem 64),
      c'.toNat = (acc ++ vkCad3dNodeSlabCellZ surfs nd sx sy).length →
      (acc ++ vkCad3dNodeSlabCellZ surfs nd sx sy).length ≤ zCapBv.toNat →
      (VkCad3dZRootArrayAt zOutPtr (acc ++ vkCad3dNodeSlabCellZ surfs nd sx sy) ⋆
       VkCad3dZRootSlots
         (zOutPtr + BitVec.ofNat 64 (16 * (acc ++ vkCad3dNodeSlabCellZ surfs nd sx sy).length))
         (zCapBv.toNat - (acc ++ vkCad3dNodeSlabCellZ surfs nd sx sy).length) ⋆ R) m' →
      wp Γ Q X (k (c', ())) m') :
    wp Γ Q X (czSlabWzExpr sPtr nPtr kBv sxBv syBv zOutPtr zCapBv cntBv k) m := by
  let s := surfs[nd.leftIdx]'hliLt
  have hsVal' : VkabSurfValid s := hsVal
  have hB := vkCad3d_surfValid_bounds hsVal'
  have hSid32' : s.surfId < 2 ^ 32 := hSid32
  have hSid64 : s.surfId < 2 ^ 64 := Nat.lt_trans hSid32' (by decide)
  unfold vkCad3dInSlab vkCad3dSlabBound at hSlB
  have hsRo' : VkCad3dSurfRoAt sPtr s m := hsRo
  obtain ⟨hSrRg, lSid, _, _, lCx, lCy, lCz, _, _, _, _, _, _, lWx, lWy, lWz, _, _⟩ :=
    cz_surf_loads hsRo'
  have hG : surfs.getD nd.leftIdx default = s := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hliLt]; rfl
  dsimp only [czSlabWzExpr]
  apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' =>
    let acc' := acc ++ vkCad3dNodeSlabCellZ surfs nd sx sy
    c'.toNat = acc'.length ∧ acc'.length ≤ zCapBv.toNat ∧
    (VkCad3dZRootArrayAt zOutPtr acc' ⋆
     VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc'.length))
       (zCapBv.toNat - acc'.length) ⋆ R) m')
  · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
    dsimp only [Blocks.get_here]; exact hCont c' m' hC' hL' hm'
  · intro _J hJ; c0_hfast_nogrp; apply vkCad3d_wp_load64 lWz; c0_hfast_nogrp
    · have hwzNe : s.wz ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
      have hSidZ : BitVec.setWidth 64 (BitVec.ofNat 32 s.surfId) = BitVec.ofNat 64 s.surfId :=
        BitVec.eq_of_toNat_eq (by
          rw [vkCad3d_bv32_zext64_toNat s.surfId hSid32, vkCad3d_bv64_ofNat_toNat hSid64])
      apply vkCad3d_wp_load32 lSid; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lCx; c0_hfast_nogrp; apply vkCad3d_wp_load64 lCy; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lWx; c0_hfast_nogrp; apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lWz; c0_hfast_nogrp
      let dx := sx - 2 * s.cx; let dy := sy - 2 * s.cy
      let lz0 := dx * s.wx + dy * s.wy; let rd := 2 * s.wz
      let denN := if rd < 0 then (-rd).natAbs else rd.natAbs
      have hLz0B : -(2 ^ 28 : Int) ≤ lz0 ∧ lz0 ≤ 2 ^ 28 := by
        have h1 := vkCad3d_int_abs_mul_le (A := 65536) (B := 1024) (a := dx) (b := s.wx)
          (by omega) (by omega)
        have h2 := vkCad3d_int_abs_mul_le (A := 65536) (B := 1024) (a := dy) (b := s.wy)
          (by omega) (by omega)
        omega
      have hDxBv : sxBv - 2 * BitVec.ofInt 64 s.cx = BitVec.ofInt 64 dx := by
        rw [hSxEq, show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
          vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
      have hDyBv : syBv - 2 * BitVec.ofInt 64 s.cy = BitVec.ofInt 64 dy := by
        rw [hSyEq, show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
          vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
      have hLz0Bv : BitVec.ofInt 64 dx * BitVec.ofInt 64 s.wx +
          BitVec.ofInt 64 dy * BitVec.ofInt 64 s.wy = BitVec.ofInt 64 lz0 := by
        rw [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
      have hRdBv : 2 * BitVec.ofInt 64 s.wz = BitVec.ofInt 64 rd := by
        rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul]
      have hDenPos : 0 < denN := by dsimp only [denN]; split <;> omega
      have hDenLt : denN < 2 ^ 60 := by dsimp only [denN]; split <;> omega
      apply wp_join_group (ts := [i64])
        (P := fun (dB, ()) m1 => m = m1 ∧ dB = BitVec.ofNat 64 denN)
      · rintro _Jd ⟨dB, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        dsimp only [Blocks.get_here]; rw [hSidZ, hDxBv, hDyBv, hLz0Bv, hRdBv]
        apply vkCad3d_wp_load64 lCz; c0_hfast_nogrp; apply vkCad3d_wp_load64 lWz; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lZlo; c0_hfast_nogrp; apply vkCad3d_wp_load64 lCz; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lWz; c0_hfast_nogrp; apply vkCad3d_wp_load64 lZhi; c0_hfast_nogrp
        let n0 := 2 * s.cz * s.wz + 2 * nd.zLo - lz0
        let n1 := 2 * s.cz * s.wz + 2 * nd.zHi - lz0
        let n0' := if rd < 0 then -n0 else n0; let n1' := if rd < 0 then -n1 else n1
        have hN01B : -(2 ^ 55 : Int) ≤ n0 ∧ n0 ≤ 2 ^ 55 ∧ -(2 ^ 55 : Int) ≤ n1 ∧ n1 ≤ 2 ^ 55 := by
          have := vkCad3d_int_abs_mul_le (A := 32768) (B := 1024) (a := 2 * s.cz) (b := s.wz)
            (by omega) (by omega); omega
        have hN0Bv : 2 * BitVec.ofInt 64 s.cz * BitVec.ofInt 64 s.wz +
            2 * BitVec.ofInt 64 nd.zLo - BitVec.ofInt 64 lz0 = BitVec.ofInt 64 n0 := by
          rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
            vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add,
            vkCad3d_bv64_ofInt_sub]
        have hN1Bv : 2 * BitVec.ofInt 64 s.cz * BitVec.ofInt 64 s.wz +
            2 * BitVec.ofInt 64 nd.zHi - BitVec.ofInt 64 lz0 = BitVec.ofInt 64 n1 := by
          rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
            vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add,
            vkCad3d_bv64_ofInt_sub]
        apply wp_join_group (ts := [i64, i64])
          (P := fun (aB, bB, ()) m2 =>
            m = m2 ∧ aB = BitVec.ofInt 64 n0' ∧ bB = BitVec.ofInt 64 n1')
        · rintro _Jnn ⟨aB, bB, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl⟩
          dsimp only [Blocks.get_here]; c0_hfast_nogrp
          have hN0'B : -(2 ^ 60 : Int) ≤ n0' ∧ n0' ≤ 2 ^ 60 := by dsimp only [n0']; split <;> omega
          have hN1'B : -(2 ^ 60 : Int) ≤ n1' ∧ n1' ≤ 2 ^ 60 := by dsimp only [n1']; split <;> omega
          refine ⟨_, (fun _ _ _ _ => False),
            hFdiv _ _ _ _ (by dsimp only [vals, Arg.val]; exact cz_fdiv_spec hN0'B hDenLt),
            ?_, fun _ _ _ _ h => h.elim⟩
          rintro ⟨z0B, ⟨⟩⟩ m3 ⟨rfl, rfl⟩; c0_hfast_nogrp
          refine ⟨_, (fun _ _ _ _ => False),
            hFdiv _ _ _ _ (by dsimp only [vals, Arg.val]; exact cz_fdiv_spec hN1'B hDenLt),
            ?_, fun _ _ _ _ h => h.elim⟩
          rintro ⟨z1B, ⟨⟩⟩ m4 ⟨rfl, rfl⟩
          let z0 := vkCad3dFloorDiv n0' denN; let z1 := vkCad3dFloorDiv n1' denN
          have hZ0Rg : vkCad3dInI64 z0 := by
            have := vkCad3d_floorDiv_abs_le n0' hDenPos hN0'B.1 hN0'B.2; unfold vkCad3dInI64; omega
          have hZ1Rg : vkCad3dInI64 z1 := by
            have := vkCad3d_floorDiv_abs_le n1' hDenPos hN1'B.1 hN1'B.2; unfold vkCad3dInI64; omega
          have hSlEq : vkCad3dNodeSlabCellZ surfs nd sx sy =
              vkCad3dPushZRootIfIn z0 s.surfId ++ vkCad3dPushZRootIfIn z1 s.surfId := by
            unfold vkCad3dNodeSlabCellZ; dsimp only
            simp only [hop0, hhs1, hliLt, and_self, ↓reduceIte, hG, iff_true_intro hwzNe]; rfl
          exact cz_push_wp hZ0Rg hSid64 hCnt hAccLe hCap59 hm
            (fun hIn0 hFull => by
              have hP0 : vkCad3dPushZRootIfIn z0 s.surfId =
                  [{ zVal := z0, surfId := s.surfId }] := by
                unfold vkCad3dPushZRootIfIn; exact ite_eq_left_iff.mpr fun h => absurd hIn0 h
              exact hOvf acc m ([{ zVal := z0, surfId := s.surfId }] ++
                vkCad3dPushZRootIfIn z1 s.surfId) (by rw [hSlEq, hP0]) (by simp) hFull hm)
            (fun c1 m5 hc1 hl1 hm5 =>
              cz_push_wp hZ1Rg hSid64 hc1 hl1 hCap59 hm5
                (fun hIn1 hFull => by
                  have hP1 : vkCad3dPushZRootIfIn z1 s.surfId =
                      [{ zVal := z1, surfId := s.surfId }] := by
                    unfold vkCad3dPushZRootIfIn; exact ite_eq_left_iff.mpr fun h => absurd hIn1 h
                  exact hOvf (acc ++ vkCad3dPushZRootIfIn z0 s.surfId) m5
                    [{ zVal := z1, surfId := s.surfId }]
                    (by rw [hSlEq, hP1, List.append_assoc]) (by simp) hFull hm5)
                (fun c2 m6 hc2 hl2 hm6 => by
                  c0_hfast_nogrp
                  exact hJ (c2, ()) m6
                    (by rw [hSlEq, ← List.append_assoc]; exact ⟨hc2, hl2, hm6⟩)))
        · intro _Jnn hJnn; rw [hN0Bv, hN1Bv]; c0_hfast_nogrp
          · have hNeg : rd < 0 := (vkCad3d_bv64_slt_iff (by unfold vkCad3dInI64; omega)
              (by unfold vkCad3dInI64; omega)).mp hc
            exact hJnn _ m ⟨rfl,
              by simp only [n0', hNeg, ↓reduceIte]; exact vkCad3d_bv64_neg_ofInt n0,
              by simp only [n1', hNeg, ↓reduceIte]; exact vkCad3d_bv64_neg_ofInt n1⟩
          · have hNn : ¬ rd < 0 := vkCad3d_bv64_slt_false (by unfold vkCad3dInI64; omega)
              (by unfold vkCad3dInI64; omega) hc
            exact hJnn _ m ⟨rfl, by simp [n0', hNn], by simp [n1', hNn]⟩
      · intro _Jd hJd; rw [hRdBv]; c0_hfast_nogrp
        · have hNeg : rd < 0 := (vkCad3d_bv64_slt_iff (by unfold vkCad3dInI64; omega)
            (by unfold vkCad3dInI64; omega)).mp hc
          refine hJd _ m ⟨rfl, ?_⟩; simp only [denN, hNeg, ↓reduceIte]
          rw [vkCad3d_bv64_neg_ofInt rd, show -rd = ((-rd).natAbs : Int) by omega,
            BitVec.ofInt_natCast]; simp only [Int.natAbs_natCast]
        · have hNn : ¬ rd < 0 := vkCad3d_bv64_slt_false (by unfold vkCad3dInI64; omega)
            (by unfold vkCad3dInI64; omega) hc
          refine hJd _ m ⟨rfl, ?_⟩; simp only [denN, hNn, ↓reduceIte]
          rw [show rd = (rd.natAbs : Int) by omega, BitVec.ofInt_natCast]
          simp only [Int.natAbs_natCast]
    · have hwz0 : s.wz = 0 := (vkCad3d_bv64_ofInt_eq_iff
        hSrRg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by unfold vkCad3dInI64; omega)).mp hc
      have hE : vkCad3dNodeSlabCellZ surfs nd sx sy = [] := by
        unfold vkCad3dNodeSlabCellZ; dsimp only; rw [hG]
        simp only [hop0, hhs1, hliLt, and_self, ↓reduceIte, hwz0]
        split
        · exact absurd rfl ‹_›
        · rfl
      exact hJ (cntBv, ()) m ⟨by rw [hE]; simpa using hCnt,
        by rw [hE]; simpa using hAccLe, by rw [hE]; simpa using hm⟩

private theorem cz_cyl_arith {s : VkabSurfModel} {dx dy lx0 ly0 : Int}
    (hsVal : VkabSurfValid s)
    (hDxB : (-65536 : Int) ≤ dx ∧ dx ≤ 65536) (hDyB : (-65536 : Int) ≤ dy ∧ dy ≤ 65536)
    (hLx0B : -(2 ^ 28 : Int) ≤ lx0 ∧ lx0 ≤ 2 ^ 28)
    (hLy0B : -(2 ^ 28 : Int) ≤ ly0 ∧ ly0 ≤ 2 ^ 28) :
    let a := s.uz * s.uz + s.vz * s.vz
    let bHalf := lx0 * s.uz + ly0 * s.vz
    let cross := s.wx * dy - s.wy * dx
    let dCyl := 4 * a * s.r1 * s.r1 - cross * cross
    (0 : Int) ≤ a ∧ a ≤ 2097152 ∧ -(2 ^ 40 : Int) ≤ bHalf ∧ bHalf ≤ 2 ^ 40 ∧
    -(2 ^ 58 : Int) ≤ dCyl ∧ dCyl ≤ 2 ^ 58 := by
  have hB := vkCad3d_surfValid_bounds hsVal
  have h1 := vkCad3d_int_abs_mul_le (A := 1024) (B := 1024) (a := s.uz) (b := s.uz)
    (by omega) (by omega)
  have h2 := vkCad3d_int_abs_mul_le (A := 1024) (B := 1024) (a := s.vz) (b := s.vz)
    (by omega) (by omega)
  have := cz_sq_nonneg s.uz; have := cz_sq_nonneg s.vz
  have h3 := vkCad3d_int_abs_mul_le (A := 2 ^ 28) (B := 1024) (a := lx0) (b := s.uz)
    hLx0B (by omega)
  have h4 := vkCad3d_int_abs_mul_le (A := 2 ^ 28) (B := 1024) (a := ly0) (b := s.vz)
    hLy0B (by omega)
  have h5 := vkCad3d_int_abs_mul_le (A := 1024) (B := 65536) (a := s.wx) (b := dy) (by omega) hDyB
  have h6 := vkCad3d_int_abs_mul_le (A := 1024) (B := 65536) (a := s.wy) (b := dx) (by omega) hDxB
  have h7 := vkCad3d_int_abs_mul_le (A := 16384) (B := 16384) (a := s.r1) (b := s.r1)
    (by omega) (by omega)
  have h8 := vkCad3d_int_abs_mul_le (A := 8388608) (B := 16384 * 16384)
    (a := 4 * (s.uz * s.uz + s.vz * s.vz)) (b := s.r1 * s.r1) (by omega) h7
  have h9 := vkCad3d_int_abs_mul_le (A := 2 ^ 28) (B := 2 ^ 28)
    (a := s.wx * dy - s.wy * dx) (b := s.wx * dy - s.wy * dx) (by omega) (by omega)
  have hAssoc : 4 * (s.uz * s.uz + s.vz * s.vz) * s.r1 * s.r1 =
      (4 * (s.uz * s.uz + s.vz * s.vz)) * (s.r1 * s.r1) := by grind
  dsimp only; omega

private theorem cz_cone_arith {r2 dx dy : Int}
    (hr2 : (-16384 : Int) ≤ r2 ∧ r2 ≤ 16384)
    (hDxB : (-65536 : Int) ≤ dx ∧ dx ≤ 65536) (hDyB : (-65536 : Int) ≤ dy ∧ dy ≤ 65536) :
    (0 : Int) ≤ r2 * r2 * (dx * dx + dy * dy) ∧ r2 * r2 * (dx * dx + dy * dy) ≤ 2 ^ 61 := by
  have h1 := vkCad3d_int_abs_mul_le (A := 16384) (B := 16384) hr2 hr2
  have h2 := vkCad3d_int_abs_mul_le (A := 65536) (B := 65536) hDxB hDxB
  have h3 := vkCad3d_int_abs_mul_le (A := 65536) (B := 65536) hDyB hDyB
  have hnn1 := cz_sq_nonneg r2
  have hnn2 := Int.add_nonneg (cz_sq_nonneg dx) (cz_sq_nonneg dy)
  have h4 := vkCad3d_int_abs_mul_le (A := 16384 * 16384) (B := 2 * 65536 * 65536)
    (a := r2 * r2) (b := dx * dx + dy * dy) (by omega) (by omega)
  have hnn3 := Int.mul_nonneg hnn1 hnn2; omega

/-! ## 3. Function `28`: `vkCad3d_collect_cell_z_wp` -/

/-- 28. `brep_vkcad3d_collect_cell_z`: exact autonomous `z`-root collector for one solid,
with fail-closed `-2` rejection on tori or tilted cones. -/
public theorem vkCad3d_collect_cell_z_wp (Γ : Env)
    (hSqrt : Γ.Has "brep_vkcad3d_isqrt64" vkCad3dIsqrt64Spec)
    (hFdiv : Γ.Has "brep_vkcad3d_floor_div" vkCad3dFloorDivSpec) :
    ∀ xs m Q X, vkCad3dCollectCellZSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_collect_cell_z.body xs m Q X := by
  dsimp only [brep_vkcad3d_collect_cell_z, vkCad3dCollectCellZSpec]
  rintro ⟨solPtr, sxBv, syBv, zOutPtr, zCapBv, curNBv, ⟨⟩⟩ m Q X
    ⟨sol, pref, ROrig, hNsMax, hNnMax, hSurfsV, hSlabsV, hSxLo, hSxHi, hSyLo, hSyHi,
     hCurN, hPrefLe, hCap59, hm0Orig, hRo, hQ⟩
  dsimp only at hNsMax hNnMax hSurfsV hSlabsV hSxLo hSxHi hSyLo hSyHi hCurN hPrefLe hCap59
  dsimp only at hm0Orig hRo hQ
  let sx := sxBv.toInt; let sy := syBv.toInt
  let zCap := zCapBv.toNat; let zs := vkCad3dCollectCellZ sol sx sy
  let supp := vkCad3dAutoSolidSupported sol = true
  obtain ⟨mW0, mR, huW0, hdjW0, hWm0, hRm⟩ := sep_iff.mp (fperm% hm0Orig :
    ((VkCad3dZRootArrayAt zOutPtr pref ⋆
      VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * pref.length))
        (zCap - pref.length)) ⋆ ROrig) m)
  let R : Mem 64 → Prop := Eq mR
  have hm0 : (VkCad3dZRootArrayAt zOutPtr pref ⋆
      VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * pref.length))
        (zCap - pref.length) ⋆ R) m := by
    have h1 : ((VkCad3dZRootArrayAt zOutPtr pref ⋆
      VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * pref.length))
        (zCap - pref.length)) ⋆ R) m := sep_iff.mpr ⟨mW0, mR, huW0, hdjW0, hWm0, rfl⟩
    fperm h1
  have hLiftR : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (P ⋆ R) mx → (P ⋆ ROrig) mx := fun h => by
    obtain ⟨m1, m2, hu, hdj, hp, rfl⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, mR, hu, hdj, hp, hRm⟩
  have hQ' : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (¬ supp → rc = 18446744073709551614#64 → m' = m → Q (rc, ()) m') ∧
      (supp → pref.length + zs.length ≤ zCap → rc = BitVec.ofNat 64 (pref.length + zs.length) →
        (VkCad3dZRootArrayAt zOutPtr (pref ++ zs) ⋆
         VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * (pref.length + zs.length)))
           (zCap - (pref.length + zs.length)) ⋆ R) m' → Q (rc, ()) m') ∧
      (supp → zCap < pref.length + zs.length → rc = 18446744073709551615#64 →
        (VkCad3dZRootSlots zOutPtr zCap ⋆ R) m' → Q (rc, ()) m')) :=
    ⟨fun rc m' => ⟨(hQ rc m').1,
      fun hs hle hrc hm' => (hQ rc m').2.1 hs hle hrc
        (by have h1 := hLiftR (fperm% hm' : (_ ⋆ R) m'); fperm h1),
      fun hs hgt hrc hm' => (hQ rc m').2.2 hs hgt hrc (hLiftR hm')⟩⟩
  have hSxEq : sxBv = BitVec.ofInt 64 sx := by simp [sx]
  have hSyEq : syBv = BitVec.ofInt 64 sy := by simp [sy]
  obtain ⟨sPtr, nPtr, _, _, _, _, lSPtrR, lNsR, lNPtrR, lNnR, hSsR, hNsR⟩ :=
    hRo mR emp (by fperm hRm)
  have hFr0 : (Eq mR ⋆ (VkCad3dZRootArrayAt zOutPtr pref ⋆
      VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * pref.length))
        (zCap - pref.length))) m := by fperm hm0
  have lSPtr := loadVal_frame hFr0 lSPtrR; have lNs := loadVal_frame hFr0 lNsR
  have lNPtr := loadVal_frame hFr0 lNPtrR; have lNn := loadVal_frame hFr0 lNnR
  have hNs64 : sol.surfs.length < 2 ^ 64 := by omega
  have hNn64 : sol.nodes.length < 2 ^ 64 := by omega
  let surfTail (i : Nat) : List VkCad3dZRootModel :=
    (sol.surfs.drop i).flatMap (fun s => vkCad3dSurfCellZ s sx sy) ++
      sol.nodes.flatMap (fun nd => vkCad3dNodeSlabCellZ sol.surfs nd sx sy)
  let slabTail (k : Nat) : List VkCad3dZRootModel :=
    (sol.nodes.drop k).flatMap (fun nd => vkCad3dNodeSlabCellZ sol.surfs nd sx sy)
  unfold Func.wp brep_vkcad3d_collect_cell_z_body
  apply vkCad3d_wp_load64 lNs; c0_hfast_nogrp
  apply vkCad3d_wp_load64 lNn
  apply vkCad3d_wp_load64 lSPtr; c0_hfast_nogrp
  apply vkCad3d_wp_load64 lNPtr; c0_hfast_nogrp
  apply vkCad3d_auto_supp_preloop_wp hNs64
    (fun i hi => cz_surfRo_frame hFr0 (hSsR i hi).2)
    (fun hUnsup => (hQ'.val 18446744073709551614#64 m).1 hUnsup rfl rfl)
  intro hSupp
  floop_inv
    (inv := fun (cntBv, iBv, ()) mI =>
      iBv.toNat ≤ sol.surfs.length ∧
      VkCad3dHold (∃ acc : List VkCad3dZRootModel,
        cntBv.toNat = acc.length ∧ acc.length ≤ zCap ∧
        acc ++ surfTail iBv.toNat = pref ++ zs ∧
        (VkCad3dZRootArrayAt zOutPtr acc ⋆
         VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length))
           (zCap - acc.length) ⋆ R) mI))
    (μ := fun (_, iBv, ()) => sol.surfs.length - iBv.toNat)
  · fjump
    exact ⟨Nat.zero_le _, ⟨pref, hCurN, hPrefLe, by simp [surfTail, zs, vkCad3dCollectCellZ], hm0⟩⟩
  · rename_i mI ih1 hiLe hHold1
    rcases hHold1.val with ⟨acc, hCnt, hAccLe, hAccEq, hmI⟩; c0_hfast_nogrp
    · have hiLt : iBv.toNat < sol.surfs.length := by rw [Nat.mod_eq_of_lt hNs64] at hc; exact hc
      have hi1 := vkCad3d_bv64_add1_toNat (x := iBv) (by omega)
      let s := sol.surfs[iBv.toNat]'hiLt
      have hsVal := (hSurfsV s (List.getElem_mem hiLt)).1
      have hSid32 := (hSurfsV s (List.getElem_mem hiLt)).2
      have hSid64 : s.surfId < 2 ^ 64 := Nat.lt_trans hSid32 (by decide)
      have hB := vkCad3d_surfValid_bounds hsVal
      have hKindLt4 : s.kind < 4 := by
        have hS := List.all_eq_true.mp hSupp s (List.getElem_mem hiLt)
        unfold vkCad3dAutoSurfSupported at hS; simp only [Bool.and_eq_true] at hS
        exact of_decide_eq_true hS.1
      have hAccStep : acc ++ vkCad3dSurfCellZ s sx sy ++ surfTail (iBv.toNat + 1) = pref ++ zs := by
        rw [List.append_assoc]; unfold surfTail at hAccEq ⊢
        rw [List.drop_eq_getElem_cons hiLt, List.flatMap_cons, List.append_assoc] at hAccEq
        exact hAccEq
      have hsRoP : VkCad3dSurfRoAt (sPtr + iBv * 128#64) s mI := by
        rw [vkCad3d_bv64_mul_off]
        exact cz_surfRo_frame (fperm% hmI : (Eq mR ⋆ _) mI) (hSsR iBv.toNat hiLt).2
      obtain ⟨hSrRg, lSid, lKind, lSc, lCx, lCy, lCz, lUx, lUy, lUz, lVx, lVy, lVz,
        lWx, lWy, lWz, lR1, lR2⟩ := cz_surf_loads hsRoP
      have hKZ : BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 s.kind :=
        BitVec.eq_of_toNat_eq (by
          rw [vkCad3d_bv32_zext64_toNat s.kind hSrRg.2.1, vkCad3d_bv64_ofNat_toNat (by omega)])
      have hSidZ : BitVec.setWidth 64 (BitVec.ofNat 32 s.surfId) = BitVec.ofNat 64 s.surfId :=
        BitVec.eq_of_toNat_eq (by
          rw [vkCad3d_bv32_zext64_toNat s.surfId hSid32, vkCad3d_bv64_ofNat_toNat hSid64])
      let dx := sx - 2 * s.cx; let dy := sy - 2 * s.cy
      let lx0 := dx * s.ux + dy * s.uy; let ly0 := dx * s.vx + dy * s.vy
      let lz0 := dx * s.wx + dy * s.wy
      have hDxB : (-65536 : Int) ≤ dx ∧ dx ≤ 65536 := by omega
      have hDyB : (-65536 : Int) ≤ dy ∧ dy ≤ 65536 := by omega
      have hLx0B : -(2 ^ 28 : Int) ≤ lx0 ∧ lx0 ≤ 2 ^ 28 := by
        have h1 := vkCad3d_int_abs_mul_le (A := 65536) (B := 1024) hDxB (by omega : _ ≤ s.ux ∧ _)
        have h2 := vkCad3d_int_abs_mul_le (A := 65536) (B := 1024) hDyB (by omega : _ ≤ s.uy ∧ _)
        omega
      have hLy0B : -(2 ^ 28 : Int) ≤ ly0 ∧ ly0 ≤ 2 ^ 28 := by
        have h1 := vkCad3d_int_abs_mul_le (A := 65536) (B := 1024) hDxB (by omega : _ ≤ s.vx ∧ _)
        have h2 := vkCad3d_int_abs_mul_le (A := 65536) (B := 1024) hDyB (by omega : _ ≤ s.vy ∧ _)
        omega
      have hDxBv : sxBv - 2 * BitVec.ofInt 64 s.cx = BitVec.ofInt 64 dx := by
        rw [hSxEq, show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
          vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
      have hDyBv : syBv - 2 * BitVec.ofInt 64 s.cy = BitVec.ofInt 64 dy := by
        rw [hSyEq, show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
          vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
      have hLx0Bv : BitVec.ofInt 64 dx * BitVec.ofInt 64 s.ux +
          BitVec.ofInt 64 dy * BitVec.ofInt 64 s.uy = BitVec.ofInt 64 lx0 := by
        rw [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
      have hLy0Bv : BitVec.ofInt 64 dx * BitVec.ofInt 64 s.vx +
          BitVec.ofInt 64 dy * BitVec.ofInt 64 s.vy = BitVec.ofInt 64 ly0 := by
        rw [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
      have hLz0Bv : BitVec.ofInt 64 dx * BitVec.ofInt 64 s.wx +
          BitVec.ofInt 64 dy * BitVec.ofInt 64 s.wy = BitVec.ofInt 64 lz0 := by
        rw [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
      apply vkCad3d_wp_load32 lKind; c0_hfast_nogrp; apply vkCad3d_wp_load32 lSid; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lCx; c0_hfast_nogrp; apply vkCad3d_wp_load64 lCy; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lUx; c0_hfast_nogrp; apply vkCad3d_wp_load64 lUy; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lVx; c0_hfast_nogrp; apply vkCad3d_wp_load64 lVy; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lWx; c0_hfast_nogrp; apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp
      let AfterSurf (c' : BitVec 64) (m' : Mem 64) : Prop :=
        let acc' := acc ++ vkCad3dSurfCellZ s sx sy
        c'.toNat = acc'.length ∧ acc'.length ≤ zCap ∧
        (VkCad3dZRootArrayAt zOutPtr acc' ⋆
         VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc'.length))
           (zCap - acc'.length) ⋆ R) m'
      apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
      · rintro _J ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
        dsimp only [Blocks.get_here]; c0_hfast_nogrp
        apply ih1 _ _ (by dsimp only; rw [hi1]; omega); dsimp only
        rw [hi1]; exact ⟨by omega, ⟨_, hC', hL', hAccStep, hm'⟩⟩
      · intro _J hJ; rw [hKZ, hSidZ, hDxBv, hDyBv, hLx0Bv, hLy0Bv, hLz0Bv]; c0_hfast_nogrp
        · -- Case 1: Plane (`kind == 0`)
          have hK0 : s.kind = vkabSurfPlane := by
            have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this
            exact this
          dsimp only
          apply cz_plane_wz_wp hFdiv hK0 hsVal hSid64 ⟨hSxLo, hSxHi⟩ ⟨hSyLo, hSyHi⟩
            hsRoP hCnt hAccLe hCap59 hmI
          · intro r hP hFull
            exact cz_ovf_ret hSupp hQ'.val
              (by rw [← List.append_assoc]; exact hAccStep) (by rw [hP]; simp) hFull hmI
          · intro c' m' hC' hL' hm'
            dsimp only; c0_hfast_nogrp; exact hJ (c', ()) m' ⟨hC', hL', hm'⟩
        · -- `kind != 0`: Sphere / Cylinder / Cone
          have hKNe0 : s.kind ≠ vkabSurfPlane := fun h0 => hc (by rw [h0])
          apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
          · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
          intro _J hJ; c0_hfast_nogrp
          · -- Case 2: Sphere (`kind == 3`)
            have hK3 : s.kind = vkabSurfSphere := by
              have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this
              exact this
            apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
            apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
            let d := 4 * s.r1 * s.r1 - dx * dx - dy * dy
            have hDB : -(2 ^ 36 : Int) ≤ d ∧ d ≤ 2 ^ 36 := by
              have h1 := vkCad3d_int_abs_mul_le (A := 16384) (B := 16384) (a := s.r1) (b := s.r1)
                (by omega) (by omega)
              have h2 := vkCad3d_int_abs_mul_le (A := 65536) (B := 65536) hDxB hDxB
              have h3 := vkCad3d_int_abs_mul_le (A := 65536) (B := 65536) hDyB hDyB
              have : 4 * s.r1 * s.r1 = 4 * (s.r1 * s.r1) := Int.mul_assoc ..; omega
            have hDBv : 4 * BitVec.ofInt 64 s.r1 * BitVec.ofInt 64 s.r1 -
                BitVec.ofInt 64 dx * BitVec.ofInt 64 dx -
                BitVec.ofInt 64 dy * BitVec.ofInt 64 dy = BitVec.ofInt 64 d := by
              rw [show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl, vkCad3d_bv64_ofInt_mul,
                vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul,
                vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_sub]
            have hScz : vkCad3dSurfCellZ s sx sy = czSphereQuadRes s.cz d s.surfId := by
              unfold vkCad3dSurfCellZ czSphereQuadRes; dsimp only
              simp only [hK3, show vkabSurfSphere ≠ vkabSurfPlane by decide, ↓reduceIte]; rfl
            rw [hDBv]; dsimp only
            apply cz_sphere_quad_wp hSqrt lCz (by omega) hDB hSid64 hCnt hAccLe hCap59 hmI
            · intro cur mC extra hEq hPos hFull hmC
              exact cz_ovf_ret hSupp hQ'.val
                (by rw [← hScz] at hEq; rw [← List.append_assoc, hEq]; exact hAccStep)
                (by simp; omega) hFull hmC
            · intro c' m' hC' hL' hm'
              dsimp only; c0_hfast_nogrp
              exact hJ (c', ()) m' (by dsimp only [AfterSurf]; rw [hScz]; exact ⟨hC', hL', hm'⟩)
          · -- `kind != 3`: Cylinder (`1`) or Cone (`2`)
            have hKNe3 : s.kind ≠ vkabSurfSphere := fun h3 => hc (by rw [h3])
            apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
            · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
            intro _J hJ; c0_hfast_nogrp
            · -- Case 3: Cylinder (`kind == 1`)
              have hK1 : s.kind = vkabSurfCylinder := by
                have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this
                exact this
              apply vkCad3d_wp_load64 lUz; c0_hfast_nogrp
              apply vkCad3d_wp_load64 lUz; c0_hfast_nogrp
              apply vkCad3d_wp_load64 lVz; c0_hfast_nogrp
              apply vkCad3d_wp_load64 lVz; c0_hfast_nogrp
              have hCA := cz_cyl_arith hsVal hDxB hDyB hLx0B hLy0B
              let a := s.uz * s.uz + s.vz * s.vz
              have hABv : BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.uz +
                  BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.vz = BitVec.ofInt 64 a := by
                rw [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
              apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
              · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
              intro _J hJ; rw [hABv]; c0_hfast_nogrp
              · have haPos : 0 < a := (vkCad3d_bv64_slt_iff (by unfold vkCad3dInI64; omega)
                  (by unfold vkCad3dInI64; omega)).mp hc
                apply vkCad3d_wp_load64 lUz; c0_hfast_nogrp
                apply vkCad3d_wp_load64 lVz; c0_hfast_nogrp
                apply vkCad3d_wp_load64 lWx; c0_hfast_nogrp
                apply vkCad3d_wp_load64 lWy; c0_hfast_nogrp
                apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
                apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
                let bHalf := lx0 * s.uz + ly0 * s.vz; let cross := s.wx * dy - s.wy * dx
                let dCyl := 4 * a * s.r1 * s.r1 - cross * cross; let den := (2 * a).natAbs
                have hDenEq : 2 * BitVec.ofInt 64 a = BitVec.ofNat 64 den := by
                  rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vkCad3d_bv64_ofInt_mul,
                    show 2 * a = (den : Int) by omega, BitVec.ofInt_natCast]
                have hBhBv : BitVec.ofInt 64 lx0 * BitVec.ofInt 64 s.uz +
                    BitVec.ofInt 64 ly0 * BitVec.ofInt 64 s.vz = BitVec.ofInt 64 bHalf := by
                  rw [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
                have hCrBv : BitVec.ofInt 64 s.wx * BitVec.ofInt 64 dy -
                    BitVec.ofInt 64 s.wy * BitVec.ofInt 64 dx = BitVec.ofInt 64 cross := by
                  rw [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub]
                have hDcBv : 4 * BitVec.ofInt 64 a * BitVec.ofInt 64 s.r1 * BitVec.ofInt 64 s.r1 -
                    BitVec.ofInt 64 cross * BitVec.ofInt 64 cross = BitVec.ofInt 64 dCyl := by
                  rw [show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl, vkCad3d_bv64_ofInt_mul,
                    vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul,
                    vkCad3d_bv64_ofInt_sub]
                have hScz : vkCad3dSurfCellZ s sx sy = czCylDiscRes s a bHalf dCyl := by
                  unfold vkCad3dSurfCellZ czCylDiscRes; dsimp only
                  simp only [hK1, show vkabSurfCylinder ≠ vkabSurfPlane by decide,
                    show vkabSurfCylinder ≠ vkabSurfSphere by decide, ↓reduceIte]
                  change (if 0 < a then _ else []) = _; simp only [haPos, ↓reduceIte]; rfl
                rw [hBhBv, hCrBv, hDcBv, hDenEq]; dsimp only
                apply cz_cyl_disc_wp hSqrt hFdiv lSc lCz (by omega) (by omega) hSid64
                  ⟨haPos, hCA.2.1⟩ ⟨hCA.2.2.1, hCA.2.2.2.1⟩ hCA.2.2.2.2 hCnt hAccLe hCap59 hmI
                · intro cur mC extra hEq hPos hFull hmC
                  exact cz_ovf_ret hSupp hQ'.val
                    (by rw [← hScz] at hEq; rw [← List.append_assoc, hEq]; exact hAccStep)
                    (by simp; omega) hFull hmC
                · intro c' m' hC' hL' hm'
                  dsimp only; c0_hfast_nogrp
                  exact hJ (c', ()) m'
                    (by dsimp only [AfterSurf]; rw [hScz]; exact ⟨hC', hL', hm'⟩)
              · have haLe0 : ¬ 0 < a := vkCad3d_bv64_slt_false (a := 0) (b := a)
                  (by unfold vkCad3dInI64; omega) (by unfold vkCad3dInI64; omega) hc
                have hE : vkCad3dSurfCellZ s sx sy = [] := by
                  unfold vkCad3dSurfCellZ; dsimp only
                  simp only [hK1, show vkabSurfCylinder ≠ vkabSurfPlane by decide,
                    show vkabSurfCylinder ≠ vkabSurfSphere by decide, ↓reduceIte]
                  change (if 0 < a then _ else []) = _; simp [haLe0]
                exact hJ (cntBv, ()) mI ⟨by rw [hE]; simpa using hCnt,
                  by rw [hE]; simpa using hAccLe, by rw [hE]; simpa using hmI⟩
            · -- Case 4: Cone (`kind == 2`); `kind < 4` rules out `else`!
              have hKNe1 : s.kind ≠ vkabSurfCylinder := fun h1 => hc (by rw [h1])
              apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
              · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
              intro _J hJ; c0_hfast_nogrp
              · have hK2 : s.kind = vkabSurfCone := by
                  have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this
                  exact this
                have hS := List.all_eq_true.mp hSupp s (List.getElem_mem hiLt)
                unfold vkCad3dAutoSurfSupported at hS; simp [hK2] at hS
                apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterSurf c' m')
                · rintro _J' ⟨c', ⟨⟩⟩ m' hP; dsimp only [Blocks.get_here]; exact hJ (c', ()) m' hP
                intro _J hJ; c0_hfast_nogrp
                apply vkCad3d_wp_load64 lUz; rw [hS.2.1]; c0_hfast_nogrp
                · apply vkCad3d_wp_load64 lVz; rw [hS.2.2]; c0_hfast_nogrp
                  · apply vkCad3d_wp_load64 lWz; c0_hfast_nogrp
                    · have hwzNe : s.wz ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
                      apply vkCad3d_wp_load64 lR1; c0_hfast_nogrp
                      · have hr1Pos : 0 < s.r1 := (vkCad3d_bv64_slt_iff
                          (by unfold vkCad3dInI64; omega) (by unfold vkCad3dInI64; omega)).mp hc
                        apply vkCad3d_wp_load64 lR2; c0_hfast_nogrp
                        apply vkCad3d_wp_load64 lR2; c0_hfast_nogrp
                        let dCone := s.r2 * s.r2 * (dx * dx + dy * dy)
                        have hDC := cz_cone_arith (r2 := s.r2) (by omega) hDxB hDyB
                        have hDCBv : BitVec.ofInt 64 s.r2 * BitVec.ofInt 64 s.r2 *
                            (BitVec.ofInt 64 dx * BitVec.ofInt 64 dx +
                             BitVec.ofInt 64 dy * BitVec.ofInt 64 dy) = BitVec.ofInt 64 dCone := by
                          rw [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_mul,
                            vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_mul]
                        have hScz : vkCad3dSurfCellZ s sx sy = czConeDiscRes s dCone := by
                          unfold vkCad3dSurfCellZ czConeDiscRes; dsimp only
                          simp only [hK2, show vkabSurfCone ≠ vkabSurfPlane by decide,
                            show vkabSurfCone ≠ vkabSurfSphere by decide,
                            show vkabSurfCone ≠ vkabSurfCylinder by decide, ↓reduceIte]
                          split
                          · rfl
                          · exact absurd (And.intro hS.2.1 (And.intro hS.2.2
                              (And.intro hwzNe hr1Pos))) ‹_›
                        rw [hDCBv]; dsimp only
                        apply cz_cone_disc_wp hSqrt lCz lR1 (by omega) ⟨hr1Pos, by omega⟩
                          hSid64 hDC hCnt hAccLe hCap59 hmI
                        · intro cur mC extra hEq hPos hFull hmC
                          exact cz_ovf_ret hSupp hQ'.val
                            (by rw [← hScz] at hEq; rw [← List.append_assoc, hEq]; exact hAccStep)
                            (by simp; omega) hFull hmC
                        · intro c' m' hC' hL' hm'
                          dsimp only; c0_hfast_nogrp
                          exact hJ (c', ()) m'
                            (by dsimp only [AfterSurf]; rw [hScz]; exact ⟨hC', hL', hm'⟩)
                      · have hNot := vkCad3d_bv64_slt_false (a := 0) (b := s.r1)
                          (by unfold vkCad3dInI64; omega) (by unfold vkCad3dInI64; omega) hc
                        have hE : vkCad3dSurfCellZ s sx sy = [] := by
                          unfold vkCad3dSurfCellZ
                          simp [hK2, hNot, vkabSurfCone, vkabSurfPlane, vkabSurfSphere,
                            vkabSurfCylinder]
                        exact hJ (cntBv, ()) mI ⟨by rw [hE]; simpa using hCnt,
                          by rw [hE]; simpa using hAccLe, by rw [hE]; simpa using hmI⟩
                    · have hwz0 : s.wz = 0 := (vkCad3d_bv64_ofInt_eq_iff
                        hSrRg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by unfold vkCad3dInI64; omega)).mp hc
                      have hE : vkCad3dSurfCellZ s sx sy = [] := by
                        unfold vkCad3dSurfCellZ
                        simp [hK2, hwz0, vkabSurfCone, vkabSurfPlane, vkabSurfSphere,
                          vkabSurfCylinder]
                      exact hJ (cntBv, ()) mI ⟨by rw [hE]; simpa using hCnt,
                        by rw [hE]; simpa using hAccLe, by rw [hE]; simpa using hmI⟩
                  · exact absurd rfl hc
                · exact absurd rfl hc
              · have hKNe2 : s.kind ≠ vkabSurfCone := fun h2 => hc (by rw [h2])
                unfold vkabSurfPlane vkabSurfCylinder vkabSurfCone vkabSurfSphere at *
                omega
    · -- Loop 1 exit (`i = ns`): Loop 2 over `sol.nodes` (slabs)
      have hiEq : iBv.toNat = sol.surfs.length := by rw [Nat.mod_eq_of_lt hNs64] at hc; omega
      have hSlabInit : acc ++ slabTail 0 = pref ++ zs := by
        rw [hiEq] at hAccEq; simpa [surfTail, slabTail] using hAccEq
      floop_inv
        (inv := fun (cntBv2, kBv, ()) mK =>
          kBv.toNat ≤ sol.nodes.length ∧
          VkCad3dHold (∃ accK : List VkCad3dZRootModel,
            cntBv2.toNat = accK.length ∧ accK.length ≤ zCap ∧
            accK ++ slabTail kBv.toNat = pref ++ zs ∧
            (VkCad3dZRootArrayAt zOutPtr accK ⋆
             VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * accK.length))
               (zCap - accK.length) ⋆ R) mK))
        (μ := fun (_, kBv, ()) => sol.nodes.length - kBv.toNat)
      · fjump; exact ⟨Nat.zero_le _, ⟨acc, hCnt, hAccLe, hSlabInit, hmI⟩⟩
      · rename_i mK ih2 hkLe hHold2
        rcases hHold2.val with ⟨accK, hCntK, hAccKLe, hAccKEq, hmK⟩; c0_hfast_nogrp
        · have hkLt : kBv.toNat < sol.nodes.length := by rw [Nat.mod_eq_of_lt hNn64] at hc; exact hc
          have hk1 := vkCad3d_bv64_add1_toNat (x := kBv) (by omega)
          let nd := sol.nodes[kBv.toNat]'hkLt
          have hAccKStep : accK ++ vkCad3dNodeSlabCellZ sol.surfs nd sx sy ++
              slabTail (kBv.toNat + 1) = pref ++ zs := by
            rw [List.append_assoc]; unfold slabTail at hAccKEq ⊢
            rw [List.drop_eq_getElem_cons hkLt, List.flatMap_cons] at hAccKEq; exact hAccKEq
          have hFrK : (Eq mR ⋆ (VkCad3dZRootArrayAt zOutPtr accK ⋆
              VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * accK.length))
                (zCap - accK.length))) mK := by fperm hmK
          obtain ⟨hOp64, hL64, _, hHs64, _, _, lOp, lLeft, _, lHs, lZlo, lZhi⟩ :=
            cz_nodeRo_frame hFrK (hNsR kBv.toNat hkLt)
          rw [← vkCad3d_bv64_mul_off nPtr kBv 64] at lOp lLeft lHs lZlo lZhi
          let AfterNode (c' : BitVec 64) (m' : Mem 64) : Prop :=
            let acc' := accK ++ vkCad3dNodeSlabCellZ sol.surfs nd sx sy
            c'.toNat = acc'.length ∧ acc'.length ≤ zCap ∧
            (VkCad3dZRootArrayAt zOutPtr acc' ⋆
             VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc'.length))
               (zCap - acc'.length) ⋆ R) m'
          apply wp_join_group (ts := [i64]) (P := fun (c', ()) m' => AfterNode c' m')
          · rintro _Jn ⟨c', ⟨⟩⟩ m' ⟨hC', hL', hm'⟩
            dsimp only [Blocks.get_here]; c0_hfast_nogrp
            apply ih2 _ _ (by dsimp only; rw [hk1]; omega); dsimp only
            rw [hk1]; exact ⟨by omega, ⟨_, hC', hL', hAccKStep, hm'⟩⟩
          · intro _Jn hJn; apply vkCad3d_wp_load64 lOp; c0_hfast_nogrp
            · have hop0 : nd.op = vkabCsgLeaf := by
                have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat hOp64] at this
                exact this
              apply vkCad3d_wp_load64 lHs; c0_hfast_nogrp
              · have hhs1 : nd.hasSlab = 1 := by
                  have := congrArg BitVec.toNat hc; rw [vkCad3d_bv64_ofNat_toNat hHs64] at this
                  exact this
                apply vkCad3d_wp_load64 lLeft; c0_hfast_nogrp
                · have hliLt : nd.leftIdx < sol.surfs.length := by
                    rw [Nat.mod_eq_of_lt hL64, Nat.mod_eq_of_lt hNs64] at hc; exact hc
                  have hPS : sPtr + BitVec.ofNat 64 nd.leftIdx * 128#64 =
                      sPtr + BitVec.ofNat 64 (128 * nd.leftIdx) := by
                    rw [vkCad3d_bv64_mul_off, vkCad3d_bv64_ofNat_toNat hL64]
                  have hsRo : VkCad3dSurfRoAt (sPtr + BitVec.ofNat 64 nd.leftIdx * 128#64)
                      (sol.surfs[nd.leftIdx]'hliLt) mK := by
                    rw [hPS]; exact cz_surfRo_frame hFrK (hSsR nd.leftIdx hliLt).2
                  apply vkCad3d_wp_load64 lLeft; c0_hfast_nogrp; dsimp only
                  apply cz_slab_wz_wp hFdiv hop0 hhs1 hliLt
                    (hSurfsV _ (List.getElem_mem hliLt)).1 (hSurfsV _ (List.getElem_mem hliLt)).2
                    (hSlabsV nd (List.getElem_mem hkLt) hop0 hhs1) hSxEq hSyEq
                    ⟨hSxLo, hSxHi⟩ ⟨hSyLo, hSyHi⟩ hsRo lZlo lZhi hCntK hAccKLe hCap59 hmK
                  · intro cur mC extra hEq hPos hFull hmC
                    exact cz_ovf_ret hSupp hQ'.val
                      (by rw [← List.append_assoc, hEq]; exact hAccKStep)
                      (by simp; omega) hFull hmC
                  · intro c' m' hC' hL' hm'
                    dsimp only; c0_hfast_nogrp; exact hJn (c', ()) m' ⟨hC', hL', hm'⟩
                · have hliGe : ¬ nd.leftIdx < sol.surfs.length := by
                    rw [Nat.mod_eq_of_lt hL64, Nat.mod_eq_of_lt hNs64] at hc; omega
                  have hE : vkCad3dNodeSlabCellZ sol.surfs nd sx sy = [] := by
                    unfold vkCad3dNodeSlabCellZ; simp [hliGe]
                  exact hJn (cntBv2, ()) mK ⟨by rw [hE]; simpa using hCntK,
                    by rw [hE]; simpa using hAccKLe, by rw [hE]; simpa using hmK⟩
              · have hhsNe : nd.hasSlab ≠ 1 := fun h1 => hc (by rw [h1]; rfl)
                have hE : vkCad3dNodeSlabCellZ sol.surfs nd sx sy = [] := by
                  unfold vkCad3dNodeSlabCellZ; simp [hhsNe]
                exact hJn (cntBv2, ()) mK ⟨by rw [hE]; simpa using hCntK,
                  by rw [hE]; simpa using hAccKLe, by rw [hE]; simpa using hmK⟩
            · have hopNe : nd.op ≠ vkabCsgLeaf := fun h0 => hc (by rw [h0]; rfl)
              have hE : vkCad3dNodeSlabCellZ sol.surfs nd sx sy = [] := by
                unfold vkCad3dNodeSlabCellZ; simp [hopNe]
              exact hJn (cntBv2, ()) mK ⟨by rw [hE]; simpa using hCntK,
                by rw [hE]; simpa using hAccKLe, by rw [hE]; simpa using hmK⟩
        · have hkEq : kBv.toNat = sol.nodes.length := by rw [Nat.mod_eq_of_lt hNn64] at hc; omega
          rw [hkEq] at hAccKEq
          have hAccFinal : accK = pref ++ zs := by simpa [slabTail] using hAccKEq
          subst hAccFinal
          have hLenSum : (pref ++ zs).length = pref.length + zs.length := List.length_append
          have hCntEq : cntBv2 = BitVec.ofNat 64 (pref.length + zs.length) :=
            BitVec.eq_of_toNat_eq (by rw [hCntK, hLenSum, vkCad3d_bv64_ofNat_toNat (by omega)])
          rw [hCntEq]
          exact (hQ'.val _ mK).2.1 hSupp (by omega) rfl (by rw [hLenSum] at hmK; exact hmK)

#assert_std3 vkCad3d_collect_cell_z_wp

end LeanQbe.T.Examples.BRep.Proofs
