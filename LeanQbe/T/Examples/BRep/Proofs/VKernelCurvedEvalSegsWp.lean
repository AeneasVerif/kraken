/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Layer 1 Non-Crossing Segment Check WP Proof (`9`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedEvalSegsWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proof for Fn `9`:
9. `vkce_segs_noncrossing_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem vkce_inUv_inI64 {x : Int} (h : vkceInUv x) : vkceInI64 x := by
  unfold vkceInUv vkceUvBound at h; constructor <;> omega

private theorem vkce_inUv_diff_inI64 {a b : Int} (ha : vkceInUv a) (hb : vkceInUv b) :
    vkceInI64 (a - b) := by
  unfold vkceInUv vkceUvBound at ha hb; constructor <;> omega

private theorem vkce_sle_bv_iff {a b : Int} (ha : vkceInI64 a) (hb : vkceInI64 b) :
    ((BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true) ↔ a ≤ b := by
  rw [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt ha, vkce_bv64_ofInt_toInt hb]

private theorem vkce_canonU_eq_of_eq (u p : Int) (hp : 0 < p) (h : u = p) :
    vkceCanonU u p = 0 := by
  unfold vkceCanonU; rw [ite_eq_left ⟨hp, h⟩]

private theorem vkce_canonU_eq_of_ne (u p : Int) (h : u ≠ p) :
    vkceCanonU u p = u := by
  unfold vkceCanonU; rw [ite_eq_right (fun hc => h hc.2)]

private theorem vkce_canonU_inI64 {u p : Int} (hu : vkceInUv u) :
    vkceInI64 (vkceCanonU u p) := by
  unfold vkceCanonU; split
  · exact ⟨by decide, by decide⟩
  · exact vkce_inUv_inI64 hu

private theorem vkce_dup_bool_true {a0 b0 a1 b1 c0 d0 c1 d1 : Int}
    (h : (a0 = c0 ∧ b0 = d0 ∧ a1 = c1 ∧ b1 = d1) ∨
         (a0 = c1 ∧ b0 = d1 ∧ a1 = c0 ∧ b1 = d0)) :
    ((a0 == c0 && b0 == d0 && a1 == c1 && b1 == d1) ||
     (a0 == c1 && b0 == d1 && a1 == c0 && b1 == d0)) = true := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp

private theorem vkce_dup_bool_false {a0 b0 a1 b1 c0 d0 c1 d1 : Int}
    (h1 : ¬(a0 = c0 ∧ b0 = d0 ∧ a1 = c1 ∧ b1 = d1))
    (h2 : ¬(a0 = c1 ∧ b0 = d1 ∧ a1 = c0 ∧ b1 = d0)) :
    ((a0 == c0 && b0 == d0 && a1 == c1 && b1 == d1) ||
     (a0 == c1 && b0 == d1 && a1 == c0 && b1 == d0)) = false := by
  cases h : ((a0 == c0 && b0 == d0 && a1 == c1 && b1 == d1) ||
      (a0 == c1 && b0 == d1 && a1 == c0 && b1 == d0))
  · rfl
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ | ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩
    · exact absurd ⟨e1, e2, e3, e4⟩ h1
    · exact absurd ⟨e1, e2, e3, e4⟩ h2

private theorem vkce_onOpenSegB_iff {x0 y0 x1 y1 pu pv : Int} :
    vkceOnOpenSegB x0 y0 x1 y1 pu pv = true ↔
    ¬(pu = x0 ∧ pv = y0) ∧ ¬(pu = x1 ∧ pv = y1) ∧
    (if x1 < x0 then x1 else x0) ≤ pu ∧ pu ≤ (if x1 < x0 then x0 else x1) ∧
    (if y1 < y0 then y1 else y0) ≤ pv ∧ pv ≤ (if y1 < y0 then y0 else y1) := by
  unfold vkceOnOpenSegB
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨fun ⟨a, b⟩ => h1.elim (· a) (· b), fun ⟨a, b⟩ => h2.elim (· a) (· b), h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, h5⟩, h6⟩
    · by_cases h : pu = x0
      · exact Or.inr fun hv => h1 ⟨h, hv⟩
      · exact Or.inl h
    · by_cases h : pu = x1
      · exact Or.inr fun hv => h2 ⟨h, hv⟩
      · exact Or.inl h

private theorem vkce_cmp_prod_inI64 {a b : Int} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    vkceInI64 (a * b) := by
  have h1 : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have h2 : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

private theorem vkce_cmp_range (a b c d : Int) :
    -1 ≤ vkceCmpMul128 a b c d ∧ vkceCmpMul128 a b c d ≤ 1 := by
  unfold vkceCmpMul128 vkceIntSign
  by_cases h1 : a * b - c * d < 0
  · rw [ite_eq_left h1]; exact ⟨by decide, by decide⟩
  · rw [ite_eq_right h1]
    by_cases h2 : 0 < a * b - c * d
    · rw [ite_eq_left h2]; exact ⟨by decide, by decide⟩
    · rw [ite_eq_right h2]; exact ⟨by decide, by decide⟩

/-- Reusable helper for `if (o == 0 && !(pu == x0 && pv == y0) && !(pu == x1 && pv == y1) &&
minU <= pu && pu <= maxU && minV <= pv && pv <= maxV) return 0;` (used 4x for `o1..o4`). -/
private theorem vkce_open_seg_check_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {x0 y0 x1 y1 pu pv o : Int} {eOut : Expr Val Cont [i64]}
    (hx0 : vkceInI64 x0) (hy0 : vkceInI64 y0) (hx1 : vkceInI64 x1) (hy1 : vkceInI64 y1)
    (hpu : vkceInI64 pu) (hpv : vkceInI64 pv) (ho : vkceInI64 o)
    (hHit : (o == 0 && vkceOnOpenSegB x0 y0 x1 y1 pu pv) = true → Q (0#64, ()) m)
    (hOut : (o == 0 && vkceOnOpenSegB x0 y0 x1 y1 pu pv) = false → wp Γ Q X eOut m) :
    let minU := if x1 < x0 then x1 else x0
    let maxU := if x1 < x0 then x0 else x1
    let minV := if y1 < y0 then y1 else y0
    let maxV := if y1 < y0 then y0 else y1
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                   args := (Arg.var (BitVec.ofInt 64 o), Arg.imm 0, ()) } fun c0 =>
       Expr.jnz (Arg.var c0.1)
         (Expr.group (sig := [[]])
           (fun _ => Blocks.cons (fun _ =>
             Expr.group (sig := [[]])
               (fun _ => Blocks.cons (fun _ =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                             args := (Arg.var (BitVec.ofInt 64 minU),
                                      Arg.var (BitVec.ofInt 64 pu), ()) } fun c1 =>
                 Expr.jnz (Arg.var c1.1)
                   (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                                args := (Arg.var (BitVec.ofInt 64 pu),
                                         Arg.var (BitVec.ofInt 64 maxU), ()) } fun c2 =>
                    Expr.jnz (Arg.var c2.1)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                                   args := (Arg.var (BitVec.ofInt 64 minV),
                                            Arg.var (BitVec.ofInt 64 pv), ()) } fun c3 =>
                       Expr.jnz (Arg.var c3.1)
                         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                                      args := (Arg.var (BitVec.ofInt 64 pv),
                                               Arg.var (BitVec.ofInt 64 maxV), ()) } fun c4 =>
                          Expr.jnz (Arg.var c4.1)
                            (Expr.ret (Arg.imm 0, ()))
                            eOut)
                         eOut)
                      eOut)
                   eOut) Blocks.nil)
               (fun Jn2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                             args := (Arg.var (BitVec.ofInt 64 pu),
                                      Arg.var (BitVec.ofInt 64 x1), ()) } fun e3 =>
                 Expr.jnz (Arg.var e3.1)
                   (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                                args := (Arg.var (BitVec.ofInt 64 pv),
                                         Arg.var (BitVec.ofInt 64 y1), ()) } fun e4 =>
                    Expr.jnz (Arg.var e4.1) eOut (Expr.jump Jn2.1 ()))
                   (Expr.jump Jn2.1 ()))) Blocks.nil)
           (fun Jn1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                         args := (Arg.var (BitVec.ofInt 64 pu),
                                  Arg.var (BitVec.ofInt 64 x0), ()) } fun e1 =>
             Expr.jnz (Arg.var e1.1)
               (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                            args := (Arg.var (BitVec.ofInt 64 pv),
                                     Arg.var (BitVec.ofInt 64 y0), ()) } fun e2 =>
                Expr.jnz (Arg.var e2.1) eOut (Expr.jump Jn1.1 ()))
               (Expr.jump Jn1.1 ())))
         eOut) m := by
  dsimp only
  have hMinU : vkceInI64 (if x1 < x0 then x1 else x0) := by split <;> assumption
  have hMaxU : vkceInI64 (if x1 < x0 then x0 else x1) := by split <;> assumption
  have hMinV : vkceInI64 (if y1 < y0 then y1 else y0) := by split <;> assumption
  have hMaxV : vkceInI64 (if y1 < y0 then y0 else y1) := by split <;> assumption
  have hHitH : VkceHold ((o == 0 && vkceOnOpenSegB x0 y0 x1 y1 pu pv) = true → Q (0#64, ()) m) :=
    ⟨hHit⟩
  have hOutH : VkceHold ((o == 0 && vkceOnOpenSegB x0 y0 x1 y1 pu pv) = false → wp Γ Q X eOut m) :=
    ⟨hOut⟩
  clear hHit hOut
  sym =>
    fsteps_nogrp
    · ftactic =>
        have ho0 : o = 0 := (vkce_bv64_ofInt_eq_iff ho ⟨by decide, by decide⟩).mp hc
        apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬(pu = x0 ∧ pv = y0))
        · rintro _ ⟨⟩ _ ⟨rfl, hNe0⟩
          apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬(pu = x1 ∧ pv = y1))
          · rintro _ ⟨⟩ _ ⟨rfl, hNe1⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i h1 h2 h3
                  apply hHitH.val
                  rw [Bool.and_eq_true, beq_iff_eq, vkce_onOpenSegB_iff]
                  exact ⟨ho0, hNe0, hNe1, (vkce_sle_bv_iff hMinU hpu).mp h1,
                    (vkce_sle_bv_iff hpu hMaxU).mp h2, (vkce_sle_bv_iff hMinV hpv).mp h3,
                    (vkce_sle_bv_iff hpv hMaxV).mp hc⟩
              · ftactic =>
                  apply hOutH.val
                  cases hB : (o == 0 && vkceOnOpenSegB x0 y0 x1 y1 pu pv)
                  · rfl
                  · rw [Bool.and_eq_true, vkce_onOpenSegB_iff] at hB
                    have := (vkce_sle_bv_iff hpv hMaxV).mpr hB.2.2.2.2.2.2
                    rw [this] at hc; cases hc
              · ftactic =>
                  apply hOutH.val
                  cases hB : (o == 0 && vkceOnOpenSegB x0 y0 x1 y1 pu pv)
                  · rfl
                  · rw [Bool.and_eq_true, vkce_onOpenSegB_iff] at hB
                    have := (vkce_sle_bv_iff hMinV hpv).mpr hB.2.2.2.2.2.1
                    rw [this] at hc; cases hc
              · ftactic =>
                  apply hOutH.val
                  cases hB : (o == 0 && vkceOnOpenSegB x0 y0 x1 y1 pu pv)
                  · rfl
                  · rw [Bool.and_eq_true, vkce_onOpenSegB_iff] at hB
                    have := (vkce_sle_bv_iff hpu hMaxU).mpr hB.2.2.2.2.1
                    rw [this] at hc; cases hc
              · ftactic =>
                  apply hOutH.val
                  cases hB : (o == 0 && vkceOnOpenSegB x0 y0 x1 y1 pu pv)
                  · rfl
                  · rw [Bool.and_eq_true, vkce_onOpenSegB_iff] at hB
                    have := (vkce_sle_bv_iff hMinU hpu).mpr hB.2.2.2.1
                    rw [this] at hc; cases hc
          · intro _ _; sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i eu
                  apply hOutH.val
                  cases hB : (o == 0 && vkceOnOpenSegB x0 y0 x1 y1 pu pv)
                  · rfl
                  · rw [Bool.and_eq_true, vkce_onOpenSegB_iff] at hB
                    exact absurd ⟨(vkce_bv64_ofInt_eq_iff hpu hx1).mp eu,
                      (vkce_bv64_ofInt_eq_iff hpv hy1).mp hc⟩ hB.2.2.1
              · ftactic => exact ⟨rfl, fun ⟨_, hv⟩ => hc ((vkce_bv64_ofInt_eq_iff hpv hy1).mpr hv)⟩
              · ftactic => exact ⟨rfl, fun ⟨hu, _⟩ => hc ((vkce_bv64_ofInt_eq_iff hpu hx1).mpr hu)⟩
        · intro _ _; sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i eu
                apply hOutH.val
                cases hB : (o == 0 && vkceOnOpenSegB x0 y0 x1 y1 pu pv)
                · rfl
                · rw [Bool.and_eq_true, vkce_onOpenSegB_iff] at hB
                  exact absurd ⟨(vkce_bv64_ofInt_eq_iff hpu hx0).mp eu,
                    (vkce_bv64_ofInt_eq_iff hpv hy0).mp hc⟩ hB.2.1
            · ftactic => exact ⟨rfl, fun ⟨_, hv⟩ => hc ((vkce_bv64_ofInt_eq_iff hpv hy0).mpr hv)⟩
            · ftactic => exact ⟨rfl, fun ⟨hu, _⟩ => hc ((vkce_bv64_ofInt_eq_iff hpu hx0).mpr hu)⟩
    · ftactic =>
        apply hOutH.val
        cases hB : (o == 0 && vkceOnOpenSegB x0 y0 x1 y1 pu pv)
        · rfl
        · rw [Bool.and_eq_true, beq_iff_eq] at hB
          exact absurd (by rw [hB.1]; rfl) hc

/-- 9. `brep_vkce_segs_noncrossing`: exact 128-bit interior non-crossing segment check WP. -/
private theorem vkce_segs_canon_eq_step {u uPer : Int} (hp : 0 < uPer)
    (huI : vkceInI64 u) (huPI : vkceInI64 uPer)
    (hc : BitVec.ofInt 64 u = BitVec.ofInt 64 uPer) :
    0#64 = BitVec.ofInt 64 (vkceCanonU u uPer) := by
  rw [vkce_canonU_eq_of_eq u uPer hp ((vkce_bv64_ofInt_eq_iff huI huPI).mp hc)]; rfl

private theorem vkce_segs_canon_ne_step {u uPer : Int}
    (hc : BitVec.ofInt 64 u ≠ BitVec.ofInt 64 uPer) :
    BitVec.ofInt 64 u = BitVec.ofInt 64 (vkceCanonU u uPer) := by
  rw [vkce_canonU_eq_of_ne u uPer fun h => hc (by rw [h])]

public theorem vkce_segs_noncrossing_wp (Γ : Env)
    (hCmp : Γ.Has "brep_vkce_cmp_mul128" vkceCmpMul128Spec) :
    ∀ xs m Q X, vkceSegsNoncrossingSpec xs m Q X →
      Func.wp Γ brep_vkce_segs_noncrossing.body xs m Q X := by
  dsimp [brep_vkce_segs_noncrossing, vkceSegsNoncrossingSpec]
  rintro ⟨pA, pB, uPer, ⟨⟩⟩ m Q X
    ⟨sa, sb, hARo, hBRo, huP0, huPB, ha0u, ha0v, ha1u, ha1v, hb0u, hb0v, hb1u, hb1v, hPost⟩
  dsimp only at huP0 huPB hARo hBRo hPost
  rcases hARo with ⟨_, _, _, _, _, _, lau0, lav0, lau1, lav1, _, _⟩
  rcases hBRo with ⟨_, _, _, _, _, _, lbu0, lbv0, lbu1, lbv1, _, _⟩
  have ha0uI := vkce_inUv_inI64 ha0u; have ha0vI := vkce_inUv_inI64 ha0v
  have ha1uI := vkce_inUv_inI64 ha1u; have ha1vI := vkce_inUv_inI64 ha1v
  have hb0uI := vkce_inUv_inI64 hb0u; have hb0vI := vkce_inUv_inI64 hb0v
  have hb1uI := vkce_inUv_inI64 hb1u; have hb1vI := vkce_inUv_inI64 hb1v
  have huPI : vkceInI64 uPer.toInt := vkce_inUv_inI64 ⟨by unfold vkceUvBound; omega, huPB⟩
  have huPEq : BitVec.ofInt 64 uPer.toInt = uPer := BitVec.ofInt_toInt
  have hHold : VkceHold (Q (BitVec.ofNat 64
      (if vkceSegsNoncrossingB sa sb uPer.toInt then 1 else 0), ()) m) := ⟨hPost⟩
  clear hPost; unfold Func.wp brep_vkce_segs_noncrossing_body; dsimp only
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lau0
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lav0
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lau1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lav1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lbu0
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lbv0
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lbu1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lbv1
    fsteps_nogrp; ftactic =>
      have hDup1 : VkceHold (((sa.u0 == sb.u0 && sa.v0 == sb.v0 && sa.u1 == sb.u1 &&
          sa.v1 == sb.v1) ||
          (sa.u0 == sb.u1 && sa.v0 == sb.v1 && sa.u1 == sb.u0 && sa.v1 == sb.v0)) = true →
          Q (0#64, ()) m) := ⟨fun hD => by
        have h := hHold.val; unfold vkceSegsNoncrossingB at h; simp only [hD, ↓reduceIte] at h
        exact h⟩
      apply wp_join_group (ts := [])
        (P := fun () ml => m = ml ∧ ¬(sa.u0 = sb.u0 ∧ sa.v0 = sb.v0 ∧ sa.u1 = sb.u1 ∧
          sa.v1 = sb.v1))
      · rintro _Jd1a ⟨⟩ _ ⟨rfl, hNot1a⟩
        apply wp_join_group (ts := [])
          (P := fun () ml => m = ml ∧
            ((sa.u0 == sb.u0 && sa.v0 == sb.v0 && sa.u1 == sb.u1 && sa.v1 == sb.v1) ||
             (sa.u0 == sb.u1 && sa.v0 == sb.v1 && sa.u1 == sb.u0 && sa.v1 == sb.v0)) = false)
        · rintro _Jd1 ⟨⟩ _ ⟨rfl, hNoDup1⟩
          apply wp_join_group (ts := [])
            (P := fun () ml2 => m = ml2 ∧
              (if decide (0 < uPer.toInt) then
                let au0c := vkceCanonU sa.u0 uPer.toInt; let au1c := vkceCanonU sa.u1 uPer.toInt
                let bu0c := vkceCanonU sb.u0 uPer.toInt; let bu1c := vkceCanonU sb.u1 uPer.toInt
                (au0c == bu0c && sa.v0 == sb.v0 && au1c == bu1c && sa.v1 == sb.v1) ||
                (au0c == bu1c && sa.v0 == sb.v1 && au1c == bu0c && sa.v1 == sb.v0)
               else false) = false)
          · rintro _Jd2 ⟨⟩ _ ⟨rfl, hNoDup2⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hCmp
                dsimp only [vals, Arg.val, vkceCmpMul128Spec]
                simp only [vkce_bv64_ofInt_sub,
                  vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 ha1u ha0u),
                  vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 hb0v ha0v),
                  vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 ha1v ha0v),
                  vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 hb0u ha0u)]
                generalize ho1 : vkceCmpMul128 (sa.u1 - sa.u0) (sb.v0 - sa.v0)
                  (sa.v1 - sa.v0) (sb.u0 - sa.u0) = o1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hCmp
                    dsimp only [vals, Arg.val, vkceCmpMul128Spec]
                    simp only [vkce_bv64_ofInt_sub,
                      vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 ha1u ha0u),
                      vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 hb1v ha0v),
                      vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 ha1v ha0v),
                      vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 hb1u ha0u)]
                    generalize ho2 : vkceCmpMul128 (sa.u1 - sa.u0) (sb.v1 - sa.v0)
                      (sa.v1 - sa.v0) (sb.u1 - sa.u0) = o2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hCmp
                        dsimp only [vals, Arg.val, vkceCmpMul128Spec]
                        simp only [vkce_bv64_ofInt_sub,
                          vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 hb1u hb0u),
                          vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 ha0v hb0v),
                          vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 hb1v hb0v),
                          vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 ha0u hb0u)]
                        generalize ho3 : vkceCmpMul128 (sb.u1 - sb.u0) (sa.v0 - sb.v0)
                          (sb.v1 - sb.v0) (sa.u0 - sb.u0) = o3
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hCmp
                            dsimp only [vals, Arg.val, vkceCmpMul128Spec]
                            simp only [vkce_bv64_ofInt_sub,
                              vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 hb1u hb0u),
                              vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 ha1v hb0v),
                              vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 hb1v hb0v),
                              vkce_bv64_ofInt_toInt (vkce_inUv_diff_inI64 ha1u hb0u)]
                            generalize ho4 : vkceCmpMul128 (sb.u1 - sb.u0) (sa.v1 - sb.v0)
                              (sb.v1 - sb.v0) (sa.u1 - sb.u0) = o4
                            have hO1B : -1 ≤ o1 ∧ o1 ≤ 1 := by rw [← ho1]; exact vkce_cmp_range ..
                            have hO2B : -1 ≤ o2 ∧ o2 ≤ 1 := by rw [← ho2]; exact vkce_cmp_range ..
                            have hO3B : -1 ≤ o3 ∧ o3 ≤ 1 := by rw [← ho3]; exact vkce_cmp_range ..
                            have hO4B : -1 ≤ o4 ∧ o4 ≤ 1 := by rw [← ho4]; exact vkce_cmp_range ..
                            have hO1I : vkceInI64 o1 := ⟨by omega, by omega⟩
                            have hO2I : vkceInI64 o2 := ⟨by omega, by omega⟩
                            have hO3I : vkceInI64 o3 := ⟨by omega, by omega⟩
                            have hO4I : vkceInI64 o4 := ⟨by omega, by omega⟩
                            have hP12 := vkce_cmp_prod_inI64 hO1B hO2B
                            have hP34 := vkce_cmp_prod_inI64 hO3B hO4B
                            have hPost0 : VkceHold (Q (BitVec.ofNat 64 (if
                                (if decide (o1 * o2 < 0) && decide (o3 * o4 < 0) then false
                                 else if o1 == 0 && vkceOnOpenSegB sa.u0 sa.v0 sa.u1 sa.v1 sb.u0
                                   sb.v0 then false
                                 else if o2 == 0 && vkceOnOpenSegB sa.u0 sa.v0 sa.u1 sa.v1 sb.u1
                                   sb.v1 then false
                                 else if o3 == 0 && vkceOnOpenSegB sb.u0 sb.v0 sb.u1 sb.v1 sa.u0
                                   sa.v0 then false
                                 else if o4 == 0 && vkceOnOpenSegB sb.u0 sb.v0 sb.u1 sb.v1 sa.u1
                                   sa.v1 then false
                                 else true) then 1 else 0), ()) m) := ⟨by
                              have h := hHold.val
                              unfold vkceSegsNoncrossingB at h
                              simp only [hNoDup1, Bool.false_eq_true, ↓reduceIte] at h
                              simp only [hNoDup2, Bool.false_eq_true, ↓reduceIte] at h
                              rw [ho1, ho2, ho3, ho4] at h; exact h⟩
                            apply wp_join_group (ts := [])
                              (P := fun () ml3 => m = ml3 ∧
                                (decide (o1 * o2 < 0) && decide (o3 * o4 < 0)) = false)
                            · rintro _Jc ⟨⟩ _ ⟨rfl, hNoCross⟩
                              let aminU := if sa.u1 < sa.u0 then sa.u1 else sa.u0
                              let amaxU := if sa.u1 < sa.u0 then sa.u0 else sa.u1
                              let aminV := if sa.v1 < sa.v0 then sa.v1 else sa.v0
                              let amaxV := if sa.v1 < sa.v0 then sa.v0 else sa.v1
                              let bminU := if sb.u1 < sb.u0 then sb.u1 else sb.u0
                              let bmaxU := if sb.u1 < sb.u0 then sb.u0 else sb.u1
                              let bminV := if sb.v1 < sb.v0 then sb.v1 else sb.v0
                              let bmaxV := if sb.v1 < sb.v0 then sb.v0 else sb.v1
                              apply wp_join_group (ts := [i64, i64])
                                (P := fun (uA, uB, ()) ml => m = ml ∧
                                  uA = BitVec.ofInt 64 aminU ∧ uB = BitVec.ofInt 64 amaxU)
                              · rintro _ ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
                                apply wp_join_group (ts := [i64, i64])
                                  (P := fun (vA, vB, ()) ml => m = ml ∧
                                    vA = BitVec.ofInt 64 aminV ∧ vB = BitVec.ofInt 64 amaxV)
                                · rintro _ ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
                                  apply wp_join_group (ts := [])
                                    (P := fun () ml => m = ml ∧
                                      (o1 == 0 && vkceOnOpenSegB sa.u0 sa.v0 sa.u1 sa.v1 sb.u0
                                        sb.v0) = false)
                                  · rintro _ ⟨⟩ _ ⟨rfl, hNoO1⟩
                                    apply wp_join_group (ts := [])
                                      (P := fun () ml => m = ml ∧
                                        (o2 == 0 && vkceOnOpenSegB sa.u0 sa.v0 sa.u1 sa.v1 sb.u1
                                          sb.v1) = false)
                                    · rintro _ ⟨⟩ _ ⟨rfl, hNoO2⟩
                                      apply wp_join_group (ts := [i64, i64])
                                        (P := fun (uA, uB, ()) ml => m = ml ∧
                                          uA = BitVec.ofInt 64 bminU ∧ uB = BitVec.ofInt 64 bmaxU)
                                      · rintro _ ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
                                        apply wp_join_group (ts := [i64, i64])
                                          (P := fun (vA, vB, ()) ml => m = ml ∧
                                            vA = BitVec.ofInt 64 bminV ∧ vB = BitVec.ofInt 64 bmaxV)
                                        · rintro _ ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
                                          apply wp_join_group (ts := [])
                                            (P := fun () ml => m = ml ∧
                                              (o3 == 0 && vkceOnOpenSegB sb.u0 sb.v0 sb.u1 sb.v1
                                                sa.u0 sa.v0) = false)
                                          · rintro _ ⟨⟩ _ ⟨rfl, hNoO3⟩
                                            simp only [Blocks.get]
                                            exact vkce_open_seg_check_wp hb0uI hb0vI hb1uI hb1vI
                                              ha1uI ha1vI hO4I
                                              (fun hT => by have h := hPost0.val; rw [hNoCross,
                                                hNoO1, hNoO2, hNoO3, hT] at h; simpa using h)
                                              (fun hNoO4 => by
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    have h := hPost0.val
                                                    rw [hNoCross, hNoO1, hNoO2, hNoO3, hNoO4] at h
                                                    simpa using h)
                                          · intro _J3 hJ3
                                            dsimp only
                                            exact vkce_open_seg_check_wp hb0uI hb0vI hb1uI hb1vI
                                              ha0uI ha0vI hO3I
                                              (fun hT => by have h := hPost0.val; rw [hNoCross,
                                                hNoO1, hNoO2, hT] at h; simpa using h)
                                              (fun hF => hJ3 () m ⟨rfl, hF⟩)
                                        · intro _ _; sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hLt := (vkce_bv64_slt_iff hb1vI hb0vI).mp hc
                                                exact ⟨rfl, by dsimp [bminV]; rw [ite_eq_left hLt],
                                                  by dsimp [bmaxV]; rw [ite_eq_left hLt]⟩
                                            · ftactic =>
                                                have hGe : ¬ sb.v1 < sb.v0 := fun h => by
                                                  have hT := (vkce_bv64_slt_iff hb1vI hb0vI).mpr h;
                                                    rw [hT] at hc; cases hc
                                                exact ⟨rfl, by dsimp [bminV]; rw [ite_eq_right hGe],
                                                  by dsimp [bmaxV]; rw [ite_eq_right hGe]⟩
                                      · intro _ _; sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hLt := (vkce_bv64_slt_iff hb1uI hb0uI).mp hc
                                              exact ⟨rfl, by dsimp [bminU]; rw [ite_eq_left hLt],
                                                by dsimp [bmaxU]; rw [ite_eq_left hLt]⟩
                                          · ftactic =>
                                              have hGe : ¬ sb.u1 < sb.u0 := fun h => by
                                                have hT := (vkce_bv64_slt_iff hb1uI hb0uI).mpr h;
                                                  rw [hT] at hc; cases hc
                                              exact ⟨rfl, by dsimp [bminU]; rw [ite_eq_right hGe],
                                                by dsimp [bmaxU]; rw [ite_eq_right hGe]⟩
                                    · intro _J2 hJ2
                                      dsimp only
                                      exact vkce_open_seg_check_wp ha0uI ha0vI ha1uI ha1vI hb1uI
                                        hb1vI hO2I
                                        (fun hT => by
                                          have h := hPost0.val
                                          rw [hNoCross, hNoO1, hT] at h; simpa using h)
                                        (fun hF => hJ2 () m ⟨rfl, hF⟩)
                                  · intro _J1 hJ1
                                    dsimp only
                                    exact vkce_open_seg_check_wp ha0uI ha0vI ha1uI ha1vI hb0uI hb0vI
                                      hO1I
                                      (fun hT => by
                                        have h := hPost0.val; rw [hNoCross, hT] at h;
                                        simpa using h)
                                      (fun hF => hJ1 () m ⟨rfl, hF⟩)
                                · intro _ _; sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hLt := (vkce_bv64_slt_iff ha1vI ha0vI).mp hc
                                        exact ⟨rfl, by dsimp [aminV]; rw [ite_eq_left hLt],
                                          by dsimp [amaxV]; rw [ite_eq_left hLt]⟩
                                    · ftactic =>
                                        have hGe : ¬ sa.v1 < sa.v0 := fun h => by
                                          have hT := (vkce_bv64_slt_iff ha1vI ha0vI).mpr h;
                                            rw [hT] at hc; cases hc
                                        exact ⟨rfl, by dsimp [aminV]; rw [ite_eq_right hGe],
                                          by dsimp [amaxV]; rw [ite_eq_right hGe]⟩
                              · intro _ _; sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hLt := (vkce_bv64_slt_iff ha1uI ha0uI).mp hc
                                      exact ⟨rfl, by dsimp [aminU]; rw [ite_eq_left hLt],
                                        by dsimp [amaxU]; rw [ite_eq_left hLt]⟩
                                  · ftactic =>
                                      have hGe : ¬ sa.u1 < sa.u0 := fun h => by
                                        have hT := (vkce_bv64_slt_iff ha1uI ha0uI).mpr h;
                                          rw [hT] at hc; cases hc
                                      exact ⟨rfl, by dsimp [aminU]; rw [ite_eq_right hGe],
                                        by dsimp [amaxU]; rw [ite_eq_right hGe]⟩
                            · intro _Jc _hJc
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rename_i h1
                                    rw [vkce_bv64_ofInt_mul] at h1 hc
                                    have h0In : vkceInI64 0 := ⟨by decide, by decide⟩
                                    have h1' := (vkce_bv64_slt_iff hP12 h0In).mp h1
                                    have h2' := (vkce_bv64_slt_iff hP34 h0In).mp hc
                                    have h := hPost0.val
                                    simp only [h1', h2', decide_true, Bool.and_self,
                                      ↓reduceIte] at h
                                    exact h
                                · ftactic =>
                                    rw [vkce_bv64_ofInt_mul] at hc
                                    refine ⟨rfl, ?_⟩
                                    cases hB : (decide (o1 * o2 < 0) && decide (o3 * o4 < 0))
                                    · rfl
                                    · rw [Bool.and_eq_true, decide_eq_true_eq,
                                        decide_eq_true_eq] at hB
                                      have hT := (vkce_bv64_slt_iff hP34 ⟨by decide,
                                        by decide⟩).mpr hB.2
                                      change (BitVec.ofInt 64 (o3 * o4)).slt (0 : BitVec 64) =
                                        true at hT
                                      rw [hT] at hc; cases hc
                                · ftactic =>
                                    rw [vkce_bv64_ofInt_mul] at hc
                                    refine ⟨rfl, ?_⟩
                                    cases hB : (decide (o1 * o2 < 0) && decide (o3 * o4 < 0))
                                    · rfl
                                    · rw [Bool.and_eq_true, decide_eq_true_eq,
                                        decide_eq_true_eq] at hB
                                      have hT := (vkce_bv64_slt_iff hP12 ⟨by decide,
                                        by decide⟩).mpr hB.1
                                      change (BitVec.ofInt 64 (o1 * o2)).slt (0 : BitVec 64) =
                                        true at hT
                                      rw [hT] at hc; cases hc
          · intro _Jd2 _hJd2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hp : 0 < uPer.toInt := by
                    rw [← huPEq] at hc
                    exact (vkce_bv64_slt_iff ⟨by decide, by decide⟩ huPI).mp hc
                  apply wp_join_group (ts := [i64])
                    (P := fun (v, ()) ml => m = ml ∧
                      v = BitVec.ofInt 64 (vkceCanonU sa.u0 uPer.toInt))
                  · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                    apply wp_join_group (ts := [i64])
                      (P := fun (v, ()) ml => m = ml ∧
                        v = BitVec.ofInt 64 (vkceCanonU sa.u1 uPer.toInt))
                    · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                      apply wp_join_group (ts := [i64])
                        (P := fun (v, ()) ml => m = ml ∧
                          v = BitVec.ofInt 64 (vkceCanonU sb.u0 uPer.toInt))
                      · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                        apply wp_join_group (ts := [i64])
                          (P := fun (v, ()) ml => m = ml ∧
                            v = BitVec.ofInt 64 (vkceCanonU sb.u1 uPer.toInt))
                        · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                          have c1 := vkce_canonU_inI64 (p := uPer.toInt) ha0u
                          have c2 := vkce_canonU_inI64 (p := uPer.toInt) ha1u
                          have c3 := vkce_canonU_inI64 (p := uPer.toInt) hb0u
                          have c4 := vkce_canonU_inI64 (p := uPer.toInt) hb1u
                          have hDup2 : VkceHold (((vkceCanonU sa.u0 uPer.toInt == vkceCanonU sb.u0
                            uPer.toInt &&
                              sa.v0 == sb.v0 && vkceCanonU sa.u1 uPer.toInt == vkceCanonU sb.u1
                                uPer.toInt &&
                              sa.v1 == sb.v1) ||
                             (vkceCanonU sa.u0 uPer.toInt == vkceCanonU sb.u1 uPer.toInt &&
                              sa.v0 == sb.v1 && vkceCanonU sa.u1 uPer.toInt == vkceCanonU sb.u0
                                uPer.toInt &&
                              sa.v1 == sb.v0)) = true → Q (0#64, ()) m) := ⟨fun hD => by
                            have h := hHold.val
                            unfold vkceSegsNoncrossingB at h
                            simp only [hNoDup1, Bool.false_eq_true, ↓reduceIte] at h
                            simp only [decide_eq_true hp, ↓reduceIte, hD] at h
                            exact h⟩
                          apply wp_join_group (ts := [])
                            (P := fun () ml => m = ml ∧
                              ¬(vkceCanonU sa.u0 uPer.toInt = vkceCanonU sb.u0 uPer.toInt ∧
                                sa.v0 = sb.v0 ∧
                                  vkceCanonU sa.u1 uPer.toInt = vkceCanonU sb.u1 uPer.toInt ∧
                                sa.v1 = sb.v1))
                          · rintro _ ⟨⟩ _ ⟨rfl, hNotA⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i e1 e2 e3
                                  exact hDup2.val (vkce_dup_bool_true (Or.inr
                                    ⟨(vkce_bv64_ofInt_eq_iff c1 c4).mp e1,
                                      (vkce_bv64_ofInt_eq_iff ha0vI hb1vI).mp e2,
                                     (vkce_bv64_ofInt_eq_iff c2 c3).mp e3,
                                       (vkce_bv64_ofInt_eq_iff ha1vI hb0vI).mp hc⟩))
                              · ftactic =>
                                  refine ⟨rfl, ?_⟩; simp only [decide_eq_true hp, ↓reduceIte]
                                  exact vkce_dup_bool_false hNotA fun ⟨_, _, _, d⟩ =>
                                    hc ((vkce_bv64_ofInt_eq_iff ha1vI hb0vI).mpr d)
                              · ftactic =>
                                  refine ⟨rfl, ?_⟩; simp only [decide_eq_true hp, ↓reduceIte]
                                  exact vkce_dup_bool_false hNotA fun ⟨_, _, c, _⟩ =>
                                    hc ((vkce_bv64_ofInt_eq_iff c2 c3).mpr c)
                              · ftactic =>
                                  refine ⟨rfl, ?_⟩; simp only [decide_eq_true hp, ↓reduceIte]
                                  exact vkce_dup_bool_false hNotA fun ⟨_, b, _, _⟩ =>
                                    hc ((vkce_bv64_ofInt_eq_iff ha0vI hb1vI).mpr b)
                              · ftactic =>
                                  refine ⟨rfl, ?_⟩; simp only [decide_eq_true hp, ↓reduceIte]
                                  exact vkce_dup_bool_false hNotA fun ⟨a, _, _, _⟩ =>
                                    hc ((vkce_bv64_ofInt_eq_iff c1 c4).mpr a)
                          · intro _ _; sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i e1 e2 e3
                                  exact hDup2.val (vkce_dup_bool_true (Or.inl
                                    ⟨(vkce_bv64_ofInt_eq_iff c1 c3).mp e1,
                                      (vkce_bv64_ofInt_eq_iff ha0vI hb0vI).mp e2,
                                     (vkce_bv64_ofInt_eq_iff c2 c4).mp e3,
                                       (vkce_bv64_ofInt_eq_iff ha1vI hb1vI).mp hc⟩))
                              · ftactic => exact ⟨rfl, fun ⟨_, _, _, d⟩ =>
                                  hc ((vkce_bv64_ofInt_eq_iff ha1vI hb1vI).mpr d)⟩
                              · ftactic => exact ⟨rfl, fun ⟨_, _, c, _⟩ =>
                                  hc ((vkce_bv64_ofInt_eq_iff c2 c4).mpr c)⟩
                              · ftactic => exact ⟨rfl, fun ⟨_, b, _, _⟩ =>
                                  hc ((vkce_bv64_ofInt_eq_iff ha0vI hb0vI).mpr b)⟩
                              · ftactic => exact ⟨rfl, fun ⟨a, _, _, _⟩ =>
                                  hc ((vkce_bv64_ofInt_eq_iff c1 c3).mpr a)⟩
                        · intro _ _; sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rw [← huPEq] at hc
                                exact ⟨rfl, vkce_segs_canon_eq_step hp hb1uI huPI hc⟩
                            · ftactic => rw [← huPEq] at hc; exact ⟨rfl, vkce_segs_canon_ne_step hc⟩
                      · intro _ _; sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rw [← huPEq] at hc
                              exact ⟨rfl, vkce_segs_canon_eq_step hp hb0uI huPI hc⟩
                          · ftactic => rw [← huPEq] at hc; exact ⟨rfl, vkce_segs_canon_ne_step hc⟩
                    · intro _ _; sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rw [← huPEq] at hc
                            exact ⟨rfl, vkce_segs_canon_eq_step hp ha1uI huPI hc⟩
                        · ftactic => rw [← huPEq] at hc; exact ⟨rfl, vkce_segs_canon_ne_step hc⟩
                  · intro _ _; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rw [← huPEq] at hc
                          exact ⟨rfl, vkce_segs_canon_eq_step hp ha0uI huPI hc⟩
                      · ftactic => rw [← huPEq] at hc; exact ⟨rfl, vkce_segs_canon_ne_step hc⟩
              · ftactic =>
                  have hLe0 : ¬ 0 < uPer.toInt := fun h => by
                    rw [← huPEq] at hc
                    have hT := (vkce_bv64_slt_iff ⟨by decide, by decide⟩ huPI).mpr h
                    change (0 : BitVec 64).slt (BitVec.ofInt 64 uPer.toInt) = true at hT
                    rw [hT] at hc; cases hc
                  exact ⟨rfl, by rw [decide_eq_false hLe0]; rfl⟩
        · intro _Jd1 _hJd1
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i e1 e2 e3
                exact hDup1.val (vkce_dup_bool_true (Or.inr
                  ⟨(vkce_bv64_ofInt_eq_iff ha0uI hb1uI).mp e1,
                    (vkce_bv64_ofInt_eq_iff ha0vI hb1vI).mp e2,
                   (vkce_bv64_ofInt_eq_iff ha1uI hb0uI).mp e3,
                     (vkce_bv64_ofInt_eq_iff ha1vI hb0vI).mp hc⟩))
            · ftactic => exact ⟨rfl, vkce_dup_bool_false hNot1a fun ⟨_, _, _, d⟩ =>
                hc ((vkce_bv64_ofInt_eq_iff ha1vI hb0vI).mpr d)⟩
            · ftactic => exact ⟨rfl, vkce_dup_bool_false hNot1a fun ⟨_, _, c, _⟩ =>
                hc ((vkce_bv64_ofInt_eq_iff ha1uI hb0uI).mpr c)⟩
            · ftactic => exact ⟨rfl, vkce_dup_bool_false hNot1a fun ⟨_, b, _, _⟩ =>
                hc ((vkce_bv64_ofInt_eq_iff ha0vI hb1vI).mpr b)⟩
            · ftactic => exact ⟨rfl, vkce_dup_bool_false hNot1a fun ⟨a, _, _, _⟩ =>
                hc ((vkce_bv64_ofInt_eq_iff ha0uI hb1uI).mpr a)⟩
      · intro _Jd1a _hJd1a
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i e1 e2 e3
              exact hDup1.val (vkce_dup_bool_true (Or.inl
                ⟨(vkce_bv64_ofInt_eq_iff ha0uI hb0uI).mp e1,
                  (vkce_bv64_ofInt_eq_iff ha0vI hb0vI).mp e2,
                 (vkce_bv64_ofInt_eq_iff ha1uI hb1uI).mp e3,
                   (vkce_bv64_ofInt_eq_iff ha1vI hb1vI).mp hc⟩))
          · ftactic => exact ⟨rfl, fun ⟨_, _, _, d⟩ =>
              hc ((vkce_bv64_ofInt_eq_iff ha1vI hb1vI).mpr d)⟩
          · ftactic => exact ⟨rfl, fun ⟨_, _, c, _⟩ =>
              hc ((vkce_bv64_ofInt_eq_iff ha1uI hb1uI).mpr c)⟩
          · ftactic => exact ⟨rfl, fun ⟨_, b, _, _⟩ =>
              hc ((vkce_bv64_ofInt_eq_iff ha0vI hb0vI).mpr b)⟩
          · ftactic => exact ⟨rfl, fun ⟨a, _, _, _⟩ =>
              hc ((vkce_bv64_ofInt_eq_iff ha0uI hb0uI).mpr a)⟩

#assert_std3 vkce_segs_noncrossing_wp

end LeanQbe.T.Examples.BRep.Proofs
