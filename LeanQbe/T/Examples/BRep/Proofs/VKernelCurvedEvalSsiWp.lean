/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCoreWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCoreMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolConicWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCurveWp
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
# FrameCalc V2.10 Layer 2 Surface Validator & 5-Surface Residual WP Proofs (`13`–`14`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedEvalSsiWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for Fns `13`–`14`:
13. `vkce_check_surf_wp`
14. `vkce_surf_tol_ok_q_wp`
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

/-! ## 1. Function `13`: `brep_vkce_check_surf` WP Proof -/

private theorem vkce_check_surf_orth_of_bv {s : VkabSurfModel}
    (hscHi : s.frameScale ≤ 1024)
    (huxB : vkabInFrame s.ux) (huyB : vkabInFrame s.uy) (huzB : vkabInFrame s.uz)
    (hvxB : vkabInFrame s.vx) (hvyB : vkabInFrame s.vy) (hvzB : vkabInFrame s.vz)
    (hwxB : vkabInFrame s.wx) (hwyB : vkabInFrame s.wy) (hwzB : vkabInFrame s.wz)
    (huuE : BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.ux +
            BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.uy +
            BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.uz =
            BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale)
    (hvvE : BitVec.ofInt 64 s.vx * BitVec.ofInt 64 s.vx +
            BitVec.ofInt 64 s.vy * BitVec.ofInt 64 s.vy +
            BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.vz =
            BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale)
    (hwwE : BitVec.ofInt 64 s.wx * BitVec.ofInt 64 s.wx +
            BitVec.ofInt 64 s.wy * BitVec.ofInt 64 s.wy +
            BitVec.ofInt 64 s.wz * BitVec.ofInt 64 s.wz =
            BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale)
    (huvE : BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.vx +
            BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.vy +
            BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.vz = 0)
    (hvwE : BitVec.ofInt 64 s.vx * BitVec.ofInt 64 s.wx +
            BitVec.ofInt 64 s.vy * BitVec.ofInt 64 s.wy +
            BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.wz = 0)
    (hwuE : BitVec.ofInt 64 s.wx * BitVec.ofInt 64 s.ux +
            BitVec.ofInt 64 s.wy * BitVec.ofInt 64 s.uy +
            BitVec.ofInt 64 s.wz * BitVec.ofInt 64 s.uz = 0)
    (hdetE : (BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.vz -
              BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.vy) * BitVec.ofInt 64 s.wx +
             (BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.vx -
              BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.vz) * BitVec.ofInt 64 s.wy +
             (BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.vy -
              BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.vx) * BitVec.ofInt 64 s.wz =
             BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale *
               BitVec.ofNat 64 s.frameScale) :
    let sc : Int := (s.frameScale : Int)
    s.ux * s.ux + s.uy * s.uy + s.uz * s.uz = sc * sc ∧
    s.vx * s.vx + s.vy * s.vy + s.vz * s.vz = sc * sc ∧
    s.wx * s.wx + s.wy * s.wy + s.wz * s.wz = sc * sc ∧
    s.ux * s.vx + s.uy * s.vy + s.uz * s.vz = 0 ∧
    s.vx * s.wx + s.vy * s.wy + s.vz * s.wz = 0 ∧
    s.wx * s.ux + s.wy * s.uy + s.wz * s.uz = 0 ∧
    (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz = sc * sc * sc := by
  let scI : Int := (s.frameScale : Int)
  have hscEq : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 scI := rfl
  have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  have hIn64 : ∀ {v B : Int}, -B ≤ v ∧ v ≤ B → B ≤ 2 ^ 62 → vkceInI64 v := fun h hB => by
    constructor <;> omega
  have hscB : -1024 ≤ scI ∧ scI ≤ 1024 := by dsimp only [scI]; omega
  have hs2B := vkcb_surf_prod_bound hscB hscB
  have hs3B := vkcb_surf_prod_bound hs2B hscB
  have hdot : ∀ a1 a2 a3 b1 b2 b3 : Int,
      vkabInFrame a1 → vkabInFrame a2 → vkabInFrame a3 →
      vkabInFrame b1 → vkabInFrame b2 → vkabInFrame b3 →
      -(3 * 1048576) ≤ a1 * b1 + a2 * b2 + a3 * b3 ∧ a1 * b1 + a2 * b2 + a3 * b3 ≤ 3 * 1048576 := by
    intro a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3
    unfold vkabInFrame vkabFrameScaleMaxI at ha1 ha2 ha3 hb1 hb2 hb3
    have := vkcb_surf_prod_bound ha1 hb1; have := vkcb_surf_prod_bound ha2 hb2
    have := vkcb_surf_prod_bound ha3 hb3; omega
  have huuB := hdot _ _ _ _ _ _ huxB huyB huzB huxB huyB huzB
  have hvvB := hdot _ _ _ _ _ _ hvxB hvyB hvzB hvxB hvyB hvzB
  have hwwB := hdot _ _ _ _ _ _ hwxB hwyB hwzB hwxB hwyB hwzB
  have huvB := hdot _ _ _ _ _ _ huxB huyB huzB hvxB hvyB hvzB
  have hvwB := hdot _ _ _ _ _ _ hvxB hvyB hvzB hwxB hwyB hwzB
  have hwuB := hdot _ _ _ _ _ _ hwxB hwyB hwzB huxB huyB huzB
  have hdetB : -(6 * 1073741824) ≤
      (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz ∧
      (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz ≤ 6 * 1073741824 := by
    unfold vkabInFrame vkabFrameScaleMaxI at huxB huyB huzB hvxB hvyB hvzB hwxB hwyB hwzB
    have := vkcb_surf_prod_bound huyB hvzB; have := vkcb_surf_prod_bound huzB hvyB
    have := vkcb_surf_prod_bound huzB hvxB; have := vkcb_surf_prod_bound huxB hvzB
    have := vkcb_surf_prod_bound huxB hvyB; have := vkcb_surf_prod_bound huyB hvxB
    have := vkcb_surf_prod_bound (a := s.uy * s.vz - s.uz * s.vy) (A := 2 * 1048576) (by omega) hwxB
    have := vkcb_surf_prod_bound (a := s.uz * s.vx - s.ux * s.vz) (A := 2 * 1048576) (by omega) hwyB
    have := vkcb_surf_prod_bound (a := s.ux * s.vy - s.uy * s.vx) (A := 2 * 1048576) (by omega) hwzB
    omega
  rw [hscEq] at huuE hvvE hwwE hdetE
  rw [h0Eq] at huvE hvwE hwuE
  simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add] at huuE hvvE hwwE huvE hvwE hwuE
  simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add, vkce_bv64_ofInt_sub] at hdetE
  exact
    ⟨(vkce_bv64_ofInt_eq_iff (hIn64 huuB (by decide)) (hIn64 hs2B (by decide))).mp huuE,
     (vkce_bv64_ofInt_eq_iff (hIn64 hvvB (by decide)) (hIn64 hs2B (by decide))).mp hvvE,
     (vkce_bv64_ofInt_eq_iff (hIn64 hwwB (by decide)) (hIn64 hs2B (by decide))).mp hwwE,
     (vkce_bv64_ofInt_eq_iff (hIn64 huvB (by decide)) ⟨by decide, by decide⟩).mp huvE,
     (vkce_bv64_ofInt_eq_iff (hIn64 hvwB (by decide)) ⟨by decide, by decide⟩).mp hvwE,
     (vkce_bv64_ofInt_eq_iff (hIn64 hwuB (by decide)) ⟨by decide, by decide⟩).mp hwuE,
     (vkce_bv64_ofInt_eq_iff (hIn64 hdetB (by decide)) (hIn64 hs3B (by decide))).mp hdetE⟩

private theorem vkce_check_surf_radii_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {s : VkabSurfModel}
    (hkZ : (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)).toNat = s.kind)
    (hr1R : vkceInI64 s.r1) (hr2R : vkceInI64 s.r2)
    (hF3 : VkceHold (¬ VkabSurfValid s → Q (3#64, ()) m))
    (hCsOk : VkceHold (
      ((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1) →
      (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2) →
      (s.kind = vkabSurfTorus → 0 < s.r2 ∧ s.r2 < s.r1) →
      Q (1#64, ()) m)) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                          args := (Arg.var (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)),
                                   Arg.imm 4, ()) } fun p =>
              Expr.jnz (Arg.var p.1)
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                             args := (Arg.var (BitVec.ofInt 64 s.r2), Arg.imm 0, ()) } fun p1 =>
                 Expr.jnz (Arg.var p1.1) (Expr.ret (Arg.imm 3, ()))
                   (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sge i64 .bool rfl,
                                args := (Arg.var (BitVec.ofInt 64 s.r2),
                                         Arg.var (BitVec.ofInt 64 s.r1), ()) } fun p2 =>
                    Expr.jnz (Arg.var p2.1) (Expr.ret (Arg.imm 3, ()))
                      (Expr.ret (Arg.imm 1, ()))))
                (Expr.ret (Arg.imm 1, ()))) Blocks.nil)
            (fun Js2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                          args := (Arg.var (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)),
                                   Arg.imm 2, ()) } fun p =>
              Expr.jnz (Arg.var p.1)
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                             args := (Arg.var (BitVec.ofInt 64 s.r1), Arg.imm 0, ()) } fun p1 =>
                 Expr.jnz (Arg.var p1.1) (Expr.ret (Arg.imm 3, ()))
                   (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                                args := (Arg.var (BitVec.ofInt 64 s.r2), Arg.imm 0, ()) } fun p2 =>
                    Expr.jnz (Arg.var p2.1) (Expr.ret (Arg.imm 3, ()))
                      (Expr.jump Js2.1 ())))
                (Expr.jump Js2.1 ()))) Blocks.nil)
        (fun Js1 =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                          args := (Arg.var (BitVec.ofInt 64 s.r1), Arg.imm 0, ()) } fun p =>
              Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm 3, ()))
                (Expr.jump Js1.1 ())) Blocks.nil)
            (fun Jcs =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                          args := (Arg.var (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)),
                                   Arg.imm 1, ()) } fun p =>
              Expr.jnz (Arg.var p.1) (Expr.jump Jcs.1 ())
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                             args := (Arg.var (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)),
                                      Arg.imm 3, ()) } fun p2 =>
                 Expr.jnz (Arg.var p2.1) (Expr.jump Jcs.1 ())
                   (Expr.jump Js1.1 ()))))) m := by
  have hr1Le : (BitVec.ofInt 64 s.r1).sle (0 : BitVec 64) = true ↔ s.r1 ≤ 0 := by
    rw [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt hr1R]; rfl
  have hr2Le : (BitVec.ofInt 64 s.r2).sle (0 : BitVec 64) = true ↔ s.r2 ≤ 0 := by
    rw [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt hr2R]; rfl
  have hr2Ge : (BitVec.ofInt 64 s.r1).sle (BitVec.ofInt 64 s.r2) = true ↔ s.r1 ≤ s.r2 := by
    rw [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt hr1R, vkce_bv64_ofInt_toInt hr2R]
  have hKindVal : ∀ n : Nat, n < 2 ^ 64 →
      ((BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 n) ↔ s.kind = n) := by
    intro n hn
    exact ⟨fun h => by have := congrArg BitVec.toNat h; rw [hkZ,
      vkce_bv64_ofNat_toNat hn] at this; exact this,
           fun h => BitVec.eq_of_toNat_eq (by rw [hkZ, vkce_bv64_ofNat_toNat hn, h])⟩
  apply wp_join_group (ts := [])
    (P := fun () ml => m = ml ∧ ((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1))
  · rintro _J1 ⟨⟩ _ ⟨rfl, hCylSph⟩
    apply wp_join_group (ts := [])
      (P := fun () ml => m = ml ∧ (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2))
    · rintro _J2 ⟨⟩ _ ⟨rfl, hCone⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i hkt
            have hTor : s.kind = vkabSurfTorus := (hKindVal 4 (by decide)).mp hkt
            exact hF3.val fun h => by
              have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hTor).1
              have := hr2Le.mp hc; omega
        · ftactic =>
            rename_i hkt _
            have hTor : s.kind = vkabSurfTorus := (hKindVal 4 (by decide)).mp hkt
            exact hF3.val fun h => by
              have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hTor).2
              have := hr2Ge.mp hc; omega
        · ftactic =>
            rename_i hkt h2f
            have hTor : s.kind = vkabSurfTorus := (hKindVal 4 (by decide)).mp hkt
            have h2p : 0 < s.r2 := by have := mt hr2Le.mpr (by rw [h2f]; decide); omega
            have hlt : s.r2 < s.r1 := by have := mt hr2Ge.mpr (by rw [hc]; decide); omega
            exact hCsOk.val hCylSph hCone (fun _ => ⟨h2p, hlt⟩)
        · ftactic =>
            have hNt : s.kind ≠ vkabSurfTorus := fun h => hc ((hKindVal 4 (by decide)).mpr h)
            exact hCsOk.val hCylSph hCone (fun h => absurd h hNt)
    · intro _J2 _hJ2
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i hkc
            have hCo : s.kind = vkabSurfCone := (hKindVal 2 (by decide)).mp hkc
            exact hF3.val fun h => by
              have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hCo).1
              have := hr1Le.mp hc; omega
        · ftactic =>
            rename_i hkc _
            have hCo : s.kind = vkabSurfCone := (hKindVal 2 (by decide)).mp hkc
            exact hF3.val fun h => by
              have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hCo).2
              have := hr2Le.mp hc; omega
        · ftactic =>
            rename_i hkc h1f
            have h1p : 0 < s.r1 := by have := mt hr1Le.mpr (by rw [h1f]; decide); omega
            have h2p : 0 < s.r2 := by have := mt hr2Le.mpr (by rw [hc]; decide); omega
            exact ⟨rfl, fun _ => ⟨h1p, h2p⟩⟩
        · ftactic =>
            have hNc : s.kind ≠ vkabSurfCone := fun h => hc ((hKindVal 2 (by decide)).mpr h)
            exact ⟨rfl, fun h => absurd h hNc⟩
  · intro _J1 _hJ1
    apply wp_join_group (ts := [])
      (P := fun () ml => m = ml ∧ (s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere))
    · rintro _Jcs ⟨⟩ _ ⟨rfl, hcs⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hF3.val fun h => by
              have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcs
              have := hr1Le.mp hc; omega
        · ftactic =>
            have h1p : 0 < s.r1 := by have := mt hr1Le.mpr (by rw [hc]; decide); omega
            exact ⟨rfl, fun _ => h1p⟩
    · intro _Jcs _hJcs
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, Or.inl ((hKindVal 1 (by decide)).mp hc)⟩
        · ftactic => exact ⟨rfl, Or.inr ((hKindVal 3 (by decide)).mp hc)⟩
        · ftactic =>
            rename_i hne1
            exact ⟨rfl, fun h => h.elim
              (fun h1 => absurd ((hKindVal 1 (by decide)).mpr h1) hne1)
              (fun h3 => absurd ((hKindVal 3 (by decide)).mpr h3) hc)⟩

/-- 13. `brep_vkce_check_surf`: fail-closed validator for 128-byte `BrepVkabSurf`. -/
public theorem vkce_check_surf_wp (Γ : Env) :
    ∀ xs m Q X, vkceCheckSurfSpec xs m Q X → Func.wp Γ brep_vkce_check_surf.body xs m Q X := by
  dsimp [brep_vkce_check_surf, vkceCheckSurfSpec]
  rintro ⟨sPtr, ⟨⟩⟩ m Q X hPre
  by_cases h0 : sPtr = 0#64
  · subst h0; simp only [↓reduceIte] at hPre
    unfold Func.wp brep_vkce_check_surf_body; sym => fsteps_nogrp
  · simp only [h0, ↓reduceIte] at hPre
    obtain ⟨s, hS, hQ⟩ := hPre
    have hHold : VkceHold (∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkceErrDegenerate) →
        (rc = 1#64 ↔ VkabSurfValid s) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF3 : VkceHold (¬ VkabSurfValid s → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 (Or.inr rfl)
        (vkcb_fail_iff (k := 3) (by decide) (by decide) hN)⟩
    rcases hS with ⟨⟨hid32, hk32, hsc64, hcxR, hcyR, hczR, huxR, huyR, huzR,
        hvxR, hvyR, hvzR, hwxR, hwyR, hwzR, hr1R, hr2R⟩,
      _lid, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
    have hkZ := vkce_bv32_zext64_toNat s.kind hk32
    have hscN := vkce_bv64_ofNat_toNat hsc64
    unfold Func.wp brep_vkce_check_surf_body
    sym =>
      fsteps_nogrp
      ftactic =>
        sym =>
          fsteps_nogrp; ftactic => apply vkce_wp_load32 lk
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lsc
          fsteps_nogrp
          · ftactic =>
              exact hF3.val fun h => by have := h.2.1; unfold vkabSurfTorus at this; omega
          · ftactic =>
              exact hF3.val fun h => by
                have hsc0 : s.frameScale = 0 := by
                  have := congrArg BitVec.toNat hc; rw [hscN] at this; exact this
                have := h.2.2.1; omega
          · ftactic =>
              exact hF3.val fun h => by
                have h1024 : (1024 : BitVec 64).toNat = 1024 := rfl
                rw [h1024] at hc
                have := h.2.2.2.1; unfold vkabFrameScaleMax at this; omega
          · ftactic =>
              rename_i _ hkOk hscNe0
              have h1024 : (1024 : BitVec 64).toNat = 1024 := rfl
              rw [h1024] at hc
              have hkLe : s.kind ≤ vkabSurfTorus := by unfold vkabSurfTorus; omega
              have hscLo : 1 ≤ s.frameScale := by
                have hsc0 : s.frameScale ≠ 0 := fun hz => hscNe0 (by rw [hz]; rfl)
                omega
              have hscHi : s.frameScale ≤ vkabFrameScaleMax := by
                unfold vkabFrameScaleMax; omega
              clear lk lsc hscN hkOk hscNe0 hc h1024
              sym =>
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lcx
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lcy
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lcz
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lux
                fsteps_nogrp; ftactic => apply vkce_wp_load64 luy
                fsteps_nogrp; ftactic => apply vkce_wp_load64 luz
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lvx
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lvy
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lvz
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lwx
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lwy
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lwz
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lr1
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lr2
                fsteps_nogrp
                · ftactic => exact hF3.val fun h =>
                    vkce_bv64_shift_fail hcxR (B := 16384) (by decide) hc h.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkce_bv64_shift_fail hcyR (B := 16384) (by decide) hc h.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkce_bv64_shift_fail hczR (B := 16384) (by decide) hc h.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkce_bv64_shift_fail huxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkce_bv64_shift_fail huyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkce_bv64_shift_fail huzR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkce_bv64_shift_fail hvxR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.1
                · ftactic => exact hF3.val fun h =>
                    vkce_bv64_shift_fail hvyR (B := 1024) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkce_bv64_shift_fail hvzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkce_bv64_shift_fail hwxR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkce_bv64_shift_fail hwyR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkce_bv64_shift_fail hwzR (B := 1024) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkce_bv64_shift_fail hr1R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    exact hF3.val fun h =>
                      vkce_bv64_shift_fail hr2R (B := 16384) (by decide) hc
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc; simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc; simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc; simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc; simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc; simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
                    rw [h0Eq] at hc; simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    have hscEq : BitVec.ofNat 64 s.frameScale =
                      BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    rw [hscEq] at hc
                    simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add,
                      vkce_bv64_ofInt_sub] at hc
                    exact hF3.val fun h =>
                      hc (congrArg (BitVec.ofInt 64)
                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                · ftactic =>
                    rename_i hcxO hcyO hczO huxO huyO huzO hvxO hvyO hvzO hwxO hwyO hwzO
                      hr1O hr2O huuE hvvE hwwE huvE hvwE hwuE
                    have hcxB : vkabInCoord s.cx :=
                      vkce_bv64_shift_ok hcxR (B := 16384) (by decide) hcxO
                    have hcyB : vkabInCoord s.cy :=
                      vkce_bv64_shift_ok hcyR (B := 16384) (by decide) hcyO
                    have hczB : vkabInCoord s.cz :=
                      vkce_bv64_shift_ok hczR (B := 16384) (by decide) hczO
                    have huxB : vkabInFrame s.ux :=
                      vkce_bv64_shift_ok huxR (B := 1024) (by decide) huxO
                    have huyB : vkabInFrame s.uy :=
                      vkce_bv64_shift_ok huyR (B := 1024) (by decide) huyO
                    have huzB : vkabInFrame s.uz :=
                      vkce_bv64_shift_ok huzR (B := 1024) (by decide) huzO
                    have hvxB : vkabInFrame s.vx :=
                      vkce_bv64_shift_ok hvxR (B := 1024) (by decide) hvxO
                    have hvyB : vkabInFrame s.vy :=
                      vkce_bv64_shift_ok hvyR (B := 1024) (by decide) hvyO
                    have hvzB : vkabInFrame s.vz :=
                      vkce_bv64_shift_ok hvzR (B := 1024) (by decide) hvzO
                    have hwxB : vkabInFrame s.wx :=
                      vkce_bv64_shift_ok hwxR (B := 1024) (by decide) hwxO
                    have hwyB : vkabInFrame s.wy :=
                      vkce_bv64_shift_ok hwyR (B := 1024) (by decide) hwyO
                    have hwzB : vkabInFrame s.wz :=
                      vkce_bv64_shift_ok hwzR (B := 1024) (by decide) hwzO
                    have hr1B : vkabInCoord s.r1 :=
                      vkce_bv64_shift_ok hr1R (B := 16384) (by decide) hr1O
                    have hr2B : vkabInCoord s.r2 :=
                      vkce_bv64_shift_ok hr2R (B := 16384) (by decide) hr2O
                    have hOrth :=
                      vkce_check_surf_orth_of_bv hscHi huxB huyB huzB hvxB hvyB hvzB
                        hwxB hwyB hwzB huuE hvvE hwwE huvE hvwE hwuE hc
                    have hCsOk : VkceHold (
                        ((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1) →
                        (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2) →
                        (s.kind = vkabSurfTorus → 0 < s.r2 ∧ s.r2 < s.r1) →
                        Q (1#64, ()) m) :=
                      ⟨fun h1 h2 h3 => hHold.val 1#64 (Or.inl rfl)
                        ⟨fun _ => ⟨hid32, hkLe, hscLo, hscHi, hcxB, hcyB, hczB,
                          huxB, huyB, huzB, hvxB, hvyB, hvzB, hwxB, hwyB, hwzB, hr1B, hr2B,
                          hOrth.1, hOrth.2.1, hOrth.2.2.1, hOrth.2.2.2.1,
                          hOrth.2.2.2.2.1, hOrth.2.2.2.2.2.1, hOrth.2.2.2.2.2.2, h1, h2, h3⟩,
                         fun _ => rfl⟩⟩
                    exact vkce_check_surf_radii_wp hkZ hr1R hr2R hF3 hCsOk

#assert_std3 vkce_check_surf_wp

/-! ## 2. Function `14`: `brep_vkce_surf_tol_ok_q` WP Proof -/

private theorem vkce_wp_passthru5 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J P : Cont [i64, i64, i64, i64, i64]}
    {body : Tup Cont [[i64, i64, i64, i64, i64]] → Expr Val Cont rs}
    (hJ : ∀ xs ml, P xs ml → J xs ml)
    (hB : ∀ J2 : Cont [i64, i64, i64, i64, i64], (∀ xs ml, P xs ml → J2 xs ml) →
      wp Γ Q X (body (J2, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64, i64, i64]])
      (fun _ => Blocks.cons (fun p =>
        Expr.jump J (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1,
          Arg.var p.2.2.2.2.1, ())) Blocks.nil)
      body) m :=
  wp_join_group P (fun _ xs ml hP => hJ xs ml hP) hB

private theorem vkce_wp_ld64_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base off v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (base + off) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.add i64) (.var base, .imm off, ())) fun p =>
       .load i64 (.var p.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨v, h, hk⟩

private theorem vkce_curve_jnz_eq_zext {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {x : BitVec 64} {imm : BitVec 32} {t e : Expr Val Cont rs}
    (hT : x = BitVec.setWidth 64 imm → wp Γ Q X t m)
    (hF : x ≠ BitVec.setWidth 64 imm → wp Γ Q X e m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.zext 32 64) (.imm imm, ())) fun z =>
       .let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var x, .var z.1, ())) fun p =>
       .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun h => hT (of_decide_eq_true h), fun h => hF (of_decide_eq_false h)⟩

private theorem vkce_kind_torus_of_ne {k : Nat} (hkLe : k ≤ vkabSurfTorus)
    (hkZ : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k)
    (h0 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 0#64)
    (h1 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 1#64)
    (h2 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 2#64)
    (h3 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 3#64) : k = vkabSurfTorus := by
  unfold vkabSurfTorus at hkLe ⊢
  have hne : ∀ n : Nat, BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ BitVec.ofNat 64 n →
      n < 2 ^ 64 → k ≠ n := fun n hn hlt heq =>
    hn (BitVec.eq_of_toNat_eq (by rw [hkZ, vkce_bv64_ofNat_toNat hlt, heq]))
  have := hne 0 h0 (by decide); have := hne 1 h1 (by decide)
  have := hne 2 h2 (by decide); have := hne 3 h3 (by decide)
  omega

private theorem vkce_surf_i64_bounds {s : VkabSurfModel} {px py pz : Int} {q : Nat}
    (hV : VkcbSurfEvalQValid s px py pz q) :
    let qi : Int := (q : Int)
    let dx := px - qi * s.cx; let dy := py - qi * s.cy; let dz := pz - qi * s.cz
    let lx := dx * s.ux + dy * s.uy + dz * s.uz
    let ly := dx * s.vx + dy * s.vy + dz * s.vz
    let lz := dx * s.wx + dy * s.wy + dz * s.wz
    let qsr1 := qi * (s.frameScale : Int) * s.r1
    let qsr2 := qi * (s.frameScale : Int) * s.r2
    vkceInI64 lz ∧ vkceInI64 (lx * lx + ly * ly) ∧ vkceInI64 (lz * lz) ∧
    vkceInI64 (lx * lx + ly * ly + lz * lz) ∧
    vkceInI64 (lx * lx + ly * ly + lz * lz + qsr1 * qsr1 - qsr2 * qsr2) ∧
    vkceInI64 qsr1 ∧ vkceInI64 (4 * (qsr1 * qsr1)) ∧
    vkceInI64 (s.r1 * s.r1) ∧ vkceInI64 (s.r2 * s.r2) := by
  have hB := vkcb_surf_local_q_bounds hV
  dsimp only [vkcbSurfLocalQ] at hB
  rcases hB with ⟨_, _, _, _, _, hLz, _, hQsr1, hQsr2, hRho2, hLz2, hD2, hQv, _, _⟩
  have hR1B := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR2B := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_2 := vkcb_surf_prod_bound hR1B hR1B
  have hR2_2 := vkcb_surf_prod_bound hR2B hR2B
  have hQsr1_2 := vkcb_surf_prod_bound hQsr1 hQsr1
  unfold vkabCoordBound at hR1_2 hR2_2
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem vkce_surf_tol_abs_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hUmul : Γ.Has "brep_vkce_umul64_hi" vkceUmul64HiSpec)
    (hMulHi : Γ.Has "brep_vkce_mul128_hi" vkceMul128HiSpec)
    {s : VkabSurfModel} {pt : VkceSsiSampleModel} {tolNumBv tolDenBv aBv bBv cBv dBv : BitVec 64}
    (hq1 : 1 ≤ pt.q) (hqMax : pt.q ≤ vkcbCurveMaxQ) (hqsLe : pt.q * s.frameScale ≤ vkcbMaxQS)
    (hpxB : vkcbInScaledQ pt.q pt.xQ) (hpyB : vkcbInScaledQ pt.q pt.yQ)
    (hpzB : vkcbInScaledQ pt.q pt.zQ)
    (hTolN : tolNumBv.toNat ≤ 1048576) (hTolD1 : 1 ≤ tolDenBv.toNat)
    (hTolDM : tolDenBv.toNat ≤ 1048576)
    (hRawLo : -(2 ^ 127 : Int) ≤ vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q)
    (hRawHi : vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q < 2 ^ 127)
    (hProdEq : aBv.toInt * bBv.toInt - cBv.toInt * dBv.toInt =
      vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q)
    (hHold : VkceHold (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 0#64) →
      (rc = 1#64 ↔ VkcbSurfTolOkQ s (vkceSampleToVkcb pt) tolNumBv.toNat tolDenBv.toNat) →
      Q (rc, ()) m))
    (hF0 : VkceHold (¬ VkcbSurfTolOkQ s (vkceSampleToVkcb pt) tolNumBv.toNat tolDenBv.toNat →
      Q (0#64, ()) m)) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var aBv, Arg.var bBv, ()) } fun p1 =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_mul128_hi"
         (Arg.var aBv, Arg.var bBv, ()) fun r1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var cBv, Arg.var dBv, ()) } fun p2 =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_mul128_hi"
         (Arg.var cBv, Arg.var dBv, ()) fun r2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                   args := (Arg.var p1.1, Arg.var p2.1, ()) } fun plo =>
       Expr.group (sig := [[i64]])
         (fun _ => Blocks.cons (fun brw =>
           Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var r1.1, Arg.var r2.1, ()) } fun hsub =>
           Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var hsub.1, Arg.var brw.1, ()) } fun phi =>
           Expr.group (sig := [[i64, i64]])
             (fun _ => Blocks.cons (fun ab =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var tolNumBv,
                                    Arg.var (BitVec.ofNat 64 (vkcbQScale s.kind pt.q)), ()) }
                                    fun prhs =>
               Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl,
                           args := (Arg.var ab.2.1, Arg.imm 0, ()) } fun c1 =>
               Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 0, ()))
                 (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                              args := (Arg.var ab.1, Arg.var prhs.1, ()) } fun c2 =>
                  Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 0, ()))
                    (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_umul64_hi"
                       (Arg.var ab.1, Arg.var tolDenBv, ()) fun rum =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl,
                                 args := (Arg.var rum.1, Arg.imm 0, ()) } fun c3 =>
                     Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 0, ()))
                       (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var ab.1, Arg.var tolDenBv, ()) } fun pm =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                                    args := (Arg.var pm.1, Arg.var prhs.1, ()) } fun c4 =>
                        Expr.jnz (Arg.var c4.1) (Expr.ret (Arg.imm 0, ()))
                          (Expr.ret (Arg.imm 1, ())))))) Blocks.nil)
             (fun Ja =>
               Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                           args := (Arg.var phi.1, Arg.imm 0, ()) } fun cs =>
               Expr.jnz (Arg.var cs.1)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                              args := (Arg.imm 0, Arg.var plo.1, ()) } fun nlo =>
                  Expr.group (sig := [[i64]])
                    (fun _ => Blocks.cons (fun cn =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                  args := (Arg.imm 0, Arg.var phi.1, ()) } fun nhi1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                  args := (Arg.var nhi1.1, Arg.var cn.1, ()) } fun nhi2 =>
                      Expr.jump Ja.1 (Arg.var nlo.1, Arg.var nhi2.1, ())) Blocks.nil)
                    (fun Jc =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl,
                                  args := (Arg.var plo.1, Arg.imm 0, ()) } fun cnz =>
                      Expr.jnz (Arg.var cnz.1) (Expr.jump Jc.1 (Arg.imm 1, ()))
                        (Expr.jump Jc.1 (Arg.imm 0, ()))))
                 (Expr.jump Ja.1 (Arg.var plo.1, Arg.var phi.1, ())))) Blocks.nil)
         (fun Jb =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                       args := (Arg.var p1.1, Arg.var p2.1, ()) } fun cb =>
           Expr.jnz (Arg.var cb.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
             (Expr.jump Jb.1 (Arg.imm 0, ())))) m := by
  let raw := vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q
  have hSubEx := vkcb_sub_mul128_exact aBv bBv cBv dBv
    (by rw [hProdEq]; exact hRawLo) (by rw [hProdEq]; exact hRawHi)
  rw [hProdEq] at hSubEx
  have hqScLe : vkcbQScale s.kind pt.q ≤ 256 * 256 * 256 * 256 := by
    change pt.q ≤ 256 at hqMax
    have h2 : pt.q * pt.q ≤ 256 * 256 := Nat.mul_le_mul hqMax hqMax
    have h4 : (pt.q * pt.q) * (pt.q * pt.q) ≤ (256 * 256) * (256 * 256) := Nat.mul_le_mul h2 h2
    unfold vkcbQScale; split
    · omega
    · split <;> omega
  have hRhsLt : tolNumBv.toNat * vkcbQScale s.kind pt.q < 2 ^ 64 := by
    have := Nat.mul_le_mul hTolN hqScLe; omega
  have hAbsIff := vkcb_abs_i128_le_rhs_iff raw tolDenBv.toNat
    (tolNumBv.toNat * vkcbQScale s.kind pt.q) hRawLo hRawHi hTolD1 (by omega) hRhsLt
  have hRhsN : (tolNumBv.toNat * (vkcbQScale s.kind pt.q % 2 ^ 64)) % 2 ^ 64 =
      tolNumBv.toNat * vkcbQScale s.kind pt.q := by
    rw [Nat.mod_eq_of_lt (by omega : vkcbQScale s.kind pt.q < 2 ^ 64), Nat.mod_eq_of_lt hRhsLt]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMulHi
      dsimp only [vals, Arg.val, vkceMul128HiSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMulHi
          dsimp only [vals, Arg.val, vkceMul128HiSpec]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_join_group (ts := [i64])
                (P := fun (brw, ()) ml1 =>
                  ml1 = m ∧ brw = if aBv * bBv < cBv * dBv then 1#64 else 0#64)
              · rintro _Jb ⟨brw, ⟨⟩⟩ m ⟨rfl, rfl⟩
                let r128 := vkabI128OfInt raw
                let aloE : BitVec 64 :=
                  if (BitVec.ofInt 64 r128.hi).slt 0#64
                  then 0#64 - BitVec.ofNat 64 r128.lo else BitVec.ofNat 64 r128.lo
                let ahiE : BitVec 64 :=
                  if (BitVec.ofInt 64 r128.hi).slt 0#64
                  then (0#64 - BitVec.ofInt 64 r128.hi) -
                    (if BitVec.ofNat 64 r128.lo ≠ 0#64 then 1#64 else 0#64)
                  else BitVec.ofInt 64 r128.hi
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_join_group (ts := [i64, i64])
                      (P := fun (aloBv, ahiBv, ()) ml2 => ml2 = m ∧ aloBv = aloE ∧ ahiBv = ahiE)
                    · rintro _Ja ⟨aloBv, ahiBv, ⟨⟩⟩ m ⟨rfl, rfl, rfl⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hF0.val fun hOk => by
                              have ⟨h1, _, _, _⟩ := hAbsIff.mpr hOk.2.2.2.2.2.2; exact hc h1
                        · ftactic =>
                            exact hF0.val fun hOk => by
                              have ⟨_, h2, _, _⟩ := hAbsIff.mpr hOk.2.2.2.2.2.2
                              dsimp only [aloE, r128] at hc; rw [hRhsN] at hc; omega
                        · ftactic =>
                            rename_i hAhi0
                            have hAloLe := hc; rw [hRhsN] at hAloLe
                            apply wp_call_of_spec; apply hUmul
                            dsimp only [vals, Arg.val, vkceUmul64HiSpec]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hF0.val fun hOk => by
                                    have ⟨_, _, h3, _⟩ := hAbsIff.mpr hOk.2.2.2.2.2.2
                                    exact hc (by
                                      change BitVec.ofNat 64
                                        (vkcbUmul64Hi aloE.toNat tolDenBv.toNat) = 0
                                      rw [h3]; rfl)
                              · ftactic =>
                                  exact hF0.val fun hOk => by
                                    have ⟨_, _, _, h4⟩ := hAbsIff.mpr hOk.2.2.2.2.2.2
                                    have hEqD : BitVec.ofNat 64 tolDenBv.toNat = tolDenBv :=
                                      BitVec.eq_of_toNat_eq (by simp)
                                    rw [hEqD, BitVec.toNat_mul] at h4
                                    dsimp only [aloE, r128] at hc; rw [hRhsN] at hc; omega
                              · ftactic =>
                                  rename_i hUm0
                                  rw [hRhsN] at hc
                                  have hUm0N : vkcbUmul64Hi aloE.toNat tolDenBv.toNat = 0 := by
                                    have hLt : vkcbUmul64Hi aloE.toNat tolDenBv.toNat < 2 ^ 64 := by
                                      unfold vkcbUmul64Hi
                                      have := Nat.mul_lt_mul'' aloE.isLt tolDenBv.isLt; omega
                                    have := congrArg BitVec.toNat hUm0
                                    change (BitVec.ofNat 64
                                      (vkcbUmul64Hi aloE.toNat tolDenBv.toNat)).toNat = 0 at this
                                    rwa [vkce_bv64_ofNat_toNat hLt] at this
                                  have hMulLe : (aloE * BitVec.ofNat 64 tolDenBv.toNat).toNat ≤
                                      tolNumBv.toNat * vkcbQScale s.kind pt.q := by
                                    have hEqD : BitVec.ofNat 64 tolDenBv.toNat = tolDenBv :=
                                      BitVec.eq_of_toNat_eq (by simp)
                                    rw [hEqD, BitVec.toNat_mul]; omega
                                  have hAloLe' :
                                    (if (BitVec.ofInt 64 (vkabI128OfInt raw).hi).slt 0#64 = true
                                      then 0#64 - BitVec.ofNat 64 (vkabI128OfInt raw).lo
                                      else BitVec.ofNat 64 (vkabI128OfInt raw).lo).toNat ≤
                                      tolNumBv.toNat * vkcbQScale s.kind pt.q := by
                                    dsimp only [aloE, r128] at hAloLe; omega
                                  have hOk : VkcbSurfTolOkQ s (vkceSampleToVkcb pt)
                                      tolNumBv.toNat tolDenBv.toNat :=
                                    ⟨hq1, hqMax, hqsLe, hpxB, hpyB, hpzB,
                                     hAbsIff.mp ⟨hAhi0, hAloLe', hUm0N, hMulLe⟩⟩
                                  exact hHold.val 1#64 (Or.inl rfl) ⟨fun _ => hOk, fun _ => rfl⟩
                    · intro _Ja _hJa
                      have hSub1 : aBv * bBv - cBv * dBv = BitVec.ofNat 64 (vkabI128OfInt raw).lo :=
                        hSubEx.1
                      have hSub2 : BitVec.ofInt 64 (vkceMul128Hi aBv.toInt bBv.toInt) -
                          BitVec.ofInt 64 (vkceMul128Hi cBv.toInt dBv.toInt) -
                          (if aBv * bBv < cBv * dBv then 1#64 else 0#64) =
                          BitVec.ofInt 64 (vkabI128OfInt raw).hi := hSubEx.2.1
                      rw [hSub1, hSub2]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hSlt : (BitVec.ofInt 64 r128.hi).slt 0#64 = true := hc
                            apply wp_join_group (ts := [i64])
                              (P := fun (cn, ()) ml2 =>
                                ml2 = m ∧
                                  cn = if BitVec.ofNat 64 r128.lo ≠ 0#64 then 1#64 else 0#64)
                            · rintro _Jc ⟨cn, ⟨⟩⟩ m ⟨rfl, rfl⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ⟨rfl, ?_, ?_⟩
                                  · dsimp [aloE]; simp only [hSlt, ↓reduceIte]; rfl
                                  · dsimp [ahiE]; simp only [hSlt, ↓reduceIte]; rfl
                            · intro _Jc _hJc
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine ⟨rfl, ?_⟩
                                    dsimp only [r128]; split
                                    · rfl
                                    · rename_i h0; exact absurd hc h0
                                · ftactic =>
                                    refine ⟨rfl, ?_⟩
                                    dsimp only [r128]; split
                                    · rename_i hne; exact absurd hc hne
                                    · rfl
                        · ftactic =>
                            have hSlt : (BitVec.ofInt 64 r128.hi).slt 0#64 = false := hc
                            refine ⟨rfl, ?_, ?_⟩
                            · dsimp [aloE]; simp only [hSlt, Bool.false_eq_true, ↓reduceIte]; rfl
                            · dsimp [ahiE]; simp only [hSlt, Bool.false_eq_true, ↓reduceIte]; rfl
              · intro _Jb _hJb
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hlt : aBv * bBv < cBv * dBv := by
                        rw [BitVec.lt_def, BitVec.toNat_mul, BitVec.toNat_mul]; exact hc
                      exact ⟨rfl, by simp [hlt]⟩
                  · ftactic =>
                      have hnl : ¬ aBv * bBv < cBv * dBv := fun h =>
                        hc (by
                          rw [← BitVec.toNat_mul, ← BitVec.toNat_mul]
                          exact BitVec.lt_def.mp h)
                      exact ⟨rfl, by simp [hnl]⟩

/-- 14. `brep_vkce_surf_tol_ok_q`: exact 128-bit 5-surface implicit residual check. -/
public theorem vkce_surf_tol_ok_q_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vkce_umul64_hi" vkceUmul64HiSpec)
    (hMulHi : Γ.Has "brep_vkce_mul128_hi" vkceMul128HiSpec) :
    ∀ xs m Q X, vkceSurfTolOkQSpec xs m Q X →
      Func.wp Γ brep_vkce_surf_tol_ok_q.body xs m Q X := by
  dsimp [brep_vkce_surf_tol_ok_q, vkceSurfTolOkQSpec]
  rintro ⟨sPtr, ptPtr, tolNumBv, tolDenBv, ⟨⟩⟩ m Q X
    ⟨s, pt, hSRo, hPtRo, hSV, hTolN, hTolD1, hTolDM, hQ⟩
  dsimp only at hTolN hTolD1 hTolDM hQ
  change tolNumBv.toNat ≤ 1048576 at hTolN
  change tolDenBv.toNat ≤ 1048576 at hTolDM
  let ptCb : VkcbCurveSampleModel := vkceSampleToVkcb pt
  have hHold : VkceHold (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 0#64) →
      (rc = 1#64 ↔ VkcbSurfTolOkQ s ptCb tolNumBv.toNat tolDenBv.toNat) → Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  have hF0 : VkceHold (¬ VkcbSurfTolOkQ s ptCb tolNumBv.toNat tolDenBv.toNat → Q (0#64, ()) m) :=
    ⟨fun hN => hHold.val 0#64 (Or.inr rfl)
      (vkcb_fail_iff (k := 0) (by decide) (by decide) hN)⟩
  rcases hSRo with ⟨⟨_, hk32, hsc64, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    _, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
  rcases hPtRo with ⟨hpxR, hpyR, hpzR, hq64, _, _, _, _, lpx, lpy, lpz, lq, _, _, _, _⟩
  have hkZ := vkce_bv32_zext64_toNat s.kind hk32
  have hqN := vkce_bv64_ofNat_toNat hq64
  have h256 : (256 : BitVec 64).toNat = 256 := rfl
  have h8192 : (8192 : BitVec 64).toNat = 8192 := rfl
  unfold Func.wp brep_vkce_surf_tol_ok_q_body
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lq
    fsteps_nogrp
    · ftactic =>
        exact hF0.val fun h => by
          have hq0 : pt.q = 0 := by have := congrArg BitVec.toNat hc; rwa [hqN] at this
          have := h.1; dsimp [ptCb, vkceSampleToVkcb] at this; omega
    · ftactic =>
        exact hF0.val fun h => by
          rw [h256, Nat.mod_eq_of_lt hq64] at hc
          have := h.2.1; unfold vkcbCurveMaxQ at this
          dsimp [ptCb, vkceSampleToVkcb] at this; omega
    · ftactic =>
        rename_i hqNe0
        rw [h256, Nat.mod_eq_of_lt hq64] at hc
        have hq1 : 1 ≤ pt.q := by
          have hq0 : pt.q ≠ 0 := fun hz => hqNe0 (by rw [hz]; rfl)
          omega
        have hqMax : pt.q ≤ vkcbCurveMaxQ := by unfold vkcbCurveMaxQ; omega
        have hscHi : s.frameScale ≤ 1024 := hSV.2.2.2.1
        sym =>
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lsc
          fsteps_nogrp
          · ftactic =>
              exact hF0.val fun h => by
                have := h.2.2.1; unfold vkcbMaxQS at this
                dsimp [ptCb, vkceSampleToVkcb] at this
                have hqs64 : pt.q * s.frameScale < 2 ^ 64 := by
                  have := Nat.mul_le_mul hqMax hscHi; omega
                rw [h8192, Nat.mod_eq_of_lt hq64, Nat.mod_eq_of_lt hsc64,
                  Nat.mod_eq_of_lt hqs64] at hc; omega
          · ftactic =>
              have hqsLe : pt.q * s.frameScale ≤ vkcbMaxQS := by
                unfold vkcbMaxQS
                have hqs64 : pt.q * s.frameScale < 2 ^ 64 := by
                  have := Nat.mul_le_mul hqMax hscHi; omega
                rw [h8192, Nat.mod_eq_of_lt hq64, Nat.mod_eq_of_lt hsc64,
                  Nat.mod_eq_of_lt hqs64] at hc; omega
              sym =>
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lpx
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lpy
                fsteps_nogrp; ftactic => apply vkce_wp_load64 lpz
                fsteps_nogrp
                · ftactic =>
                    exact hF0.val fun h => by
                      rw [Nat.mod_eq_of_lt hq64] at hc
                      have hFail := vkcb_scaled_shift_fail (x := BitVec.ofInt 64 pt.xQ)
                        hq1 (by omega) hc
                      rw [vkce_bv64_ofInt_toInt hpxR] at hFail
                      exact hFail h.2.2.2.1
                · ftactic =>
                    exact hF0.val fun h => by
                      rw [Nat.mod_eq_of_lt hq64] at hc
                      have hFail := vkcb_scaled_shift_fail (x := BitVec.ofInt 64 pt.yQ)
                        hq1 (by omega) hc
                      rw [vkce_bv64_ofInt_toInt hpyR] at hFail
                      exact hFail h.2.2.2.2.1
                · ftactic =>
                    exact hF0.val fun h => by
                      rw [Nat.mod_eq_of_lt hq64] at hc
                      have hFail := vkcb_scaled_shift_fail (x := BitVec.ofInt 64 pt.zQ)
                        hq1 (by omega) hc
                      rw [vkce_bv64_ofInt_toInt hpzR] at hFail
                      exact hFail h.2.2.2.2.2.1
                · ftactic =>
                    rename_i hpxO hpyO
                    rw [Nat.mod_eq_of_lt hq64] at hpxO hpyO hc
                    have hpxB : vkcbInScaledQ pt.q pt.xQ := by
                      have h := vkcb_scaled_shift_ok (x := BitVec.ofInt 64 pt.xQ)
                        hq1 (by omega) hpxO
                      rwa [vkce_bv64_ofInt_toInt hpxR] at h
                    have hpyB : vkcbInScaledQ pt.q pt.yQ := by
                      have h := vkcb_scaled_shift_ok (x := BitVec.ofInt 64 pt.yQ)
                        hq1 (by omega) hpyO
                      rwa [vkce_bv64_ofInt_toInt hpyR] at h
                    have hpzB : vkcbInScaledQ pt.q pt.zQ := by
                      have h := vkcb_scaled_shift_ok (x := BitVec.ofInt 64 pt.zQ) hq1 (by omega) hc
                      rwa [vkce_bv64_ofInt_toInt hpzR] at h
                    have hEvalV : VkcbSurfEvalQValid s pt.xQ pt.yQ pt.zQ pt.q :=
                      ⟨hSV, hq1, by unfold vkcbMaxQ; omega, hqsLe, hpxB, hpyB, hpzB⟩
                    have hBnds := vkcb_surf_local_q_bounds hEvalV
                    have ⟨hRawLo, hRawHi⟩ := hBnds.2.2.2.2.2.2.2.2.2.2.2.2.2
                    have hqIntEq : BitVec.ofNat 64 pt.q = BitVec.ofInt 64 (pt.q : Int) := rfl
                    have hscIntEq :
                        BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    sym =>
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lcx
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lcy
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lcz
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lux
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 luy
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 luz
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lvx
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lvy
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lvz
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lwx
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lwy
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 lwz
                      fsteps_nogrp; ftactic => apply vkce_wp_load32 lk
                      fsteps_nogrp
                      ftactic =>
                        let raw := vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q
                        apply wp_join_group (ts := [i64, i64, i64, i64, i64])
                          (P := fun (aBv, bBv, cBv, dBv, qsBv, ()) ml => ml = m ∧
                            aBv.toInt * bBv.toInt - cBv.toInt * dBv.toInt = raw ∧
                            qsBv = BitVec.ofNat 64 (vkcbQScale s.kind pt.q))
                        · rintro _J ⟨aBv, bBv, cBv, dBv, qsBv, ⟨⟩⟩ m ⟨rfl, hProdEq, rfl⟩
                          exact vkce_surf_tol_abs_tail_wp hUmul hMulHi hq1 hqMax hqsLe hpxB hpyB
                            hpzB hTolN hTolD1 hTolDM hRawLo hRawHi hProdEq hHold hF0
                        · intro _J _hJ
                          rcases vkce_surf_i64_bounds hEvalV with
                            ⟨hLzIn, hRho2In, hLz2In, hD2In, hQvIn, hQsr1In, h4Qsr1_2In,
                             hR1_2In, hR2_2In⟩
                          have h1toI : (1 : BitVec 64).toInt = 1 := rfl
                          have h0toI : (0 : BitVec 64).toInt = 0 := rfl
                          have h4I : (4 : BitVec 64) = BitVec.ofInt 64 4 := rfl
                          have hq2Bv : BitVec.ofNat 64 pt.q * BitVec.ofNat 64 pt.q =
                              BitVec.ofNat 64 (pt.q * pt.q) := by
                            apply BitVec.eq_of_toNat_eq
                            have h2 : pt.q * pt.q ≤ 256 * 256 := Nat.mul_le_mul hqMax hqMax
                            rw [BitVec.toNat_mul, hqN, vkce_bv64_ofNat_toNat (by omega),
                              Nat.mod_eq_of_lt (by omega)]
                          have hq4Bv : (BitVec.ofNat 64 pt.q * BitVec.ofNat 64 pt.q) *
                              (BitVec.ofNat 64 pt.q * BitVec.ofNat 64 pt.q) =
                              BitVec.ofNat 64 ((pt.q * pt.q) * (pt.q * pt.q)) := by
                            rw [hq2Bv]; apply BitVec.eq_of_toNat_eq
                            have h2 : pt.q * pt.q ≤ 256 * 256 := Nat.mul_le_mul hqMax hqMax
                            have h4 : (pt.q * pt.q) * (pt.q * pt.q) ≤ (256 * 256) * (256 * 256) :=
                              Nat.mul_le_mul h2 h2
                            rw [BitVec.toNat_mul, vkce_bv64_ofNat_toNat (by omega),
                              vkce_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
                          have hSkLe : s.kind ≤ vkabSurfTorus := hSV.2.1
                          clear hBnds hEvalV hSV hpxB hpyB hpzB hqsLe
                          have hdxBv : BitVec.ofInt 64 pt.xQ - BitVec.ofNat 64 pt.q *
                              BitVec.ofInt 64 s.cx =
                              BitVec.ofInt 64 (pt.xQ - (pt.q : Int) * s.cx) := by
                            rw [hqIntEq, vkce_bv64_ofInt_mul, vkce_bv64_ofInt_sub]
                          have hdyBv : BitVec.ofInt 64 pt.yQ - BitVec.ofNat 64 pt.q *
                              BitVec.ofInt 64 s.cy =
                              BitVec.ofInt 64 (pt.yQ - (pt.q : Int) * s.cy) := by
                            rw [hqIntEq, vkce_bv64_ofInt_mul, vkce_bv64_ofInt_sub]
                          have hdzBv : BitVec.ofInt 64 pt.zQ - BitVec.ofNat 64 pt.q *
                              BitVec.ofInt 64 s.cz =
                              BitVec.ofInt 64 (pt.zQ - (pt.q : Int) * s.cz) := by
                            rw [hqIntEq, vkce_bv64_ofInt_mul, vkce_bv64_ofInt_sub]
                          rw [hdxBv, hdyBv, hdzBv]
                          simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add]
                          generalize hlxE : (pt.xQ - (pt.q : Int) * s.cx) * s.ux +
                            (pt.yQ - (pt.q : Int) * s.cy) * s.uy +
                            (pt.zQ - (pt.q : Int) * s.cz) * s.uz = lx at hRho2In hD2In hQvIn ⊢
                          generalize hlyE : (pt.xQ - (pt.q : Int) * s.cx) * s.vx +
                            (pt.yQ - (pt.q : Int) * s.cy) * s.vy +
                            (pt.zQ - (pt.q : Int) * s.cz) * s.vz = ly at hRho2In hD2In hQvIn ⊢
                          generalize hlzE : (pt.xQ - (pt.q : Int) * s.cx) * s.wx +
                            (pt.yQ - (pt.q : Int) * s.cy) * s.wy +
                            (pt.zQ - (pt.q : Int) * s.cz) * s.wz = lz at hLzIn hLz2In hD2In hQvIn ⊢
                          apply vkce_curve_jnz_eq_zext
                          · intro hc
                            have hk0 : s.kind = vkabSurfPlane := by
                              have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                            dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]
                            apply _hJ ((1 : BitVec 64), BitVec.ofInt 64 lz, (0 : BitVec 64),
                              (0 : BitVec 64), BitVec.ofNat 64 pt.q, ()) m
                            refine ⟨rfl, ?_, by unfold vkcbQScale; simp [hk0]⟩
                            rw [h1toI, vkce_bv64_ofInt_toInt hLzIn, h0toI, Int.one_mul,
                              Int.zero_mul, Int.sub_zero, ← hlzE]
                            unfold raw vkcbSurfEvalRawQ vkcbSurfLocalQ; simp [hk0]
                          · intro hne0
                            apply vkce_wp_passthru5 _hJ; intro _J1 _hJ1
                            apply vkce_curve_jnz_eq_zext
                            · intro hc
                              have hk1 : s.kind = vkabSurfCylinder := by
                                have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                              apply vkce_wp_ld64_off lr1
                              dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                              apply _hJ1
                              refine ⟨rfl, ?_, by unfold vkcbQScale; simp [hk1,
                                vkabSurfPlane, vkabSurfCylinder, vkabSurfTorus, hq2Bv]⟩
                              rw [hqIntEq, hscIntEq]
                              simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add]
                              rw [h1toI, vkce_bv64_ofInt_toInt hRho2In,
                                vkce_bv64_ofInt_toInt hQsr1In, Int.one_mul, ← hlxE, ← hlyE]
                              unfold raw vkcbSurfEvalRawQ vkcbSurfLocalQ
                              simp [hk1, vkabSurfPlane, vkabSurfCylinder]
                            · intro hne1
                              apply vkce_wp_passthru5 _hJ1; intro _J2 _hJ2
                              apply vkce_curve_jnz_eq_zext
                              · intro hc
                                have hk2 : s.kind = vkabSurfCone := by
                                  have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                                apply vkce_wp_ld64_off lr2; apply vkce_wp_ld64_off lr2
                                sym =>
                                  fsteps_nogrp; ftactic => apply vkce_wp_load64 lr1
                                  fsteps_nogrp; ftactic => apply vkce_wp_load64 lr1
                                  fsteps_nogrp
                                  ftactic =>
                                    refine ⟨rfl, ?_, by unfold vkcbQScale; simp [hk2,
                                      vkabSurfPlane, vkabSurfTorus, hq2Bv]⟩
                                    simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add]
                                    rw [vkce_bv64_ofInt_toInt hR2_2In,
                                      vkce_bv64_ofInt_toInt hRho2In,
                                      vkce_bv64_ofInt_toInt hR1_2In,
                                      vkce_bv64_ofInt_toInt hLz2In, ← hlxE, ← hlyE, ← hlzE]
                                    unfold raw vkcbSurfEvalRawQ vkcbSurfLocalQ
                                    simp [hk2, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone]
                              · intro hne2
                                apply vkce_wp_passthru5 _hJ2; intro _J3 _hJ3
                                apply vkce_curve_jnz_eq_zext
                                · intro hc
                                  have hk3 : s.kind = vkabSurfSphere := by
                                    have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                                  apply vkce_wp_ld64_off lr1
                                  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                                  apply _hJ3
                                  refine ⟨rfl, ?_, by unfold vkcbQScale; simp [hk3,
                                    vkabSurfPlane, vkabSurfSphere, vkabSurfTorus, hq2Bv]⟩
                                  rw [hqIntEq, hscIntEq]
                                  simp only [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add]
                                  rw [h1toI, vkce_bv64_ofInt_toInt hD2In,
                                    vkce_bv64_ofInt_toInt hQsr1In, Int.one_mul,
                                    ← hlxE, ← hlyE, ← hlzE]
                                  unfold raw vkcbSurfEvalRawQ vkcbSurfLocalQ
                                  simp [hk3, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
                                    vkabSurfSphere]
                                · intro hc
                                  have hk4 := vkce_kind_torus_of_ne hSkLe hkZ hne0 hne1 hne2 hc
                                  apply vkce_wp_ld64_off lr1
                                  sym =>
                                    fsteps_nogrp; ftactic => apply vkce_wp_load64 lr2
                                    fsteps_nogrp
                                    ftactic =>
                                      refine ⟨rfl, ?_, by unfold vkcbQScale; simp [hk4,
                                        vkabSurfPlane, vkabSurfTorus, hq4Bv]⟩
                                      rw [hqIntEq, hscIntEq, h4I]
                                      simp only [lift2, vkce_bv64_ofInt_sub, vkce_bv64_ofInt_mul,
                                        vkce_bv64_ofInt_add]
                                      rw [vkce_bv64_ofInt_toInt hQvIn,
                                        vkce_bv64_ofInt_toInt h4Qsr1_2In,
                                        vkce_bv64_ofInt_toInt hRho2In, ← hlxE, ← hlyE, ← hlzE]
                                      unfold raw vkcbSurfEvalRawQ vkcbSurfLocalQ
                                      simp [hk4, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
                                        vkabSurfSphere]

#assert_std3 vkce_surf_tol_ok_q_wp

end LeanQbe.T.Examples.BRep.Proofs
