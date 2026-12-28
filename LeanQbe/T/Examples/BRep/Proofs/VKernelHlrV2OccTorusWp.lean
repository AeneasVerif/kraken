/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2OccHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Torus Ray-Occlusion Sub-Block WP Lemmas (`BRep/Proofs/VKernelHlrV2OccTorusWp.lean`)

Arch-independent, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`.
Proves the torus bounding-cylinder rejection (`vk_occ_torus_miss_wp`) and torus equatorial
crossing / planar slice / `sro == 0` block (`vk_occ_torus_body_wp`) for
`brep_vkhlr_ray_quadric_occlude`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelHlr
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Torus Bounding-Cylinder Rejection (`miss_cyl`) -/

public theorem vk_occ_torus_miss_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec)
    (hSign : Γ.Has "brep_vkhlr_sign_quad_rat" brepVkHlrSignQuadRatSpec)
    (hQrc : Γ.Has "brep_vkhlr_quad_root_count" brepVkHlrQuadRootCountSpec)
    {ca cb cc : Int} {pa qa acl pb qb bcl aEqB : Nat}
    (hcaNn : 0 ≤ ca) (hca2 : ca ≤ 2 ^ 60)
    (hcbB : -(2 ^ 60 : Int) ≤ cb ∧ cb ≤ 2 ^ 60)
    (hccB : -(2 ^ 60 : Int) ≤ cc ∧ cc ≤ 2 ^ 60)
    (hpa : pa ≤ 2 ^ 24) (hqa1 : 1 ≤ qa) (hqa : qa ≤ 2 ^ 24)
    (hpb : pb ≤ 2 ^ 24) (hqb1 : 1 ≤ qb) (hqb : qb ≤ 2 ^ 24)
    (hacl : acl ≤ 1) (hbcl : bcl ≤ 1) (haeq : aEqB ≤ 1)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hk :
      let missCyl : Bool :=
        if ca = 0 then decide (cc > 0)
        else
          let (dn, nr) := vkHlrUpwardQuadRoots ca cb cc pa qa acl pb qb bcl aEqB
          decide (dn ≠ 0 ∨ (nr = 0 ∧ vkHlrSignQuadRat ca cb cc pa qa = 2 ∧
            vkHlrSignQuadRat ca cb cc pb qb = 2))
      wp Γ Q X (body (if missCyl then 1#64 else 0#64, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil) fun Jmc =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 ca), Arg.imm 0, ()) } fun p0 =>
        Expr.jnz (Arg.var p0.1)
          (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pm =>
             Expr.jump Jmc.1 (Arg.var pm.1, ())) Blocks.nil) fun Jm0 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofInt 64 cc), Arg.imm 0, ()) } fun pc =>
           Expr.jnz (Arg.var pc.1) (Expr.jump Jm0.1 (Arg.imm 1, ()))
             (Expr.jump Jm0.1 (Arg.imm 0, ())))
          (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pab =>
             Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pcd =>
               Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pm =>
                 Expr.jump Jmc.1 (Arg.var pm.1, ())) Blocks.nil) fun Jm1 =>
               Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                 Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                   "brep_vkhlr_sign_quad_rat"
                   (Arg.var (BitVec.ofInt 64 ca), Arg.var (BitVec.ofInt 64 cb),
                    Arg.var (BitVec.ofInt 64 cc),
                    Arg.var (BitVec.ofNat 64 pa), Arg.var (BitVec.ofNat 64 qa), ()) fun psa =>
                 Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                   "brep_vkhlr_sign_quad_rat"
                   (Arg.var (BitVec.ofInt 64 ca), Arg.var (BitVec.ofInt 64 cb),
                    Arg.var (BitVec.ofInt 64 cc),
                    Arg.var (BitVec.ofNat 64 pb), Arg.var (BitVec.ofNat 64 qb), ()) fun psb =>
                 Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pvv =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                               args := (Arg.var pvv.2.1, Arg.imm 1, ()) } fun s1 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                               args := (Arg.var pvv.1, Arg.var s1.1, ()) } fun fv =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                               args := (Arg.var (BitVec.ofNat 64 bcl), Arg.imm 1, ()) } fun s2 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                               args := (Arg.var (BitVec.ofNat 64 acl), Arg.var s2.1,
                                 ()) } fun fc0 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                               args := (Arg.var (BitVec.ofNat 64 aEqB), Arg.imm 2, ()) } fun s3 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                               args := (Arg.var fc0.1, Arg.var s3.1, ()) } fun fc =>
                   Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pdz =>
                     Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                       "brep_vkhlr_quad_root_count"
                       (Arg.var psa.1, Arg.var psb.1, Arg.var fv.1, Arg.var fc.1,
                        Arg.var pdz.1, ()) fun prc =>
                     Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pm =>
                       Expr.jump Jm1.1 (Arg.var pm.1, ())) Blocks.nil) fun Jm2 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                 args := (Arg.var prc.1, Arg.imm 0, ()) } fun hrc0 =>
                     Expr.jnz (Arg.var hrc0.1)
                       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                    args := (Arg.var psa.1, Arg.imm 2, ()) } fun hsa2 =>
                        Expr.jnz (Arg.var hsa2.1)
                          (Expr.let_ { sig := [i64, i64],
                                       code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                       args := (Arg.var psb.1, Arg.imm 2, ()) } fun hsb2 =>
                           Expr.jnz (Arg.var hsb2.1) (Expr.jump Jm2.1 (Arg.imm 1, ()))
                             (Expr.jump Jm2.1 (Arg.imm 0, ())))
                          (Expr.jump Jm2.1 (Arg.imm 0, ())))
                       (Expr.jump Jm2.1 (Arg.imm 0, ()))) Blocks.nil) fun Jdz =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                               args := (Arg.var (BitVec.ofInt 64 cc), Arg.imm 0, ()) } fun hcc =>
                   Expr.jnz (Arg.var hcc.1)
                     (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                  args := (Arg.var pcd.1, Arg.imm 0, ()) } fun hcd0 =>
                      Expr.jnz (Arg.var hcd0.1) (Expr.jump Jdz.1 (Arg.imm 1, ()))
                        (Expr.jump Jdz.1 (Arg.imm 0, ())))
                     (Expr.jump Jdz.1 (Arg.imm 0, ()))) Blocks.nil) fun Jvv =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                             args := (Arg.var (BitVec.ofInt 64 cb), Arg.imm 0, ()) } fun hbn =>
                 Expr.jnz (Arg.var hbn.1)
                   (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 cb), ()) } fun nb =>
                    Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pva =>
                      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pvb =>
                        Expr.jump Jvv.1 (Arg.var pva.1, Arg.var pvb.1, ())) Blocks.nil) fun Jb =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.imm 2, Arg.var (BitVec.ofInt 64 ca), ()) } fun t2a =>
                      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                        "brep_vkhlr_cmp_mul_u64"
                        (Arg.var nb.1, Arg.var (BitVec.ofNat 64 qb), Arg.var (BitVec.ofNat 64 pb),
                         Arg.var t2a.1, ()) fun cr =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                  args := (Arg.var cr.1, Arg.imm 1, ()) } fun c1 =>
                      Expr.jnz (Arg.var c1.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                        (Expr.jump Jb.1 (Arg.imm 0, ())))
                      Blocks.nil) fun Ja =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.imm 2, Arg.var (BitVec.ofInt 64 ca), ()) } fun t2a =>
                    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_cmp_mul_u64"
                      (Arg.var (BitVec.ofNat 64 pa), Arg.var t2a.1, Arg.var nb.1,
                       Arg.var (BitVec.ofNat 64 qa), ()) fun cr =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                args := (Arg.var cr.1, Arg.imm 1, ()) } fun c1 =>
                    Expr.jnz (Arg.var c1.1) (Expr.jump Ja.1 (Arg.imm 1, ()))
                      (Expr.jump Ja.1 (Arg.imm 0, ())))
                   (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pvb =>
                      Expr.jump Jvv.1 (Arg.imm 0, Arg.var pvb.1, ())) Blocks.nil) fun Jb =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                args := (Arg.var (BitVec.ofNat 64 pb), Arg.imm 0, ()) } fun cp =>
                    Expr.jnz (Arg.var cp.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                                   args := (Arg.var (BitVec.ofInt 64 cb), Arg.imm 0,
                                     ()) } fun cb0 =>
                       Expr.jnz (Arg.var cb0.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                         (Expr.jump Jb.1 (Arg.imm 0, ()))))) Blocks.nil) fun Jft =>
               Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                           args := (Arg.var (BitVec.ofInt 64 cc), Arg.imm 0, ()) } fun hcc =>
               Expr.jnz (Arg.var hcc.1)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                              args := (Arg.var pcd.1, Arg.imm 1, ()) } fun hcd1 =>
                  Expr.jnz (Arg.var hcd1.1) (Expr.jump Jm1.1 (Arg.imm 1, ()))
                    (Expr.jump Jft.1 ()))
                 (Expr.jump Jft.1 ())) Blocks.nil) fun Jcd =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                         args := (Arg.var (BitVec.ofInt 64 cc), Arg.imm 0, ()) } fun hcc =>
             Expr.jnz (Arg.var hcc.1)
               (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.imm 4, Arg.var (BitVec.ofInt 64 ca), ()) } fun p4a =>
                Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_cmp_mul_u64"
                  (Arg.var pab.1, Arg.var pab.1, Arg.var p4a.1,
                   Arg.var (BitVec.ofInt 64 cc), ()) fun pcr =>
                Expr.jump Jcd.1 (Arg.var pcr.1, ()))
               (Expr.jump Jcd.1 (Arg.imm 0, ()))) Blocks.nil) fun Jab =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofInt 64 cb), Arg.imm 0, ()) } fun hbn =>
           Expr.jnz (Arg.var hbn.1)
             (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 cb), ()) } fun nb =>
              Expr.jump Jab.1 (Arg.var nb.1, ()))
             (Expr.jump Jab.1 (Arg.var (BitVec.ofInt 64 cb), ())))) m := by
  have h0I : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  let missCyl : Bool :=
    if ca = 0 then decide (cc > 0)
    else
      let (dn, nr) := vkHlrUpwardQuadRoots ca cb cc pa qa acl pb qb bcl aEqB
      decide (dn ≠ 0 ∨ (nr = 0 ∧ vkHlrSignQuadRat ca cb cc pa qa = 2 ∧
        vkHlrSignQuadRat ca cb cc pb qb = 2))
  apply vk_wp_join_id (ts := [i64])
    (P := fun (mcBv, ()) m1 => m = m1 ∧ mcBv = (if missCyl then 1#64 else 0#64))
  · rintro ⟨mcBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; exact hk
  intro Jmc hJmc
  apply vk_wp_jnz_eq
  · intro hCa0'; dsimp only [Arg.val] at hCa0'; rw [h0I] at hCa0'
    have hCa0 : ca = 0 :=
      (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hCa0'
    apply vk_wp_join_id (ts := [i64])
      (P := fun (mcBv, ()) m1 => m = m1 ∧ mcBv = (if missCyl then 1#64 else 0#64))
    · rintro ⟨mcBv, ⟨⟩⟩ m1 hp; exact hJmc _ m1 hp
    intro Jm0 hJm0
    apply vk_wp_jnz_sgt
    · intro hCcPos'; dsimp only [Arg.val] at hCcPos'; rw [h0I] at hCcPos'
      have hCcPos : cc > 0 :=
        (vk_bv64_ofInt_slt_true ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCcPos'
      apply hJm0 _ m; refine ⟨rfl, ?_⟩
      dsimp only [missCyl, vals, Arg.val]
      simp only [hCa0, hCcPos, ↓reduceIte, decide_true]; rfl
    intro hCcLe0'; dsimp only [Arg.val] at hCcLe0'; rw [h0I] at hCcLe0'
    have hCcLe0 : ¬ cc > 0 := by
      have := (vk_bv64_ofInt_slt_false ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCcLe0'
      omega
    apply hJm0 _ m; refine ⟨rfl, ?_⟩
    dsimp only [missCyl, vals, Arg.val]
    simp only [hCa0, hCcLe0, ↓reduceIte, decide_false, Bool.false_eq_true]; rfl
  intro hCaNe0'; dsimp only [Arg.val] at hCaNe0'; rw [h0I] at hCaNe0'
  have hCaNe0 : ca ≠ 0 := fun h0 => hCaNe0' (by rw [h0])
  have hCaPos : 1 ≤ ca := by omega
  apply vk_occ_abs64_wp hcbB
  let cdM : Nat :=
    if cc > 0 then
      if cb * cb < 4 * ca * cc then 1
      else if 4 * ca * cc < cb * cb then 2 else 0
    else 0
  apply vk_wp_join_id (ts := [i64])
    (P := fun (cdBv, ()) m1 => m = m1 ∧ cdBv = BitVec.ofNat 64 cdM)
  · rintro ⟨cdBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    apply vk_wp_join_id (ts := [i64])
      (P := fun (mcBv, ()) m2 => m = m2 ∧ mcBv = (if missCyl then 1#64 else 0#64))
    · rintro ⟨mcBv, ⟨⟩⟩ m2 hp; exact hJmc _ m2 hp
    intro Jm1 hJm1
    apply vk_wp_join_id (ts := [])
      (P := fun () m2 => m = m2 ∧ ¬ (cc > 0 ∧ cb * cb < 4 * ca * cc))
    · rintro ⟨⟩ m2 ⟨rfl, hNotDn⟩
      have hcaI := vk_bv64_ofInt_toInt (v := ca) ⟨by omega, by omega⟩
      have hcbI := vk_bv64_ofInt_toInt (v := cb) ⟨by omega, by omega⟩
      have hccI := vk_bv64_ofInt_toInt (v := cc) ⟨by omega, by omega⟩
      apply vk_wp_call5_vvvvv hSign
      refine ⟨by rw [hcaI]; omega, by rw [hcaI]; omega, by rw [hcbI]; omega,
        by rw [hcbI]; omega, by rw [hccI]; omega, by rw [hccI]; omega,
        by rw [vk_bv64_ofNat_toNat (by omega)]; exact hpa,
        by rw [vk_bv64_ofNat_toNat (by omega)]; exact hqa, ?_⟩
      rw [hcaI, hcbI, hccI, vk_bv64_ofNat_toNat (by omega), vk_bv64_ofNat_toNat (by omega)]
      apply vk_wp_call5_vvvvv hSign
      refine ⟨by rw [hcaI]; omega, by rw [hcaI]; omega, by rw [hcbI]; omega,
        by rw [hcbI]; omega, by rw [hccI]; omega, by rw [hccI]; omega,
        by rw [vk_bv64_ofNat_toNat (by omega)]; exact hpb,
        by rw [vk_bv64_ofNat_toNat (by omega)]; exact hqb, ?_⟩
      rw [hcaI, hcbI, hccI, vk_bv64_ofNat_toNat (by omega), vk_bv64_ofNat_toNat (by omega)]
      apply vk_occ_vavb_wp hCmp hCaPos hca2 hcbB hpa hqa hpb hqb
      apply vk_wp_shl_vi; apply vk_wp_or_vv
      apply vk_wp_shl_vi; apply vk_wp_or_vv
      apply vk_wp_shl_vi; apply vk_wp_or_vv
      rw [vk_occ_vavb_flags_bv _ _ (by split <;> decide) (by split <;> split <;> decide),
        vk_occ_abcl_flags_bv acl bcl aEqB hacl hbcl haeq]
      let dzM : Nat := if cc > 0 ∧ cb * cb = 4 * ca * cc then 1 else 0
      apply vk_wp_join_id (ts := [i64])
        (P := fun (dzBv, ()) m3 => m = m3 ∧ dzBv = BitVec.ofNat 64 dzM)
      · rintro ⟨dzBv, ⟨⟩⟩ m3 ⟨rfl, rfl⟩
        apply vk_wp_call5_vvvvv hQrc; dsimp only [brepVkHlrQuadRootCountSpec]
        have hsa64 : vkHlrSignQuadRat ca cb cc pa qa < 2 ^ 64 := by
          unfold vkHlrSignQuadRat; dsimp only; split <;> (try split) <;> decide
        have hsb64 : vkHlrSignQuadRat ca cb cc pb qb < 2 ^ 64 := by
          unfold vkHlrSignQuadRat; dsimp only; split <;> (try split) <;> decide
        have hfv64 : ((if cb < 0 ∧ pa * (2 * ca.toNat) < (-cb).toNat * qa then 1 else 0) |||
            ((if cb < 0 then if (-cb).toNat * qb < pb * (2 * ca.toNat) then 1 else 0
              else if pb > 0 ∨ cb > 0 then 1 else 0) <<< 1)) < 2 ^ 64 := by
          split <;> split <;> (try split) <;> decide
        have hfc64 : (acl ||| (bcl <<< 1) ||| (aEqB <<< 2)) < 2 ^ 64 := by
          rcases (show acl = 0 ∨ acl = 1 by omega) with rfl | rfl <;>
            rcases (show bcl = 0 ∨ bcl = 1 by omega) with rfl | rfl <;>
            rcases (show aEqB = 0 ∨ aEqB = 1 by omega) with rfl | rfl <;> decide
        have hdz64 : dzM < 2 ^ 64 := by dsimp only [dzM]; split <;> decide
        rw [vk_bv64_ofNat_toNat hsa64, vk_bv64_ofNat_toNat hsb64,
          vk_bv64_ofNat_toNat hfv64, vk_bv64_ofNat_toNat hfc64, vk_bv64_ofNat_toNat hdz64]
        have hUpEq : vkHlrUpwardQuadRoots ca cb cc pa qa acl pb qb bcl aEqB =
            (0, vkHlrQuadRootCount (vkHlrSignQuadRat ca cb cc pa qa)
              (vkHlrSignQuadRat ca cb cc pb qb)
              ((if cb < 0 ∧ pa * (2 * ca.toNat) < (-cb).toNat * qa then 1 else 0) |||
                ((if cb < 0 then if (-cb).toNat * qb < pb * (2 * ca.toNat) then 1 else 0
                  else if pb > 0 ∨ cb > 0 then 1 else 0) <<< 1))
              (acl ||| (bcl <<< 1) ||| (aEqB <<< 2)) dzM) := by
          unfold vkHlrUpwardQuadRoots; dsimp only [dzM]
          rw [ite_eq_right hNotDn]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases h00 : cc = 0 ∧ cb = 0
          · have hDz0 : (if cc > 0 ∧ cb * cb = 4 * ca * cc then 1 else 0) = 0 :=
              ite_eq_right (by omega)
            have hDz1 : (if (cc > 0 ∧ cb * cb = 4 * ca * cc) ∨ (cc = 0 ∧ cb = 0)
                then 1 else 0) = 1 := ite_eq_left (Or.inr h00)
            rw [hDz0, hDz1]
            congr 1; exact (vk_occ_torus_miss_dzero_eq hCaPos h00.2 h00.1 hqa1 hqb1).symm
          simp only [h00, or_false]
        have hQrc64 : (vkHlrUpwardQuadRoots ca cb cc pa qa acl pb qb bcl aEqB).2 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (vk_occ_upward_le2 _ _ _ _ _ _ _ _ _ _).2 (by decide)
        refine vk_wp_join_id (ts := [i64])
          (P := fun (mcBv, ()) m4 => m = m4 ∧ mcBv = (if missCyl then 1#64 else 0#64))
          (fun ⟨mcBv, ⟨⟩⟩ m4 hp => hJm1 (mcBv, ()) m4 hp) ?_
        intro Jm1 hJm1
        apply vk_wp_jnz_eq
        · intro hRc0'; dsimp only [Arg.val] at hRc0'
          have hRc0 : (vkHlrUpwardQuadRoots ca cb cc pa qa acl pb qb bcl aEqB).2 = 0 := by
            rw [hUpEq] at hQrc64 ⊢; dsimp only at hQrc64 ⊢
            have := congrArg BitVec.toNat hRc0'
            rw [vk_bv64_ofNat_toNat hQrc64, h0N] at this; exact this
          apply vk_wp_jnz_eq
          · intro hSa2'; dsimp only [Arg.val] at hSa2'
            have hSa2 : vkHlrSignQuadRat ca cb cc pa qa = 2 := by
              have := congrArg BitVec.toNat hSa2'
              rw [vk_bv64_ofNat_toNat hsa64, show (2 : BitVec 64).toNat = 2 from rfl] at this
              exact this
            apply vk_wp_jnz_eq
            · intro hSb2'; dsimp only [Arg.val] at hSb2'
              have hSb2 : vkHlrSignQuadRat ca cb cc pb qb = 2 := by
                have := congrArg BitVec.toNat hSb2'
                rw [vk_bv64_ofNat_toNat hsb64, show (2 : BitVec 64).toNat = 2 from rfl] at this
                exact this
              have hM : missCyl = true := by
                dsimp only [missCyl]; rw [ite_eq_right hCaNe0, hUpEq]
                rw [hUpEq] at hRc0; dsimp only at hRc0 ⊢
                exact decide_eq_true (Or.inr ⟨hRc0, hSa2, hSb2⟩)
              apply hJm1 _ m; refine ⟨rfl, ?_⟩; rw [hM]; rfl
            intro hSbNe2'; dsimp only [Arg.val] at hSbNe2'
            have hSbNe2 : vkHlrSignQuadRat ca cb cc pb qb ≠ 2 := fun h2 =>
              hSbNe2' (by rw [h2]; rfl)
            have hM : missCyl = false := by
              dsimp only [missCyl]; rw [ite_eq_right hCaNe0, hUpEq]; dsimp only
              exact decide_eq_false (fun h => Or.elim h (fun h0 => h0 rfl)
                (fun ⟨_, _, h2⟩ => hSbNe2 h2))
            apply hJm1 _ m; refine ⟨rfl, ?_⟩; rw [hM]; rfl
          intro hSaNe2'; dsimp only [Arg.val] at hSaNe2'
          have hSaNe2 : vkHlrSignQuadRat ca cb cc pa qa ≠ 2 := fun h2 =>
            hSaNe2' (by rw [h2]; rfl)
          have hM : missCyl = false := by
            dsimp only [missCyl]; rw [ite_eq_right hCaNe0, hUpEq]; dsimp only
            exact decide_eq_false (fun h => Or.elim h (fun h0 => h0 rfl)
              (fun ⟨_, h2, _⟩ => hSaNe2 h2))
          apply hJm1 _ m; refine ⟨rfl, ?_⟩; rw [hM]; rfl
        intro hRcNe0'; dsimp only [Arg.val] at hRcNe0'
        have hRcNe0 : (vkHlrUpwardQuadRoots ca cb cc pa qa acl pb qb bcl aEqB).2 ≠ 0 :=
          fun h0 => by rw [hUpEq] at h0; dsimp only at h0; exact hRcNe0' (by rw [h0]; rfl)
        have hM : missCyl = false := by
          dsimp only [missCyl]; rw [ite_eq_right hCaNe0, hUpEq]; dsimp only
          rw [hUpEq] at hRcNe0; dsimp only at hRcNe0
          exact decide_eq_false (fun h => Or.elim h (fun h0 => h0 rfl)
            (fun ⟨h2, _, _⟩ => hRcNe0 h2))
        apply hJm1 _ m; refine ⟨rfl, ?_⟩; rw [hM]; rfl
      intro Jdz hJdz
      apply vk_wp_jnz_sgt
      · intro hCcPos'; dsimp only [Arg.val] at hCcPos'; rw [h0I] at hCcPos'
        have hCcPos : cc > 0 :=
          (vk_bv64_ofInt_slt_true ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCcPos'
        apply vk_wp_jnz_eq
        · intro hCd0'; dsimp only [Arg.val] at hCd0'
          have hEq : cb * cb = 4 * ca * cc := Classical.byContradiction fun hn => by
            dsimp only [cdM] at hCd0'
            rw [ite_eq_left hCcPos, ite_eq_right (fun h => hNotDn ⟨hCcPos, h⟩)] at hCd0'
            rw [ite_eq_left (by omega : 4 * ca * cc < cb * cb)] at hCd0'
            exact absurd hCd0' (by decide)
          apply hJdz _ m; refine ⟨rfl, ?_⟩
          dsimp only [dzM, vals, Arg.val]; rw [ite_eq_left ⟨hCcPos, hEq⟩]; rfl
        intro hCdNe0'; dsimp only [Arg.val] at hCdNe0'
        have hNeq : cb * cb ≠ 4 * ca * cc := fun he => by
          apply hCdNe0'; dsimp only [cdM]
          rw [ite_eq_left hCcPos, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        apply hJdz _ m; refine ⟨rfl, ?_⟩
        dsimp only [dzM, vals, Arg.val]; rw [ite_eq_right (by omega)]; rfl
      intro hCcLe0'; dsimp only [Arg.val] at hCcLe0'; rw [h0I] at hCcLe0'
      have hCcLe0 : cc ≤ 0 :=
        (vk_bv64_ofInt_slt_false ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCcLe0'
      apply hJdz _ m; refine ⟨rfl, ?_⟩
      dsimp only [dzM, vals, Arg.val]; rw [ite_eq_right (by omega)]; rfl
    intro Jft hJft
    apply vk_wp_jnz_sgt
    · intro hCcPos'; dsimp only [Arg.val] at hCcPos'; rw [h0I] at hCcPos'
      have hCcPos : cc > 0 :=
        (vk_bv64_ofInt_slt_true ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCcPos'
      apply vk_wp_jnz_eq
      · intro hCd1'; dsimp only [Arg.val] at hCd1'
        have hDn : cb * cb < 4 * ca * cc := Classical.byContradiction fun hn => by
          dsimp only [cdM] at hCd1'; rw [ite_eq_left hCcPos, ite_eq_right hn] at hCd1'
          split at hCd1' <;> exact absurd hCd1' (by decide)
        apply hJm1 _ m; refine ⟨rfl, ?_⟩
        dsimp only [missCyl, vals, Arg.val]; unfold vkHlrUpwardQuadRoots
        simp only [hCaNe0, hCcPos, hDn, and_self, ↓reduceIte, ne_eq, Nat.one_ne_zero,
          not_false_eq_true, true_or, decide_true]; rfl
      intro hCdNe1'; dsimp only [Arg.val] at hCdNe1'
      have hNotDn : ¬ (cc > 0 ∧ cb * cb < 4 * ca * cc) := fun ⟨_, hdn⟩ => by
        apply hCdNe1'; dsimp only [cdM]; rw [ite_eq_left hCcPos, ite_eq_left hdn]; rfl
      exact hJft () m ⟨rfl, hNotDn⟩
    intro hCcLe0'; dsimp only [Arg.val] at hCcLe0'; rw [h0I] at hCcLe0'
    have hCcLe0 : cc ≤ 0 :=
      (vk_bv64_ofInt_slt_false ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCcLe0'
    exact hJft () m ⟨rfl, by omega⟩
  intro Jcd hJcd
  apply vk_wp_jnz_sgt
  · intro hCcPos'; dsimp only [Arg.val] at hCcPos'; rw [h0I] at hCcPos'
    have hCcPos : cc > 0 :=
      (vk_bv64_ofInt_slt_true ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCcPos'
    apply vk_wp_mul_iv; apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
    have hD := vk_occ_upward_disc_cmp hCaPos hca2 hcbB hCcPos hccB.2
    dsimp only at hD
    apply hJcd _ m; refine ⟨rfl, ?_⟩
    dsimp only [cdM, vals, Arg.val]; rw [ite_eq_left hCcPos]; unfold vkHlrCmpMulNat
    by_cases hlt : cb * cb < 4 * ca * cc
    · rw [ite_eq_left (hD.1.mpr hlt), ite_eq_left hlt]
    rw [ite_eq_right (fun h => hlt (hD.1.mp h)), ite_eq_right hlt]
    by_cases hgt : 4 * ca * cc < cb * cb
    · rw [ite_eq_left (hD.2.1.mpr hgt), ite_eq_left hgt]
    have hng : ¬ ((BitVec.ofNat 64 cb.natAbs).toNat *
        (BitVec.ofNat 64 cb.natAbs).toNat >
        (4 * BitVec.ofInt 64 ca).toNat * (BitVec.ofInt 64 cc).toNat) := fun h =>
      hgt (hD.2.1.mp h)
    rw [ite_eq_right hng, ite_eq_right hgt]
  intro hCcLe0'; dsimp only [Arg.val] at hCcLe0'; rw [h0I] at hCcLe0'
  have hCcLe0 : ¬ cc > 0 := by
    have := (vk_bv64_ofInt_slt_false ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCcLe0'
    omega
  apply hJcd _ m; refine ⟨rfl, ?_⟩
  dsimp only [cdM, vals, Arg.val]; rw [ite_eq_right hCcLe0]; rfl

/-! ## 2. Torus Equatorial Crossing, Planar Slice, & `sro == 0` Check -/

public abbrev vkOccTorusBodyExpr {rs : List Ty}
    (ozl dzl ca cb cc cIn sro : Int) (pa qa acl pb qb bcl aEqB : Nat) (missCyl : Bool)
    (J : Cont [i64, i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun pt =>
    Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun po =>
      Expr.jump J (Arg.var po.1, Arg.var pt.2.1, Arg.var pt.2.2.1, ())) Blocks.nil) fun Jsro =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var (BitVec.ofInt 64 sro), Arg.imm 0, ()) } fun hs0 =>
    Expr.jnz (Arg.var hs0.1) (Expr.jump Jsro.1 (Arg.imm 0, ()))
      (Expr.jump Jsro.1 (Arg.var pt.1, ()))) Blocks.nil) fun Jtor =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                args := (Arg.var (if missCyl then 1#64 else 0#64), Arg.imm 0, ()) } fun hmc =>
    Expr.jnz (Arg.var hmc.1) (Expr.jump Jtor.1 (Arg.imm 0, Arg.imm 1, Arg.imm 0, ()))
          (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
             Expr.jump Jtor.1 (Arg.var p.1, Arg.imm 0, Arg.var p.2.1, ())) Blocks.nil) fun Jt2 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofInt 64 dzl), Arg.imm 0, ()) } fun hdz0 =>
           Expr.jnz (Arg.var hdz0.1)
             (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 ozl), ()) } fun noz =>
              Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pnd =>
                Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
                  Expr.jump Jt2.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil) fun Jeq0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sge i64 Ty.bool rfl,
                            args := (Arg.var pnd.1, Arg.imm 0, ()) } fun hge =>
                Expr.jnz (Arg.var hge.1)
                  (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_cmp_mul_u64"
                     (Arg.var (BitVec.ofNat 64 pa), Arg.var pnd.2.1, Arg.var pnd.1,
                      Arg.var (BitVec.ofNat 64 qa), ()) fun pc1 =>
                   Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_cmp_mul_u64"
                     (Arg.var pnd.1, Arg.var (BitVec.ofNat 64 qb), Arg.var (BitVec.ofNat 64 pb),
                      Arg.var pnd.2.1, ()) fun pc2 =>
                   Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pok1 =>
                     Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pok2 =>
                       Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
                         Expr.jump Jeq0.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil) fun Jeq =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                   args := (Arg.var pok1.1, Arg.imm 0, ()) } fun h1 =>
                       Expr.jnz (Arg.var h1.1)
                         (Expr.let_ { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                      args := (Arg.var pok2.1, Arg.imm 0, ()) } fun h2 =>
                          Expr.jnz (Arg.var h2.1)
                            (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                               "brep_vkhlr_sign_quad_rat"
                               (Arg.var (BitVec.ofInt 64 ca), Arg.var (BitVec.ofInt 64 cb),
                                Arg.var (BitVec.ofInt 64 cc), Arg.var pnd.1,
                                Arg.var pnd.2.1, ()) fun pso =>
                             Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                               "brep_vkhlr_sign_quad_rat"
                               (Arg.var (BitVec.ofInt 64 ca), Arg.var (BitVec.ofInt 64 cb),
                                Arg.var (BitVec.ofInt 64 cIn), Arg.var pnd.1,
                                Arg.var pnd.2.1, ()) fun psi =>
                             Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
                               Expr.jump Jeq.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil)
                               fun Jsi =>
                             Expr.let_ { sig := [i64, i64],
                                         code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                         args := (Arg.var pso.1, Arg.imm 2, ()) } fun hso =>
                             Expr.jnz (Arg.var hso.1)
                               (Expr.let_ { sig := [i64, i64],
                                            code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                            args := (Arg.var psi.1, Arg.imm 0, ()) } fun hsi =>
                                Expr.jnz (Arg.var hsi.1)
                                  (Expr.jump Jsi.1 (Arg.imm 1, Arg.imm 1, ()))
                                  (Expr.jump Jsi.1 (Arg.imm 0, Arg.imm 0, ())))
                               (Expr.jump Jsi.1 (Arg.imm 0, Arg.imm 0, ())))
                            (Expr.jump Jeq.1 (Arg.imm 0, Arg.imm 0, ())))
                         (Expr.jump Jeq.1 (Arg.imm 0, Arg.imm 0, ()))) Blocks.nil) fun Jok2 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                 args := (Arg.var pc2.1, Arg.imm 1, ()) } fun h21 =>
                     Expr.jnz (Arg.var h21.1) (Expr.jump Jok2.1 (Arg.imm 1, ()))
                       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                    args := (Arg.var (BitVec.ofNat 64 bcl), Arg.imm 0,
                                      ()) } fun hb =>
                        Expr.jnz (Arg.var hb.1)
                          (Expr.let_ { sig := [i64, i64],
                                       code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                       args := (Arg.var pc2.1, Arg.imm 0, ()) } fun h20 =>
                           Expr.jnz (Arg.var h20.1) (Expr.jump Jok2.1 (Arg.imm 1, ()))
                             (Expr.jump Jok2.1 (Arg.imm 0, ())))
                          (Expr.jump Jok2.1 (Arg.imm 0, ())))) Blocks.nil) fun Jok1 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                               args := (Arg.var pc1.1, Arg.imm 1, ()) } fun h11 =>
                   Expr.jnz (Arg.var h11.1) (Expr.jump Jok1.1 (Arg.imm 1, ()))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                  args := (Arg.var (BitVec.ofNat 64 acl), Arg.imm 0, ()) } fun ha =>
                      Expr.jnz (Arg.var ha.1)
                        (Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                     args := (Arg.var pc1.1, Arg.imm 0, ()) } fun h10 =>
                         Expr.jnz (Arg.var h10.1) (Expr.jump Jok1.1 (Arg.imm 1, ()))
                           (Expr.jump Jok1.1 (Arg.imm 0, ())))
                        (Expr.jump Jok1.1 (Arg.imm 0, ()))))
                  (Expr.jump Jeq0.1 (Arg.imm 0, Arg.imm 0, ()))) Blocks.nil) fun Jnd =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                          args := (Arg.var (BitVec.ofInt 64 dzl), Arg.imm 0, ()) } fun hdn =>
              Expr.jnz (Arg.var hdn.1)
                (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                             args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 dzl), ()) } fun nd =>
                 Expr.jump Jnd.1 (Arg.var (BitVec.ofInt 64 ozl), Arg.var nd.1, ()))
                (Expr.jump Jnd.1 (Arg.var noz.1, Arg.var (BitVec.ofInt 64 dzl), ())))
             (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
                Expr.jump Jt2.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil) fun Jslc =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var (BitVec.ofInt 64 ozl), Arg.imm 0, ()) } fun hoz0 =>
              Expr.jnz (Arg.var hoz0.1)
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                             args := (Arg.var (BitVec.ofInt 64 ca), Arg.imm 0, ()) } fun hcap =>
                 Expr.jnz (Arg.var hcap.1)
                   (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pab =>
                      Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pvv =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                                    args := (Arg.var pvv.2.1, Arg.imm 1, ()) } fun s1 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                                    args := (Arg.var pvv.1, Arg.var s1.1, ()) } fun fv =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                                    args := (Arg.var (BitVec.ofNat 64 bcl), Arg.imm 1,
                                      ()) } fun s2 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                                    args := (Arg.var (BitVec.ofNat 64 acl), Arg.var s2.1,
                                      ()) } fun fc0 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                                    args := (Arg.var (BitVec.ofNat 64 aEqB), Arg.imm 2,
                                      ()) } fun s3 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                                    args := (Arg.var fc0.1, Arg.var s3.1, ()) } fun fc =>
                        Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pcdo =>
                          Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pnr1 =>
                            Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pnr =>
                              Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun poc =>
                                Expr.jump Jslc.1 (Arg.var poc.1, Arg.var pnr.1, ())) Blocks.nil)
                                fun Jocc =>
                              Expr.let_ { sig := [i64, i64],
                                          code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                          args := (Arg.var pnr.1, Arg.imm 0, ()) } fun hnp =>
                              Expr.jnz (Arg.var hnp.1) (Expr.jump Jocc.1 (Arg.imm 1, ()))
                                (Expr.jump Jocc.1 (Arg.imm 0, ()))) Blocks.nil) fun Jnr2 =>
                            Expr.let_ { sig := [i64, i64],
                                        code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                        args := (Arg.var pnr1.1, Arg.imm 0, ()) } fun hn0 =>
                            Expr.jnz (Arg.var hn0.1)
                              (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pcdi =>
                                 Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pnr2 =>
                                   Expr.jump Jnr2.1 (Arg.var pnr2.1, ())) Blocks.nil) fun Jnri =>
                                 Expr.let_ { sig := [i64, i64],
                                             code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                             args := (Arg.var pcdi.1, Arg.imm 1, ()) } fun hni =>
                                 Expr.jnz (Arg.var hni.1)
                                   (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                      "brep_vkhlr_sign_quad_rat"
                                      (Arg.var (BitVec.ofInt 64 ca), Arg.var (BitVec.ofInt 64 cb),
                                       Arg.var (BitVec.ofInt 64 cIn),
                                       Arg.var (BitVec.ofNat 64 pa),
                                       Arg.var (BitVec.ofNat 64 qa), ()) fun sai =>
                                    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                      "brep_vkhlr_sign_quad_rat"
                                      (Arg.var (BitVec.ofInt 64 ca), Arg.var (BitVec.ofInt 64 cb),
                                       Arg.var (BitVec.ofInt 64 cIn),
                                       Arg.var (BitVec.ofNat 64 pb),
                                       Arg.var (BitVec.ofNat 64 qb), ()) fun sbi =>
                                    Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pdzi =>
                                      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                        "brep_vkhlr_quad_root_count"
                                        (Arg.var sai.1, Arg.var sbi.1, Arg.var fv.1, Arg.var fc.1,
                                         Arg.var pdzi.1, ()) fun nr2 =>
                                      Expr.jump Jnri.1 (Arg.var nr2.1, ())) Blocks.nil) fun Jdzi =>
                                    Expr.let_ { sig := [i64, i64],
                                                code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                args := (Arg.var pcdi.1, Arg.imm 0, ()) } fun h0 =>
                                    Expr.jnz (Arg.var h0.1) (Expr.jump Jdzi.1 (Arg.imm 1, ()))
                                      (Expr.jump Jdzi.1 (Arg.imm 0, ())))
                                   (Expr.jump Jnri.1 (Arg.var pnr1.1, ()))) Blocks.nil) fun Jcdi =>
                               Expr.let_ { sig := [i64, i64],
                                           code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                                           args := (Arg.var (BitVec.ofInt 64 cIn),
                                                    Arg.imm 0, ()) } fun hci =>
                               Expr.jnz (Arg.var hci.1)
                                 (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                              args := (Arg.imm 4,
                                                       Arg.var (BitVec.ofInt 64 ca),
                                                         ()) } fun p4a =>
                                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                    "brep_vkhlr_cmp_mul_u64"
                                    (Arg.var pab.1, Arg.var pab.1, Arg.var p4a.1,
                                     Arg.var (BitVec.ofInt 64 cIn), ()) fun cr =>
                                  Expr.jump Jcdi.1 (Arg.var cr.1, ()))
                                 (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
                                    Expr.jump Jcdi.1 (Arg.var p.1, ())) Blocks.nil) fun Jcdi2 =>
                                  Expr.let_ { sig := [i64, i64],
                                              code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                              args := (Arg.var (BitVec.ofInt 64 cIn),
                                                       Arg.imm 0, ()) } fun hc0 =>
                                  Expr.jnz (Arg.var hc0.1)
                                    (Expr.let_ { sig := [i64, i64],
                                                 code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                 args := (Arg.var (BitVec.ofInt 64 cb),
                                                          Arg.imm 0, ()) } fun hb0 =>
                                     Expr.jnz (Arg.var hb0.1) (Expr.jump Jcdi2.1 (Arg.imm 0, ()))
                                       (Expr.jump Jcdi2.1 (Arg.imm 2, ())))
                                    (Expr.jump Jcdi2.1 (Arg.imm 2, ()))))
                              (Expr.jump Jnr2.1 (Arg.var pnr1.1, ()))) Blocks.nil) fun Jnro =>
                          Expr.let_ { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                      args := (Arg.var pcdo.1, Arg.imm 1, ()) } fun hno =>
                          Expr.jnz (Arg.var hno.1)
                            (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                               "brep_vkhlr_sign_quad_rat"
                               (Arg.var (BitVec.ofInt 64 ca), Arg.var (BitVec.ofInt 64 cb),
                                Arg.var (BitVec.ofInt 64 cc), Arg.var (BitVec.ofNat 64 pa),
                                Arg.var (BitVec.ofNat 64 qa), ()) fun sao =>
                             Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                               "brep_vkhlr_sign_quad_rat"
                               (Arg.var (BitVec.ofInt 64 ca), Arg.var (BitVec.ofInt 64 cb),
                                Arg.var (BitVec.ofInt 64 cc), Arg.var (BitVec.ofNat 64 pb),
                                Arg.var (BitVec.ofNat 64 qb), ()) fun sbo =>
                             Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pdzo =>
                               Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                 "brep_vkhlr_quad_root_count"
                                 (Arg.var sao.1, Arg.var sbo.1, Arg.var fv.1, Arg.var fc.1,
                                  Arg.var pdzo.1, ()) fun nr1 =>
                               Expr.jump Jnro.1 (Arg.var nr1.1, ())) Blocks.nil) fun Jdzo =>
                             Expr.let_ { sig := [i64, i64],
                                         code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                         args := (Arg.var pcdo.1, Arg.imm 0, ()) } fun h0 =>
                             Expr.jnz (Arg.var h0.1) (Expr.jump Jdzo.1 (Arg.imm 1, ()))
                               (Expr.jump Jdzo.1 (Arg.imm 0, ())))
                            (Expr.jump Jnro.1 (Arg.imm 0, ()))) Blocks.nil) fun Jcdo =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                                    args := (Arg.var (BitVec.ofInt 64 cc), Arg.imm 0,
                                      ()) } fun hco =>
                        Expr.jnz (Arg.var hco.1)
                          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                       args := (Arg.imm 4,
                                                Arg.var (BitVec.ofInt 64 ca), ()) } fun p4a =>
                           Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                             "brep_vkhlr_cmp_mul_u64"
                             (Arg.var pab.1, Arg.var pab.1, Arg.var p4a.1,
                              Arg.var (BitVec.ofInt 64 cc), ()) fun cr =>
                           Expr.jump Jcdo.1 (Arg.var cr.1, ()))
                          (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
                             Expr.jump Jcdo.1 (Arg.var p.1, ())) Blocks.nil) fun Jcdo2 =>
                           Expr.let_ { sig := [i64, i64],
                                       code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                       args := (Arg.var (BitVec.ofInt 64 cc),
                                                Arg.imm 0, ()) } fun hc0 =>
                           Expr.jnz (Arg.var hc0.1)
                             (Expr.let_ { sig := [i64, i64],
                                          code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                          args := (Arg.var (BitVec.ofInt 64 cb),
                                                   Arg.imm 0, ()) } fun hb0 =>
                              Expr.jnz (Arg.var hb0.1) (Expr.jump Jcdo2.1 (Arg.imm 0, ()))
                                (Expr.jump Jcdo2.1 (Arg.imm 2, ())))
                             (Expr.jump Jcdo2.1 (Arg.imm 2, ())))) Blocks.nil) fun Jvv =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                                  args := (Arg.var (BitVec.ofInt 64 cb), Arg.imm 0, ()) } fun hbn =>
                      Expr.jnz (Arg.var hbn.1)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                     args := (Arg.imm 0,
                                              Arg.var (BitVec.ofInt 64 cb), ()) } fun nb =>
                         Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pva =>
                           Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pvb =>
                             Expr.jump Jvv.1 (Arg.var pva.1, Arg.var pvb.1,
                               ())) Blocks.nil) fun Jb =>
                           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                       args := (Arg.imm 2,
                                                Arg.var (BitVec.ofInt 64 ca), ()) } fun t2a =>
                           Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                             "brep_vkhlr_cmp_mul_u64"
                             (Arg.var nb.1, Arg.var (BitVec.ofNat 64 qb),
                              Arg.var (BitVec.ofNat 64 pb), Arg.var t2a.1, ()) fun cr =>
                           Expr.let_ { sig := [i64, i64],
                                       code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                       args := (Arg.var cr.1, Arg.imm 1, ()) } fun c1 =>
                           Expr.jnz (Arg.var c1.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                             (Expr.jump Jb.1 (Arg.imm 0, ()))) Blocks.nil) fun Ja =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                     args := (Arg.imm 2,
                                              Arg.var (BitVec.ofInt 64 ca), ()) } fun t2a =>
                         Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                           "brep_vkhlr_cmp_mul_u64"
                           (Arg.var (BitVec.ofNat 64 pa), Arg.var t2a.1, Arg.var nb.1,
                            Arg.var (BitVec.ofNat 64 qa), ()) fun cr =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                     args := (Arg.var cr.1, Arg.imm 1, ()) } fun c1 =>
                         Expr.jnz (Arg.var c1.1) (Expr.jump Ja.1 (Arg.imm 1, ()))
                           (Expr.jump Ja.1 (Arg.imm 0, ())))
                        (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pvb =>
                           Expr.jump Jvv.1 (Arg.imm 0, Arg.var pvb.1, ())) Blocks.nil) fun Jb =>
                         Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                     args := (Arg.var (BitVec.ofNat 64 pb),
                                              Arg.imm 0, ()) } fun cp =>
                         Expr.jnz (Arg.var cp.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                           (Expr.let_ { sig := [i64, i64],
                                        code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                                        args := (Arg.var (BitVec.ofInt 64 cb),
                                                 Arg.imm 0, ()) } fun cb0 =>
                            Expr.jnz (Arg.var cb0.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                              (Expr.jump Jb.1 (Arg.imm 0, ()))))) Blocks.nil) fun Jab =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                                args := (Arg.var (BitVec.ofInt 64 cb), Arg.imm 0, ()) } fun hbn =>
                    Expr.jnz (Arg.var hbn.1)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                   args := (Arg.imm 0,
                                            Arg.var (BitVec.ofInt 64 cb), ()) } fun nb =>
                       Expr.jump Jab.1 (Arg.var nb.1, ()))
                      (Expr.jump Jab.1 (Arg.var (BitVec.ofInt 64 cb), ())))
                   (Expr.jump Jslc.1 (Arg.imm 0, Arg.imm 0, ())))
                (Expr.jump Jslc.1 (Arg.imm 0, Arg.imm 0, ()))))

public theorem vk_occ_torus_body_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec)
    (hSign : Γ.Has "brep_vkhlr_sign_quad_rat" brepVkHlrSignQuadRatSpec)
    (hQrc : Γ.Has "brep_vkhlr_quad_root_count" brepVkHlrQuadRootCountSpec)
    {ozl dzl ca cb cc cIn sro : Int} {pa qa acl pb qb bcl aEqB : Nat} {missCyl : Bool}
    (hoz : -(524288 : Int) ≤ ozl ∧ ozl ≤ 524288)
    (hdz : -(16384 : Int) ≤ dzl ∧ dzl ≤ 16384)
    (hcaNn : 0 ≤ ca) (hca2 : ca ≤ 2 ^ 60)
    (hcbB : -(2 ^ 60 : Int) ≤ cb ∧ cb ≤ 2 ^ 60)
    (hccB : -(2 ^ 60 : Int) ≤ cc ∧ cc ≤ 2 ^ 60)
    (hcInB : -(2 ^ 60 : Int) ≤ cIn ∧ cIn ≤ 2 ^ 60)
    (hsro1 : 1 ≤ sro) (hsro2 : sro ≤ 2 ^ 60)
    (hpa : pa ≤ 2 ^ 24) (hqa : qa ≤ 2 ^ 24) (hpb : pb ≤ 2 ^ 24) (hqb : qb ≤ 2 ^ 24)
    (hacl : acl ≤ 1) (hbcl : bcl ≤ 1) (haeq : aEqB ≤ 1)
    {J : Cont [i64, i64, i64]}
    (hJ :
      let res : Nat × Nat × Nat :=
        if missCyl then (0, 1, 0)
        else if dzl ≠ 0 then
          let (num, den) := if dzl < 0 then (ozl, -dzl) else (-ozl, dzl)
          if 0 ≤ num then
            let peq := num.toNat; let qeq := den.toNat
            let ok1 := pa * qeq < peq * qa ∨ (acl ≠ 0 ∧ pa * qeq = peq * qa)
            let ok2 := peq * qb < pb * qeq ∨ (bcl ≠ 0 ∧ peq * qb = pb * qeq)
            let so := vkHlrSignQuadRat ca cb cc peq qeq
            let si := vkHlrSignQuadRat ca cb cIn peq qeq
            if ok1 ∧ ok2 ∧ so ≠ 2 ∧ si ≠ 0 then (1, 0, 1) else (0, 0, 0)
          else (0, 0, 0)
        else if ozl = 0 ∧ ca > 0 then
          let nr1 := (vkHlrUpwardQuadRoots ca cb cc pa qa acl pb qb bcl aEqB).2
          let nr2 := (vkHlrUpwardQuadRoots ca cb cIn pa qa acl pb qb bcl aEqB).2
          let nr := if nr1 > 0 then nr1 else nr2
          if nr > 0 then (1, 0, nr) else (0, 0, 0)
        else (0, 0, 0)
      J (BitVec.ofNat 64 res.1, BitVec.ofNat 64 res.2.1, BitVec.ofNat 64 res.2.2, ()) m) :
    wp Γ Q X (vkOccTorusBodyExpr ozl dzl ca cb cc cIn sro pa qa acl pb qb bcl aEqB missCyl J) m :=
      by
  have h0I : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  let res : Nat × Nat × Nat :=
    if missCyl then (0, 1, 0)
    else if dzl ≠ 0 then
      let (num, den) := if dzl < 0 then (ozl, -dzl) else (-ozl, dzl)
      if 0 ≤ num then
        let peq := num.toNat; let qeq := den.toNat
        let ok1 := pa * qeq < peq * qa ∨ (acl ≠ 0 ∧ pa * qeq = peq * qa)
        let ok2 := peq * qb < pb * qeq ∨ (bcl ≠ 0 ∧ peq * qb = pb * qeq)
        let so := vkHlrSignQuadRat ca cb cc peq qeq
        let si := vkHlrSignQuadRat ca cb cIn peq qeq
        if ok1 ∧ ok2 ∧ so ≠ 2 ∧ si ≠ 0 then (1, 0, 1) else (0, 0, 0)
      else (0, 0, 0)
    else if ozl = 0 ∧ ca > 0 then
      let nr1 := (vkHlrUpwardQuadRoots ca cb cc pa qa acl pb qb bcl aEqB).2
      let nr2 := (vkHlrUpwardQuadRoots ca cb cIn pa qa acl pb qb bcl aEqB).2
      let nr := if nr1 > 0 then nr1 else nr2
      if nr > 0 then (1, 0, nr) else (0, 0, 0)
    else (0, 0, 0)
  apply vk_wp_join_id (ts := [i64, i64, i64])
    (P := fun (ocBv, dnBv, nrBv, ()) m1 =>
      m = m1 ∧ ocBv = BitVec.ofNat 64 res.1 ∧ dnBv = BitVec.ofNat 64 res.2.1 ∧
      nrBv = BitVec.ofNat 64 res.2.2)
  · rintro ⟨ocBv, dnBv, nrBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl⟩
    apply vk_wp_join_id (ts := [i64])
      (P := fun (oc2, ()) m2 => m = m2 ∧ oc2 = BitVec.ofNat 64 res.1)
    · rintro ⟨oc2, ⟨⟩⟩ m2 ⟨rfl, rfl⟩; exact hJ
    intro Jsro hJsro
    apply vk_wp_jnz_eq
    · intro h0; dsimp only [Arg.val] at h0; rw [h0I] at h0
      have : sro = 0 :=
        (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp h0
      omega
    intro _; exact hJsro _ m ⟨rfl, rfl⟩
  intro Jtor hJtor
  apply vk_wp_jnz_ne
  · intro hMc'; dsimp only [Arg.val] at hMc'
    have hMc : missCyl = true := by cases missCyl <;> simp at hMc' ⊢
    apply hJtor _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      (dsimp only [res, vals, Arg.val]; rw [hMc]; simp)
  intro hNotMc'; dsimp only [Arg.val] at hNotMc'
  have hNotMc : missCyl = false := by cases missCyl <;> simp at hNotMc' ⊢
  apply vk_wp_join_id (ts := [i64, i64])
    (P := fun (ocBv, nrBv, ()) m1 =>
      m = m1 ∧ ocBv = BitVec.ofNat 64 res.1 ∧ nrBv = BitVec.ofNat 64 res.2.2)
  · rintro ⟨ocBv, nrBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl⟩
    apply hJtor _ m; refine ⟨rfl, rfl, ?_, rfl⟩
    have hDn0 : res.2.1 = 0 := by
      have hI : ∀ (P : Prop) [Decidable P] (t1 t2 : Nat × Nat × Nat),
          t1.2.1 = 0 → t2.2.1 = 0 → (if P then t1 else t2).2.1 = 0 := fun P _ _ _ h1 h2 => by
        by_cases h : P <;> simp [h, h1, h2]
      dsimp only [res]; rw [hNotMc]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply hI
      · apply hI
        · apply hI <;> rfl
        rfl
      apply hI
      · apply hI <;> rfl
      rfl
    rw [hDn0]; rfl
  intro Jt2 hJt2
  apply vk_wp_jnz_ne
  · intro hDzNe0'; dsimp only [Arg.val] at hDzNe0'; rw [h0I] at hDzNe0'
    have hDzNe0 : dzl ≠ 0 := fun h0 => hDzNe0' (by rw [h0])
    let num := if dzl < 0 then ozl else -ozl
    let den := if dzl < 0 then -dzl else dzl
    apply vk_wp_sub_iv
    apply vk_wp_join_id (ts := [i64, i64])
      (P := fun (nBv, dBv, ()) m1 =>
        m = m1 ∧ nBv = BitVec.ofInt 64 num ∧ dBv = BitVec.ofInt 64 den)
    · rintro ⟨nBv, dBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl⟩
      apply vk_wp_join_id (ts := [i64, i64])
        (P := fun (ocBv, nrBv, ()) m2 =>
          m = m2 ∧ ocBv = BitVec.ofNat 64 res.1 ∧ nrBv = BitVec.ofNat 64 res.2.2)
      · rintro ⟨ocBv, nrBv, ⟨⟩⟩ m2 hp; exact hJt2 _ m2 hp
      intro Jeq0 hJeq0
      apply vk_wp_jnz_sge
      · intro hNumGe'; dsimp only [Arg.val] at hNumGe'; rw [h0I] at hNumGe'
        have hNumI : vkHlrInI64 num := by dsimp only [num]; split <;> exact ⟨by omega, by omega⟩
        have hNumGe : 0 ≤ num := by
          rw [BitVec.sle_iff_toInt_le, vk_bv64_ofInt_toInt ⟨by decide, by decide⟩,
            vk_bv64_ofInt_toInt hNumI] at hNumGe'; exact hNumGe'
        have hDenPos : 0 < den := by dsimp only [den]; split <;> omega
        have hPeqN : (BitVec.ofInt 64 num).toNat = num.toNat :=
          vk_bv64_ofInt_toNat_nonneg hNumGe (by dsimp only [num]; split <;> omega)
        have hQeqN : (BitVec.ofInt 64 den).toNat = den.toNat :=
          vk_bv64_ofInt_toNat_nonneg (by omega) (by dsimp only [den]; split <;> omega)
        have hPairEq : (if dzl < 0 then (ozl, -dzl) else (-ozl, dzl)) = (num, den) := by
          dsimp only [num, den]; split <;> rfl
        apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
        rw [vk_bv64_ofNat_toNat (by omega), hQeqN, hPeqN, vk_bv64_ofNat_toNat (by omega)]
        apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
        rw [hPeqN, vk_bv64_ofNat_toNat (by omega), vk_bv64_ofNat_toNat (by omega), hQeqN]
        apply vk_occ_cmp_cl_wp hacl
        apply vk_occ_cmp_cl_wp hbcl
        apply vk_wp_join_id (ts := [i64, i64])
          (P := fun (ocBv, nrBv, ()) m3 =>
            m = m3 ∧ ocBv = BitVec.ofNat 64 res.1 ∧ nrBv = BitVec.ofNat 64 res.2.2)
        · rintro ⟨ocBv, nrBv, ⟨⟩⟩ m3 hp; exact hJeq0 _ m3 hp
        intro Jeq hJeq
        apply vk_wp_jnz_ne
        · intro hOk1'; dsimp only [Arg.val] at hOk1'
          have hOk1 : pa * den.toNat < num.toNat * qa ∨
              (acl ≠ 0 ∧ pa * den.toNat = num.toNat * qa) :=
            Classical.byContradiction fun hn => by rw [ite_eq_right hn] at hOk1'; exact hOk1' rfl
          apply vk_wp_jnz_ne
          · intro hOk2'; dsimp only [Arg.val] at hOk2'
            have hOk2 : num.toNat * qb < pb * den.toNat ∨
                (bcl ≠ 0 ∧ num.toNat * qb = pb * den.toNat) :=
              Classical.byContradiction fun hn => by rw [ite_eq_right hn] at hOk2'; exact hOk2' rfl
            have hcaI := vk_bv64_ofInt_toInt (v := ca) ⟨by omega, by omega⟩
            have hcbI := vk_bv64_ofInt_toInt (v := cb) ⟨by omega, by omega⟩
            have hccI := vk_bv64_ofInt_toInt (v := cc) ⟨by omega, by omega⟩
            have hcInI := vk_bv64_ofInt_toInt (v := cIn) ⟨by omega, by omega⟩
            apply vk_wp_call5_vvvvv hSign
            refine ⟨by rw [hcaI]; omega, by rw [hcaI]; omega, by rw [hcbI]; omega,
              by rw [hcbI]; omega, by rw [hccI]; omega, by rw [hccI]; omega,
              by rw [hPeqN]; dsimp only [num]; split <;> omega,
              by rw [hQeqN]; dsimp only [den]; split <;> omega, ?_⟩
            rw [hcaI, hcbI, hccI, hPeqN, hQeqN]
            apply vk_wp_call5_vvvvv hSign
            refine ⟨by rw [hcaI]; omega, by rw [hcaI]; omega, by rw [hcbI]; omega,
              by rw [hcbI]; omega, by rw [hcInI]; omega, by rw [hcInI]; omega,
              by rw [hPeqN]; dsimp only [num]; split <;> omega,
              by rw [hQeqN]; dsimp only [den]; split <;> omega, ?_⟩
            rw [hcaI, hcbI, hcInI, hPeqN, hQeqN]
            have hSo64 : vkHlrSignQuadRat ca cb cc num.toNat den.toNat < 2 ^ 64 := by
              unfold vkHlrSignQuadRat; dsimp only; split <;> (try split) <;> decide
            have hSi64 : vkHlrSignQuadRat ca cb cIn num.toNat den.toNat < 2 ^ 64 := by
              unfold vkHlrSignQuadRat; dsimp only; split <;> (try split) <;> decide
            apply vk_wp_join_id (ts := [i64, i64])
              (P := fun (ocBv, nrBv, ()) m4 =>
                m = m4 ∧ ocBv = BitVec.ofNat 64 res.1 ∧ nrBv = BitVec.ofNat 64 res.2.2)
            · rintro ⟨ocBv, nrBv, ⟨⟩⟩ m4 hp; exact hJeq _ m4 hp
            intro Jsi hJsi
            apply vk_wp_jnz_ne
            · intro hSoNe2'; dsimp only [Arg.val] at hSoNe2'
              have hSoNe2 : vkHlrSignQuadRat ca cb cc num.toNat den.toNat ≠ 2 :=
                fun h2 => hSoNe2' (by rw [h2]; rfl)
              apply vk_wp_jnz_ne
              · intro hSiNe0'; dsimp only [Arg.val] at hSiNe0'
                have hSiNe0 : vkHlrSignQuadRat ca cb cIn num.toNat den.toNat ≠ 0 :=
                  fun h0 => hSiNe0' (by rw [h0]; rfl)
                apply hJsi _ m; refine ⟨rfl, ?_, ?_⟩ <;>
                  (dsimp only [res, vals, Arg.val]
                   rw [hNotMc, ite_eq_right (by decide), ite_eq_left hDzNe0, hPairEq]
                   dsimp only; rw [ite_eq_left hNumGe, ite_eq_left ⟨hOk1, hOk2, hSoNe2, hSiNe0⟩]
                   rfl)
              intro hSi0'; dsimp only [Arg.val] at hSi0'
              have hSi0 : vkHlrSignQuadRat ca cb cIn num.toNat den.toNat = 0 := by
                have := congrArg BitVec.toNat hSi0'
                rw [vk_bv64_ofNat_toNat hSi64, h0N] at this; exact this
              apply hJsi _ m; refine ⟨rfl, ?_, ?_⟩ <;>
                (dsimp only [res, vals, Arg.val]
                 rw [hNotMc, ite_eq_right (by decide), ite_eq_left hDzNe0, hPairEq]
                 dsimp only; rw [ite_eq_left hNumGe, ite_eq_right (fun ⟨_, _, _, h⟩ => h hSi0)]
                 rfl)
            intro hSo2'; dsimp only [Arg.val] at hSo2'
            have hSo2 : vkHlrSignQuadRat ca cb cc num.toNat den.toNat = 2 := by
              have := congrArg BitVec.toNat hSo2'
              rw [vk_bv64_ofNat_toNat hSo64, show (2 : BitVec 64).toNat = 2 from rfl] at this
              exact this
            apply hJsi _ m; refine ⟨rfl, ?_, ?_⟩ <;>
              (dsimp only [res, vals, Arg.val]
               rw [hNotMc, ite_eq_right (by decide), ite_eq_left hDzNe0, hPairEq]
               dsimp only; rw [ite_eq_left hNumGe, ite_eq_right (fun ⟨_, _, h, _⟩ => h hSo2)]; rfl)
          intro hNotOk2'; dsimp only [Arg.val] at hNotOk2'
          have hNotOk2 : ¬ (num.toNat * qb < pb * den.toNat ∨
              (bcl ≠ 0 ∧ num.toNat * qb = pb * den.toNat)) := fun h => by
            rw [ite_eq_left h] at hNotOk2'; exact absurd hNotOk2' (by decide)
          apply hJeq _ m; refine ⟨rfl, ?_, ?_⟩ <;>
            (dsimp only [res, vals, Arg.val]
             rw [hNotMc, ite_eq_right (by decide), ite_eq_left hDzNe0, hPairEq]
             dsimp only; rw [ite_eq_left hNumGe, ite_eq_right (fun ⟨_, h, _, _⟩ => hNotOk2 h)]; rfl)
        intro hNotOk1'; dsimp only [Arg.val] at hNotOk1'
        have hNotOk1 : ¬ (pa * den.toNat < num.toNat * qa ∨
            (acl ≠ 0 ∧ pa * den.toNat = num.toNat * qa)) := fun h => by
          rw [ite_eq_left h] at hNotOk1'; exact absurd hNotOk1' (by decide)
        apply hJeq _ m; refine ⟨rfl, ?_, ?_⟩ <;>
          (dsimp only [res, vals, Arg.val]
           rw [hNotMc, ite_eq_right (by decide), ite_eq_left hDzNe0, hPairEq]
           dsimp only; rw [ite_eq_left hNumGe, ite_eq_right (fun ⟨h, _, _, _⟩ => hNotOk1 h)]; rfl)
      intro hNumLt'; dsimp only [Arg.val] at hNumLt'; rw [h0I] at hNumLt'
      have hNumI : vkHlrInI64 num := by dsimp only [num]; split <;> exact ⟨by omega, by omega⟩
      have hNumLt : ¬ 0 ≤ num := by
        rw [← Bool.not_eq_true, BitVec.sle_iff_toInt_le,
          vk_bv64_ofInt_toInt ⟨by decide, by decide⟩,
          vk_bv64_ofInt_toInt hNumI] at hNumLt'; exact hNumLt'
      have hPairEq : (if dzl < 0 then (ozl, -dzl) else (-ozl, dzl)) = (num, den) := by
        dsimp only [num, den]; split <;> rfl
      apply hJeq0 _ m; refine ⟨rfl, ?_, ?_⟩ <;>
        (dsimp only [res, vals, Arg.val]
         rw [hNotMc, ite_eq_right (by decide), ite_eq_left hDzNe0, hPairEq]
         dsimp only; rw [ite_eq_right hNumLt]; rfl)
    intro Jnd hJnd
    apply vk_wp_jnz_slt
    · intro hNeg'; dsimp only [Arg.val] at hNeg'; rw [h0I] at hNeg'
      have hNeg : dzl < 0 :=
        (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hNeg'
      apply vk_wp_sub_iv; apply hJnd _ m; refine ⟨rfl, ?_, ?_⟩
      · dsimp only [num, vals, Arg.val]; rw [ite_eq_left hNeg]
      dsimp only [den, vals, Arg.val]; rw [ite_eq_left hNeg, vk_bv64_ofInt_neg]
    intro hPos'; dsimp only [Arg.val] at hPos'; rw [h0I] at hPos'
    have hPos : ¬ dzl < 0 := by
      have := (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hPos'
      omega
    apply hJnd _ m; refine ⟨rfl, ?_, ?_⟩
    · dsimp only [num, vals, Arg.val]; rw [ite_eq_right hPos, vk_bv64_ofInt_neg]
    dsimp only [den, vals, Arg.val]; rw [ite_eq_right hPos]
  intro hDz0'; dsimp only [Arg.val] at hDz0'; rw [h0I] at hDz0'
  have hDz0 : dzl = 0 :=
    (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hDz0'
  apply vk_wp_join_id (ts := [i64, i64])
    (P := fun (ocBv, nrBv, ()) m1 =>
      m = m1 ∧ ocBv = BitVec.ofNat 64 res.1 ∧ nrBv = BitVec.ofNat 64 res.2.2)
  · rintro ⟨ocBv, nrBv, ⟨⟩⟩ m1 hp; exact hJt2 _ m1 hp
  intro Jslc hJslc
  apply vk_wp_jnz_eq
  · intro hOz0'; dsimp only [Arg.val] at hOz0'; rw [h0I] at hOz0'
    have hOz0 : ozl = 0 :=
      (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hOz0'
    apply vk_wp_jnz_sgt
    · intro hCaPos'; dsimp only [Arg.val] at hCaPos'; rw [h0I] at hCaPos'
      have hCaPos : 0 < ca :=
        (vk_bv64_ofInt_slt_true ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCaPos'
      apply vk_occ_abs64_wp hcbB
      apply vk_occ_vavb_wp hCmp (by omega) hca2 hcbB hpa hqa hpb hqb
      apply vk_wp_shl_vi; apply vk_wp_or_vv
      apply vk_wp_shl_vi; apply vk_wp_or_vv
      apply vk_wp_shl_vi; apply vk_wp_or_vv
      rw [vk_occ_vavb_flags_bv _ _ (by split <;> decide) (by split <;> split <;> decide),
        vk_occ_abcl_flags_bv acl bcl aEqB hacl hbcl haeq]
      apply vk_occ_torus_slice_quad_wp hCmp hSign hQrc (by omega) hca2 hcbB hccB
        hpa hqa hpb hqb hacl hbcl haeq rfl
      let nr1 := (vkHlrUpwardQuadRoots ca cb cc pa qa acl pb qb bcl aEqB).2
      let nr2 := (vkHlrUpwardQuadRoots ca cb cIn pa qa acl pb qb bcl aEqB).2
      let nrFin := if nr1 > 0 then nr1 else nr2
      have hNr1Le : nr1 ≤ 2 := (vk_occ_upward_le2 _ _ _ _ _ _ _ _ _ _).2
      have hNr2Le : nr2 ≤ 2 := (vk_occ_upward_le2 _ _ _ _ _ _ _ _ _ _).2
      have hNrFinLe : nrFin ≤ 2 := by dsimp only [nrFin]; split <;> omega
      apply vk_wp_join_id (ts := [i64])
        (P := fun (nrBv, ()) m2 => m = m2 ∧ nrBv = BitVec.ofNat 64 nrFin)
      · rintro ⟨nrBv, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
        apply vk_wp_join_id (ts := [i64])
          (P := fun (ocBv, ()) m3 => m = m3 ∧ ocBv = BitVec.ofNat 64 res.1)
        · rintro ⟨ocBv, ⟨⟩⟩ m3 ⟨rfl, rfl⟩
          have hResEq : res = if nrFin > 0 then (1, 0, nrFin) else (0, 0, 0) := by
            dsimp only [res, nrFin, nr1, nr2]
            simp only [hNotMc, Bool.false_eq_true, ↓reduceIte, hDz0, ne_eq,
              not_true_eq_false, hOz0, hCaPos, and_self]
          apply hJslc _ m; refine ⟨rfl, rfl, ?_⟩
          rw [hResEq]; by_cases hp : nrFin > 0
          · rw [ite_eq_left hp]; rfl
          rw [ite_eq_right hp]; have hZ : nrFin = 0 := by omega
          rw [hZ]; rfl
        intro Jocc hJocc
        have hResEq : res = if nrFin > 0 then (1, 0, nrFin) else (0, 0, 0) := by
          dsimp only [res, nrFin, nr1, nr2]
          simp only [hNotMc, Bool.false_eq_true, ↓reduceIte, hDz0, ne_eq,
            not_true_eq_false, hOz0, hCaPos, and_self]
        apply vk_wp_jnz_ugt
        · intro hNrPos'; dsimp only [Arg.val] at hNrPos'
          rw [vk_bv64_ofNat_toNat (by omega), h0N] at hNrPos'
          apply hJocc _ m; refine ⟨rfl, ?_⟩
          rw [hResEq, ite_eq_left hNrPos']; rfl
        intro hNr0'; dsimp only [Arg.val] at hNr0'
        rw [vk_bv64_ofNat_toNat (by omega), h0N] at hNr0'
        apply hJocc _ m; refine ⟨rfl, ?_⟩
        rw [hResEq, ite_eq_right hNr0']; rfl
      intro Jnr2 hJnr2
      apply vk_wp_jnz_eq
      · intro hNr1Eq0'; dsimp only [Arg.val] at hNr1Eq0'
        have hNr1Eq0 : nr1 = 0 := by
          have := congrArg BitVec.toNat hNr1Eq0'
          rw [vk_bv64_ofNat_toNat (by omega), h0N] at this; exact this
        rw [show BitVec.ofNat 64 nr1 = (0 : BitVec 64) by rw [hNr1Eq0]; rfl]
        apply vk_occ_torus_slice_quad_wp hCmp hSign hQrc (by omega) hca2 hcbB hcInB
          hpa hqa hpb hqb hacl hbcl haeq rfl
        apply hJnr2 _ m; refine ⟨rfl, ?_⟩
        dsimp only [nrFin, vals, Arg.val]; rw [ite_eq_right (by omega)]
      intro hNr1Ne0'; dsimp only [Arg.val] at hNr1Ne0'
      have hNr1Pos : nr1 > 0 := by
        have hne : nr1 ≠ 0 := fun h0 => hNr1Ne0' (by dsimp only [nr1] at h0; rw [h0]; rfl)
        omega
      apply hJnr2 _ m; refine ⟨rfl, ?_⟩
      dsimp only [nrFin, vals, Arg.val]; rw [ite_eq_left hNr1Pos]
    intro hCaLe0'; dsimp only [Arg.val] at hCaLe0'; rw [h0I] at hCaLe0'
    have hCaLe0 : ¬ ca > 0 := by
      have := (vk_bv64_ofInt_slt_false ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCaLe0'
      omega
    apply hJslc _ m; refine ⟨rfl, ?_, ?_⟩ <;>
      (dsimp only [res, vals, Arg.val]
       rw [hNotMc, ite_eq_right (by decide), ite_eq_right (by omega),
         ite_eq_right (fun ⟨_, h⟩ => hCaLe0 h)]; rfl)
  intro hOzNe0'; dsimp only [Arg.val] at hOzNe0'; rw [h0I] at hOzNe0'
  have hOzNe0 : ozl ≠ 0 := fun h0 => hOzNe0' (by rw [h0])
  apply hJslc _ m; refine ⟨rfl, ?_, ?_⟩ <;>
    (dsimp only [res, vals, Arg.val]
     rw [hNotMc, ite_eq_right (by decide), ite_eq_right (by omega),
       ite_eq_right (fun ⟨h, _⟩ => hOzNe0 h)]; rfl)

#assert_std3 vk_occ_torus_miss_wp
#assert_std3 vkOccTorusBodyExpr
#assert_std3 vk_occ_torus_body_wp

end LeanQbe.T.Examples.BRep.Proofs
