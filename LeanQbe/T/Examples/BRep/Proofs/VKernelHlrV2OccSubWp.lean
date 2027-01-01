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
# Factored Sub-Block WP Lemmas for `brep_vkhlr_ray_quadric_occlude`
  (`BRep/Proofs/VKernelHlrV2OccSubWp.lean`)

Arch-independent, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`.
Isolates the 4 complex control-flow blocks of `brep_vkhlr_ray_quadric_occlude` into small, fast
sub-lemmas (`<= 250 L` each):
1. `vk_occ_gen_quad_wp` — general upward/downward quadric (`ca != 0`)
2. `vk_occ_torus_miss_wp` — torus bounding-cylinder rejection (`miss_cyl`)
3. `vk_occ_torus_body_wp` — torus equatorial crossing + planar slice + `sro == 0`
4. `vk_occ_clip_wp` — axial slab interval clipping (`vkHlrClipInterval`)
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

/-! ## 1. General Quadric (`ca != 0`) Block -/

public theorem vk_occ_gen_quad_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec)
    (hSign : Γ.Has "brep_vkhlr_sign_quad_rat" brepVkHlrSignQuadRatSpec)
    (hQrc : Γ.Has "brep_vkhlr_quad_root_count" brepVkHlrQuadRootCountSpec)
    {ca cb cc : Int} {pa qa acl pb qb bcl aEqB : Nat}
    (hcaNe0 : ca ≠ 0)
    (hcaB : -(2 ^ 60 : Int) ≤ ca ∧ ca ≤ 2 ^ 60)
    (hcbB : -(2 ^ 60 : Int) ≤ cb ∧ cb ≤ 2 ^ 60)
    (hccB : -(2 ^ 60 : Int) ≤ cc ∧ cc ≤ 2 ^ 60)
    (hpa : pa ≤ 2 ^ 24) (hqa : qa ≤ 2 ^ 24) (hpb : pb ≤ 2 ^ 24) (hqb : qb ≤ 2 ^ 24)
    (hacl : acl ≤ 1) (hbcl : bcl ≤ 1) (haeq : aEqB ≤ 1)
    {J : Cont [i64, i64, i64]}
    (hJ :
      let ap := if ca < 0 then -ca else ca
      let bp := if ca < 0 then -cb else cb
      let cp := if ca < 0 then -cc else cc
      let (dn, nr) := vkHlrUpwardQuadRoots ap bp cp pa qa acl pb qb bcl aEqB
      let occ : Nat := if nr > 0 then 1 else 0
      J (BitVec.ofNat 64 occ, BitVec.ofNat 64 dn, BitVec.ofNat 64 nr, ()) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun p =>
        Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pab =>
          Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pd =>
            Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pon =>
              Expr.jump J (Arg.var pon.1, Arg.var pd.1, Arg.var pon.2.1, ()))
              Blocks.nil) fun J4g =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var pd.1, Arg.imm 0, ()) } fun hd0 =>
            Expr.jnz (Arg.var hd0.1)
              (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                 "brep_vkhlr_sign_quad_rat"
                 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
                  Arg.var (BitVec.ofNat 64 pa), Arg.var (BitVec.ofNat 64 qa), ()) fun psa =>
               Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                 "brep_vkhlr_sign_quad_rat"
                 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
                  Arg.var (BitVec.ofNat 64 pb), Arg.var (BitVec.ofNat 64 qb), ()) fun psb =>
               Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pvv =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                             args := (Arg.var pvv.2.1, Arg.imm 1, ()) } fun s1 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                             args := (Arg.var pvv.1, Arg.var s1.1, ()) } fun fv =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                             args := (Arg.var (BitVec.ofNat 64 bcl), Arg.imm 1, ()) } fun s2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                             args := (Arg.var (BitVec.ofNat 64 acl), Arg.var s2.1, ()) } fun fc0 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                             args := (Arg.var (BitVec.ofNat 64 aEqB), Arg.imm 2, ()) } fun s3 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                             args := (Arg.var fc0.1, Arg.var s3.1, ()) } fun fc =>
                 Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                   "brep_vkhlr_quad_root_count"
                   (Arg.var psa.1, Arg.var psb.1, Arg.var fv.1, Arg.var fc.1,
                    Arg.var pd.2.1, ()) fun pnr =>
                 Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pocc =>
                   Expr.jump J4g.1 (Arg.var pocc.1, Arg.var pnr.1, ())) Blocks.nil) fun Jocc =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                             args := (Arg.var pnr.1, Arg.imm 0, ()) } fun hpos =>
                 Expr.jnz (Arg.var hpos.1)
                   (Expr.jump Jocc.1 (Arg.imm 1, ())) (Expr.jump Jocc.1 (Arg.imm 0, ())))
                 Blocks.nil) fun Jvv =>
               Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                           args := (Arg.var p.2.1, Arg.imm 0, ()) } fun pbneg =>
               Expr.jnz (Arg.var pbneg.1)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                              args := (Arg.imm 0, Arg.var p.2.1, ()) } fun nb =>
                  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pva =>
                    Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pvb =>
                      Expr.jump Jvv.1 (Arg.var pva.1, Arg.var pvb.1, ())) Blocks.nil) fun Jb =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.imm 2, Arg.var p.1, ()) } fun t2a =>
                    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_cmp_mul_u64"
                      (Arg.var nb.1, Arg.var (BitVec.ofNat 64 qb), Arg.var (BitVec.ofNat 64 pb),
                       Arg.var t2a.1, ()) fun cr =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                args := (Arg.var cr.1, Arg.imm 1, ()) } fun c1 =>
                    Expr.jnz (Arg.var c1.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                      (Expr.jump Jb.1 (Arg.imm 0, ())))
                    Blocks.nil) fun Ja =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.imm 2, Arg.var p.1, ()) } fun t2a =>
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
                                 args := (Arg.var p.2.1, Arg.imm 0, ()) } fun cb =>
                     Expr.jnz (Arg.var cb.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                       (Expr.jump Jb.1 (Arg.imm 0, ())))))
              (Expr.jump J4g.1 (Arg.imm 0, Arg.imm 0, ())))
            Blocks.nil) fun Jdz =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                      args := (Arg.var p.2.2.1, Arg.imm 0, ()) } fun hcp =>
          Expr.jnz (Arg.var hcp.1)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.imm 4, Arg.var p.1, ()) } fun p4a =>
             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_cmp_mul_u64"
               (Arg.var pab.1, Arg.var pab.1, Arg.var p4a.1, Arg.var p.2.2.1, ()) fun pdc =>
             Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pd2 =>
               Expr.jump Jdz.1 (Arg.var pd2.1, Arg.var pd2.2.1, ())) Blocks.nil) fun Jdz2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var pdc.1, Arg.imm 1, ()) } fun hd1 =>
             Expr.jnz (Arg.var hd1.1) (Expr.jump Jdz2.1 (Arg.imm 1, Arg.imm 0, ()))
               (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pdz =>
                  Expr.jump Jdz2.1 (Arg.imm 0, Arg.var pdz.1, ())) Blocks.nil) fun Jdz3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var pdc.1, Arg.imm 0, ()) } fun hd0 =>
                Expr.jnz (Arg.var hd0.1) (Expr.jump Jdz3.1 (Arg.imm 1, ()))
                  (Expr.jump Jdz3.1 (Arg.imm 0, ()))))
            (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pdz =>
               Expr.jump Jdz.1 (Arg.imm 0, Arg.var pdz.1, ())) Blocks.nil) fun Jdz1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var p.2.2.1, Arg.imm 0, ()) } fun hc0 =>
             Expr.jnz (Arg.var hc0.1)
               (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var p.2.1, Arg.imm 0, ()) } fun hb0 =>
                Expr.jnz (Arg.var hb0.1) (Expr.jump Jdz1.1 (Arg.imm 1, ()))
                  (Expr.jump Jdz1.1 (Arg.imm 0, ())))
               (Expr.jump Jdz1.1 (Arg.imm 0, ()))))
          Blocks.nil) fun Jab =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                    args := (Arg.var p.2.1, Arg.imm 0, ()) } fun hbn =>
        Expr.jnz (Arg.var hbn.1)
          (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.imm 0, Arg.var p.2.1, ()) } fun nbp =>
           Expr.jump Jab.1 (Arg.var nbp.1, ()))
          (Expr.jump Jab.1 (Arg.var p.2.1, ()))) Blocks.nil) fun Jflip =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 ca), Arg.imm 0, ()) } fun han =>
        Expr.jnz (Arg.var han.1)
          (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 ca), ()) } fun na =>
           Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 cb), ()) } fun nb =>
           Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 cc), ()) } fun nc =>
           Expr.jump Jflip.1 (Arg.var na.1, Arg.var nb.1, Arg.var nc.1, ()))
          (Expr.jump Jflip.1 (Arg.var (BitVec.ofInt 64 ca), Arg.var (BitVec.ofInt 64 cb),
            Arg.var (BitVec.ofInt 64 cc), ()))) m := by
  have h0I : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  let ap := if ca < 0 then -ca else ca
  let bp := if ca < 0 then -cb else cb
  let cp := if ca < 0 then -cc else cc
  have hap1 : 1 ≤ ap := by dsimp only [ap]; split <;> omega
  have hap2 : ap ≤ 2 ^ 60 := by dsimp only [ap]; split <;> omega
  have hbpB : -(2 ^ 60 : Int) ≤ bp ∧ bp ≤ 2 ^ 60 := by dsimp only [bp]; split <;> omega
  have hcpB : -(2 ^ 60 : Int) ≤ cp ∧ cp ≤ 2 ^ 60 := by dsimp only [cp]; split <;> omega
  let dnM : Nat := if cp > 0 ∧ bp * bp < 4 * ap * cp then 1 else 0
  let dzM : Nat := if (cp > 0 ∧ bp * bp = 4 * ap * cp) ∨ (cp = 0 ∧ bp = 0) then 1 else 0
  let up := vkHlrUpwardQuadRoots ap bp cp pa qa acl pb qb bcl aEqB
  let occM : Nat := if up.2 > 0 then 1 else 0
  have hDnEq : up.1 = dnM := by
    dsimp only [up, dnM]; unfold vkHlrUpwardQuadRoots; dsimp only
    by_cases h : cp > 0 ∧ bp * bp < 4 * ap * cp <;> simp [h]
  apply vk_wp_join_id (ts := [i64, i64, i64])
    (P := fun (aBv, bBv, cBv, ()) m1 =>
      m = m1 ∧ aBv = BitVec.ofInt 64 ap ∧ bBv = BitVec.ofInt 64 bp ∧ cBv = BitVec.ofInt 64 cp)
  · rintro ⟨aBv, bBv, cBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl⟩
    apply vk_occ_abs64_wp hbpB
    apply vk_wp_join_id (ts := [i64, i64])
      (P := fun (dnBv, dzBv, ()) m2 =>
        m = m2 ∧ dnBv = BitVec.ofNat 64 dnM ∧ dzBv = BitVec.ofNat 64 dzM)
    · rintro ⟨dnBv, dzBv, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl⟩
      apply vk_wp_join_id (ts := [i64, i64])
        (P := fun (ocBv, nrBv, ()) m3 =>
          m = m3 ∧ ocBv = BitVec.ofNat 64 occM ∧ nrBv = BitVec.ofNat 64 up.2)
      · rintro ⟨ocBv, nrBv, ⟨⟩⟩ m3 ⟨rfl, rfl, rfl⟩
        rw [← hDnEq]; exact hJ
      intro J4g hJ4g
      apply vk_wp_jnz_eq
      · intro hDn0'; dsimp only [Arg.val] at hDn0'
        have hNotDn : ¬ (cp > 0 ∧ bp * bp < 4 * ap * cp) := fun h => by
          dsimp only [dnM] at hDn0'; rw [ite_eq_left h] at hDn0'; exact absurd hDn0' (by decide)
        have hapI := vk_bv64_ofInt_toInt (v := ap) ⟨by omega, by omega⟩
        have hbpI := vk_bv64_ofInt_toInt (v := bp) ⟨by omega, by omega⟩
        have hcpI := vk_bv64_ofInt_toInt (v := cp) ⟨by omega, by omega⟩
        apply vk_wp_call5_vvvvv hSign
        refine ⟨by rw [hapI]; omega, by rw [hapI]; omega, by rw [hbpI]; omega,
          by rw [hbpI]; omega, by rw [hcpI]; omega, by rw [hcpI]; omega,
          by rw [vk_bv64_ofNat_toNat (by omega)]; exact hpa,
          by rw [vk_bv64_ofNat_toNat (by omega)]; exact hqa, ?_⟩
        rw [hapI, hbpI, hcpI, vk_bv64_ofNat_toNat (by omega), vk_bv64_ofNat_toNat (by omega)]
        apply vk_wp_call5_vvvvv hSign
        refine ⟨by rw [hapI]; omega, by rw [hapI]; omega, by rw [hbpI]; omega,
          by rw [hbpI]; omega, by rw [hcpI]; omega, by rw [hcpI]; omega,
          by rw [vk_bv64_ofNat_toNat (by omega)]; exact hpb,
          by rw [vk_bv64_ofNat_toNat (by omega)]; exact hqb, ?_⟩
        rw [hapI, hbpI, hcpI, vk_bv64_ofNat_toNat (by omega), vk_bv64_ofNat_toNat (by omega)]
        apply vk_occ_vavb_wp hCmp hap1 hap2 hbpB hpa hqa hpb hqb
        apply vk_wp_shl_vi; apply vk_wp_or_vv
        apply vk_wp_shl_vi; apply vk_wp_or_vv
        apply vk_wp_shl_vi; apply vk_wp_or_vv
        rw [vk_occ_vavb_flags_bv _ _ (by split <;> decide) (by split <;> split <;> decide),
          vk_occ_abcl_flags_bv acl bcl aEqB hacl hbcl haeq]
        apply vk_wp_call5_vvvvv hQrc; dsimp only [brepVkHlrQuadRootCountSpec]
        have hsa64 : vkHlrSignQuadRat ap bp cp pa qa < 2 ^ 64 := by
          unfold vkHlrSignQuadRat; dsimp only; split <;> (try split) <;> decide
        have hsb64 : vkHlrSignQuadRat ap bp cp pb qb < 2 ^ 64 := by
          unfold vkHlrSignQuadRat; dsimp only; split <;> (try split) <;> decide
        have hfv64 : ((if bp < 0 ∧ pa * (2 * ap.toNat) < (-bp).toNat * qa then 1 else 0) |||
            ((if bp < 0 then if (-bp).toNat * qb < pb * (2 * ap.toNat) then 1 else 0
              else if pb > 0 ∨ bp > 0 then 1 else 0) <<< 1)) < 2 ^ 64 := by
          split <;> split <;> (try split) <;> decide
        have hfc64 : (acl ||| (bcl <<< 1) ||| (aEqB <<< 2)) < 2 ^ 64 := by
          rcases (show acl = 0 ∨ acl = 1 by omega) with rfl | rfl <;>
            rcases (show bcl = 0 ∨ bcl = 1 by omega) with rfl | rfl <;>
            rcases (show aEqB = 0 ∨ aEqB = 1 by omega) with rfl | rfl <;> decide
        have hdz64 : dzM < 2 ^ 64 := by dsimp only [dzM]; split <;> decide
        rw [vk_bv64_ofNat_toNat hsa64, vk_bv64_ofNat_toNat hsb64, vk_bv64_ofNat_toNat hfv64,
          vk_bv64_ofNat_toNat hfc64, vk_bv64_ofNat_toNat hdz64]
        have hNrEq : vkHlrQuadRootCount (vkHlrSignQuadRat ap bp cp pa qa)
            (vkHlrSignQuadRat ap bp cp pb qb)
            ((if bp < 0 ∧ pa * (2 * ap.toNat) < (-bp).toNat * qa then 1 else 0) |||
              ((if bp < 0 then if (-bp).toNat * qb < pb * (2 * ap.toNat) then 1 else 0
                else if pb > 0 ∨ bp > 0 then 1 else 0) <<< 1))
            (acl ||| (bcl <<< 1) ||| (aEqB <<< 2)) dzM = up.2 := by
          dsimp only [up, dzM]; unfold vkHlrUpwardQuadRoots
          simp only [hNotDn, ↓reduceIte, ne_eq, not_true_eq_false]
        rw [hNrEq]
        have hUpLe : up.2 ≤ 2 := (vk_occ_upward_le2 ap bp cp pa qa acl pb qb bcl aEqB).2
        have hUp1Z : up.1 = 0 := by rw [hDnEq]; dsimp only [dnM]; rw [ite_eq_right hNotDn]
        apply vk_wp_join_id (ts := [i64])
          (P := fun (ocBv, ()) m4 => m = m4 ∧ ocBv = BitVec.ofNat 64 occM)
        · rintro ⟨ocBv, ⟨⟩⟩ m4 ⟨rfl, rfl⟩; exact hJ4g _ m ⟨rfl, rfl, rfl⟩
        intro Jocc hJocc
        apply vk_wp_jnz_ugt
        · intro hPos'; dsimp only [Arg.val] at hPos'
          rw [vk_bv64_ofNat_toNat (by omega), h0N] at hPos'
          apply hJocc _ m; refine ⟨rfl, ?_⟩
          dsimp only [occM, vals, Arg.val]; simp only [hPos', ↓reduceIte]; rfl
        intro hZero'; dsimp only [Arg.val] at hZero'
        rw [vk_bv64_ofNat_toNat (by omega), h0N] at hZero'
        apply hJocc _ m; refine ⟨rfl, ?_⟩
        dsimp only [occM, vals, Arg.val]; simp only [hZero', ↓reduceIte]; rfl
      intro hDnNe0'; dsimp only [Arg.val] at hDnNe0'
      have hDn : cp > 0 ∧ bp * bp < 4 * ap * cp := Classical.byContradiction fun hn => by
        dsimp only [dnM] at hDnNe0'; rw [ite_eq_right hn] at hDnNe0'; exact hDnNe0' rfl
      have hUp1 : up = (1, 0) := by
        dsimp only [up]; unfold vkHlrUpwardQuadRoots; simp [hDn]
      apply hJ4g _ m; refine ⟨rfl, ?_, ?_⟩ <;>
        (dsimp only [occM, vals, Arg.val]; rw [hUp1]; simp)
    intro Jdz hJdz
    apply vk_wp_jnz_sgt
    · intro hCpPos'; dsimp only [Arg.val] at hCpPos'; rw [h0I] at hCpPos'
      have hCpPos : cp > 0 :=
        (vk_bv64_ofInt_slt_true ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCpPos'
      apply vk_wp_mul_iv; apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
      have hD := vk_occ_upward_disc_cmp hap1 hap2 hbpB hCpPos hcpB.2
      dsimp only at hD
      apply vk_wp_join_id (ts := [i64, i64])
        (P := fun (dnBv, dzBv, ()) m2 =>
          m = m2 ∧ dnBv = BitVec.ofNat 64 dnM ∧ dzBv = BitVec.ofNat 64 dzM)
      · rintro ⟨dnBv, dzBv, ⟨⟩⟩ m2 hp; exact hJdz _ m2 hp
      intro Jdz2 hJdz2
      apply vk_wp_jnz_eq
      · intro h1'; dsimp only [Arg.val] at h1'
        have hlt : bp * bp < 4 * ap * cp := hD.1.mp (Classical.byContradiction fun hn => by
          unfold vkHlrCmpMulNat at h1'; rw [ite_eq_right hn] at h1'
          split at h1' <;> exact absurd h1' (by decide))
        apply hJdz2 _ m; refine ⟨rfl, ?_, ?_⟩
        · dsimp only [dnM, vals, Arg.val]; rw [ite_eq_left ⟨hCpPos, hlt⟩]; rfl
        dsimp only [dzM, vals, Arg.val]; rw [ite_eq_right (by omega)]; rfl
      intro hne1'; dsimp only [Arg.val] at hne1'
      have hnl : ¬ bp * bp < 4 * ap * cp := fun h => by
        unfold vkHlrCmpMulNat at hne1'; rw [ite_eq_left (hD.1.mpr h)] at hne1'; exact hne1' rfl
      apply vk_wp_join_id (ts := [i64])
        (P := fun (dzBv, ()) m2 => m = m2 ∧ dzBv = BitVec.ofNat 64 dzM)
      · rintro ⟨dzBv, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
        apply hJdz2 _ m; refine ⟨rfl, ?_, rfl⟩
        dsimp only [dnM, vals, Arg.val]; rw [ite_eq_right (by omega)]; rfl
      intro Jdz3 hJdz3
      apply vk_wp_jnz_eq
      · intro h0'; dsimp only [Arg.val] at h0'
        have heq : bp * bp = 4 * ap * cp := Classical.byContradiction fun hn => by
          unfold vkHlrCmpMulNat at h0'
          rw [ite_eq_right (fun h => hnl (hD.1.mp h))] at h0'
          have hgt' := hD.2.1.mpr (show 4 * ap * cp < bp * bp by omega)
          rw [ite_eq_left hgt'] at h0'; exact absurd h0' (by decide)
        apply hJdz3 _ m; refine ⟨rfl, ?_⟩
        dsimp only [dzM, vals, Arg.val]; rw [ite_eq_left (Or.inl ⟨hCpPos, heq⟩)]; rfl
      intro hne0'; dsimp only [Arg.val] at hne0'
      have hne : bp * bp ≠ 4 * ap * cp := fun he => by
        unfold vkHlrCmpMulNat at hne0'
        rw [ite_eq_right (fun h => hnl (hD.1.mp h))] at hne0'
        have hng : ¬ ((BitVec.ofNat 64 bp.natAbs).toNat *
            (BitVec.ofNat 64 bp.natAbs).toNat >
            (4 * BitVec.ofInt 64 ap).toNat * (BitVec.ofInt 64 cp).toNat) := fun h => by
          have := hD.2.1.mp h; omega
        rw [ite_eq_right hng] at hne0'; exact hne0' rfl
      apply hJdz3 _ m; refine ⟨rfl, ?_⟩
      dsimp only [dzM, vals, Arg.val]; rw [ite_eq_right (by omega)]; rfl
    intro hCpLe0'; dsimp only [Arg.val] at hCpLe0'; rw [h0I] at hCpLe0'
    have hCpLe0 : cp ≤ 0 :=
      (vk_bv64_ofInt_slt_false ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hCpLe0'
    apply vk_wp_join_id (ts := [i64])
      (P := fun (dzBv, ()) m2 => m = m2 ∧ dzBv = BitVec.ofNat 64 dzM)
    · rintro ⟨dzBv, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
      apply hJdz _ m; refine ⟨rfl, ?_, rfl⟩
      dsimp only [dnM, vals, Arg.val]; rw [ite_eq_right (by omega)]; rfl
    intro Jdz1 hJdz1
    apply vk_wp_jnz_eq
    · intro hCp0'; dsimp only [Arg.val] at hCp0'; rw [h0I] at hCp0'
      have hCp0 : cp = 0 :=
        (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hCp0'
      apply vk_wp_jnz_eq
      · intro hBp0'; dsimp only [Arg.val] at hBp0'; rw [h0I] at hBp0'
        have hBp0 : bp = 0 :=
          (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hBp0'
        apply hJdz1 _ m; refine ⟨rfl, ?_⟩
        dsimp only [dzM, vals, Arg.val]; rw [ite_eq_left (Or.inr ⟨hCp0, hBp0⟩)]; rfl
      intro hBpNe0'; dsimp only [Arg.val] at hBpNe0'; rw [h0I] at hBpNe0'
      have hBpNe0 : bp ≠ 0 := fun h => hBpNe0' (by rw [h])
      apply hJdz1 _ m; refine ⟨rfl, ?_⟩
      dsimp only [dzM, vals, Arg.val]; rw [ite_eq_right (by omega)]; rfl
    intro hCpNe0'; dsimp only [Arg.val] at hCpNe0'; rw [h0I] at hCpNe0'
    have hCpNe0 : cp ≠ 0 := fun h => hCpNe0' (by rw [h])
    apply hJdz1 _ m; refine ⟨rfl, ?_⟩
    dsimp only [dzM, vals, Arg.val]; rw [ite_eq_right (by omega)]; rfl
  intro Jflip hJflip
  apply vk_wp_jnz_slt
  · intro hNeg'; dsimp only [Arg.val] at hNeg'; rw [h0I] at hNeg'
    have hNeg : ca < 0 :=
      (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hNeg'
    apply vk_wp_sub_iv; apply vk_wp_sub_iv; apply vk_wp_sub_iv
    apply hJflip _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      (dsimp only [ap, bp, cp, vals, Arg.val]; rw [ite_eq_left hNeg, vk_bv64_ofInt_neg])
  intro hPos'; dsimp only [Arg.val] at hPos'; rw [h0I] at hPos'
  have hPos : ¬ ca < 0 := by
    have := (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hPos'
    omega
  apply hJflip _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    (dsimp only [ap, bp, cp, vals, Arg.val]; rw [ite_eq_right hPos])

/-! ## 2. Axial Slab Interval Clipping (`vkHlrClipInterval`) Block -/

public abbrev vkOccClipExpr {rs : List Ty}
    (ozl dzl ezLo ezHi : Int) (tNum tDen effSlab : Nat)
    (body : Tup Val [i64, i64, i64, i64, i64, i64, i64, i64] → Expr Val Cont rs) :
    Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64]])
    (fun _ => Blocks.cons body Blocks.nil) fun J2 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                args := (Arg.var (BitVec.ofNat 64 effSlab), Arg.imm 0, ()) } fun hef =>
    Expr.jnz (Arg.var hef.1)
          (Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64]]) (fun _ => Blocks.cons
            (fun p =>
              Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pq =>
                Expr.jump J2.1 (Arg.var pq.1, Arg.var p.2.1, Arg.var p.2.2.1,
                  Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1,
                  Arg.var p.2.2.2.2.2.2.1, Arg.var pq.2.1, ())) Blocks.nil) fun J2b =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var p.1, Arg.imm 0, ()) } fun hem =>
              Expr.jnz (Arg.var hem.1)
                (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_cmp_mul_u64"
                   (Arg.var p.2.1, Arg.var p.2.2.2.2.2.1, Arg.var p.2.2.2.2.1,
                    Arg.var p.2.2.1, ()) fun pcab =>
                 Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pq =>
                   Expr.jump J2b.1 (Arg.var pq.1, Arg.var pq.2.1, ())) Blocks.nil) fun J2c =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                             args := (Arg.var pcab.1, Arg.imm 2, ()) } fun hc2 =>
                 Expr.jnz (Arg.var hc2.1) (Expr.jump J2c.1 (Arg.imm 1, Arg.imm 0, ()))
                   (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pq =>
                      Expr.jump J2c.1 (Arg.var pq.1, Arg.var pq.2.1, ())) Blocks.nil) fun J2d =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                args := (Arg.var pcab.1, Arg.imm 0, ()) } fun hc0 =>
                    Expr.jnz (Arg.var hc0.1)
                      (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pq =>
                         Expr.jump J2d.1 (Arg.var pq.1, Arg.var pq.2.1, ())) Blocks.nil) fun J2e =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                   args := (Arg.var p.2.2.2.1, Arg.imm 0, ()) } fun ha1 =>
                       Expr.jnz (Arg.var ha1.1)
                         (Expr.let_ { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                      args := (Arg.var p.2.2.2.2.2.2.1, Arg.imm 0, ()) } fun hb1 =>
                          Expr.jnz (Arg.var hb1.1) (Expr.jump J2e.1 (Arg.var p.1, Arg.imm 1, ()))
                            (Expr.jump J2e.1 (Arg.imm 1, Arg.imm 0, ())))
                         (Expr.jump J2e.1 (Arg.imm 1, Arg.imm 0, ())))
                      (Expr.jump J2d.1 (Arg.var p.1, Arg.imm 0, ()))))
                (Expr.jump J2b.1 (Arg.var p.1, Arg.imm 0, ()))) Blocks.nil) fun Jpre =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofInt 64 ezLo),
                                Arg.var (BitVec.ofInt 64 ezHi), ()) } fun hgt =>
           Expr.jnz (Arg.var hgt.1)
             (Expr.jump Jpre.1 (Arg.imm 1, Arg.imm 0, Arg.imm 1, Arg.imm 0,
               Arg.var (BitVec.ofNat 64 tNum), Arg.var (BitVec.ofNat 64 tDen), Arg.imm 0, ()))
             (Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64]]) (fun _ => Blocks.cons
                (fun p => Expr.jump Jpre.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
                  Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1,
                  Arg.var p.2.2.2.2.2.2.1, ())) Blocks.nil) fun Jpre1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var (BitVec.ofInt 64 dzl), Arg.imm 0, ()) } fun hdz0 =>
              Expr.jnz (Arg.var hdz0.1)
                (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pem =>
                   Expr.jump Jpre1.1 (Arg.var pem.1, Arg.imm 0, Arg.imm 1, Arg.imm 0,
                     Arg.var (BitVec.ofNat 64 tNum), Arg.var (BitVec.ofNat 64 tDen),
                     Arg.imm 0, ())) Blocks.nil) fun Jem1 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                             args := (Arg.var (BitVec.ofInt 64 ozl),
                                      Arg.var (BitVec.ofInt 64 ezLo), ()) } fun hlt =>
                 Expr.jnz (Arg.var hlt.1) (Expr.jump Jem1.1 (Arg.imm 1, ()))
                   (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                                args := (Arg.var (BitVec.ofInt 64 ozl),
                                         Arg.var (BitVec.ofInt 64 ezHi), ()) } fun hgt2 =>
                    Expr.jnz (Arg.var hgt2.1) (Expr.jump Jem1.1 (Arg.imm 1, ()))
                      (Expr.jump Jem1.1 (Arg.imm 0, ()))))
                (Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64]]) (fun _ => Blocks.cons
                   (fun p => Expr.jump Jpre1.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
                     Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1,
                     Arg.var p.2.2.2.2.2.2.1, ())) Blocks.nil) fun Jpre2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                             args := (Arg.var (BitVec.ofInt 64 dzl), Arg.imm 0, ()) } fun hdzp =>
                 Expr.jnz (Arg.var hdzp.1)
                   (Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun ppa =>
                      Expr.group (sig := [[i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun p4 =>
                        Expr.jump Jpre2.1 (Arg.var p4.1, Arg.var ppa.1, Arg.var ppa.2.1,
                          Arg.var ppa.2.2.1, Arg.var p4.2.1, Arg.var p4.2.2.1,
                          Arg.var p4.2.2.2.1, ())) Blocks.nil) fun Jp4 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sle i64 Ty.bool rfl,
                                  args := (Arg.var (BitVec.ofInt 64 ezHi),
                                           Arg.var (BitVec.ofInt 64 ozl), ()) } fun hle =>
                      Expr.jnz (Arg.var hle.1)
                        (Expr.jump Jp4.1 (Arg.imm 1, Arg.var (BitVec.ofNat 64 tNum),
                          Arg.var (BitVec.ofNat 64 tDen), Arg.imm 0, ()))
                        (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                     args := (Arg.var (BitVec.ofInt 64 ezHi),
                                              Arg.var (BitVec.ofInt 64 ozl), ()) } fun psh =>
                         Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun p3 =>
                           Expr.jump Jp4.1 (Arg.imm 0, Arg.var p3.1, Arg.var p3.2.1,
                             Arg.var p3.2.2.1, ())) Blocks.nil) fun Jpb =>
                         Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                           "brep_vkhlr_cmp_mul_u64"
                           (Arg.var psh.1, Arg.var (BitVec.ofNat 64 tDen),
                            Arg.var (BitVec.ofNat 64 tNum),
                            Arg.var (BitVec.ofInt 64 dzl), ()) fun pcr =>
                         Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                     args := (Arg.var pcr.1, Arg.imm 1, ()) } fun hc1 =>
                         Expr.jnz (Arg.var hc1.1)
                           (Expr.jump Jpb.1 (Arg.var psh.1, Arg.var (BitVec.ofInt 64 dzl),
                             Arg.imm 1, ()))
                           (Expr.jump Jpb.1 (Arg.var (BitVec.ofNat 64 tNum),
                             Arg.var (BitVec.ofNat 64 tDen), Arg.imm 0, ()))))
                      Blocks.nil) fun Jpa =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                                args := (Arg.var (BitVec.ofInt 64 ezLo),
                                         Arg.var (BitVec.ofInt 64 ozl), ()) } fun hgt3 =>
                    Expr.jnz (Arg.var hgt3.1)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                   args := (Arg.var (BitVec.ofInt 64 ezLo),
                                            Arg.var (BitVec.ofInt 64 ozl), ()) } fun d0 =>
                       Expr.jump Jpa.1 (Arg.var d0.1, Arg.var (BitVec.ofInt 64 dzl),
                         Arg.imm 1, ()))
                      (Expr.jump Jpa.1 (Arg.imm 0, Arg.imm 1, Arg.imm 0, ())))
                   (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 dzl), ()) } fun pndz =>
                    Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun ppa =>
                      Expr.group (sig := [[i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun p4 =>
                        Expr.jump Jpre2.1 (Arg.var p4.1, Arg.var ppa.1, Arg.var ppa.2.1,
                          Arg.var ppa.2.2.1, Arg.var p4.2.1, Arg.var p4.2.2.1,
                          Arg.var p4.2.2.2.1, ())) Blocks.nil) fun Jp4 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sle i64 Ty.bool rfl,
                                  args := (Arg.var (BitVec.ofInt 64 ozl),
                                           Arg.var (BitVec.ofInt 64 ezLo), ()) } fun hle =>
                      Expr.jnz (Arg.var hle.1)
                        (Expr.jump Jp4.1 (Arg.imm 1, Arg.var (BitVec.ofNat 64 tNum),
                          Arg.var (BitVec.ofNat 64 tDen), Arg.imm 0, ()))
                        (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                     args := (Arg.var (BitVec.ofInt 64 ozl),
                                              Arg.var (BitVec.ofInt 64 ezLo), ()) } fun psh =>
                         Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun p3 =>
                           Expr.jump Jp4.1 (Arg.imm 0, Arg.var p3.1, Arg.var p3.2.1,
                             Arg.var p3.2.2.1, ())) Blocks.nil) fun Jpb =>
                         Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                           "brep_vkhlr_cmp_mul_u64"
                           (Arg.var psh.1, Arg.var (BitVec.ofNat 64 tDen),
                            Arg.var (BitVec.ofNat 64 tNum), Arg.var pndz.1, ()) fun pcr =>
                         Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                     args := (Arg.var pcr.1, Arg.imm 1, ()) } fun hc1 =>
                         Expr.jnz (Arg.var hc1.1)
                           (Expr.jump Jpb.1 (Arg.var psh.1, Arg.var pndz.1, Arg.imm 1, ()))
                           (Expr.jump Jpb.1 (Arg.var (BitVec.ofNat 64 tNum),
                             Arg.var (BitVec.ofNat 64 tDen), Arg.imm 0, ()))))
                      Blocks.nil) fun Jpa =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                                args := (Arg.var (BitVec.ofInt 64 ozl),
                                         Arg.var (BitVec.ofInt 64 ezHi), ()) } fun hgt3 =>
                    Expr.jnz (Arg.var hgt3.1)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                   args := (Arg.var (BitVec.ofInt 64 ozl),
                                            Arg.var (BitVec.ofInt 64 ezHi), ()) } fun d0 =>
                       Expr.jump Jpa.1 (Arg.var d0.1, Arg.var pndz.1, Arg.imm 1, ()))
                      (Expr.jump Jpa.1 (Arg.imm 0, Arg.imm 1, Arg.imm 0, ()))))))
      (Expr.jump J2.1 (Arg.imm 0, Arg.imm 0, Arg.imm 1, Arg.imm 0,
        Arg.var (BitVec.ofNat 64 tNum), Arg.var (BitVec.ofNat 64 tDen),
        Arg.imm 0, Arg.imm 0, ()))

private abbrev vkOccClipPre (ozl dzl ezLo ezHi : Int) (tNum tDen : Nat) :
    Bool × Nat × Nat × Nat × Nat × Nat × Nat :=
  if ezLo > ezHi then (true, 0, 1, 0, tNum, tDen, 0)
  else if dzl = 0 then (decide (ozl < ezLo ∨ ozl > ezHi), 0, 1, 0, tNum, tDen, 0)
  else if dzl > 0 then
    let (pa1, qa1, acl1) := if ezLo > ozl then ((ezLo - ozl).toNat, dzl.toNat, 1) else (0, 1, 0)
    if ezHi ≤ ozl then (true, pa1, qa1, acl1, tNum, tDen, 0)
    else
      let sh := (ezHi - ozl).toNat
      if sh * tDen < tNum * dzl.toNat then (false, pa1, qa1, acl1, sh, dzl.toNat, 1)
      else (false, pa1, qa1, acl1, tNum, tDen, 0)
  else
    let ndz := (-dzl).toNat
    let (pa1, qa1, acl1) := if ozl > ezHi then ((ozl - ezHi).toNat, ndz, 1) else (0, 1, 0)
    if ozl ≤ ezLo then (true, pa1, qa1, acl1, tNum, tDen, 0)
    else
      let sh := (ozl - ezLo).toNat
      if sh * tDen < tNum * ndz then (false, pa1, qa1, acl1, sh, ndz, 1)
      else (false, pa1, qa1, acl1, tNum, tDen, 0)

private theorem vk_occ_clip_pre_props {ozl dzl ezLo ezHi : Int} {tNum tDen effSlab : Nat}
    (hoz : -(524288 : Int) ≤ ozl ∧ ozl ≤ 524288)
    (hdz : -(16384 : Int) ≤ dzl ∧ dzl ≤ 16384)
    (htn : 1 ≤ tNum ∧ tNum ≤ 4096) (htd : 1 ≤ tDen ∧ tDen ≤ 64)
    (hEffNe0 : effSlab ≠ 0)
    (hEz : -(524288 : Int) ≤ ezLo ∧ ezLo ≤ 524288 ∧ -(524288 : Int) ≤ ezHi ∧ ezHi ≤ 524288) :
    let pre := vkOccClipPre ozl dzl ezLo ezHi tNum tDen
    let clip := vkHlrClipInterval ozl dzl tNum tDen effSlab ezLo ezHi
    (pre.2.1 ≤ 2 ^ 24 ∧ pre.2.2.1 ≤ 2 ^ 24 ∧ pre.2.2.2.1 ≤ 1 ∧
      pre.2.2.2.2.1 ≤ 2 ^ 24 ∧ pre.2.2.2.2.2.1 ≤ 2 ^ 24 ∧ pre.2.2.2.2.2.2 ≤ 1) ∧
    (clip =
      if pre.1 then (true, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
        pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0)
      else if pre.2.1 * pre.2.2.2.2.2.1 > pre.2.2.2.2.1 * pre.2.2.1 then
        (true, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
         pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0)
      else if pre.2.1 * pre.2.2.2.2.2.1 = pre.2.2.2.2.1 * pre.2.2.1 then
        if pre.2.2.2.1 ≠ 0 ∧ pre.2.2.2.2.2.2 ≠ 0 then
          (false, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
           pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 1)
        else (true, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
          pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0)
      else (false, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
        pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0)) ∧
    (clip.2.1 = pre.2.1 ∧ clip.2.2.1 = pre.2.2.1 ∧ clip.2.2.2.1 = pre.2.2.2.1 ∧
      clip.2.2.2.2.1 = pre.2.2.2.2.1 ∧ clip.2.2.2.2.2.1 = pre.2.2.2.2.2.1 ∧
      clip.2.2.2.2.2.2.1 = pre.2.2.2.2.2.2) := by
  intro pre clip
  have hPreB : pre.2.1 ≤ 2 ^ 24 ∧ pre.2.2.1 ≤ 2 ^ 24 ∧ pre.2.2.2.1 ≤ 1 ∧
      pre.2.2.2.2.1 ≤ 2 ^ 24 ∧ pre.2.2.2.2.2.1 ≤ 2 ^ 24 ∧ pre.2.2.2.2.2.2 ≤ 1 := by
    dsimp only [pre, vkOccClipPre, vkOccClipPre]
    by_cases h1 : ezLo > ezHi
    · simp only [h1, ↓reduceIte]; omega
    simp only [h1, ↓reduceIte]
    by_cases h2 : dzl = 0
    · simp only [h2, ↓reduceIte]; omega
    simp only [h2, ↓reduceIte]
    by_cases h3 : dzl > 0
    · simp only [h3, ↓reduceIte]
      by_cases h4 : ezLo > ozl <;> by_cases h5 : ezHi ≤ ozl <;> simp only [h4, h5, ↓reduceIte]
      · omega
      · by_cases h6 : (ezHi - ozl).toNat * tDen < tNum * dzl.toNat <;>
          simp only [h6, ↓reduceIte] <;> omega
      · omega
      by_cases h6 : (ezHi - ozl).toNat * tDen < tNum * dzl.toNat <;>
        simp only [h6, ↓reduceIte] <;> omega
    simp only [h3, ↓reduceIte]
    by_cases h4 : ozl > ezHi <;> by_cases h5 : ozl ≤ ezLo <;> simp only [h4, h5, ↓reduceIte]
    · omega
    · by_cases h6 : (ozl - ezLo).toNat * tDen < tNum * (-dzl).toNat <;>
        simp only [h6, ↓reduceIte] <;> omega
    · omega
    by_cases h6 : (ozl - ezLo).toNat * tDen < tNum * (-dzl).toNat <;>
      simp only [h6, ↓reduceIte] <;> omega
  have hClipOfPre : clip =
      if pre.1 then (true, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
        pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0)
      else if pre.2.1 * pre.2.2.2.2.2.1 > pre.2.2.2.2.1 * pre.2.2.1 then
        (true, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
         pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0)
      else if pre.2.1 * pre.2.2.2.2.2.1 = pre.2.2.2.2.1 * pre.2.2.1 then
        if pre.2.2.2.1 ≠ 0 ∧ pre.2.2.2.2.2.2 ≠ 0 then
          (false, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
           pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 1)
        else (true, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
          pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0)
      else (false, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
        pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0) := by
    dsimp only [clip, pre, vkOccClipPre]; unfold vkHlrClipInterval; rw [ite_eq_right hEffNe0]
    by_cases h1 : ezLo > ezHi
    · simp only [h1, ↓reduceIte]
    simp only [h1, ↓reduceIte]
    by_cases h2 : dzl = 0
    · simp only [h2, ↓reduceIte]
      by_cases h3 : ozl < ezLo ∨ ozl > ezHi <;>
        simp only [h3, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true,
          Nat.zero_mul, Nat.mul_one, gt_iff_lt, Nat.not_lt_zero, show ¬ (0 = tNum) by omega]
    simp only [h2, ↓reduceIte]
  have hPreFields :
      clip.2.1 = pre.2.1 ∧ clip.2.2.1 = pre.2.2.1 ∧ clip.2.2.2.1 = pre.2.2.2.1 ∧
      clip.2.2.2.2.1 = pre.2.2.2.2.1 ∧ clip.2.2.2.2.2.1 = pre.2.2.2.2.2.1 ∧
      clip.2.2.2.2.2.2.1 = pre.2.2.2.2.2.2 := by
    rw [hClipOfPre]; split <;> (try split) <;> (try split) <;> (try split) <;> simp
  exact ⟨hPreB, hClipOfPre, hPreFields⟩

public theorem vk_occ_clip_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec)
    {ozl dzl ezLo ezHi : Int} {tNum tDen effSlab : Nat}
    (hoz : -(524288 : Int) ≤ ozl ∧ ozl ≤ 524288)
    (hdz : -(16384 : Int) ≤ dzl ∧ dzl ≤ 16384)
    (htn : 1 ≤ tNum ∧ tNum ≤ 4096) (htd : 1 ≤ tDen ∧ tDen ≤ 64)
    (heff64 : effSlab < 2 ^ 64)
    (hez : effSlab ≠ 0 →
      -(524288 : Int) ≤ ezLo ∧ ezLo ≤ 524288 ∧ -(524288 : Int) ≤ ezHi ∧ ezHi ≤ 524288)
    {body : Tup Val [i64, i64, i64, i64, i64, i64, i64, i64] → Expr Val Cont rs}
    (hk :
      let c := vkHlrClipInterval ozl dzl tNum tDen effSlab ezLo ezHi
      wp Γ Q X (body (if c.1 then 1#64 else 0#64, BitVec.ofNat 64 c.2.1,
        BitVec.ofNat 64 c.2.2.1, BitVec.ofNat 64 c.2.2.2.1, BitVec.ofNat 64 c.2.2.2.2.1,
        BitVec.ofNat 64 c.2.2.2.2.2.1, BitVec.ofNat 64 c.2.2.2.2.2.2.1,
        BitVec.ofNat 64 c.2.2.2.2.2.2.2, ())) m) :
    wp Γ Q X (vkOccClipExpr ozl dzl ezLo ezHi tNum tDen effSlab body) m := by
  have h0I : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  let clip := vkHlrClipInterval ozl dzl tNum tDen effSlab ezLo ezHi
  apply vk_wp_join_id (ts := [i64, i64, i64, i64, i64, i64, i64, i64])
    (P := fun (emBv, paBv, qaBv, aclBv, pbBv, qbBv, bclBv, aeqBv, ()) m1 =>
      m = m1 ∧ emBv = (if clip.1 then 1#64 else 0#64) ∧ paBv = BitVec.ofNat 64 clip.2.1 ∧
      qaBv = BitVec.ofNat 64 clip.2.2.1 ∧ aclBv = BitVec.ofNat 64 clip.2.2.2.1 ∧
      pbBv = BitVec.ofNat 64 clip.2.2.2.2.1 ∧ qbBv = BitVec.ofNat 64 clip.2.2.2.2.2.1 ∧
      bclBv = BitVec.ofNat 64 clip.2.2.2.2.2.2.1 ∧ aeqBv = BitVec.ofNat 64 clip.2.2.2.2.2.2.2)
  · rintro ⟨emBv, paBv, qaBv, aclBv, pbBv, qbBv, bclBv, aeqBv, ⟨⟩⟩ m1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact hk
  intro J2 hJ2
  apply vk_wp_jnz_ne
  · intro hEffNe0'; dsimp only [Arg.val] at hEffNe0'
    have hEffNe0 : effSlab ≠ 0 := fun h0 => hEffNe0' (by rw [h0]; rfl)
    have hEz := hez hEffNe0
    let pre := vkOccClipPre ozl dzl ezLo ezHi tNum tDen
    have hPre := vk_occ_clip_pre_props hoz hdz htn htd hEffNe0 hEz
    have hPreB : pre.2.1 ≤ 2 ^ 24 ∧ pre.2.2.1 ≤ 2 ^ 24 ∧ pre.2.2.2.1 ≤ 1 ∧
        pre.2.2.2.2.1 ≤ 2 ^ 24 ∧ pre.2.2.2.2.2.1 ≤ 2 ^ 24 ∧ pre.2.2.2.2.2.2 ≤ 1 := hPre.1
    have hClipOfPre : clip =
        if pre.1 then (true, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
          pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0)
        else if pre.2.1 * pre.2.2.2.2.2.1 > pre.2.2.2.2.1 * pre.2.2.1 then
          (true, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
           pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0)
        else if pre.2.1 * pre.2.2.2.2.2.1 = pre.2.2.2.2.1 * pre.2.2.1 then
          if pre.2.2.2.1 ≠ 0 ∧ pre.2.2.2.2.2.2 ≠ 0 then
            (false, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
             pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 1)
          else (true, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
            pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0)
        else (false, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
          pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0) := hPre.2.1
    have hPreFields :
        clip.2.1 = pre.2.1 ∧ clip.2.2.1 = pre.2.2.1 ∧ clip.2.2.2.1 = pre.2.2.2.1 ∧
        clip.2.2.2.2.1 = pre.2.2.2.2.1 ∧ clip.2.2.2.2.2.1 = pre.2.2.2.2.2.1 ∧
        clip.2.2.2.2.2.2.1 = pre.2.2.2.2.2.2 := hPre.2.2
    apply vk_wp_join_id (ts := [i64, i64, i64, i64, i64, i64, i64])
      (P := fun (em0, pa0, qa0, acl0, pb0, qb0, bcl0, ()) m1 =>
        m = m1 ∧ em0 = (if pre.1 then 1#64 else 0#64) ∧ pa0 = BitVec.ofNat 64 pre.2.1 ∧
        qa0 = BitVec.ofNat 64 pre.2.2.1 ∧ acl0 = BitVec.ofNat 64 pre.2.2.2.1 ∧
        pb0 = BitVec.ofNat 64 pre.2.2.2.2.1 ∧ qb0 = BitVec.ofNat 64 pre.2.2.2.2.2.1 ∧
        bcl0 = BitVec.ofNat 64 pre.2.2.2.2.2.2)
    · rintro ⟨em0, pa0, qa0, acl0, pb0, qb0, bcl0, ⟨⟩⟩ m1
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      apply vk_wp_join_id (ts := [i64, i64])
        (P := fun (em2, aeq2, ()) m2 =>
          m = m2 ∧ em2 = (if clip.1 then 1#64 else 0#64) ∧
          aeq2 = BitVec.ofNat 64 clip.2.2.2.2.2.2.2)
      · rintro ⟨em2, aeq2, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl⟩
        exact hJ2 _ m ⟨rfl, rfl,
          by dsimp only [vals, Arg.val]; rw [hPreFields.1],
          by dsimp only [vals, Arg.val]; rw [hPreFields.2.1],
          by dsimp only [vals, Arg.val]; rw [hPreFields.2.2.1],
          by dsimp only [vals, Arg.val]; rw [hPreFields.2.2.2.1],
          by dsimp only [vals, Arg.val]; rw [hPreFields.2.2.2.2.1],
          by dsimp only [vals, Arg.val]; rw [hPreFields.2.2.2.2.2], rfl⟩
      intro J2b hJ2b
      apply vk_wp_jnz_eq
      · intro hEm0'; dsimp only [Arg.val] at hEm0'
        have hEm0 : pre.1 = false := by cases h : pre.1 <;> simp [h] at hEm0' ⊢
        apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
        rw [vk_bv64_ofNat_toNat (by omega), vk_bv64_ofNat_toNat (by omega),
          vk_bv64_ofNat_toNat (by omega), vk_bv64_ofNat_toNat (by omega)]
        apply vk_wp_join_id (ts := [i64, i64])
          (P := fun (em2, aeq2, ()) m2 =>
            m = m2 ∧ em2 = (if clip.1 then 1#64 else 0#64) ∧
            aeq2 = BitVec.ofNat 64 clip.2.2.2.2.2.2.2)
        · rintro ⟨em2, aeq2, ⟨⟩⟩ m2 hp; exact hJ2b _ m2 hp
        intro J2c hJ2c
        apply vk_wp_jnz_eq
        · intro hCab2'; dsimp only [Arg.val] at hCab2'
          have hGt : pre.2.1 * pre.2.2.2.2.2.1 > pre.2.2.2.2.1 * pre.2.2.1 :=
            Classical.byContradiction fun hn => by
              unfold vkHlrCmpMulNat at hCab2'
              by_cases hlt : pre.2.1 * pre.2.2.2.2.2.1 < pre.2.2.2.2.1 * pre.2.2.1
              · rw [ite_eq_left hlt] at hCab2'; exact absurd hCab2' (by decide)
              rw [ite_eq_right hlt, ite_eq_right hn] at hCab2'
              exact absurd hCab2' (by decide)
          apply hJ2c _ m; refine ⟨rfl, ?_, ?_⟩ <;>
            (rw [hClipOfPre, hEm0]; simp only [Bool.false_eq_true, ↓reduceIte, hGt]; rfl)
        intro hCabNe2'; dsimp only [Arg.val] at hCabNe2'
        have hNotGt : ¬ (pre.2.1 * pre.2.2.2.2.2.1 > pre.2.2.2.2.1 * pre.2.2.1) :=
          fun hg => by
            unfold vkHlrCmpMulNat at hCabNe2'
            rw [ite_eq_right (by omega), ite_eq_left hg] at hCabNe2'; exact hCabNe2' rfl
        apply vk_wp_join_id (ts := [i64, i64])
          (P := fun (em2, aeq2, ()) m2 =>
            m = m2 ∧ em2 = (if clip.1 then 1#64 else 0#64) ∧
            aeq2 = BitVec.ofNat 64 clip.2.2.2.2.2.2.2)
        · rintro ⟨em2, aeq2, ⟨⟩⟩ m2 hp; exact hJ2c _ m2 hp
        intro J2d hJ2d
        apply vk_wp_jnz_eq
        · intro hCab0'; dsimp only [Arg.val] at hCab0'
          have hEq : pre.2.1 * pre.2.2.2.2.2.1 = pre.2.2.2.2.1 * pre.2.2.1 :=
            Classical.byContradiction fun hn => by
              unfold vkHlrCmpMulNat at hCab0'
              rw [ite_eq_left (by omega : pre.2.1 * pre.2.2.2.2.2.1 <
                pre.2.2.2.2.1 * pre.2.2.1)] at hCab0'
              exact absurd hCab0' (by decide)
          apply vk_wp_join_id (ts := [i64, i64])
            (P := fun (em2, aeq2, ()) m2 =>
              m = m2 ∧ em2 = (if clip.1 then 1#64 else 0#64) ∧
              aeq2 = BitVec.ofNat 64 clip.2.2.2.2.2.2.2)
          · rintro ⟨em2, aeq2, ⟨⟩⟩ m2 hp; exact hJ2d _ m2 hp
          intro J2e hJ2e
          apply vk_wp_jnz_ne
          · intro hAclNe0'; dsimp only [Arg.val] at hAclNe0'
            have hAclNe0 : pre.2.2.2.1 ≠ 0 := fun h0 => hAclNe0' (by rw [h0]; rfl)
            apply vk_wp_jnz_ne
            · intro hBclNe0'; dsimp only [Arg.val] at hBclNe0'
              have hBclNe0 : pre.2.2.2.2.2.2 ≠ 0 := fun h0 => hBclNe0' (by rw [h0]; rfl)
              have hC : clip = (false, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
                  pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 1) := by
                rw [hClipOfPre, hEm0]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [ite_eq_right hNotGt, ite_eq_left hEq, ite_eq_left ⟨hAclNe0, hBclNe0⟩]
              apply hJ2e _ m; refine ⟨rfl, ?_, ?_⟩
              · dsimp only [vals, Arg.val]; rw [hC, hEm0]
              rw [hC]; rfl
            intro hBcl0'; dsimp only [Arg.val] at hBcl0'
            have hBcl0 : pre.2.2.2.2.2.2 = 0 := by
              have := congrArg BitVec.toNat hBcl0'
              rw [vk_bv64_ofNat_toNat (by omega), h0N] at this; exact this
            have hC : clip = (true, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
                pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0) := by
              rw [hClipOfPre, hEm0]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [ite_eq_right hNotGt, ite_eq_left hEq, ite_eq_right (by omega)]
            apply hJ2e _ m; refine ⟨rfl, ?_, ?_⟩ <;> (rw [hC]; rfl)
          intro hAcl0'; dsimp only [Arg.val] at hAcl0'
          have hAcl0 : pre.2.2.2.1 = 0 := by
            have := congrArg BitVec.toNat hAcl0'
            rw [vk_bv64_ofNat_toNat (by omega), h0N] at this; exact this
          have hC : clip = (true, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
              pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0) := by
            rw [hClipOfPre, hEm0]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right hNotGt, ite_eq_left hEq, ite_eq_right (by omega)]
          apply hJ2e _ m; refine ⟨rfl, ?_, ?_⟩ <;> (rw [hC]; rfl)
        intro hCabNe0'; dsimp only [Arg.val] at hCabNe0'
        have hNeq : pre.2.1 * pre.2.2.2.2.2.1 ≠ pre.2.2.2.2.1 * pre.2.2.1 := fun he => by
          unfold vkHlrCmpMulNat at hCabNe0'
          rw [ite_eq_right (by omega), ite_eq_right hNotGt] at hCabNe0'
          exact hCabNe0' rfl
        have hC : clip = (false, pre.2.1, pre.2.2.1, pre.2.2.2.1, pre.2.2.2.2.1,
            pre.2.2.2.2.2.1, pre.2.2.2.2.2.2, 0) := by
          rw [hClipOfPre, hEm0]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right hNotGt, ite_eq_right hNeq]
        apply hJ2d _ m; refine ⟨rfl, ?_, ?_⟩
        · dsimp only [vals, Arg.val]; rw [hC, hEm0]
        rw [hC]; rfl
      intro hEm1'; dsimp only [Arg.val] at hEm1'
      have hEm1 : pre.1 = true := by cases h : pre.1 <;> simp [h] at hEm1' ⊢
      apply hJ2b _ m; refine ⟨rfl, ?_, ?_⟩ <;>
        (rw [hClipOfPre, hEm1]; simp only [↓reduceIte]; rfl)
    intro Jpre hJpre
    apply vk_wp_jnz_sgt
    · intro hGt'; dsimp only [Arg.val] at hGt'
      have hGt : ezLo > ezHi :=
        (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hGt'
      apply hJpre _ m; refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (dsimp only [pre, vkOccClipPre, vals, Arg.val]; simp only [hGt, ↓reduceIte]; try rfl)
    intro hLe'; dsimp only [Arg.val] at hLe'
    have hNotGt : ¬ ezLo > ezHi := by
      have := (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hLe'
      omega
    apply vk_wp_join_fwd7 hJpre; intro Jpre1 hJpre1
    apply vk_wp_jnz_eq
    · intro hDz0'; dsimp only [Arg.val] at hDz0'; rw [h0I] at hDz0'
      have hDz0 : dzl = 0 :=
        (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hDz0'
      apply vk_wp_join_id (ts := [i64])
        (P := fun (em1, ()) m2 => m = m2 ∧ em1 = (if pre.1 then 1#64 else 0#64))
      · rintro ⟨em1, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
        apply hJpre1 _ m; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (dsimp only [pre, vkOccClipPre, vals, Arg.val]; simp only [hNotGt, hDz0,
            ↓reduceIte]; try rfl)
      intro Jem1 hJem1
      apply vk_wp_jnz_slt
      · intro hLt'; dsimp only [Arg.val] at hLt'
        have hLt : ozl < ezLo :=
          (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hLt'
        apply hJem1 _ m; refine ⟨rfl, ?_⟩
        dsimp only [pre, vkOccClipPre, vals, Arg.val]
        simp only [hNotGt, hDz0, hLt, true_or, decide_true, ↓reduceIte]; rfl
      intro hGe'; dsimp only [Arg.val] at hGe'
      have hGe : ezLo ≤ ozl :=
        (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hGe'
      apply vk_wp_jnz_sgt
      · intro hGt2'; dsimp only [Arg.val] at hGt2'
        have hGt2 : ozl > ezHi :=
          (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hGt2'
        apply hJem1 _ m; refine ⟨rfl, ?_⟩
        dsimp only [pre, vkOccClipPre, vals, Arg.val]
        simp only [hNotGt, hDz0, hGt2, or_true, decide_true, ↓reduceIte]; rfl
      intro hLe2'; dsimp only [Arg.val] at hLe2'
      have hLe2 : ozl ≤ ezHi :=
        (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hLe2'
      apply hJem1 _ m; refine ⟨rfl, ?_⟩
      dsimp only [pre, vkOccClipPre, vals, Arg.val]
      simp only [hNotGt, hDz0, show ¬ (ozl < ezLo ∨ ozl > ezHi) by omega,
        decide_false, ↓reduceIte]; rfl
    intro hDzNe0'; dsimp only [Arg.val] at hDzNe0'; rw [h0I] at hDzNe0'
    have hDzNe0 : dzl ≠ 0 := fun h => hDzNe0' (by rw [h])
    apply vk_wp_join_fwd7 hJpre1; intro Jpre2 hJpre2
    apply vk_wp_jnz_sgt
    · intro hDzPos'; dsimp only [Arg.val] at hDzPos'; rw [h0I] at hDzPos'
      have hDzPos : dzl > 0 :=
        (vk_bv64_ofInt_slt_true ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hDzPos'
      let pa1 := if ezLo > ozl then (ezLo - ozl).toNat else 0
      let qa1 := if ezLo > ozl then dzl.toNat else 1
      let acl1 := if ezLo > ozl then 1 else 0
      apply vk_wp_join_id (ts := [i64, i64, i64])
        (P := fun (p1, q1, a1, ()) m2 => m = m2 ∧
          p1 = BitVec.ofNat 64 pa1 ∧ q1 = BitVec.ofNat 64 qa1 ∧ a1 = BitVec.ofNat 64 acl1)
      · rintro ⟨p1, q1, a1, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl, rfl⟩
        apply vk_wp_join_id (ts := [i64, i64, i64, i64])
          (P := fun (em1, pb1, qb1, bcl1, ()) m3 => m = m3 ∧
            em1 = (if pre.1 then 1#64 else 0#64) ∧
            pb1 = BitVec.ofNat 64 pre.2.2.2.2.1 ∧
            qb1 = BitVec.ofNat 64 pre.2.2.2.2.2.1 ∧
            bcl1 = BitVec.ofNat 64 pre.2.2.2.2.2.2)
        · rintro ⟨em1, pb1, qb1, bcl1, ⟨⟩⟩ m3 ⟨rfl, rfl, rfl, rfl, rfl⟩
          apply hJpre2 _ m; refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;>
            (dsimp only [pre, vkOccClipPre, pa1, qa1, acl1, vals, Arg.val]
             simp only [hNotGt, hDzNe0, hDzPos, ↓reduceIte]
             by_cases h4 : ezLo > ozl <;> by_cases h5 : ezHi ≤ ozl <;>
               simp only [h4, h5, ↓reduceIte] <;> (try split) <;> rfl)
        intro Jp4 hJp4
        apply vk_wp_jnz_sle
        · intro hLe'; dsimp only [Arg.val] at hLe'
          have hLe : ezHi ≤ ozl := by
            rw [BitVec.sle_iff_toInt_le, vk_bv64_ofInt_toInt ⟨by omega, by omega⟩,
              vk_bv64_ofInt_toInt ⟨by omega, by omega⟩] at hLe'; exact hLe'
          have hP : pre = (true, pa1, qa1, acl1, tNum, tDen, 0) := by
            dsimp only [pre, vkOccClipPre, pa1, qa1, acl1]
            simp only [hNotGt, hDzNe0, hDzPos, hLe, ↓reduceIte]
            by_cases h4 : ezLo > ozl <;> simp only [h4, ↓reduceIte]
          apply hJp4 _ m; refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> (rw [hP]; rfl)
        intro hGt'; dsimp only [Arg.val] at hGt'
        have hNotLe : ¬ ezHi ≤ ozl := by
          rw [← Bool.not_eq_true, BitVec.sle_iff_toInt_le,
            vk_bv64_ofInt_toInt ⟨by omega, by omega⟩,
            vk_bv64_ofInt_toInt ⟨by omega, by omega⟩] at hGt'; exact hGt'
        apply vk_wp_sub_vv
        apply vk_wp_join_id (ts := [i64, i64, i64])
          (P := fun (pb1, qb1, bcl1, ()) m3 => m = m3 ∧
            pb1 = BitVec.ofNat 64 pre.2.2.2.2.1 ∧
            qb1 = BitVec.ofNat 64 pre.2.2.2.2.2.1 ∧
            bcl1 = BitVec.ofNat 64 pre.2.2.2.2.2.2)
        · rintro ⟨pb1, qb1, bcl1, ⟨⟩⟩ m3 ⟨rfl, rfl, rfl, rfl⟩
          have hEmF : pre.1 = false := by
            dsimp only [pre, vkOccClipPre]
            simp only [hNotGt, hDzNe0, hDzPos, hNotLe, ↓reduceIte]
            by_cases h4 : ezLo > ozl <;> simp only [h4, ↓reduceIte] <;>
              (by_cases h6 : (ezHi - ozl).toNat * tDen < tNum * dzl.toNat <;>
                simp only [h6, ↓reduceIte])
          apply hJp4 _ m; refine ⟨rfl, ?_, rfl, rfl, rfl⟩; rw [hEmF]; rfl
        intro Jpb hJpb
        apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
        have hShN : (BitVec.ofInt 64 ezHi - BitVec.ofInt 64 ozl).toNat =
            (ezHi - ozl).toNat := by
          rw [vk_bv64_ofInt_sub, vk_bv64_ofInt_toNat_nonneg (by omega) (by omega)]
        have hDzN : (BitVec.ofInt 64 dzl).toNat = dzl.toNat :=
          vk_bv64_ofInt_toNat_nonneg (by omega) (by omega)
        rw [hShN, hDzN, vk_bv64_ofNat_toNat (by omega),
          vk_bv64_ofNat_toNat (by omega)]
        apply vk_wp_jnz_eq
        · intro h1'; dsimp only [Arg.val] at h1'
          have hlt : (ezHi - ozl).toNat * tDen < tNum * dzl.toNat :=
            Classical.byContradiction fun hn => by
              unfold vkHlrCmpMulNat at h1'; rw [ite_eq_right hn] at h1'
              split at h1' <;> exact absurd h1' (by decide)
          have hP : pre = (false, pa1, qa1, acl1, (ezHi - ozl).toNat, dzl.toNat, 1) := by
            dsimp only [pre, vkOccClipPre, pa1, qa1, acl1]
            simp only [hNotGt, hDzNe0, hDzPos, hNotLe, ↓reduceIte]
            by_cases h4 : ezLo > ozl <;> simp only [h4, hlt, ↓reduceIte]
          apply hJpb _ m; refine ⟨rfl, ?_, ?_, ?_⟩
          · rw [hP]; dsimp only [vals, Arg.val]; apply BitVec.eq_of_toNat_eq
            rw [hShN, vk_bv64_ofNat_toNat (by omega)]
          · rw [hP]; dsimp only [vals, Arg.val]; apply BitVec.eq_of_toNat_eq
            rw [hDzN, vk_bv64_ofNat_toNat (by omega)]
          rw [hP]; rfl
        intro hne1'; dsimp only [Arg.val] at hne1'
        have hnl : ¬ (ezHi - ozl).toNat * tDen < tNum * dzl.toNat := fun hl => by
          unfold vkHlrCmpMulNat at hne1'; rw [ite_eq_left hl] at hne1'
          exact hne1' rfl
        have hP : pre = (false, pa1, qa1, acl1, tNum, tDen, 0) := by
          dsimp only [pre, vkOccClipPre, pa1, qa1, acl1]
          simp only [hNotGt, hDzNe0, hDzPos, hNotLe, ↓reduceIte]
          by_cases h4 : ezLo > ozl <;> simp only [h4, hnl, ↓reduceIte]
        apply hJpb _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;> (rw [hP]; rfl)
      intro Jpa hJpa
      apply vk_wp_jnz_sgt
      · intro hGt'; dsimp only [Arg.val] at hGt'
        have hGt : ezLo > ozl :=
          (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hGt'
        apply vk_wp_sub_vv; apply hJpa _ m; refine ⟨rfl, ?_, ?_, ?_⟩
        · dsimp only [pa1, vals, Arg.val]; rw [ite_eq_left hGt, vk_bv64_ofInt_sub]
          apply BitVec.eq_of_toNat_eq
          rw [vk_bv64_ofInt_toNat_nonneg (by omega) (by omega),
            vk_bv64_ofNat_toNat (by omega)]
        · dsimp only [qa1, vals, Arg.val]; rw [ite_eq_left hGt]
          apply BitVec.eq_of_toNat_eq
          rw [vk_bv64_ofInt_toNat_nonneg (by omega) (by omega),
            vk_bv64_ofNat_toNat (by omega)]
        dsimp only [acl1, vals, Arg.val]; rw [ite_eq_left hGt]; rfl
      intro hLe'; dsimp only [Arg.val] at hLe'
      have hLe : ¬ ezLo > ozl := by
        have := (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hLe'
        omega
      apply hJpa _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        (dsimp only [pa1, qa1, acl1, vals, Arg.val]; rw [ite_eq_right hLe]; rfl)
    intro hDzLe0'; dsimp only [Arg.val] at hDzLe0'; rw [h0I] at hDzLe0'
    have hDzNeg : ¬ dzl > 0 := by
      have := (vk_bv64_ofInt_slt_false ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hDzLe0'
      omega
    let ndz := (-dzl).toNat
    let pa1 := if ozl > ezHi then (ozl - ezHi).toNat else 0
    let qa1 := if ozl > ezHi then ndz else 1
    let acl1 := if ozl > ezHi then 1 else 0
    apply vk_wp_sub_iv
    have hNdzBv : (0 : BitVec 64) - BitVec.ofInt 64 dzl = BitVec.ofNat 64 ndz := by
      rw [vk_bv64_ofInt_neg]; apply BitVec.eq_of_toNat_eq
      rw [vk_bv64_ofInt_toNat_nonneg (by omega) (by omega),
        vk_bv64_ofNat_toNat (by omega)]
    rw [hNdzBv]
    apply vk_wp_join_id (ts := [i64, i64, i64])
      (P := fun (p1, q1, a1, ()) m2 => m = m2 ∧
        p1 = BitVec.ofNat 64 pa1 ∧ q1 = BitVec.ofNat 64 qa1 ∧ a1 = BitVec.ofNat 64 acl1)
    · rintro ⟨p1, q1, a1, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl, rfl⟩
      apply vk_wp_join_id (ts := [i64, i64, i64, i64])
        (P := fun (em1, pb1, qb1, bcl1, ()) m3 => m = m3 ∧
          em1 = (if pre.1 then 1#64 else 0#64) ∧
          pb1 = BitVec.ofNat 64 pre.2.2.2.2.1 ∧
          qb1 = BitVec.ofNat 64 pre.2.2.2.2.2.1 ∧
          bcl1 = BitVec.ofNat 64 pre.2.2.2.2.2.2)
      · rintro ⟨em1, pb1, qb1, bcl1, ⟨⟩⟩ m3 ⟨rfl, rfl, rfl, rfl, rfl⟩
        apply hJpre2 _ m; refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;>
          (dsimp only [pre, vkOccClipPre, pa1, qa1, acl1, ndz, vals, Arg.val]
           simp only [hNotGt, hDzNe0, hDzNeg, ↓reduceIte]
           by_cases h4 : ozl > ezHi <;> by_cases h5 : ozl ≤ ezLo <;>
             simp only [h4, h5, ↓reduceIte] <;> (try split) <;> rfl)
      intro Jp4 hJp4
      apply vk_wp_jnz_sle
      · intro hLe'; dsimp only [Arg.val] at hLe'
        have hLe : ozl ≤ ezLo := by
          rw [BitVec.sle_iff_toInt_le, vk_bv64_ofInt_toInt ⟨by omega, by omega⟩,
            vk_bv64_ofInt_toInt ⟨by omega, by omega⟩] at hLe'; exact hLe'
        have hP : pre = (true, pa1, qa1, acl1, tNum, tDen, 0) := by
          dsimp only [pre, vkOccClipPre, pa1, qa1, acl1, ndz]
          simp only [hNotGt, hDzNe0, hDzNeg, hLe, ↓reduceIte]
          by_cases h4 : ozl > ezHi <;> simp only [h4, ↓reduceIte]
        apply hJp4 _ m; refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> (rw [hP]; rfl)
      intro hGt'; dsimp only [Arg.val] at hGt'
      have hNotLe : ¬ ozl ≤ ezLo := by
        rw [← Bool.not_eq_true, BitVec.sle_iff_toInt_le,
          vk_bv64_ofInt_toInt ⟨by omega, by omega⟩,
          vk_bv64_ofInt_toInt ⟨by omega, by omega⟩] at hGt'; exact hGt'
      apply vk_wp_sub_vv
      apply vk_wp_join_id (ts := [i64, i64, i64])
        (P := fun (pb1, qb1, bcl1, ()) m3 => m = m3 ∧
          pb1 = BitVec.ofNat 64 pre.2.2.2.2.1 ∧
          qb1 = BitVec.ofNat 64 pre.2.2.2.2.2.1 ∧
          bcl1 = BitVec.ofNat 64 pre.2.2.2.2.2.2)
      · rintro ⟨pb1, qb1, bcl1, ⟨⟩⟩ m3 ⟨rfl, rfl, rfl, rfl⟩
        have hEmF : pre.1 = false := by
          dsimp only [pre, vkOccClipPre]
          simp only [hNotGt, hDzNe0, hDzNeg, hNotLe, ↓reduceIte]
          by_cases h4 : ozl > ezHi <;> simp only [h4, ↓reduceIte] <;>
            (by_cases h6 : (ozl - ezLo).toNat * tDen < tNum * (-dzl).toNat <;>
              simp only [h6, ↓reduceIte])
        apply hJp4 _ m; refine ⟨rfl, ?_, rfl, rfl, rfl⟩; rw [hEmF]; rfl
      intro Jpb hJpb
      apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
      have hShN : (BitVec.ofInt 64 ozl - BitVec.ofInt 64 ezLo).toNat =
          (ozl - ezLo).toNat := by
        rw [vk_bv64_ofInt_sub, vk_bv64_ofInt_toNat_nonneg (by omega) (by omega)]
      rw [hShN, vk_bv64_ofNat_toNat (by omega), vk_bv64_ofNat_toNat (by omega),
        vk_bv64_ofNat_toNat (by omega)]
      apply vk_wp_jnz_eq
      · intro h1'; dsimp only [Arg.val] at h1'
        have hlt : (ozl - ezLo).toNat * tDen < tNum * (-dzl).toNat :=
          Classical.byContradiction fun hn => by
            unfold vkHlrCmpMulNat at h1'; rw [ite_eq_right hn] at h1'
            split at h1' <;> exact absurd h1' (by decide)
        have hP : pre = (false, pa1, qa1, acl1, (ozl - ezLo).toNat, ndz, 1) := by
          dsimp only [pre, vkOccClipPre, pa1, qa1, acl1, ndz]
          simp only [hNotGt, hDzNe0, hDzNeg, hNotLe, ↓reduceIte]
          by_cases h4 : ozl > ezHi <;> simp only [h4, hlt, ↓reduceIte]
        apply hJpb _ m; refine ⟨rfl, ?_, ?_, ?_⟩
        · rw [hP]; dsimp only [vals, Arg.val]; apply BitVec.eq_of_toNat_eq
          rw [hShN, vk_bv64_ofNat_toNat (by omega)]
        · rw [hP]; rfl
        rw [hP]; rfl
      intro hne1'; dsimp only [Arg.val] at hne1'
      have hnl : ¬ (ozl - ezLo).toNat * tDen < tNum * (-dzl).toNat := fun hl => by
        unfold vkHlrCmpMulNat at hne1'; rw [ite_eq_left hl] at hne1'
        exact hne1' rfl
      have hP : pre = (false, pa1, qa1, acl1, tNum, tDen, 0) := by
        dsimp only [pre, vkOccClipPre, pa1, qa1, acl1, ndz]
        simp only [hNotGt, hDzNe0, hDzNeg, hNotLe, ↓reduceIte]
        by_cases h4 : ozl > ezHi <;> simp only [h4, hnl, ↓reduceIte]
      apply hJpb _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;> (rw [hP]; rfl)
    intro Jpa hJpa
    apply vk_wp_jnz_sgt
    · intro hGt'; dsimp only [Arg.val] at hGt'
      have hGt : ozl > ezHi :=
        (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hGt'
      apply vk_wp_sub_vv; apply hJpa _ m; refine ⟨rfl, ?_, ?_, ?_⟩
      · dsimp only [pa1, vals, Arg.val]; rw [ite_eq_left hGt, vk_bv64_ofInt_sub]
        apply BitVec.eq_of_toNat_eq
        rw [vk_bv64_ofInt_toNat_nonneg (by omega) (by omega),
          vk_bv64_ofNat_toNat (by omega)]
      · dsimp only [qa1, vals, Arg.val]; rw [ite_eq_left hGt]
      dsimp only [acl1, vals, Arg.val]; rw [ite_eq_left hGt]; rfl
    intro hLe'; dsimp only [Arg.val] at hLe'
    have hLe : ¬ ozl > ezHi := by
      have := (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp hLe'
      omega
    apply hJpa _ m; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      (dsimp only [pa1, qa1, acl1, vals, Arg.val]; rw [ite_eq_right hLe]; rfl)
  intro hEff0'; dsimp only [Arg.val] at hEff0'
  have hEff0 : effSlab = 0 := by
    have := congrArg BitVec.toNat hEff0'; rw [vk_bv64_ofNat_toNat heff64, h0N] at this
    exact this
  apply hJ2 _ m; refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [clip, vals, Arg.val]; unfold vkHlrClipInterval; simp only [hEff0,
      ↓reduceIte]; try rfl)

/-! ## 3. Linear-Root (`ca == 0`) Non-Torus Block -/

public theorem vk_occ_lin_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec)
    {cb cc : Int} {pa qa acl pb qb bcl : Nat}
    (hcbB : -(2 ^ 60 : Int) ≤ cb ∧ cb ≤ 2 ^ 60)
    (hccB : -(2 ^ 60 : Int) ≤ cc ∧ cc ≤ 2 ^ 60)
    (hpa : pa ≤ 2 ^ 24) (hqa : qa ≤ 2 ^ 24) (hpb : pb ≤ 2 ^ 24) (hqb : qb ≤ 2 ^ 24)
    (hacl : acl ≤ 1) (hbcl : bcl ≤ 1)
    {J : Cont [i64, i64, i64]}
    (hJ :
      let res : Nat × Nat × Nat :=
        if cb = 0 then (if cc = 0 then (1, 0, 1) else (0, 0, 0))
        else
          let (num, den) := if cb < 0 then (cc, -cb) else (-cc, cb)
          if 0 ≤ num then
            let pr := num.toNat; let qr := den.toNat
            let ok1 := pa * qr < pr * qa ∨ (acl ≠ 0 ∧ pa * qr = pr * qa)
            let ok2 := pr * qb < pb * qr ∨ (bcl ≠ 0 ∧ pr * qb = pb * qr)
            if ok1 ∧ ok2 then (1, 0, 1) else (0, 0, 0)
          else (0, 0, 0)
      J (BitVec.ofNat 64 res.1, BitVec.ofNat 64 res.2.1, BitVec.ofNat 64 res.2.2, ()) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
        Expr.jump J (Arg.var p.1, Arg.imm 0, Arg.var p.2.1, ())) Blocks.nil) fun Jlin =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 cb), Arg.imm 0, ()) } fun hb0 =>
        Expr.jnz (Arg.var hb0.1)
          (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
             Expr.jump Jlin.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil) fun Jlin0 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofInt 64 cc), Arg.imm 0, ()) } fun hc0 =>
           Expr.jnz (Arg.var hc0.1) (Expr.jump Jlin0.1 (Arg.imm 1, Arg.imm 1, ()))
             (Expr.jump Jlin0.1 (Arg.imm 0, Arg.imm 0, ())))
          (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 cc), ()) } fun ncc =>
           Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pnd =>
             Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
               Expr.jump Jlin.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil) fun Jlin1 =>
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
                      Expr.jump Jlin1.1 (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil) fun Jlin2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                args := (Arg.var pok1.1, Arg.imm 0, ()) } fun h1 =>
                    Expr.jnz (Arg.var h1.1)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                   args := (Arg.var pok2.1, Arg.imm 0, ()) } fun h2 =>
                       Expr.jnz (Arg.var h2.1) (Expr.jump Jlin2.1 (Arg.imm 1, Arg.imm 1, ()))
                         (Expr.jump Jlin2.1 (Arg.imm 0, Arg.imm 0, ())))
                      (Expr.jump Jlin2.1 (Arg.imm 0, Arg.imm 0, ()))) Blocks.nil) fun Jok2 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                              args := (Arg.var pc2.1, Arg.imm 1, ()) } fun h21 =>
                  Expr.jnz (Arg.var h21.1) (Expr.jump Jok2.1 (Arg.imm 1, ()))
                    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                 args := (Arg.var (BitVec.ofNat 64 bcl), Arg.imm 0, ()) } fun hb =>
                     Expr.jnz (Arg.var hb.1)
                       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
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
                     (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                  args := (Arg.var pc1.1, Arg.imm 0, ()) } fun h10 =>
                      Expr.jnz (Arg.var h10.1) (Expr.jump Jok1.1 (Arg.imm 1, ()))
                        (Expr.jump Jok1.1 (Arg.imm 0, ())))
                     (Expr.jump Jok1.1 (Arg.imm 0, ()))))
               (Expr.jump Jlin1.1 (Arg.imm 0, Arg.imm 0, ()))) Blocks.nil) fun Jnd =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofInt 64 cb), Arg.imm 0, ()) } fun hbn =>
           Expr.jnz (Arg.var hbn.1)
             (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 cb), ()) } fun ncb =>
              Expr.jump Jnd.1 (Arg.var (BitVec.ofInt 64 cc), Arg.var ncb.1, ()))
             (Expr.jump Jnd.1 (Arg.var ncc.1, Arg.var (BitVec.ofInt 64 cb), ())))) m := by
  have h0I : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  let res : Nat × Nat × Nat :=
    if cb = 0 then (if cc = 0 then (1, 0, 1) else (0, 0, 0))
    else
      let (num, den) := if cb < 0 then (cc, -cb) else (-cc, cb)
      if 0 ≤ num then
        let pr := num.toNat; let qr := den.toNat
        let ok1 := pa * qr < pr * qa ∨ (acl ≠ 0 ∧ pa * qr = pr * qa)
        let ok2 := pr * qb < pb * qr ∨ (bcl ≠ 0 ∧ pr * qb = pb * qr)
        if ok1 ∧ ok2 then (1, 0, 1) else (0, 0, 0)
      else (0, 0, 0)
  have hDn0 : res.2.1 = 0 := by
    have hI : ∀ (P : Prop) [Decidable P] (t1 t2 : Nat × Nat × Nat),
        t1.2.1 = 0 → t2.2.1 = 0 → (if P then t1 else t2).2.1 = 0 := fun P _ _ _ h1 h2 => by
      by_cases h : P <;> simp [h, h1, h2]
    dsimp only [res]; apply hI
    · apply hI <;> rfl
    apply hI
    · apply hI <;> rfl
    rfl
  apply vk_wp_join_id (ts := [i64, i64])
    (P := fun (ocBv, nrBv, ()) m1 =>
      m = m1 ∧ ocBv = BitVec.ofNat 64 res.1 ∧ nrBv = BitVec.ofNat 64 res.2.2)
  · rintro ⟨ocBv, nrBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl⟩
    dsimp only [wp, vals, Arg.val]
    change J (BitVec.ofNat 64 res.1, BitVec.ofNat 64 res.2.1, BitVec.ofNat 64 res.2.2, ()) m at hJ
    rw [hDn0] at hJ; exact hJ
  intro Jlin hJlin
  apply vk_wp_jnz_eq
  · intro hCb0'; dsimp only [Arg.val] at hCb0'; rw [h0I] at hCb0'
    have hCb0 : cb = 0 :=
      (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hCb0'
    apply vk_wp_join_id (ts := [i64, i64])
      (P := fun (ocBv, nrBv, ()) m1 =>
        m = m1 ∧ ocBv = BitVec.ofNat 64 res.1 ∧ nrBv = BitVec.ofNat 64 res.2.2)
    · rintro ⟨ocBv, nrBv, ⟨⟩⟩ m1 hp; exact hJlin _ m1 hp
    intro Jlin0 hJlin0
    apply vk_wp_jnz_eq
    · intro hCc0'; dsimp only [Arg.val] at hCc0'; rw [h0I] at hCc0'
      have hCc0 : cc = 0 :=
        (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hCc0'
      have hR : res = (1, 0, 1) := by dsimp only [res]; simp [hCb0, hCc0]
      apply hJlin0 _ m; refine ⟨rfl, ?_, ?_⟩ <;> (rw [hR]; rfl)
    intro hCcNe0'; dsimp only [Arg.val] at hCcNe0'; rw [h0I] at hCcNe0'
    have hCcNe0 : cc ≠ 0 := fun h0 => hCcNe0' (by rw [h0])
    have hR : res = (0, 0, 0) := by dsimp only [res]; simp [hCb0, hCcNe0]
    apply hJlin0 _ m; refine ⟨rfl, ?_, ?_⟩ <;> (rw [hR]; rfl)
  intro hCbNe0'; dsimp only [Arg.val] at hCbNe0'; rw [h0I] at hCbNe0'
  have hCbNe0 : cb ≠ 0 := fun h0 => hCbNe0' (by rw [h0])
  let num := if cb < 0 then cc else -cc
  let den := if cb < 0 then -cb else cb
  have hPairEq : (if cb < 0 then (cc, -cb) else (-cc, cb)) = (num, den) := by
    dsimp only [num, den]; split <;> rfl
  apply vk_wp_sub_iv
  apply vk_wp_join_id (ts := [i64, i64])
    (P := fun (nBv, dBv, ()) m1 =>
      m = m1 ∧ nBv = BitVec.ofInt 64 num ∧ dBv = BitVec.ofInt 64 den)
  · rintro ⟨nBv, dBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl⟩
    apply vk_wp_join_id (ts := [i64, i64])
      (P := fun (ocBv, nrBv, ()) m2 =>
        m = m2 ∧ ocBv = BitVec.ofNat 64 res.1 ∧ nrBv = BitVec.ofNat 64 res.2.2)
    · rintro ⟨ocBv, nrBv, ⟨⟩⟩ m2 hp; exact hJlin _ m2 hp
    intro Jlin1 hJlin1
    apply vk_wp_jnz_sge
    · intro hNumGe'; dsimp only [Arg.val] at hNumGe'; rw [h0I] at hNumGe'
      have hNumI : vkHlrInI64 num := by dsimp only [num]; split <;> exact ⟨by omega, by omega⟩
      have hNumGe : 0 ≤ num := by
        rw [BitVec.sle_iff_toInt_le, vk_bv64_ofInt_toInt ⟨by decide, by decide⟩,
          vk_bv64_ofInt_toInt hNumI] at hNumGe'; exact hNumGe'
      have hDenPos : 0 < den := by dsimp only [den]; split <;> omega
      have hPrN : (BitVec.ofInt 64 num).toNat = num.toNat :=
        vk_bv64_ofInt_toNat_nonneg hNumGe (by dsimp only [num]; split <;> omega)
      have hQrN : (BitVec.ofInt 64 den).toNat = den.toNat :=
        vk_bv64_ofInt_toNat_nonneg (by omega) (by dsimp only [den]; split <;> omega)
      apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
      rw [vk_bv64_ofNat_toNat (by omega), hQrN, hPrN, vk_bv64_ofNat_toNat (by omega)]
      apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
      rw [hPrN, vk_bv64_ofNat_toNat (by omega), vk_bv64_ofNat_toNat (by omega), hQrN]
      apply vk_occ_cmp_cl_wp hacl
      apply vk_occ_cmp_cl_wp hbcl
      apply vk_wp_join_id (ts := [i64, i64])
        (P := fun (ocBv, nrBv, ()) m3 =>
          m = m3 ∧ ocBv = BitVec.ofNat 64 res.1 ∧ nrBv = BitVec.ofNat 64 res.2.2)
      · rintro ⟨ocBv, nrBv, ⟨⟩⟩ m3 hp; exact hJlin1 _ m3 hp
      intro Jlin2 hJlin2
      apply vk_wp_jnz_ne
      · intro hOk1'; dsimp only [Arg.val] at hOk1'
        have hOk1 : pa * den.toNat < num.toNat * qa ∨
            (acl ≠ 0 ∧ pa * den.toNat = num.toNat * qa) :=
          Classical.byContradiction fun hn => by
            rw [ite_eq_right hn] at hOk1'; exact hOk1' rfl
        apply vk_wp_jnz_ne
        · intro hOk2'; dsimp only [Arg.val] at hOk2'
          have hOk2 : num.toNat * qb < pb * den.toNat ∨
              (bcl ≠ 0 ∧ num.toNat * qb = pb * den.toNat) :=
            Classical.byContradiction fun hn => by
              rw [ite_eq_right hn] at hOk2'; exact hOk2' rfl
          have hR : res = (1, 0, 1) := by
            dsimp only [res]; rw [ite_eq_right hCbNe0, hPairEq]; dsimp only
            rw [ite_eq_left hNumGe, ite_eq_left ⟨hOk1, hOk2⟩]
          apply hJlin2 _ m; refine ⟨rfl, ?_, ?_⟩ <;> (rw [hR]; rfl)
        intro hNotOk2'; dsimp only [Arg.val] at hNotOk2'
        have hNotOk2 : ¬ (num.toNat * qb < pb * den.toNat ∨
            (bcl ≠ 0 ∧ num.toNat * qb = pb * den.toNat)) := fun h => by
          rw [ite_eq_left h] at hNotOk2'; exact absurd hNotOk2' (by decide)
        have hR : res = (0, 0, 0) := by
          dsimp only [res]; rw [ite_eq_right hCbNe0, hPairEq]; dsimp only
          rw [ite_eq_left hNumGe, ite_eq_right (fun ⟨_, h⟩ => hNotOk2 h)]
        apply hJlin2 _ m; refine ⟨rfl, ?_, ?_⟩ <;> (rw [hR]; rfl)
      intro hNotOk1'; dsimp only [Arg.val] at hNotOk1'
      have hNotOk1 : ¬ (pa * den.toNat < num.toNat * qa ∨
          (acl ≠ 0 ∧ pa * den.toNat = num.toNat * qa)) := fun h => by
        rw [ite_eq_left h] at hNotOk1'; exact absurd hNotOk1' (by decide)
      have hR : res = (0, 0, 0) := by
        dsimp only [res]; rw [ite_eq_right hCbNe0, hPairEq]; dsimp only
        rw [ite_eq_left hNumGe, ite_eq_right (fun ⟨h, _⟩ => hNotOk1 h)]
      apply hJlin2 _ m; refine ⟨rfl, ?_, ?_⟩ <;> (rw [hR]; rfl)
    intro hNumLt'; dsimp only [Arg.val] at hNumLt'; rw [h0I] at hNumLt'
    have hNumI : vkHlrInI64 num := by dsimp only [num]; split <;> exact ⟨by omega, by omega⟩
    have hNumLt : ¬ 0 ≤ num := by
      rw [← Bool.not_eq_true, BitVec.sle_iff_toInt_le,
        vk_bv64_ofInt_toInt ⟨by decide, by decide⟩,
        vk_bv64_ofInt_toInt hNumI] at hNumLt'; exact hNumLt'
    have hR : res = (0, 0, 0) := by
      dsimp only [res]; rw [ite_eq_right hCbNe0, hPairEq]; dsimp only
      rw [ite_eq_right hNumLt]
    apply hJlin1 _ m; refine ⟨rfl, ?_, ?_⟩ <;> (rw [hR]; rfl)
  intro Jnd hJnd
  apply vk_wp_jnz_slt
  · intro hNeg'; dsimp only [Arg.val] at hNeg'; rw [h0I] at hNeg'
    have hNeg : cb < 0 :=
      (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hNeg'
    apply vk_wp_sub_iv; apply hJnd _ m; refine ⟨rfl, ?_, ?_⟩
    · dsimp only [num, vals, Arg.val]; rw [ite_eq_left hNeg]
    dsimp only [den, vals, Arg.val]; rw [ite_eq_left hNeg, vk_bv64_ofInt_neg]
  intro hPos'; dsimp only [Arg.val] at hPos'; rw [h0I] at hPos'
  have hPos : ¬ cb < 0 := by
    have := (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hPos'
    omega
  apply hJnd _ m; refine ⟨rfl, ?_, ?_⟩
  · dsimp only [num, vals, Arg.val]; rw [ite_eq_right hPos, vk_bv64_ofInt_neg]
  dsimp only [den, vals, Arg.val]; rw [ite_eq_right hPos]

#assert_std3 vk_occ_gen_quad_wp
#assert_std3 vkOccClipExpr
#assert_std3 vk_occ_clip_wp
#assert_std3 vk_occ_lin_wp

end LeanQbe.T.Examples.BRep.Proofs
