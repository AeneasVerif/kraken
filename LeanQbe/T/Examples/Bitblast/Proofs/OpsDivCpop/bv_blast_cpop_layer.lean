/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_cpop_layer
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_add_into
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `bv_blast_cpop_layer` (`Proofs.OpsDivCpop.bv_blast_cpop_layer`)

Proves `bv_blast_cpop_layer_wp`
(`bvBlastCpopLayerSpec.Le (Func.wp Γ bv_blast_cpop_layer_body)`).
-/

set_option autoImplicit false

set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

attribute [local framecalc] bvHdrMem_eq_bytes

section

private theorem ofNat_1_32 : (1 : BitVec 32) = 1#32 := rfl

private abbrev cpopLayerCopyExpr (w src_off dst_off : Val i32) (ld : Val i64)
    (exitJ : Cont []) : Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun Js_1 => Blocks.cons
      (fun p_40 : Tup Val [i32] =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
          (Arg.var p_40.fst) (Arg.var w)) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (op2 (OpCode.add i32) (Arg.var dst_off) (Arg.var p_40.fst)) fun p =>
          Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p.fst)) fun p =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 4#64)) fun p =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var ld) (Arg.var p.fst)) fun p =>
          Expr.let_ (op2 (OpCode.add i32) (Arg.var src_off) (Arg.var p_40.fst)) fun p_41 =>
          Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_41.fst)) fun p_42 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p_42.fst) (Arg.imm 4#64)) fun p_43 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var ld) (Arg.var p_43.fst)) fun p_44 =>
          Expr.load i32 (Arg.var p_44.fst) fun ld_3 =>
          Expr.store (Arg.var ld_3) (Arg.var p.fst)
            (Expr.let_ (op2 (OpCode.add i32) (Arg.var p_40.fst) (Arg.imm 1#32)) fun p =>
            Expr.jump Js_1.fst (Arg.var p.fst, ())))
          (Expr.jump exitJ ()))
      Blocks.nil)
    (fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0#32, ()))

private abbrev cpopLayerLoopExpr (h : Val i64) (in_off out_off in_len w : Val i32)
    (out_len64 ld : Val i64) : Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun Js => Blocks.cons
      (fun p_19 : Tup Val [i32] =>
        Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_19.fst)) fun p_20 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
          (Arg.var p_20.fst) (Arg.var out_len64)) fun p_21 =>
        Expr.jnz (Arg.var p_21.fst)
          (Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var in_off)) fun p_22 =>
          Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_19.fst)) fun p_23 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.imm 2#64) (Arg.var p_23.fst)) fun p_24 =>
          Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var w)) fun p_25 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p_24.fst) (Arg.var p_25.fst)) fun p_26 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var p_22.fst) (Arg.var p_26.fst)) fun p_27 =>
          Expr.let_ (op1 (OpCode.trunc 64 32) (Arg.var p_27.fst)) fun p_28 =>
          Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var out_off)) fun p_29 =>
          Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_19.fst)) fun p_30 =>
          Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var w)) fun p_31 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p_30.fst) (Arg.var p_31.fst)) fun p_32 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var p_29.fst) (Arg.var p_32.fst)) fun p_33 =>
          Expr.let_ (op1 (OpCode.trunc 64 32) (Arg.var p_33.fst)) fun p_34 =>
          Expr.group
            (fun Js_1 => Blocks.cons
              (fun _ : Tup Val [] =>
                Expr.let_ (op2 (OpCode.add i32) (Arg.var p_19.fst) (Arg.imm 1#32)) fun p =>
                Expr.jump Js.fst (Arg.var p.fst, ()))
              Blocks.nil)
            (fun Js_1 =>
              Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_19.fst)) fun p_35 =>
              Expr.let_ (op2 (OpCode.mul i64) (Arg.imm 2#64) (Arg.var p_35.fst)) fun p_36 =>
              Expr.let_ (op2 (OpCode.add i64) (Arg.var p_36.fst) (Arg.imm 1#64)) fun p_37 =>
              Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var in_len)) fun p_38 =>
              Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                (Arg.var p_37.fst) (Arg.var p_38.fst)) fun p_39 =>
              Expr.jnz (Arg.var p_39.fst)
                (Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var in_off)) fun p_40 =>
                Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_19.fst)) fun p_41 =>
                Expr.let_ (op2 (OpCode.mul i64) (Arg.imm 2#64) (Arg.var p_41.fst)) fun p_42 =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var p_42.fst) (Arg.imm 1#64)) fun p_43 =>
                Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var w)) fun p_44 =>
                Expr.let_ (op2 (OpCode.mul i64) (Arg.var p_43.fst) (Arg.var p_44.fst)) fun p_45 =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var p_40.fst) (Arg.var p_45.fst)) fun p_46 =>
                Expr.let_ (op1 (OpCode.trunc 64 32) (Arg.var p_46.fst)) fun p_47 =>
                Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool])
                  "bv_blast_add_into"
                  (Arg.var h, Arg.var p_28.fst, Arg.var p_47.fst, Arg.var p_34.fst,
                    Arg.var w, ()) fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.jump Js_1.fst ())
                  (Expr.ret (Arg.imm (t := Ty.bool) false, ())))
                (cpopLayerCopyExpr w p_28.fst p_34.fst ld Js_1.fst)))
          (Expr.ret (Arg.imm (t := Ty.bool) true, ())))
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0#32, ()))

private theorem bv_cpop_layer_copy_wp (Γ : Env)
    {h : Val i64} {w src_off dst_off : BitVec 32} {ld : Val i64} {exitJ : Cont []}
    {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht lp0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hld : ld = hdr.lits_ptr)
    (hsrc : src_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (hdst : dst_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (hlencap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat)
    (hcaplen : hdr.lits_cap.toNat ≤ lp0.length)
    (hdisj : DisjointSlice dst_off.toNat w.toNat src_off.toNat w.toNat)
    (hwf_src : SliceLitsWf hdr lp0 src_off.toNat w.toNat)
    (hmem : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp0 ⋆ R) m)
    (hexit : ∀ (lp' : List (BitVec 32)) (m' : Mem 64),
      lp'.length = lp0.length →
      (∀ p, p < dst_off.toNat ∨ dst_off.toNat + w.toNat ≤ p → lp'.getD p 0#32 = lp0.getD p 0#32) →
      SliceLitsWf hdr lp' dst_off.toNat w.toNat →
      (∀ ρ, sliceVal g ρ lp' dst_off.toNat w.toNat = sliceVal g ρ lp0 src_off.toNat w.toNat) →
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
        array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp' ⋆ R) m' →
      exitJ () m') :
    wp Γ Q X (cpopLayerCopyExpr w src_off dst_off ld exitJ) m := by
  subst hld
  have hcap32 : hdr.lits_cap.toNat < 2 ^ 32 := hdr.lits_cap.isLt
  let Inv : (Nat × List (BitVec 32)) → Mem 64 → Prop := fun st ml =>
    st.1 ≤ w.toNat ∧ st.2.length = lp0.length ∧
    (∀ p, p < dst_off.toNat ∨ dst_off.toNat + st.1 ≤ p → st.2.getD p 0#32 = lp0.getD p 0#32) ∧
    (∀ j, j < st.1 → st.2.getD (dst_off.toNat + j) 0#32 = lp0.getD (src_off.toNat + j) 0#32) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr st.2 ⋆ R) ml
  dsimp only [cpopLayerCopyExpr]
  apply wp_while_state1 (fun st => BitVec.ofNat 32 st.1) (fun st => w.toNat - st.1) Inv
  · intro J hJ
    exact wp_jump_state (proj := fun st : Nat × List (BitVec 32) => (BitVec.ofNat 32 st.1, ()))
      (0, lp0) (by simp) (hJ (0, lp0) m ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
        fun _ hk => False.elim (Nat.not_lt_zero _ hk), hmem⟩)
  · intro J st ml ⟨hle, hlen, hpres, hcp, hml⟩ hIH
    rcases st with ⟨idx, lp⟩
    dsimp only at hle hlen hpres hcp hml
    by_cases hlt : idx < w.toNat
    · have hi32 : (BitVec.ofNat 32 idx).toNat = idx := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hsi_nat : (src_off + BitVec.ofNat 32 idx).toNat = src_off.toNat + idx := by
        rw [BitVec.toNat_add, hi32, Nat.mod_eq_of_lt (by omega)]
      have hdi_nat : (dst_off + BitVec.ofNat 32 idx).toNat = dst_off.toNat + idx := by
        rw [BitVec.toNat_add, hi32, Nat.mod_eq_of_lt (by omega)]
      have hbv1 : BitVec.ofNat 32 idx + 1#32 = BitVec.ofNat 32 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hi32, show (1#32 : BitVec 32).toNat = 1 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hsw_src : (BitVec.setWidth 64 (src_off + BitVec.ofNat 32 idx)).toNat =
          src_off.toNat + idx := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
          have := (src_off + BitVec.ofNat 32 idx).isLt; omega), hsi_nat]
      have hsw_dst : (BitVec.setWidth 64 (dst_off + BitVec.ofNat 32 idx)).toNat =
          dst_off.toNat + idx := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
          have := (dst_off + BitVec.ofNat 32 idx).isLt; omega), hdi_nat]
      have hsrc_lt_lp : (BitVec.setWidth 64 (src_off + BitVec.ofNat 32 idx)).toNat <
          lp.length := by omega
      have hdst_lt_lp : (BitVec.setWidth 64 (dst_off + BitVec.ofNat 32 idx)).toNat <
          lp.length := by omega
      c0_hstraight
      c0_hsplit
      · sym =>
          fsteps_nogrp
          ftactic =>
            rw [hbv1]
            have hsrc_get : lp[(BitVec.setWidth 64 (src_off + BitVec.ofNat 32 idx)).toNat] =
                lp0.getD (src_off.toNat + idx) 0#32 := by
              have hget : lp[(BitVec.setWidth 64 (src_off + BitVec.ofNat 32 idx)).toNat] =
                  lp.getD (src_off.toNat + idx) 0#32 := by
                simp only [hsw_src]
                simp [List.getD_eq_getElem?_getD, show src_off.toNat + idx < lp.length by omega]
              rw [hget]
              apply hpres; unfold DisjointSlice at hdisj; omega
            let lp1 := lp.set (dst_off.toNat + idx) (lp0.getD (src_off.toNat + idx) 0#32)
            have hset_eq : lp.set (BitVec.setWidth 64 (dst_off + BitVec.ofNat 32 idx)).toNat
                  lp[(BitVec.setWidth 64 (src_off + BitVec.ofNat 32 idx)).toNat] = lp1 := by
              dsimp only [lp1]; rw [hsw_dst, hsrc_get]
            refine hIH (idx + 1, lp1) _ (by omega) ⟨by omega, by simp [lp1, hlen], ?_, ?_, ?_⟩
            · intro p hp
              have hne : p ≠ dst_off.toNat + idx := by omega
              dsimp only [lp1]; rw [list_getD_set_ne hne.symm]
              exact hpres p (by
                rcases hp with hp | hp
                · exact Or.inl hp
                · exact Or.inr (by omega))
            · intro j hj
              by_cases hji : j = idx
              · subst hji; dsimp only [lp1]; rw [list_getD_set_self lp 0#32 _ (by omega)]
              · have hjlt : j < idx := by omega
                have hne : dst_off.toNat + j ≠ dst_off.toNat + idx := by omega
                dsimp only [lp1]; rw [list_getD_set_ne hne.symm]; exact hcp j hjlt
            · rw [← hset_eq]; framecalc
      · exfalso; omega
    · have hid : idx = w.toNat := by omega
      subst hid
      have hi32 : (BitVec.ofNat 32 w.toNat).toNat = w.toNat := by simp
      c0_hfast_nogrp
      · exfalso; omega
      · refine hexit lp ml hlen hpres ⟨hdst, fun j hj => ?_⟩ (fun ρ => ?_) hml
        · rw [hcp j hj]; exact hwf_src.2 j hj
        · apply BitVec.eq_of_getLsbD_eq; intro k hk
          rw [sliceVal_getLsbD hk, sliceVal_getLsbD hk, hcp k hk]

private theorem bv_cpop_layer_loop_wp (Γ : Env)
    (hadd : Γ.Has "bv_blast_add_into" bvBlastAddIntoSpec)
    {h : Val i64} {in_off out_off in_len w : BitVec 32} {out_len64 ld : Val i64}
    {hdr0 : BVHdrState} {g0 : Aig} {aw0 : List (BitVec 64)} {ht0 lp0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hinv0 : AigInv hdr0 g0 aw0 ht0) (ho0 : hdr0.oom = 0#32)
    (hld : ld = hdr0.lits_ptr)
    (hlencap : hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat)
    (hcaplen : hdr0.lits_cap.toNat ≤ lp0.length)
    (hptr : (0 < in_len.toNat * w.toNat ∨ 0 < (in_len.toNat + 1) / 2 * w.toNat) →
      hdr0.lits_ptr ≠ 0#64)
    (hout64 : out_len64 = BitVec.ofNat 64 ((in_len.toNat + 1) / 2))
    (hin32 : in_len.toNat * w.toNat < 2 ^ 32)
    (hout32 : (in_len.toNat + 1) / 2 * w.toNat < 2 ^ 32)
    (hin : in_off.toNat + in_len.toNat * w.toNat ≤ hdr0.lits_len.toNat)
    (hout : out_off.toNat + (in_len.toNat + 1) / 2 * w.toNat ≤ hdr0.lits_len.toNat)
    (hwf_in : SliceLitsWf hdr0 lp0 in_off.toNat (in_len.toNat * w.toNat))
    (hdisj : DisjointSlice out_off.toNat ((in_len.toNat + 1) / 2 * w.toNat)
      in_off.toNat (in_len.toNat * w.toNat))
    (hmem : (bvHdrMem h hdr0 ⋆ array64 hdr0.aig_ptr aw0 ⋆
      array (t := i32) hdr0.ht_ptr ht0 ⋆ array (t := i32) hdr0.lits_ptr lp0 ⋆ R) m0)
    (hpost : ∀ ret hdr' g' aw' ht' lp' m',
      hdr0.AigFrame hdr' → g0 ≤ g' →
      g'.nodes.size ≤ g0.nodes.size + (in_len.toNat / 2) * (9 * w.toNat) →
      AigInv hdr' g' aw' ht' → lp'.length = lp0.length →
      (∀ p, p < out_off.toNat ∨ out_off.toNat + (in_len.toNat + 1) / 2 * w.toNat ≤ p →
        lp'.getD p 0#32 = lp0.getD p 0#32) →
      (hdr0.oom ≠ 0#32 → hdr'.oom ≠ 0#32) → (ret = true ↔ hdr'.oom = 0#32) →
      (hdr0.oom = 0#32 → hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        in_len.toNat * w.toNat < 2 ^ 32 → (in_len.toNat + 1) / 2 * w.toNat < 2 ^ 32 →
        (0 < in_len.toNat * w.toNat → hdr0.lits_ptr ≠ 0#64) →
        (0 < (in_len.toNat + 1) / 2 * w.toNat → hdr0.lits_ptr ≠ 0#64) →
        in_off.toNat + in_len.toNat * w.toNat ≤ hdr0.lits_len.toNat →
        out_off.toNat + (in_len.toNat + 1) / 2 * w.toNat ≤ hdr0.lits_len.toNat →
        g0.A + 1 + g0.nodes.size + (in_len.toNat / 2) * (9 * w.toNat) ≤ hdr0.aig_cap.toNat →
        g0.nodes.size + (in_len.toNat / 2) * (9 * w.toNat) ≤ bvMaxGates → hdr'.oom = 0#32) →
      (ret = true →
        SliceLitsWf hdr' lp' out_off.toNat ((in_len.toNat + 1) / 2 * w.toNat) ∧
        ∀ ρ, sliceSum g' ρ lp' out_off.toNat ((in_len.toNat + 1) / 2) w.toNat =
          sliceSum g0 ρ lp0 in_off.toNat in_len.toNat w.toNat) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X (cpopLayerLoopExpr h in_off out_off in_len w out_len64 ld) m0 := by
  subst out_len64
  subst hld
  have hcap32 : hdr0.lits_cap.toNat < 2 ^ 32 := hdr0.lits_cap.isLt
  let outLen : Nat := (in_len.toNat + 1) / 2
  have hout_32 : outLen < 2 ^ 32 := by have := in_len.isLt; dsimp [outLen]; omega
  have hout64_nat : (BitVec.ofNat 64 outLen).toNat = outLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let Inv : (Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) ×
      List (BitVec 32)) → Mem 64 → Prop := fun st ml =>
    let (i, hdr, g, aw, ht, lp) := st
    i ≤ outLen ∧ hdr0.AigFrame hdr ∧ g0 ≤ g ∧
    g.nodes.size ≤ g0.nodes.size + min i (in_len.toNat / 2) * (9 * w.toNat) ∧
    AigInv hdr g aw ht ∧ lp.length = lp0.length ∧ hdr.oom = 0#32 ∧
    (∀ p, p < out_off.toNat ∨ out_off.toNat + i * w.toNat ≤ p → lp.getD p 0#32 = lp0.getD p 0#32) ∧
    SliceLitsWf hdr lp out_off.toNat (i * w.toNat) ∧
    (∀ k, k < i → ∀ ρ,
      if 2 * k + 1 < in_len.toNat then
        sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat =
          sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat +
            sliceVal g0 ρ lp0 (in_off.toNat + (2 * k + 1) * w.toNat) w.toNat
      else
        sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat =
          sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) ml
  dsimp only [cpopLayerLoopExpr]
  apply wp_while_state1 (fun st => BitVec.ofNat 32 st.1) (fun st => outLen - st.1) Inv
  · intro J hJ
    exact wp_jump_state
      (proj := fun st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) ×
          List (BitVec 32) => (BitVec.ofNat 32 st.1, ()))
      (0, hdr0, g0, aw0, ht0, lp0) (by simp)
      (hJ (0, hdr0, g0, aw0, ht0, lp0) m0 ⟨Nat.zero_le _, Modifies.refl _ _,
        Aig.extends_rfl g0, by simp, hinv0, rfl, ho0, fun _ _ => rfl,
        (by simpa using sliceLitsWf_zero out_off.toNat (by omega)),
        fun _ hk => False.elim (Nat.not_lt_zero _ hk), hmem⟩)
  · intro J st ml ⟨hle, hf, hg, hsz, hinv, hlen, ho, hpres, hwf_out, hstep, hml⟩ hIH
    rcases st with ⟨i, hdr, g, aw, ht, lp⟩
    dsimp only at hle hf hg hsz hinv hlen ho hpres hwf_out hstep hml
    have hi32 : (BitVec.ofNat 32 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hi64 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 i)).toNat = i := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (BitVec.ofNat 32 i).isLt; omega),
        hi32]
    by_cases hlt : i < outLen
    · have hcond : decide (BitVec.zeroExtend 64 (BitVec.ofNat 32 i) <
          BitVec.ofNat 64 outLen) = true := by simp [BitVec.lt_def, hi64, hout64_nat, hlt]
      c0_hfast_nogrp
      · let InvStep : Unit → Mem 64 → Prop := fun _ ms =>
          ∃ hdr' g' aw' ht' lp',
            hdr0.AigFrame hdr' ∧ g0 ≤ g' ∧
            g'.nodes.size ≤ g0.nodes.size + min (i + 1) (in_len.toNat / 2) * (9 * w.toNat) ∧
            AigInv hdr' g' aw' ht' ∧ lp'.length = lp0.length ∧ hdr'.oom = 0#32 ∧
            (∀ p, p < out_off.toNat ∨ out_off.toNat + (i + 1) * w.toNat ≤ p →
              lp'.getD p 0#32 = lp0.getD p 0#32) ∧
            SliceLitsWf hdr' lp' out_off.toNat ((i + 1) * w.toNat) ∧
            (∀ k, k < i + 1 → ∀ ρ,
              if 2 * k + 1 < in_len.toNat then
                sliceVal g' ρ lp' (out_off.toNat + k * w.toNat) w.toNat =
                  sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat +
                    sliceVal g0 ρ lp0 (in_off.toNat + (2 * k + 1) * w.toNat) w.toNat
              else
                sliceVal g' ρ lp' (out_off.toNat + k * w.toNat) w.toNat =
                  sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat) ∧
            (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
              array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) ms
        apply wp_join_state0 InvStep
        · intro _ _ ms ⟨hdr', g', aw', ht', lp', hf', hg', hsz', hinv', hlen', ho',
              hpres', hwf', hstep', hms⟩
          have hi1 : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hi32, show (1#32 : BitVec 32).toNat = 1 from rfl,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          c0_hfast_nogrp
          rw [hi1]
          exact hIH (i + 1, hdr', g', aw', ht', lp') ms (by omega)
            ⟨by omega, hf', hg', hsz', hinv', hlen', ho', hpres', hwf', hstep', hms⟩
        · intro J1 hJ1
          have hi2_le : 2 * i < in_len.toNat := by dsimp [outLen] at hlt; omega
          have hi2w_lt : (2 * i) * w.toNat + w.toNat ≤ in_len.toNat * w.toNat := by
            have hmul : (2 * i + 1) * w.toNat ≤ in_len.toNat * w.toNat :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul; exact hmul
          have hiw_lt : i * w.toNat + w.toNat ≤ ((in_len.toNat + 1) / 2) * w.toNat := by
            have hmul : (i + 1) * w.toNat ≤ ((in_len.toNat + 1) / 2) * w.toNat :=
              Nat.mul_le_mul_right _ (by dsimp [outLen] at hlt; exact hlt)
            rw [Nat.add_mul, Nat.one_mul] at hmul; exact hmul
          have h28_nat : (BitVec.truncate 32 (BitVec.zeroExtend 64 in_off +
              2#64 * BitVec.zeroExtend 64 (BitVec.ofNat 32 i) * BitVec.zeroExtend 64 w)).toNat =
              in_off.toNat + (2 * i) * w.toNat := by
            have h1 : (BitVec.zeroExtend 64 in_off).toNat = in_off.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]; have := in_off.isLt; omega
            have h2 : (BitVec.zeroExtend 64 w).toNat = w.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]; have := w.isLt; omega
            rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, h1, BitVec.toNat_mul,
              BitVec.toNat_mul, hi64, h2]
            have hlt1 : 2 * i < 2 ^ 64 := by omega
            have hlt2 : 2 * i * w.toNat < 2 ^ 64 := by omega
            rw [show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt hlt1,
              Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have h34_nat : (BitVec.truncate 32 (BitVec.zeroExtend 64 out_off +
              BitVec.zeroExtend 64 (BitVec.ofNat 32 i) * BitVec.zeroExtend 64 w)).toNat =
              out_off.toNat + i * w.toNat := by
            have h1 : (BitVec.zeroExtend 64 out_off).toNat = out_off.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]; have := out_off.isLt; omega
            have h2 : (BitVec.zeroExtend 64 w).toNat = w.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]; have := w.isLt; omega
            rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, h1, BitVec.toNat_mul,
              hi64, h2]
            have hlt2 : i * w.toNat < 2 ^ 64 := by omega
            rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have haig0 : hdr0.aig_len.toNat ≤ hdr.aig_len.toNat := by
            have hA := hg.1; have hs := hg.2.1; rw [hinv0.aig_len_eq, hinv.aig_len_eq, hA]; omega
          have hwf_a : SliceLitsWf hdr lp (in_off.toNat + (2 * i) * w.toNat) w.toNat := by
            refine ⟨by rw [hf.lits_len]; omega, fun j hj => ?_⟩
            have hlt_w := hwf_in.2 ((2 * i) * w.toNat + j) (by omega)
            rw [show in_off.toNat + ((2 * i) * w.toNat + j) =
              in_off.toNat + (2 * i) * w.toNat + j from by omega] at hlt_w
            rw [hpres (in_off.toNat + (2 * i) * w.toNat + j)
              (by unfold DisjointSlice at hdisj; omega)]
            exact Nat.lt_of_lt_of_le hlt_w haig0
          by_cases hpair : 2 * i + 1 < in_len.toNat
          · have hi21w_lt : (2 * i + 1) * w.toNat + w.toNat ≤ in_len.toNat * w.toNat := by
              have hmul : (2 * i + 1 + 1) * w.toNat ≤ in_len.toNat * w.toNat :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hmul; exact hmul
            have h47_nat : (BitVec.truncate 32 (BitVec.zeroExtend 64 in_off +
                (2#64 * BitVec.zeroExtend 64 (BitVec.ofNat 32 i) + 1#64) *
                  BitVec.zeroExtend 64 w)).toNat = in_off.toNat + (2 * i + 1) * w.toNat := by
              have h1 : (BitVec.zeroExtend 64 in_off).toNat = in_off.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]; have := in_off.isLt; omega
              have h2 : (BitVec.zeroExtend 64 w).toNat = w.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]; have := w.isLt; omega
              rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, h1, BitVec.toNat_mul,
                BitVec.toNat_add, BitVec.toNat_mul, hi64, h2]
              have hlt1 : 2 * i < 2 ^ 64 := by omega
              have hlt1b : 2 * i + 1 < 2 ^ 64 := by omega
              have hlt2 : (2 * i + 1) * w.toNat < 2 ^ 64 := by omega
              rw [show (2#64 : BitVec 64).toNat = 2 from rfl,
                show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt1,
                Nat.mod_eq_of_lt hlt1b, Nat.mod_eq_of_lt hlt2,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hwf_b : SliceLitsWf hdr lp (in_off.toNat + (2 * i + 1) * w.toNat) w.toNat := by
              refine ⟨by rw [hf.lits_len]; omega, fun j hj => ?_⟩
              have hlt_w := hwf_in.2 ((2 * i + 1) * w.toNat + j) (by omega)
              rw [show in_off.toNat + ((2 * i + 1) * w.toNat + j) =
                in_off.toNat + (2 * i + 1) * w.toNat + j from by omega] at hlt_w
              rw [hpres (in_off.toNat + (2 * i + 1) * w.toNat + j)
                (by unfold DisjointSlice at hdisj; omega)]
              exact Nat.lt_of_lt_of_le hlt_w haig0
            c0_hfast_nogrp
            · c0_hcall hadd
              refine ⟨hdr, g, aw, ht, lp, R, hinv, by rw [hf.lits_cap, hlen]; exact hcaplen,
                fun _ _ _ _ _ _ => ⟨by rwa [h28_nat], by rwa [h47_nat],
                  by rw [h28_nat, h34_nat]; unfold DisjointSlice at hdisj ⊢; omega,
                  by rw [h47_nat, h34_nat]; unfold DisjointSlice at hdisj ⊢; omega⟩,
                hml, ?_⟩
              intro ret hdr' g' aw' ht' lp' m' hf' hg' hsz' hinv' hlen' hpres' hoom'
                hret_iff hbound' hval' hm'
              have hf0' := hf.trans hf'
              have hg0' := Aig.extends_trans hg hg'
              have hlen0' : lp'.length = lp0.length := hlen'.trans hlen
              have hpres0' : ∀ p, p < out_off.toNat ∨ out_off.toNat + (i + 1) * w.toNat ≤ p →
                  lp'.getD p 0#32 = lp0.getD p 0#32 := fun p hp => by
                rw [hpres' p (by
                  rw [h34_nat]
                  rcases hp with hp | hp
                  · exact Or.inl (by omega)
                  · rw [Nat.add_mul, Nat.one_mul] at hp; exact Or.inr (by omega))]
                exact hpres p (by
                  rcases hp with hp | hp
                  · exact Or.inl hp
                  · rw [Nat.add_mul, Nat.one_mul] at hp; exact Or.inr (by omega))
              have hpres0_all : ∀ p, p < out_off.toNat ∨ out_off.toNat + outLen * w.toNat ≤ p →
                  lp'.getD p 0#32 = lp0.getD p 0#32 := fun p hp =>
                hpres0' p (by
                  rcases hp with hp | hp
                  · exact Or.inl hp
                  · have hmul : (i + 1) * w.toNat ≤ outLen * w.toNat :=
                      Nat.mul_le_mul_right _ hlt
                    exact Or.inr (by omega))
              have hmin : min i (in_len.toNat / 2) = i := Nat.min_eq_left (by omega)
              have hmin1 : min (i + 1) (in_len.toNat / 2) = i + 1 := Nat.min_eq_left (by omega)
              rw [hmin] at hsz
              have hmul_tot : (i + 1) * (9 * w.toNat) ≤ (in_len.toNat / 2) * (9 * w.toNat) :=
                Nat.mul_le_mul_right _ (by omega)
              have hmul_step : i * (9 * w.toNat) + 9 * w.toNat = (i + 1) * (9 * w.toNat) := by
                rw [Nat.add_mul, Nat.one_mul]
              by_cases hok : ret = true
              · subst hok
                have ho' : hdr'.oom = 0#32 := hret_iff.mp rfl
                obtain ⟨hwf_c, hval_c⟩ := hval' rfl
                c0_hfast_nogrp
                · have haig1 : hdr.aig_len.toNat ≤ hdr'.aig_len.toNat := by
                    have hA := hg'.1; have hs := hg'.2.1
                    rw [hinv.aig_len_eq, hinv'.aig_len_eq, hA]; omega
                  have hwf' : SliceLitsWf hdr' lp' out_off.toNat ((i + 1) * w.toNat) := by
                    rw [Nat.add_mul, Nat.one_mul]
                    refine ⟨by rw [hf0'.lits_len]; omega, fun j hj => ?_⟩
                    by_cases hjlt : j < i * w.toNat
                    · rw [hpres' (out_off.toNat + j) (Or.inl (by rw [h34_nat]; omega))]
                      exact Nat.lt_of_lt_of_le (hwf_out.2 j hjlt) haig1
                    · rw [show out_off.toNat + j = (out_off.toNat + i * w.toNat) + (j - i * w.toNat)
                        from by omega]
                      rw [← h34_nat]
                      exact hwf_c.2 (j - i * w.toNat) (by omega)
                  apply hJ1 () m' ⟨hdr', g', aw', ht', lp', hf0', hg0', by rw [hmin1]; omega,
                    hinv', hlen0', ho', hpres0', hwf', ?_, hm'⟩
                  intro k hk ρ
                  by_cases hki : k = i
                  · subst k; simp only [hpair, ↓reduceIte]
                    rw [← h34_nat, hval_c ρ, h28_nat, h47_nat]
                    have ha_eq : sliceVal g ρ lp (in_off.toNat + (2 * i) * w.toNat) w.toNat =
                        sliceVal g0 ρ lp0 (in_off.toNat + (2 * i) * w.toNat) w.toNat := by
                      rw [sliceVal_eq_of_agree (fun p hp1 hp2 =>
                        hpres p (by unfold DisjointSlice at hdisj; omega))]
                      refine sliceVal_extend_aig hinv0 hg ?_
                      exact sliceLitsWf_sub hwf_in ⟨by omega, by omega⟩
                    have hb_eq : sliceVal g ρ lp (in_off.toNat + (2 * i + 1) * w.toNat) w.toNat =
                        sliceVal g0 ρ lp0 (in_off.toNat + (2 * i + 1) * w.toNat) w.toNat := by
                      rw [sliceVal_eq_of_agree (fun p hp1 hp2 =>
                        hpres p (by unfold DisjointSlice at hdisj; omega))]
                      refine sliceVal_extend_aig hinv0 hg ?_
                      exact sliceLitsWf_sub hwf_in ⟨by omega, by omega⟩
                    rw [ha_eq, hb_eq]
                  · have hklt : k < i := by omega
                    have hk_old := hstep k hklt ρ
                    have hk_agree : sliceVal g' ρ lp' (out_off.toNat + k * w.toNat) w.toNat =
                        sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat := by
                      rw [sliceVal_eq_of_agree (fun p hp1 hp2 =>
                        hpres' p (Or.inl (by
                          have hm : k * w.toNat + w.toNat ≤ i * w.toNat := by
                            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
                          rw [h34_nat]; omega)))]
                      refine sliceVal_extend_aig hinv hg' ?_
                      have hm : k * w.toNat + w.toNat ≤ i * w.toNat := by
                        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
                      exact sliceLitsWf_sub hwf_out ⟨by omega, by omega⟩
                    split <;> simp only [*] at hk_old <;> rwa [hk_agree]
                · simp at ‹_›
              · have hretf : ret = false := by cases ret <;> simp_all
                subst hretf
                have hoom' : hdr'.oom ≠ 0#32 := fun h0 => by cases hret_iff.mpr h0
                c0_hfast_nogrp
                · simp at ‹_›
                · refine hpost false hdr' g' aw' ht' lp' m' hf0' hg0' (by omega) hinv' hlen0'
                    hpres0_all (fun hne => absurd ho0 hne)
                    ⟨fun h => absurd h (by decide), fun hz => absurd hz hoom'⟩
                    (fun _ _ _ _ _ _ _ _ ha hb => by
                      have hA : g0.A = g.A := hg.1
                      have hptr_i : 0 < w.toNat → hdr.lits_ptr ≠ 0#64 := fun hw => by
                        rw [hf.lits_ptr]; apply hptr; left
                        exact Nat.mul_pos (by omega) hw
                      exact absurd (hbound' ho (by rw [hf.lits_cap, hf.lits_len]; exact hlencap)
                        hptr_i (by rw [hf.lits_len, h28_nat]; omega)
                        (by rw [hf.lits_len, h47_nat]; omega)
                        (by rw [hf.lits_len, h34_nat]; omega)
                        (by rw [hf.aig_cap, ← hA]; omega) (by omega)) hoom')
                    (fun h => absurd h (by decide)) hm'
            · exfalso
              have h2m : (2 : Nat) % 2 ^ 64 = 2 := by decide
              have him : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
              have h47m : (2 * i + 1) % 2 ^ 64 = 2 * i + 1 := Nat.mod_eq_of_lt (by omega)
              rw [h2m, him, h47m] at hc; omega
          · c0_hfast_nogrp
            · exfalso
              have h2m : (2 : Nat) % 2 ^ 64 = 2 := by decide
              have him : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
              have h47m : (2 * i + 1) % 2 ^ 64 = 2 * i + 1 := Nat.mod_eq_of_lt (by omega)
              rw [h2m, him, h47m] at hc; omega
            · apply bv_cpop_layer_copy_wp Γ (g := g) (by rw [hf.lits_ptr])
                (by rw [hf.lits_len, h28_nat]; omega) (by rw [hf.lits_len, h34_nat]; omega)
                (by rw [hf.lits_len, hf.lits_cap]; exact hlencap)
                (by rw [hf.lits_cap, hlen]; exact hcaplen)
                (by rw [h28_nat, h34_nat]; unfold DisjointSlice at hdisj ⊢; omega)
                (by rwa [h28_nat]) hml
              intro lp' m' hlen' hpres' hwf_c hval_c hm'
              have hlen0' : lp'.length = lp0.length := hlen'.trans hlen
              have hpres0' : ∀ p, p < out_off.toNat ∨ out_off.toNat + (i + 1) * w.toNat ≤ p →
                  lp'.getD p 0#32 = lp0.getD p 0#32 := fun p hp => by
                rw [hpres' p (by
                  rw [h34_nat]
                  rcases hp with hp | hp
                  · exact Or.inl (by omega)
                  · rw [Nat.add_mul, Nat.one_mul] at hp; exact Or.inr (by omega))]
                exact hpres p (by
                  rcases hp with hp | hp
                  · exact Or.inl hp
                  · rw [Nat.add_mul, Nat.one_mul] at hp; exact Or.inr (by omega))
              have hmin : min i (in_len.toNat / 2) = in_len.toNat / 2 := Nat.min_eq_right (by omega)
              have hmin1 : min (i + 1) (in_len.toNat / 2) = in_len.toNat / 2 :=
                Nat.min_eq_right (by omega)
              rw [hmin] at hsz
              have hwf' : SliceLitsWf hdr lp' out_off.toNat ((i + 1) * w.toNat) := by
                rw [Nat.add_mul, Nat.one_mul]
                refine ⟨by rw [hf.lits_len]; omega, fun j hj => ?_⟩
                by_cases hjlt : j < i * w.toNat
                · rw [hpres' (out_off.toNat + j) (Or.inl (by rw [h34_nat]; omega))]
                  exact hwf_out.2 j hjlt
                · rw [show out_off.toNat + j = (out_off.toNat + i * w.toNat) + (j - i * w.toNat)
                    from by omega]
                  rw [← h34_nat]
                  exact hwf_c.2 (j - i * w.toNat) (by omega)
              apply hJ1 () m' ⟨hdr, g, aw, ht, lp', hf, hg, by rw [hmin1]; exact hsz, hinv,
                hlen0', ho, hpres0', hwf', ?_, hm'⟩
              intro k hk ρ
              by_cases hki : k = i
              · subst k; simp only [hpair, ↓reduceIte]
                rw [← h34_nat, hval_c ρ, h28_nat]
                rw [sliceVal_eq_of_agree (fun p hp1 hp2 =>
                  hpres p (by unfold DisjointSlice at hdisj; omega))]
                refine sliceVal_extend_aig hinv0 hg ?_
                exact sliceLitsWf_sub hwf_in ⟨by omega, by omega⟩
              · have hklt : k < i := by omega
                have hk_old := hstep k hklt ρ
                have hk_agree : sliceVal g ρ lp' (out_off.toNat + k * w.toNat) w.toNat =
                    sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat :=
                  sliceVal_eq_of_agree (fun p hp1 hp2 =>
                    hpres' p (Or.inl (by
                      have hm : k * w.toNat + w.toNat ≤ i * w.toNat := by
                        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
                      rw [h34_nat]; omega)))
                split <;> simp only [*] at hk_old <;> rwa [hk_agree]
      · exfalso; omega
    · have hid : i = outLen := by omega
      subst hid
      c0_hfast_nogrp
      · exfalso; omega
      · have hmin : min outLen (in_len.toNat / 2) = in_len.toNat / 2 := by
          dsimp [outLen]; exact Nat.min_eq_right (by omega)
        rw [hmin] at hsz
        refine hpost true hdr g aw ht lp ml hf hg hsz hinv hlen hpres
          (fun hne => absurd ho0 hne) ⟨fun _ => ho, fun _ => rfl⟩
          (fun _ _ _ _ _ _ _ _ _ _ => ho) (fun _ => ⟨hwf_out, fun ρ => ?_⟩) hml
        rw [← sliceSum_extend_aig hinv0 hg hwf_in]
        refine sliceSum_cpop_step_layer fun k hk => ?_
        have hk_s := hstep k hk ρ
        have h2kw : (2 * k) * w.toNat + w.toNat ≤ in_len.toNat * w.toNat := by
          have hmul : (2 * k + 1) * w.toNat ≤ in_len.toNat * w.toNat :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul; exact hmul
        split at hk_s
        · rename_i h2p
          have h21kw : (2 * k + 1) * w.toNat + w.toNat ≤ in_len.toNat * w.toNat := by
            have hmul : (2 * k + 1 + 1) * w.toNat ≤ in_len.toNat * w.toNat :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul; exact hmul
          simp only [h2p, ↓reduceIte, hk_s]
          rw [sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨by omega, by omega⟩),
            sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨by omega, by omega⟩)]
        · rename_i h2np
          simp only [h2np, ↓reduceIte, hk_s]
          rw [sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨by omega, by omega⟩)]

/-- WP soundness proof for `bv_blast_cpop_layer` against `bvBlastCpopLayerSpec`. -/
public theorem bv_blast_cpop_layer_wp (Γ : Env)
    (hΓ_ok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hΓ_add : Γ.Has "bv_blast_add_into" bvBlastAddIntoSpec) :
    bvBlastCpopLayerSpec.Le (Func.wp Γ bv_blast_cpop_layer_body) := by
  intro (h, in_off, out_off, in_len, w, ()) m Q X
  rintro ⟨hdr, g, aw, ht, lp, R, hinv, hcaplen, hwf, hmem, hpost⟩
  dsimp only [Func.wp, bv_blast_cpop_layer_body]
  let FailP : Unit → Mem 64 → Prop := fun _ ml =>
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) ml ∧
    (hdr.oom ≠ 0#32 ∨ ¬ (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      in_len.toNat * w.toNat < 2 ^ 32 ∧ (in_len.toNat + 1) / 2 * w.toNat < 2 ^ 32 ∧
      (0 < in_len.toNat * w.toNat → hdr.lits_ptr ≠ 0#64) ∧
      (0 < (in_len.toNat + 1) / 2 * w.toNat → hdr.lits_ptr ≠ 0#64) ∧
      in_off.toNat + in_len.toNat * w.toNat ≤ hdr.lits_len.toNat ∧
      out_off.toNat + (in_len.toNat + 1) / 2 * w.toNat ≤ hdr.lits_len.toNat))
  have hin64 : (BitVec.zeroExtend 64 in_len).toNat = in_len.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]; have := in_len.isLt; omega
  have hw64 : (BitVec.zeroExtend 64 w).toNat = w.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]; have := w.isLt; omega
  have hin1_lt64 : in_len.toNat + 1 < 2 ^ 64 := by have := in_len.isLt; omega
  have hprod1_lt64 : in_len.toNat * w.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt in_len.isLt w.isLt) rfl
  have hprod2_lt64 : (in_len.toNat + 1) / 2 * w.toNat < 2 ^ 64 := by
    have := in_len.isLt
    have hhalf : (in_len.toNat + 1) / 2 < 2 ^ 32 := by omega
    exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hhalf w.isLt) rfl
  have hprod1 : (BitVec.zeroExtend 64 in_len * BitVec.zeroExtend 64 w).toNat =
      in_len.toNat * w.toNat := by
    rw [BitVec.toNat_mul, hin64, hw64, Nat.mod_eq_of_lt hprod1_lt64]
  have hdiv64 : ((BitVec.zeroExtend 64 in_len + 1#64) >>> 1).toNat = (in_len.toNat + 1) / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, hin64,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hin1_lt64,
      Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hprod2 : (((BitVec.zeroExtend 64 in_len + 1#64) >>> 1) * BitVec.zeroExtend 64 w).toNat =
      (in_len.toNat + 1) / 2 * w.toNat := by
    rw [BitVec.toNat_mul, hdiv64, hw64, Nat.mod_eq_of_lt hprod2_lt64]
  c0_hstraight
  apply wp_join_state0 FailP
  · intro _ _ ml ⟨hml, hbad⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        let hdr' : BVHdrState := { hdr with oom := 1#32 }
        have hoom' : hdr'.oom ≠ 0#32 := by dsimp [hdr']; decide
        refine hpost false hdr' g aw ht lp _ hdr_with_oom_aigFrame
          (Aig.extends_rfl g) (by omega) (aigInv_with_lits_len_oom hinv hdr.lits_len 1#32) rfl
          (fun _ _ => rfl) (fun _ => hoom')
          ⟨fun h => absurd h (by decide), fun hz => absurd hz hoom'⟩
          (fun ho hl h32a h32b hpa hpb ha hb _ _ => by
            exfalso
            rcases hbad with hne | hnot
            · exact hne ho
            · exact hnot ⟨hl, h32a, h32b, hpa, hpb, ha, hb⟩)
          (fun h => absurd h (by decide))
          ?_
        dsimp only [hdr']
        framecalc
  · intro J hJ
    have hmem_r : (bvHdrMem h hdr ⋆ (array64 hdr.aig_ptr aw ⋆
        (array (t := i32) hdr.ht_ptr ht ⋆ (array (t := i32) hdr.lits_ptr lp ⋆ R)))) m := by
      framecalc
    c0_hstraight
    refine FC.Head.head_wp_load rfl (load_hdr_oom_ofNat hmem_r) ?_
    c0_hstraight
    c0_hsplit
    · c0_hfast_nogrp; exact hJ () m ⟨hmem, Or.inl hc⟩
    · have ho : hdr.oom = 0#32 := hc
      clear hc
      c0_hsplit
      · have hbad : 4294967295 < in_len.toNat * w.toNat := by
          rw [show (4294967295 : BitVec 64).toNat = 4294967295 from rfl,
            Nat.mod_eq_of_lt hprod1_lt64] at hc
          exact hc
        c0_hfast_nogrp
        exact hJ () m ⟨hmem, Or.inr (fun ⟨_, h32a, _, _⟩ => by omega)⟩
      · have hin32 : in_len.toNat * w.toNat < 2 ^ 32 := by
          rw [show (4294967295 : BitVec 64).toNat = 4294967295 from rfl,
            Nat.mod_eq_of_lt hprod1_lt64] at hc
          omega
        clear hc
        c0_hsplit
        · c0_hfast_nogrp
          have hbad : 4294967295 < (in_len.toNat + 1) / 2 * w.toNat := by
            rw [show (4294967295 : BitVec 64).toNat = 4294967295 from rfl,
              show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hin1_lt64,
              Nat.pow_one, Nat.mod_eq_of_lt hprod2_lt64] at hc
            exact hc
          exact hJ () m ⟨hmem, Or.inr (fun ⟨_, _, h32b, _⟩ => by omega)⟩
        · have hout32 : (in_len.toNat + 1) / 2 * w.toNat < 2 ^ 32 := by
            rw [show (4294967295 : BitVec 64).toNat = 4294967295 from rfl,
              show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hin1_lt64,
              Nat.pow_one, Nat.mod_eq_of_lt hprod2_lt64] at hc
            omega
          clear hc
          have htr1 : (BitVec.truncate 32 (BitVec.zeroExtend 64 in_len *
              BitVec.zeroExtend 64 w)).toNat = in_len.toNat * w.toNat := by
            rw [BitVec.truncate, BitVec.toNat_setWidth, hprod1, Nat.mod_eq_of_lt hin32]
          have htr2 : (BitVec.truncate 32 (((BitVec.zeroExtend 64 in_len + 1#64) >>> 1) *
              BitVec.zeroExtend 64 w)).toNat = (in_len.toNat + 1) / 2 * w.toNat := by
            rw [BitVec.truncate, BitVec.toNat_setWidth, hprod2, Nat.mod_eq_of_lt hout32]
          c0_hstraight
          c0_hcall hΓ_ok
          refine ⟨hdr, _, by framecalc using hmem_r, ?_⟩
          dsimp only
          c0_hsplit
          · have hok1 := hc; clear hc
            rw [Nat.mod_eq_of_lt hprod1_lt64, Nat.mod_eq_of_lt hin32] at hok1
            c0_hstraight
            c0_hcall hΓ_ok
            refine ⟨hdr, _, by framecalc using hmem_r, ?_⟩
            dsimp only
            c0_hsplit
            · have hok2 := hc; clear hc
              rw [show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hin1_lt64,
                Nat.pow_one, Nat.mod_eq_of_lt hprod2_lt64, Nat.mod_eq_of_lt hout32] at hok2
              have hlencap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat := hok1.1
              have hptr : (0 < in_len.toNat * w.toNat ∨
                  0 < (in_len.toNat + 1) / 2 * w.toNat) → hdr.lits_ptr ≠ 0#64 := fun h => by
                rcases h with h1 | h2
                · exact hok1.2.1 h1
                · exact hok2.2.1 h2
              have hin : in_off.toNat + in_len.toNat * w.toNat ≤ hdr.lits_len.toNat := by omega
              have hout : out_off.toNat + (in_len.toNat + 1) / 2 * w.toNat ≤
                  hdr.lits_len.toNat := by omega
              obtain ⟨hwf_in, hdisj⟩ := hwf ho hlencap hin32 hout32 (fun h1 => hptr (Or.inl h1))
                (fun h2 => hptr (Or.inr h2)) hin hout
              c0_hstraight
              refine FC.Head.head_wp_load rfl (load_hdr_lits_ptr_ofNat hmem_r) ?_
              c0_hstraight
              have hout64 : ((BitVec.zeroExtend 64 in_len + 1#64) >>> 1) =
                  BitVec.ofNat 64 ((in_len.toNat + 1) / 2) := by
                apply BitVec.eq_of_toNat_eq; rw [hdiv64, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by have := in_len.isLt; omega)]
              exact bv_cpop_layer_loop_wp Γ hΓ_add hinv ho rfl hlencap hcaplen hptr hout64
                hin32 hout32 hin hout hwf_in hdisj hmem hpost
            · have hno2 := hc; clear hc
              rw [show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hin1_lt64,
                Nat.pow_one, Nat.mod_eq_of_lt hprod2_lt64, Nat.mod_eq_of_lt hout32] at hno2
              c0_hfast_nogrp
              exact hJ () m ⟨hmem, Or.inr (fun ⟨hl, _, _, _, hp2, _, hb⟩ =>
                hno2 ⟨hl, hp2, by omega⟩)⟩
          · have hno1 := hc; clear hc
            rw [Nat.mod_eq_of_lt hprod1_lt64, Nat.mod_eq_of_lt hin32] at hno1
            c0_hfast_nogrp
            exact hJ () m ⟨hmem, Or.inr (fun ⟨hl, _, _, hp1, _, ha, _⟩ =>
              hno1 ⟨hl, hp1, by omega⟩)⟩

end

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
