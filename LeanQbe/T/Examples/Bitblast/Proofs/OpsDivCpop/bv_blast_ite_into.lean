/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_ite_into
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_blast_ite_into` (`Proofs.OpsDivCpop.bv_blast_ite_into`)

Proves `bv_blast_ite_into_wp` (`bvBlastIteIntoSpec.Le (Func.wp Γ bv_blast_ite_into_body)`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

section

attribute [local framecalc] bvHdrMem_eq_bytes

private theorem bv_blast_ite_into_loop_wp (Γ : Env) (hΓ_ite : Γ.Has "bv_aig_ite" bvAigIteSpec)
    {h : Val i64} {cond t_off f_off out_off w : Val i32} {Q : Post [Ty.bool]} {X : XPost}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aigWords htSlots)
    (hlcap : hdr.lits_cap.toNat ≤ litsPool.length)
    (ho : hdr.oom = 0#32)
    (hlen_cap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat)
    (_hlptr : 0 < w.toNat → hdr.lits_ptr ≠ 0#64)
    (htw : t_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (hfw : f_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (how : out_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (hcond_wf : 0 < w.toNat → (cond >>> 1).toNat < hdr.aig_len.toNat)
    (ht_wf : SliceLitsWf hdr litsPool t_off.toNat w.toNat)
    (hf_wf : SliceLitsWf hdr litsPool f_off.toNat w.toNat)
    (hdisj_t : DisjointSlice out_off.toNat w.toNat t_off.toNat w.toNat)
    (hdisj_f : DisjointSlice out_off.toNat w.toNat f_off.toNat w.toNat)
    (hm : (array (t := i32) hdr.lits_ptr litsPool ⋆
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ R)) m)
    (hpost : ∀ ret hdr' g' aigWords' htSlots' litsPool' m',
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 3 * w.toNat →
      AigInv hdr' g' aigWords' htSlots' → litsPool'.length = litsPool.length →
      (∀ p, p < out_off.toNat ∨ out_off.toNat + w.toNat ≤ p →
        litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
      (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) → (ret = true ↔ hdr'.oom = 0#32) →
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        t_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        f_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        g.A + 1 + g.nodes.size + 3 * w.toNat ≤ hdr.aig_cap.toNat →
        g.nodes.size + 3 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
      (ret = true → SliceLitsWf hdr' litsPool' out_off.toNat w.toNat ∧
        ∀ ρ, sliceVal g' ρ litsPool' out_off.toNat w.toNat =
          if g.evalLit ρ (UInt32.ofBitVec cond) then sliceVal g ρ litsPool t_off.toNat w.toNat
          else sliceVal g ρ litsPool f_off.toNat w.toNat) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X
      (Expr.group
        (fun Js => Blocks.cons (fun p : Tup Val [i32] =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i32) (Arg.var p.fst) (Arg.var w)) fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ (op2 (OpCode.add i32) (Arg.var t_off) (Arg.var p.fst)) fun p_2 =>
            Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_2.fst)) fun p_3 =>
            Expr.let_ (op2 (OpCode.mul i64) (Arg.var p_3.fst) (Arg.imm 4#64)) fun p_4 =>
            Expr.let_ (op2 (OpCode.add i64) (Arg.var hdr.lits_ptr) (Arg.var p_4.fst)) fun p_5 =>
            Expr.load i32 (Arg.var p_5.fst) fun ld_1 =>
            Expr.let_ (op2 (OpCode.add i32) (Arg.var f_off) (Arg.var p.fst)) fun p_6 =>
            Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_6.fst)) fun p_7 =>
            Expr.let_ (op2 (OpCode.mul i64) (Arg.var p_7.fst) (Arg.imm 4#64)) fun p_8 =>
            Expr.let_ (op2 (OpCode.add i64) (Arg.var hdr.lits_ptr) (Arg.var p_8.fst)) fun p_9 =>
            Expr.load i32 (Arg.var p_9.fst) fun ld_2 =>
            Expr.call (as := [i64, i32, i32, i32]) "bv_aig_ite"
              (Arg.var h, Arg.var cond, Arg.var ld_1, Arg.var ld_2, ())
              fun (p_10 : Tup Val [i32]) =>
            Expr.let_ (op2 (OpCode.add i64) (Arg.var h) (Arg.imm 120#64)) fun p_11 =>
            Expr.load i32 (Arg.var p_11.fst) fun ld_3 =>
            Expr.let_ (op2 (OpCode.cmp CmpOp.ne i32) (Arg.var ld_3) (Arg.imm 0#32)) fun p_12 =>
            Expr.jnz (Arg.var p_12.fst) (Expr.ret (Arg.imm false, ()))
              (Expr.let_ (op2 (OpCode.add i32) (Arg.var out_off) (Arg.var p.fst)) fun p_13 =>
              Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_13.fst)) fun p_14 =>
              Expr.let_ (op2 (OpCode.mul i64) (Arg.var p_14.fst) (Arg.imm 4#64)) fun p_15 =>
              Expr.let_ (op2 (OpCode.add i64) (Arg.var hdr.lits_ptr) (Arg.var p_15.fst))
                fun p_16 =>
              Expr.store (Arg.var p_10.fst) (Arg.var p_16.fst)
                (Expr.let_ (op2 (OpCode.add i32) (Arg.var p.fst) (Arg.imm 1#32)) fun p_17 =>
                Expr.jump Js.fst (Arg.var p_17.fst, ()))))
            (Expr.ret (Arg.imm true, ())))
          Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0#32, ()))) m := by
  refine ProofKit.c0_while_state
    (fun st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) ×
        List (BitVec 32) => (BitVec.ofNat 32 st.1, ()))
    (fun st => w.toNat - st.1)
    (fun st m' =>
      hdr.AigFrame st.2.1 ∧ g ≤ st.2.2.1 ∧
      st.2.2.1.nodes.size ≤ g.nodes.size + 3 * st.1 ∧
      AigInv st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 ∧
      st.2.2.2.2.2.length = litsPool.length ∧ st.1 ≤ w.toNat ∧ st.2.1.oom = 0#32 ∧
      (∀ p, p < out_off.toNat ∨ out_off.toNat + st.1 ≤ p →
        st.2.2.2.2.2.getD p 0#32 = litsPool.getD p 0#32) ∧
      (∀ k, k < st.1 →
        ((st.2.2.2.2.2.getD (out_off.toNat + k) 0#32) >>> 1).toNat < st.2.1.aig_len.toNat) ∧
      (∀ k, k < st.1 → ∀ ρ,
        st.2.2.1.evalLit ρ (UInt32.ofBitVec (st.2.2.2.2.2.getD (out_off.toNat + k) 0#32)) =
          if g.evalLit ρ (UInt32.ofBitVec cond) then
            g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (t_off.toNat + k) 0#32))
          else g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (f_off.toNat + k) 0#32))) ∧
      (array (t := i32) hdr.lits_ptr st.2.2.2.2.2 ⋆
        (bvHdrMem h st.2.1 ⋆ array64 st.2.1.aig_ptr st.2.2.2.1 ⋆
          array (t := i32) st.2.1.ht_ptr st.2.2.2.2.1 ⋆ R)) m') ?_ ?_
  · intro J2 hJ2
    exact hJ2 (0, hdr, g, aigWords, htSlots, litsPool) m
      ⟨Modifies.refl _ _, Aig.extends_rfl g, by dsimp; omega, hinv, rfl, by omega,
        ho, fun _ _ => rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk),
        fun _ hk => False.elim (Nat.not_lt_zero _ hk), hm⟩
  · intro J2 st m1 ⟨hf1, hg1, hsz1, hinv1, hlen1, hjle, hoom1, hagree1, hwf1, heval1, hm1⟩ hjind
    rcases st with ⟨j, hdr1, g1, aw1, ht1, lp1⟩
    dsimp only at hf1 hg1 hsz1 hinv1 hlen1 hjle hoom1 hagree1 hwf1 heval1 hm1 hjind ⊢
    have hmod_j : j % 2 ^ 32 = j := by
      rw [Nat.mod_eq_of_lt]; have := w.isLt; omega
    have hjn : (BitVec.ofNat 32 j).toNat = j := by rw [BitVec.toNat_ofNat]; exact hmod_j
    c0_hstraight
    c0_hsplit
    · have hjlt : j < w.toNat := by omega
      have ht_fit1 : t_off.toNat + (BitVec.ofNat 32 j).toNat < 2 ^ 32 := by
        have := hdr.lits_cap.isLt; omega
      have ht_fit2 : t_off.toNat + (BitVec.ofNat 32 j).toNat < lp1.length := by omega
      have hf_fit1 : f_off.toNat + (BitVec.ofNat 32 j).toNat < 2 ^ 32 := by
        have := hdr.lits_cap.isLt; omega
      have hf_fit2 : f_off.toNat + (BitVec.ofNat 32 j).toNat < lp1.length := by omega
      have ht_idx : BitVec.toNat (BitVec.setWidth 64 (t_off + BitVec.ofNat 32 j)) =
          t_off.toNat + j := by
        have hsum : (t_off + BitVec.ofNat 32 j).toNat = t_off.toNat + j := by
          rw [BitVec.toNat_add, hjn, Nat.mod_eq_of_lt]; omega
        rw [BitVec.toNat_setWidth, hsum, Nat.mod_eq_of_lt]; omega
      have hf_idx : BitVec.toNat (BitVec.setWidth 64 (f_off + BitVec.ofNat 32 j)) =
          f_off.toNat + j := by
        have hsum : (f_off + BitVec.ofNat 32 j).toNat = f_off.toNat + j := by
          rw [BitVec.toNat_add, hjn, Nat.mod_eq_of_lt]; omega
        rw [BitVec.toNat_setWidth, hsum, Nat.mod_eq_of_lt]; omega
      have ht_lp_lt : (t_off + BitVec.ofNat 32 j).toNat < lp1.length := by bv_omega
      have hf_lp_lt : (f_off + BitVec.ofNat 32 j).toNat < lp1.length := by bv_omega
      sym =>
        fsteps_nogrp
        ftactic =>
          c0_hcall hΓ_ite
          have haig_le : hdr.aig_len.toNat ≤ hdr1.aig_len.toNat := by
            have hA : g.A = g1.A := hg1.1
            have hsz := hg1.2.1
            rw [hinv.aig_len_eq, hinv1.aig_len_eq, hA]; omega
          have ht_lp1 :
              lp1.getD (t_off.toNat + j) 0#32 = litsPool.getD (t_off.toNat + j) 0#32 := by
            apply hagree1; unfold DisjointSlice at hdisj_t; omega
          have hf_lp1 :
              lp1.getD (f_off.toNat + j) 0#32 = litsPool.getD (f_off.toNat + j) 0#32 := by
            apply hagree1; unfold DisjointSlice at hdisj_f; omega
          have ht_get : lp1[(t_off + BitVec.ofNat 32 j).toNat]'(by omega) =
              litsPool.getD (t_off.toNat + j) 0#32 := by
            have hsum : (t_off + BitVec.ofNat 32 j).toNat = t_off.toNat + j := by
              rw [BitVec.toNat_add, hjn, Nat.mod_eq_of_lt]; omega
            simp only [hsum]
            rw [list_getD_eq_getElem lp1 0#32 (by omega)]
            exact ht_lp1
          have hf_get : lp1[(f_off + BitVec.ofNat 32 j).toNat]'(by omega) =
              litsPool.getD (f_off.toNat + j) 0#32 := by
            have hsum : (f_off + BitVec.ofNat 32 j).toNat = f_off.toNat + j := by
              rw [BitVec.toNat_add, hjn, Nat.mod_eq_of_lt]; omega
            simp only [hsum]
            rw [list_getD_eq_getElem lp1 0#32 (by omega)]
            exact hf_lp1
          have hm1_aig : (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aw1 ⋆
              array (t := i32) hdr1.ht_ptr ht1 ⋆
              (array (t := i32) hdr1.lits_ptr lp1 ⋆ R)) m1 := by
            rw [hf1.lits_ptr]
            framecalc
          refine ⟨hdr1, g1, aw1, ht1, array (t := i32) hdr1.lits_ptr lp1 ⋆ R, hinv1, ?_,
            hm1_aig, ?_⟩
          · intro _
            refine ⟨Nat.lt_of_lt_of_le (hcond_wf (by omega)) haig_le, ?_, ?_⟩
            · rw [ht_get]; exact Nat.lt_of_lt_of_le (ht_wf.2 j hjlt) haig_le
            · rw [hf_get]; exact Nat.lt_of_lt_of_le (hf_wf.2 j hjlt) haig_le
          · intro ret hdr2 g2 aw2 ht2 m2 hf12 hg12 hsz12 hinv2 hne2 hoom2 hres2 hm2
            rw [← hf12.lits_ptr] at hm2
            have hm2_full : (bvHdrMem h hdr2 ⋆ array64 hdr2.aig_ptr aw2 ⋆
                array (t := i32) hdr2.ht_ptr ht2 ⋆
                array (t := i32) hdr2.lits_ptr lp1 ⋆ R) m2 := by
              framecalc
            clear hm2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hne_oom : hdr2.oom ≠ 0#32 := by bv_omega
                  exact hpost false hdr2 g2 aw2 ht2 lp1 m2 (hf1.trans hf12)
                    (Aig.extends_trans hg1 hg12) (by omega) hinv2 hlen1
                    (fun p hp => hagree1 p (by
                      rcases hp with hp | hp
                      · exact Or.inl hp
                      · exact Or.inr (by omega)))
                    (fun h => absurd ho h) (by simp [hne_oom])
                    (fun _ _ _ _ _ _ ha hb => by
                      exfalso
                      have hle_cap2 : g1.A + 1 + g1.nodes.size + 3 ≤ hdr1.aig_cap.toNat := by
                        rw [hf1.aig_cap, ← hinv1.num_atoms_eq, hf1.num_atoms, hinv.num_atoms_eq]
                        omega
                      have hle_gates2 : g1.nodes.size + 3 ≤ bvMaxGates := by omega
                      exact hne_oom (hoom2 hoom1 hle_cap2 hle_gates2))
                    (fun h => absurd h (by decide)) hm2_full
              · ftactic =>
                  have ho2 : hdr2.oom = 0#32 := by bv_omega
                  rcases hres2 ho2 with ⟨hret_wf, hret_eval⟩
                  have ho_fit1 : out_off.toNat + (BitVec.ofNat 32 j).toNat < 2 ^ 32 := by
                    have := hdr.lits_cap.isLt; omega
                  have ho_fit2 : out_off.toNat + (BitVec.ofNat 32 j).toNat < lp1.length := by
                    omega
                  have ho_idx : (out_off + BitVec.ofNat 32 j).toNat =
                      out_off.toNat + (BitVec.ofNat 32 j).toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                  have ho_lp_lt : (out_off + BitVec.ofNat 32 j).toNat < lp1.length := by bv_omega
                  rw [hf12.lits_ptr, hf1.lits_ptr] at hm2_full
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      subst_vars
                      try simp only [Prod.snd]
                      have hadd_j1 : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := by
                        apply BitVec.eq_of_toNat_eq
                        have := w.isLt
                        have hmod1 : (1#32 : BitVec 32).toNat = 1 := rfl
                        rw [BitVec.toNat_add, hjn, hmod1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
                        omega
                      rw [hadd_j1]
                      rw [ho_idx] at *
                      let lp2 := lp1.set (out_off.toNat + (BitVec.ofNat 32 j).toNat) ret
                      refine hjind (j + 1, hdr2, g2, aw2, ht2, lp2) _ (by omega) ?_
                      have hg2 : g ≤ g2 := Aig.extends_trans hg1 hg12
                      have hf2 : hdr.AigFrame hdr2 := hf1.trans hf12
                      have haig12 : hdr1.aig_len.toNat ≤ hdr2.aig_len.toNat := by
                        have hA12 : g1.A = g2.A := hg12.1
                        have hsz12' := hg12.2.1
                        rw [hinv1.aig_len_eq, hinv2.aig_len_eq, hA12]; omega
                      refine ⟨hf2, hg2, by dsimp only; omega, hinv2, by simp [lp2, hlen1],
                        by omega, ho2, ?_, ?_, ?_, by framecalc⟩
                      · intro p hp
                        have hne_idx : p ≠ out_off.toNat + (BitVec.ofNat 32 j).toNat := by omega
                        dsimp only [lp2]
                        rw [list_getD_set_ne hne_idx.symm]
                        exact hagree1 p (by
                          rcases hp with hp | hp
                          · exact Or.inl hp
                          · exact Or.inr (by omega))
                      · intro k hk
                        by_cases hkj : k = j
                        · subst hkj
                          dsimp only [lp2]
                          simp only [hjn]
                          rw [list_getD_set_self lp1 0#32 ret (by omega)]
                          exact hret_wf
                        · have hklt : k < j := by omega
                          have hne_idx : out_off.toNat + k ≠
                              out_off.toNat + (BitVec.ofNat 32 j).toNat := by omega
                          dsimp only [lp2]
                          rw [list_getD_set_ne hne_idx.symm]
                          exact Nat.lt_of_lt_of_le (hwf1 k hklt) haig12
                      · intro k hk ρ
                        by_cases hkj : k = j
                        · subst hkj
                          dsimp only [lp2]
                          simp only [hjn]
                          rw [list_getD_set_self lp1 0#32 ret (by omega)]
                          rw [hret_eval ρ]
                          have hcond_lt :
                              (UInt32.ofBitVec cond).toNat < 2 * (g.A + 1 + g.nodes.size) := by
                            have hlt := hcond_wf (by omega)
                            rw [hinv.aig_len_eq] at hlt
                            exact lit_toNat_lt_of_shift hlt
                          have ht_lt2 :
                              (UInt32.ofBitVec (litsPool.getD (t_off.toNat + k) 0#32)).toNat <
                                2 * (g.A + 1 + g.nodes.size) := by
                            have hlt := ht_wf.2 k hjlt
                            rw [hinv.aig_len_eq] at hlt
                            exact lit_toNat_lt_of_shift hlt
                          have hf_lt2 :
                              (UInt32.ofBitVec (litsPool.getD (f_off.toNat + k) 0#32)).toNat <
                                2 * (g.A + 1 + g.nodes.size) := by
                            have hlt := hf_wf.2 k hjlt
                            rw [hinv.aig_len_eq] at hlt
                            exact lit_toNat_lt_of_shift hlt
                          rw [Aig.evalLit_extend hg1 hcond_lt]
                          have hgt : g1.evalLit ρ (UInt32.ofBitVec
                              (lp1[(t_off + BitVec.ofNat 32 k).toNat]'(by omega))) = g.evalLit ρ
                                  (UInt32.ofBitVec (litsPool.getD (t_off.toNat + k) 0#32)) := by
                            rw [ht_get]; exact Aig.evalLit_extend hg1 ht_lt2
                          have hgf : g1.evalLit ρ (UInt32.ofBitVec
                              (lp1[(f_off + BitVec.ofNat 32 k).toNat]'(by omega))) = g.evalLit ρ
                                  (UInt32.ofBitVec (litsPool.getD (f_off.toNat + k) 0#32)) := by
                            rw [hf_get]; exact Aig.evalLit_extend hg1 hf_lt2
                          rw [hgt, hgf]
                          cases g.evalLit ρ (UInt32.ofBitVec cond) <;> rfl
                        · have hklt : k < j := by omega
                          have hne_idx : out_off.toNat + k ≠
                              out_off.toNat + (BitVec.ofNat 32 j).toNat := by omega
                          dsimp only [lp2]
                          rw [list_getD_set_ne hne_idx.symm]
                          have hlt1 :
                              (UInt32.ofBitVec (lp1.getD (out_off.toNat + k) 0#32)).toNat <
                                2 * (g1.A + 1 + g1.nodes.size) := by
                            have hlt := hwf1 k hklt
                            rw [hinv1.aig_len_eq] at hlt
                            exact lit_toNat_lt_of_shift hlt
                          rw [Aig.evalLit_extend hg12 hlt1]
                          exact heval1 k hklt ρ
    · have hjge : j = w.toNat := by omega
      clear hc
      c0_hfast_nogrp
      subst hjge
      have hm1_out : (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aw1 ⋆
          array (t := i32) hdr1.ht_ptr ht1 ⋆
          array (t := i32) hdr1.lits_ptr lp1 ⋆ R) m1 := by
        rw [hf1.lits_ptr]
        framecalc
      exact hpost true hdr1 g1 aw1 ht1 lp1 m1 hf1 hg1 hsz1 hinv1 hlen1 hagree1
        (fun hne => absurd ho hne) (by simp [hoom1]) (fun _ _ _ _ _ _ _ _ => hoom1)
        (fun _ => ⟨⟨by rw [hf1.lits_len]; exact how, hwf1⟩, fun ρ => by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [sliceVal_getLsbD hi, heval1 i hi]
          cases hcond : g.evalLit ρ (UInt32.ofBitVec cond)
          · simp [sliceVal_getLsbD hi]
          · simp [sliceVal_getLsbD hi]⟩)
        hm1_out

/-- WP soundness proof for `bv_blast_ite_into` against `bvBlastIteIntoSpec`. -/
public theorem bv_blast_ite_into_wp (Γ : Env) (hΓ_ok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hΓ_ite : Γ.Has "bv_aig_ite" bvAigIteSpec) :
    bvBlastIteIntoSpec.Le (Func.wp Γ bv_blast_ite_into_body) := by
  intro ⟨h, cond, t_off, f_off, out_off, w, ⟨⟩⟩ m Q X
  rintro ⟨hdr, g, aigWords, htSlots, litsPool, R, hinv, hlcap, hpre, hmem, hpost⟩
  dsimp [Func.wp, bv_blast_ite_into_body]
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' =>
    m' = m ∧ (hdr.oom ≠ 0#32 ∨ ¬(hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
      t_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      f_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      out_off.toNat + w.toNat ≤ hdr.lits_len.toNat))) ?_ ?_
  · intro J _ m' ⟨hm_eq, hfail⟩
    subst hm_eq
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hpost false { hdr with oom := 1#32 } g aigWords htSlots litsPool _
          hdr_with_oom_aigFrame (Aig.extends_rfl g) (by omega) (aigInv_set_oom 1#32 hinv)
          rfl (fun _ _ => rfl) (fun _ => by simp) (by simp)
          (fun h0 hlcap0 hlptr ht hf ho _ _ => by
            exfalso; rcases hfail with hne | hbad
            · exact hne h0
            · exact hbad ⟨hlcap0, hlptr, ht, hf, ho⟩)
          (fun h => absurd h (by decide)) (by framecalc)
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne : hdr.oom ≠ 0#32 := by bv_omega
          exact hJ () m ⟨rfl, Or.inl hne⟩
      · ftactic =>
          have ho : hdr.oom = 0#32 := by bv_omega
          c0_hcall hΓ_ok
          refine ⟨hdr, _, by framecalc, ?_⟩
          dsimp only
          c0_hsplit
          · have hok_t := hc; clear hc
            c0_hcall hΓ_ok
            refine ⟨hdr, _, by framecalc, ?_⟩
            dsimp only
            c0_hsplit
            · have hok_f := hc; clear hc
              c0_hcall hΓ_ok
              refine ⟨hdr, _, by framecalc, ?_⟩
              dsimp only
              c0_hsplit
              · have hok_o := hc; clear hc
                have htw : t_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by omega
                have hfw : f_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by omega
                have how : out_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by omega
                rcases hpre ho hok_t.1 hok_t.2.1 htw hfw how with
                  ⟨hcond_wf, ht_wf, hf_wf, hdisj_t, hdisj_f⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine bv_blast_ite_into_loop_wp Γ hΓ_ite hinv hlcap ho hok_t.1 hok_t.2.1
                      htw hfw how hcond_wf ht_wf hf_wf hdisj_t hdisj_f ?_ hpost
                    framecalc
              · have hbad := hc; clear hc; c0_hfast_nogrp
                exact hJ () m ⟨rfl, Or.inr fun ⟨h1, h2, h3, h4, h5⟩ =>
                  hbad ⟨h1, h2, by omega, by omega⟩⟩
            · have hbad := hc; clear hc; c0_hfast_nogrp
              exact hJ () m ⟨rfl, Or.inr fun ⟨h1, h2, h3, h4, h5⟩ =>
                hbad ⟨h1, h2, by omega, by omega⟩⟩
          · have hbad := hc; clear hc; c0_hfast_nogrp
            exact hJ () m ⟨rfl, Or.inr fun ⟨h1, h2, h3, h4, h5⟩ =>
              hbad ⟨h1, h2, by omega, by omega⟩⟩

end

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
