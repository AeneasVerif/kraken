/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_sub_with_borrow
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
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
# WP Soundness Proof for `bv_blast_sub_with_borrow` (`Proofs.OpsDivCpop.bv_blast_sub_with_borrow`)

Proves `bv_blast_sub_with_borrow_wp`
(`bvBlastSubWithBorrowSpec.Le (Func.wp Γ bv_blast_sub_with_borrow_body)`).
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

private theorem bv_sub_oom_ret0_wp {Γ : Env} {h : Val i64} {a_off b_off out_off w : Val i32}
    {Q : Post [i32]} {X : XPost} {hdr hdr_prev hdr' : BVHdrState} {g g_prev g' : Aig}
    {aw' : List (BitVec 64)} {ht' lp1 litsPool : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64} {j stepGates : Nat}
    (ho : hdr.oom = 0#32)
    (hf_prev : hdr.AigFrame hdr_prev)
    (hg_prev : g ≤ g_prev)
    (hsz_prev : g_prev.nodes.size + stepGates ≤ g.nodes.size + 9 * w.toNat)
    (hf' : hdr.AigFrame hdr')
    (hg' : g ≤ g')
    (hsz' : g'.nodes.size ≤ g.nodes.size + 9 * w.toNat)
    (hinv' : AigInv hdr' g' aw' ht')
    (hlen1 : lp1.length = litsPool.length)
    (hagree1 : ∀ p, p < out_off.toNat ∨ out_off.toNat + j ≤ p →
      lp1.getD p 0#32 = litsPool.getD p 0#32)
    (hjw : j ≤ w.toNat)
    (hoom' : hdr'.oom ≠ 0#32)
    (hnofit : g_prev.A + 1 + g_prev.nodes.size + stepGates ≤ hdr_prev.aig_cap.toNat →
      g_prev.nodes.size + stepGates ≤ bvMaxGates → False)
    (hm' : (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp1 ⋆ R) m')
    (hpost : ∀ ret hdr'' g'' aw'' ht'' lp'' m'',
      hdr.AigFrame hdr'' → g ≤ g'' → g''.nodes.size ≤ g.nodes.size + 9 * w.toNat →
      AigInv hdr'' g'' aw'' ht'' → lp''.length = litsPool.length →
      (∀ p, p < out_off.toNat ∨ out_off.toNat + w.toNat ≤ p →
        lp''.getD p 0#32 = litsPool.getD p 0#32) →
      (hdr.oom ≠ 0#32 → hdr''.oom ≠ 0#32) →
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        b_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        g.A + 1 + g.nodes.size + 9 * w.toNat ≤ hdr.aig_cap.toNat →
        g.nodes.size + 9 * w.toNat ≤ bvMaxGates → hdr''.oom = 0#32) →
      (hdr''.oom ≠ 0#32 → ret = 0#32) →
      (hdr''.oom = 0#32 →
        SliceLitsWf hdr'' lp'' out_off.toNat w.toNat ∧
        (ret >>> 1).toNat < hdr''.aig_len.toNat ∧
        ∀ ρ, sliceVal g'' ρ lp'' out_off.toNat w.toNat =
          sliceVal g ρ litsPool a_off.toNat w.toNat -
            sliceVal g ρ litsPool b_off.toNat w.toNat ∧
          g''.evalLit ρ (UInt32.ofBitVec ret) =
            (sliceVal g ρ litsPool a_off.toNat w.toNat).ult
              (sliceVal g ρ litsPool b_off.toNat w.toNat)) →
      (bvHdrMem h hdr'' ⋆ array64 hdr''.aig_ptr aw'' ⋆
        array (t := i32) hdr''.ht_ptr ht'' ⋆ array (t := i32) hdr''.lits_ptr lp'' ⋆ R) m'' →
      Q (ret, ⟨⟩) m'') :
    wp Γ Q X (Expr.ret (Arg.imm 0#32, ())) m' := by
  c0_hfast_nogrp
  exact hpost 0#32 hdr' g' aw' ht' lp1 m' hf' hg' hsz' hinv' hlen1
    (fun p hp => hagree1 p (by
      rcases hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (by omega)))
    (fun hne => absurd ho hne)
    (fun _ _ _ _ _ _ ha hb => by
      exfalso
      apply hnofit
      · have hA : g.A = g_prev.A := hg_prev.1
        rw [hf_prev.aig_cap, ← hA]
        omega
      · omega)
    (fun _ => rfl) (fun hz => absurd hz hoom') hm'

/-- WP soundness proof for `bv_blast_sub_with_borrow` against `bvBlastSubWithBorrowSpec`. -/
private abbrev swbLoopInv (h : BitVec 64) (a_off b_off out_off w : BitVec 32)
    (hdr : BVHdrState) (g : Aig) (litsPool : List (BitVec 32)) (R : Mem 64 → Prop)
    (st : Nat × Val i32 × BVHdrState × Aig × List (BitVec 64) ×
      List (BitVec 32) × List (BitVec 32))
    (m1 : Mem 64) : Prop :=
  let (j, carry, hdr1, g1, aw1, ht1, lp1) := st
  hdr.AigFrame hdr1 ∧ g ≤ g1 ∧ g1.nodes.size ≤ g.nodes.size + 9 * j ∧
    AigInv hdr1 g1 aw1 ht1 ∧ lp1.length = litsPool.length ∧
    j ≤ w.toNat ∧ hdr1.oom = 0#32 ∧ (carry >>> 1).toNat < hdr1.aig_len.toNat ∧
    (∀ p, p < out_off.toNat ∨ out_off.toNat + j ≤ p →
      lp1.getD p 0#32 = litsPool.getD p 0#32) ∧
    (∀ k, k < j →
      ((lp1.getD (out_off.toNat + k) 0#32) >>> 1).toNat < hdr1.aig_len.toNat) ∧
    (∀ ρ, g1.evalLit ρ (UInt32.ofBitVec carry) =
      BitVec.carry j (sliceVal g ρ litsPool a_off.toNat w.toNat)
        (~~~(sliceVal g ρ litsPool b_off.toNat w.toNat)) true) ∧
    (∀ k, k < j → ∀ ρ,
      g1.evalLit ρ (UInt32.ofBitVec (lp1.getD (out_off.toNat + k) 0#32)) =
        (sliceVal g ρ litsPool a_off.toNat w.toNat -
          sliceVal g ρ litsPool b_off.toNat w.toNat).getLsbD k) ∧
    (array (t := i32) hdr.lits_ptr lp1 ⋆
      (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aw1 ⋆
        array (t := i32) hdr1.ht_ptr ht1 ⋆ R)) m1

/-- WP soundness proof for `bv_blast_sub_with_borrow` against `bvBlastSubWithBorrowSpec`. -/
public theorem bv_blast_sub_with_borrow_wp (Γ : Env)
    (hΓ_ok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hΓ_not : Γ.Has "bv_aig_not" bvAigNotSpec)
    (hΓ_and : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hΓ_or : Γ.Has "bv_aig_or" bvAigOrSpec)
    (hΓ_xor : Γ.Has "bv_aig_xor" bvAigXorSpec) :
    bvBlastSubWithBorrowSpec.Le (Func.wp Γ bv_blast_sub_with_borrow_body) := by
  intro ⟨h, a_off, b_off, out_off, w, ⟨⟩⟩ m Q X
  rintro ⟨hdr, g, aigWords, htSlots, litsPool, R, hinv, hlcap, hpre, hmem, hpost⟩
  dsimp [Func.wp, bv_blast_sub_with_borrow_body]
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' =>
    m' = m ∧ (hdr.oom ≠ 0#32 ∨ ¬(hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
      a_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      b_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      out_off.toNat + w.toNat ≤ hdr.lits_len.toNat))) ?_ ?_
  · intro J _ m' ⟨hm_eq, hfail⟩
    subst hm_eq
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hpost 0#32 { hdr with oom := 1#32 } g aigWords htSlots litsPool _
          hdr_with_oom_aigFrame (Aig.extends_rfl g) (by omega) (aigInv_set_oom 1#32 hinv)
          rfl (fun _ _ => rfl) (fun _ => by simp)
          (fun h0 hlcap0 hlptr ha hb ho _ _ => by
            exfalso; rcases hfail with hne | hbad
            · exact hne h0
            · exact hbad ⟨hlcap0, hlptr, ha, hb, ho⟩)
          (fun _ => rfl) (fun h => absurd h (by simp)) (by framecalc)
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne : hdr.oom ≠ 0#32 := by bv_omega
          c0_hfast_nogrp
          exact hJ () m ⟨rfl, Or.inl hne⟩
      · ftactic =>
          have ho : hdr.oom = 0#32 := by bv_omega
          c0_hcall hΓ_ok
          refine ⟨hdr, _, by framecalc, ?_⟩
          dsimp only
          c0_hsplit
          · have hok_a := hc; clear hc
            c0_hcall hΓ_ok
            refine ⟨hdr, _, by framecalc, ?_⟩
            dsimp only
            c0_hsplit
            · have hok_b := hc; clear hc
              c0_hcall hΓ_ok
              refine ⟨hdr, _, by framecalc, ?_⟩
              dsimp only
              c0_hsplit
              · have hok_o := hc; clear hc
                have haw : a_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by omega
                have hbw : b_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by omega
                have how : out_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by omega
                rcases hpre ho hok_a.1 hok_a.2.1 haw hbw how with
                  ⟨ha_wf, hb_wf, hdisj_a, hdisj_b⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ProofKit.c0_while_state
                      (fun st : Nat × Val i32 × BVHdrState × Aig × List (BitVec 64) ×
                          List (BitVec 32) × List (BitVec 32) =>
                        (st.2.1, BitVec.ofNat 32 st.1, ()))
                      (fun st => w.toNat - st.1)
                      (swbLoopInv h a_off b_off out_off w hdr g litsPool R) ?_ ?_
                    · intro J2 hJ2
                      refine hJ2 (0, 1#32, hdr, g, aigWords, htSlots, litsPool) _
                        ⟨Modifies.refl _ _, Aig.extends_rfl g, by dsimp; omega, hinv, rfl,
                          by omega, ho, by rw [hinv.aig_len_eq]; simp; omega, fun _ _ => rfl,
                          fun _ hk => False.elim (Nat.not_lt_zero _ hk),
                          fun ρ => by rw [evalLit_one, BitVec.carry_zero],
                          fun _ hk => False.elim (Nat.not_lt_zero _ hk), by framecalc⟩
                    · intro J2 st m1
                        ⟨hf1, hg1, hsz1, hinv1, hlen1, hjle, hoom1, hcarry_wf1, hagree1, hwf1,
                          hcarry_eval1, heval1, hm1⟩ hjind
                      rcases st with ⟨j, carry, hdr1, g1, aw1, ht1, lp1⟩
                      dsimp only at *
                      have hjn : (BitVec.ofNat 32 j).toNat = j := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; have := w.isLt; omega
                      c0_hstraight
                      c0_hsplit
                      · have hjlt : j < w.toNat := by omega
                        have ha_fit1 : a_off.toNat + (BitVec.ofNat 32 j).toNat < 2 ^ 32 := by
                          have := hdr.lits_cap.isLt; omega
                        have ha_fit2 : a_off.toNat + (BitVec.ofNat 32 j).toNat < lp1.length := by
                          omega
                        have hb_fit1 : b_off.toNat + (BitVec.ofNat 32 j).toNat < 2 ^ 32 := by
                          have := hdr.lits_cap.isLt; omega
                        have hb_fit2 : b_off.toNat + (BitVec.ofNat 32 j).toNat < lp1.length := by
                          omega
                        have ha_lp_lt : (a_off + BitVec.ofNat 32 j).toNat < lp1.length := by
                          bv_omega
                        have hb_lp_lt : (b_off + BitVec.ofNat 32 j).toNat < lp1.length := by
                          bv_omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have ha_lp1 : lp1.getD (a_off.toNat + j) 0#32 =
                                litsPool.getD (a_off.toNat + j) 0#32 := by
                              apply hagree1; unfold DisjointSlice at hdisj_a; omega
                            have hb_lp1 : lp1.getD (b_off.toNat + j) 0#32 =
                                litsPool.getD (b_off.toNat + j) 0#32 := by
                              apply hagree1; unfold DisjointSlice at hdisj_b; omega
                            have ha_idx : (a_off + BitVec.ofNat 32 j).toNat =
                                a_off.toNat + j := by
                              rw [BitVec.toNat_add, hjn, Nat.mod_eq_of_lt (by omega)]
                            have hb_idx : (b_off + BitVec.ofNat 32 j).toNat =
                                b_off.toNat + j := by
                              rw [BitVec.toNat_add, hjn, Nat.mod_eq_of_lt (by omega)]
                            have ha_get : lp1[(a_off + BitVec.ofNat 32 j).toNat]'(by
                                omega) = litsPool.getD (a_off.toNat + j) 0#32 := by
                              simp only [ha_idx]
                              rw [list_getD_eq_getElem lp1 0#32 (by omega)]; exact ha_lp1
                            have hb_get : lp1[(b_off + BitVec.ofNat 32 j).toNat]'(by
                                omega) = litsPool.getD (b_off.toNat + j) 0#32 := by
                              simp only [hb_idx]
                              rw [list_getD_eq_getElem lp1 0#32 (by omega)]; exact hb_lp1
                            c0_hcall hΓ_not
                            dsimp only [bvAigNotSpec]
                            have haig01 : hdr.aig_len.toNat ≤ hdr1.aig_len.toNat := by
                              have hA := hg1.1; have hsz := hg1.2.1
                              rw [hinv.aig_len_eq, hinv1.aig_len_eq, hA]; omega
                            have ha_lt1 :
                                (lp1[(a_off + BitVec.ofNat 32 j).toNat] >>> 1).toNat <
                                  hdr1.aig_len.toNat := by
                              rw [ha_get]; exact Nat.lt_of_lt_of_le (ha_wf.2 j hjlt) haig01
                            have hnb_lt1 :
                                ((lp1[(b_off + BitVec.ofNat 32 j).toNat] ^^^ 1#32) >>> 1).toNat <
                                  hdr1.aig_len.toNat := by
                              rw [aigLit_xor_one_shift, hb_get]
                              exact Nat.lt_of_lt_of_le (hb_wf.2 j hjlt) haig01
                            have ha_lt_g :
                                (UInt32.ofBitVec (litsPool.getD (a_off.toNat + j) 0#32)).toNat <
                                  2 * (g.A + 1 + g.nodes.size) := by
                              have hlt := ha_wf.2 j hjlt; rw [hinv.aig_len_eq] at hlt
                              exact lit_toNat_lt_of_shift hlt
                            have hb_lt_g :
                                (UInt32.ofBitVec (litsPool.getD (b_off.toNat + j) 0#32)).toNat <
                                  2 * (g.A + 1 + g.nodes.size) := by
                              have hlt := hb_wf.2 j hjlt; rw [hinv.aig_len_eq] at hlt
                              exact lit_toNat_lt_of_shift hlt
                            have hm1_op : (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aw1 ⋆
                                array (t := i32) hdr1.ht_ptr ht1 ⋆
                                array (t := i32) hdr1.lits_ptr lp1 ⋆ R) m1 := by
                              rw [hf1.lits_ptr]; framecalc
                            refine aigBinOom_wp Γ hΓ_xor hinv1 hoom1 ha_lt1 hnb_lt1 hm1_op ?_ ?_
                            · intro hdr2 g2 aw2 ht2 m2 hf12 hg12 hsz12 hinv2 hoom2 hnofit hm2
                              exact bv_sub_oom_ret0_wp ho hf1 hg1 (by omega) (hf1.trans hf12)
                                (Aig.extends_trans hg1 hg12) (by omega) hinv2 hlen1 hagree1
                                (by omega) hoom2 hnofit hm2 hpost
                            · intro s0 hdr2 g2 aw2 ht2 m2 hf12 hg12 hsz12 hinv2 ho2 hs0_wf
                                hs0_eval hm2
                              have haig12 : hdr1.aig_len.toNat ≤ hdr2.aig_len.toNat := by
                                have hA := hg12.1; have hsz := hg12.2.1
                                rw [hinv1.aig_len_eq, hinv2.aig_len_eq, hA]; omega
                              have hc_wf2 : (carry >>> 1).toNat < hdr2.aig_len.toNat :=
                                Nat.lt_of_lt_of_le hcarry_wf1 haig12
                              have hf2 := hf1.trans hf12
                              have hg2 := Aig.extends_trans hg1 hg12
                              refine aigBinOom_wp Γ hΓ_xor hinv2 ho2 hs0_wf hc_wf2 hm2 ?_ ?_
                              · intro hdr3 g3 aw3 ht3 m3 hf23 hg23 hsz23 hinv3 hoom3 hnofit hm3
                                exact bv_sub_oom_ret0_wp ho hf2 hg2 (by omega) (hf2.trans hf23)
                                  (Aig.extends_trans hg2 hg23) (by omega) hinv3 hlen1 hagree1
                                  (by omega) hoom3 hnofit hm3 hpost
                              · intro sum hdr3 g3 aw3 ht3 m3 hf23 hg23 hsz23 hinv3 ho3 hsum_wf
                                  hsum_eval hm3
                                have hf3 := hf2.trans hf23
                                have hg3 := Aig.extends_trans hg2 hg23
                                have ho_fit1 :
                                    out_off.toNat + (BitVec.ofNat 32 j).toNat < 2 ^ 32 := by
                                  have := hdr.lits_cap.isLt; omega
                                have ho_fit2 :
                                    out_off.toNat + (BitVec.ofNat 32 j).toNat < lp1.length := by
                                  omega
                                have hm3_l : (array (t := i32) hdr.lits_ptr lp1 ⋆
                                    (bvHdrMem h hdr3 ⋆ array64 hdr3.aig_ptr aw3 ⋆
                                      array (t := i32) hdr3.ht_ptr ht3 ⋆ R)) m3 := by
                                  rw [← hf3.lits_ptr]; framecalc
                                clear hm3
                                have ho_lp_lt :
                                    (out_off + BitVec.ofNat 32 j).toNat < lp1.length := by
                                  bv_omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    subst_vars
                                    have ho_idx : (out_off + BitVec.ofNat 32 j).toNat =
                                        out_off.toNat + j := by
                                      rw [BitVec.toNat_add, hjn, Nat.mod_eq_of_lt (by omega)]
                                    let lp2 := lp1.set (out_off.toNat + j) sum
                                    have hset_eq :
                                        lp1.set (out_off + BitVec.ofNat 32 j).toNat sum = lp2 := by
                                      dsimp only [lp2]; rw [ho_idx]
                                    have haig23 : hdr2.aig_len.toNat ≤ hdr3.aig_len.toNat := by
                                      have hA := hg23.1; have hsz := hg23.2.1
                                      rw [hinv2.aig_len_eq, hinv3.aig_len_eq, hA]; omega
                                    have hs0_wf3 : (s0 >>> 1).toNat < hdr3.aig_len.toNat :=
                                      Nat.lt_of_lt_of_le hs0_wf haig23
                                    have hc_wf3 : (carry >>> 1).toNat < hdr3.aig_len.toNat :=
                                      Nat.lt_of_lt_of_le hc_wf2 haig23
                                    have hlen2 : lp2.length = litsPool.length := by
                                      simp [lp2, hlen1]
                                    have hagree2 :
                                        ∀ p, p < out_off.toNat ∨ out_off.toNat + (j + 1) ≤ p →
                                          lp2.getD p 0#32 = litsPool.getD p 0#32 := by
                                      intro p hp
                                      have hne : p ≠ out_off.toNat + j := by omega
                                      dsimp only [lp2]; rw [list_getD_set_ne hne.symm]
                                      exact hagree1 p (by
                                        rcases hp with hp | hp
                                        · exact Or.inl hp
                                        · exact Or.inr (by omega))
                                    refine aigBinOom_wp (litsPool := lp2) (R := R)
                                      Γ hΓ_and hinv3 ho3 hs0_wf3 hc_wf3 ?_ ?_ ?_
                                    · rw [← hset_eq, hf3.lits_ptr]; framecalc
                                    · intro hdr4 g4 aw4 ht4 m4 hf34 hg34 hsz34 hinv4 hoom4 hnofit
                                        hm4
                                      exact bv_sub_oom_ret0_wp ho hf3 hg3 (by omega)
                                        (hf3.trans hf34) (Aig.extends_trans hg3 hg34) (by omega)
                                        hinv4 hlen2 hagree2 (by omega) hoom4 hnofit hm4 hpost
                                    · intro cs hdr4 g4 aw4 ht4 m4 hf34 hg34 hsz34 hinv4 ho4 hcs_wf
                                        hcs_eval hm4
                                      have hf4 := hf3.trans hf34
                                      have hg4 := Aig.extends_trans hg3 hg34
                                      have haig14 : hdr1.aig_len.toNat ≤ hdr4.aig_len.toNat := by
                                        have hA := hg12.1; have hA2 := hg23.1
                                        have hA3 := hg34.1
                                        have hs1 := hg12.2.1; have hs2 := hg23.2.1
                                        have hs3 := hg34.2.1
                                        rw [hinv1.aig_len_eq, hinv4.aig_len_eq, hA, hA2, hA3]
                                        omega
                                      have ha_wf4 :
                                          (lp1[(a_off + BitVec.ofNat 32 j).toNat] >>> 1).toNat <
                                            hdr4.aig_len.toNat :=
                                        Nat.lt_of_lt_of_le ha_lt1 haig14
                                      have hnb_wf4 :
                                          ((lp1[(b_off + BitVec.ofNat 32 j).toNat] ^^^ 1#32) >>>
                                              1).toNat < hdr4.aig_len.toNat :=
                                        Nat.lt_of_lt_of_le hnb_lt1 haig14
                                      refine aigBinOom_wp Γ hΓ_and hinv4 ho4 ha_wf4 hnb_wf4 hm4
                                        ?_ ?_
                                      · intro hdr5 g5 aw5 ht5 m5 hf45 hg45 hsz45 hinv5 hoom5
                                          hnofit hm5
                                        exact bv_sub_oom_ret0_wp ho hf4 hg4 (by omega)
                                          (hf4.trans hf45) (Aig.extends_trans hg4 hg45) (by omega)
                                          hinv5 hlen2 hagree2 (by omega) hoom5 hnofit hm5 hpost
                                      · intro ab hdr5 g5 aw5 ht5 m5 hf45 hg45 hsz45 hinv5 ho5
                                          hab_wf hab_eval hm5
                                        have hf5 := hf4.trans hf45
                                        have hg5 := Aig.extends_trans hg4 hg45
                                        have haig45 :
                                            hdr4.aig_len.toNat ≤ hdr5.aig_len.toNat := by
                                          have hA := hg45.1; have hs := hg45.2.1
                                          rw [hinv4.aig_len_eq, hinv5.aig_len_eq, hA]; omega
                                        have hcs_wf5 : (cs >>> 1).toNat < hdr5.aig_len.toNat :=
                                          Nat.lt_of_lt_of_le hcs_wf haig45
                                        refine aigBinOom_wp Γ hΓ_or hinv5 ho5 hcs_wf5 hab_wf hm5
                                          ?_ ?_
                                        · intro hdr6 g6 aw6 ht6 m6 hf56 hg56 hsz56 hinv6 hoom6
                                            hnofit hm6
                                          exact bv_sub_oom_ret0_wp ho hf5 hg5 (by omega)
                                            (hf5.trans hf56) (Aig.extends_trans hg5 hg56)
                                            (by omega) hinv6 hlen2 hagree2 (by omega) hoom6
                                            hnofit hm6 hpost
                                        · intro carry' hdr6 g6 aw6 ht6 m6 hf56 hg56 hsz56 hinv6
                                            ho6 hc'_wf hc'_eval hm6
                                          c0_hfast_nogrp
                                          have hadd_j1 :
                                              BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) :=
                                            by
                                            apply BitVec.eq_of_toNat_eq
                                            have := w.isLt
                                            have hmod1 : (1#32 : BitVec 32).toNat = 1 := rfl
                                            rw [BitVec.toNat_add, hjn, hmod1, BitVec.toNat_ofNat,
                                              Nat.mod_eq_of_lt (by omega)]
                                          rw [hadd_j1]
                                          have hf6 := hf5.trans hf56
                                          have hm6_l : (array (t := i32) hdr.lits_ptr lp2 ⋆
                                              (bvHdrMem h hdr6 ⋆ array64 hdr6.aig_ptr aw6 ⋆
                                                array (t := i32) hdr6.ht_ptr ht6 ⋆ R)) m6 := by
                                            rw [← hf6.lits_ptr]; framecalc
                                          have hg6 := Aig.extends_trans hg5 hg56
                                          have haig36 :
                                              hdr3.aig_len.toNat ≤ hdr6.aig_len.toNat := by
                                            have hA1 := hg34.1; have hA2 := hg45.1
                                            have hA3 := hg56.1
                                            have hs1 := hg34.2.1; have hs2 := hg45.2.1
                                            have hs3 := hg56.2.1
                                            rw [hinv3.aig_len_eq, hinv6.aig_len_eq, hA1, hA2, hA3]
                                            omega
                                          have hg36 : g3 ≤ g6 :=
                                            Aig.extends_trans hg34 (Aig.extends_trans hg45 hg56)
                                          have ha_lit1 : (UInt32.ofBitVec
                                              (litsPool.getD (a_off.toNat + j) 0#32)).toNat <
                                              2 * (g1.A + 1 + g1.nodes.size) := by
                                            have hA := hg1.1; have hsz := hg1.2.1; omega
                                          have hb_lit1 : (UInt32.ofBitVec
                                              (litsPool.getD (b_off.toNat + j) 0#32)).toNat <
                                              2 * (g1.A + 1 + g1.nodes.size) := by
                                            have hA := hg1.1; have hsz := hg1.2.1; omega
                                          have hc_lit2 : (UInt32.ofBitVec carry).toNat <
                                              2 * (g2.A + 1 + g2.nodes.size) := by
                                            have hlt := hc_wf2; rw [hinv2.aig_len_eq] at hlt
                                            exact lit_toNat_lt_of_shift hlt
                                          have hs0_lit2 : (UInt32.ofBitVec s0).toNat <
                                              2 * (g2.A + 1 + g2.nodes.size) := by
                                            have hlt := hs0_wf; rw [hinv2.aig_len_eq] at hlt
                                            exact lit_toNat_lt_of_shift hlt
                                          refine hjind (j + 1, carry', hdr6, g6, aw6, ht6, lp2)
                                            m6 (by omega)
                                            ⟨hf6, hg6, by omega, hinv6, hlen2,
                                              by omega, ho6, hc'_wf, hagree2, ?_, ?_, ?_, hm6_l⟩
                                          · intro k hk
                                            by_cases hkj : k = j
                                            · subst hkj; dsimp only [lp2]
                                              rw [list_getD_set_self lp1 0#32 sum (by omega)]
                                              exact Nat.lt_of_lt_of_le hsum_wf haig36
                                            · have hklt : k < j := by omega
                                              have hne : out_off.toNat + k ≠ out_off.toNat + j := by
                                                omega
                                              dsimp only [lp2]
                                              rw [list_getD_set_ne hne.symm]
                                              have haig16 :
                                                  hdr1.aig_len.toNat ≤ hdr6.aig_len.toNat :=
                                                Nat.le_trans haig12 (Nat.le_trans haig23 haig36)
                                              exact Nat.lt_of_lt_of_le (hwf1 k hklt) haig16
                                          · intro ρ
                                            dsimp only at hs0_eval hsum_eval
                                            dsimp only at hcs_eval hab_eval hc'_eval ⊢
                                            rw [hc'_eval ρ, Aig.evalLit_extend hg45
                                              (lit_toNat_lt_of_shift (by
                                                rw [← hinv4.aig_len_eq]; exact hcs_wf)),
                                              hcs_eval ρ, hab_eval ρ]
                                            have hg14 : g1 ≤ g4 := Aig.extends_trans hg12
                                              (Aig.extends_trans hg23 hg34)
                                            have ha_e : g4.evalLit ρ (UInt32.ofBitVec
                                                (lp1[(a_off + BitVec.ofNat 32 j).toNat])) =
                                                (sliceVal g ρ litsPool a_off.toNat
                                                  w.toNat).getLsbD j := by
                                              rw [ha_get, Aig.evalLit_extend hg14 ha_lit1,
                                                Aig.evalLit_extend hg1 ha_lt_g,
                                                sliceVal_getLsbD hjlt]
                                            have hnb_e : g4.evalLit ρ (UInt32.ofBitVec
                                                (lp1[(b_off + BitVec.ofNat 32 j).toNat] ^^^
                                                  1#32)) =
                                                (!(sliceVal g ρ litsPool b_off.toNat
                                                  w.toNat).getLsbD j) := by
                                              rw [evalLit_xor_one, hb_get,
                                                Aig.evalLit_extend hg14 hb_lit1,
                                                Aig.evalLit_extend hg1 hb_lt_g,
                                                sliceVal_getLsbD hjlt]
                                            have hs0_e : g3.evalLit ρ (UInt32.ofBitVec s0) =
                                                ((sliceVal g ρ litsPool a_off.toNat
                                                    w.toNat).getLsbD j ^^
                                                  !(sliceVal g ρ litsPool b_off.toNat
                                                    w.toNat).getLsbD j) := by
                                              rw [Aig.evalLit_extend hg23 hs0_lit2, hs0_eval ρ,
                                                ha_get, hb_get, evalLit_xor_one,
                                                Aig.evalLit_extend hg1 ha_lt_g,
                                                Aig.evalLit_extend hg1 hb_lt_g,
                                                sliceVal_getLsbD hjlt, sliceVal_getLsbD hjlt]
                                            have hc_e : g3.evalLit ρ (UInt32.ofBitVec carry) =
                                                BitVec.carry j
                                                  (sliceVal g ρ litsPool a_off.toNat w.toNat)
                                                  (~~~(sliceVal g ρ litsPool b_off.toNat w.toNat))
                                                  true := by
                                              rw [Aig.evalLit_extend hg23 hc_lit2,
                                                Aig.evalLit_extend hg12 (by
                                                  have hlt := hcarry_wf1
                                                  rw [hinv1.aig_len_eq] at hlt
                                                  exact lit_toNat_lt_of_shift hlt), hcarry_eval1 ρ]
                                            rw [hs0_e, hc_e, ha_e, hnb_e]
                                            rw [BitVec.carry_succ, BitVec.getLsbD_not]
                                            simp only [hjlt, decide_true, Bool.true_and]
                                            cases (sliceVal g ρ litsPool a_off.toNat
                                                w.toNat).getLsbD j <;>
                                              cases (sliceVal g ρ litsPool b_off.toNat
                                                  w.toNat).getLsbD j <;>
                                              cases BitVec.carry j
                                                  (sliceVal g ρ litsPool a_off.toNat w.toNat)
                                                  (~~~(sliceVal g ρ litsPool b_off.toNat w.toNat))
                                                  true <;> rfl
                                          · intro k hk ρ
                                            by_cases hkj : k = j
                                            · subst hkj; dsimp only [lp2] at *
                                              rw [list_getD_set_self lp1 0#32 sum (by omega)]
                                              have hsum_lt3 : (UInt32.ofBitVec sum).toNat <
                                                  2 * (g3.A + 1 + g3.nodes.size) := by
                                                have hlt := hsum_wf
                                                rw [hinv3.aig_len_eq] at hlt
                                                exact lit_toNat_lt_of_shift hlt
                                              rw [Aig.evalLit_extend hg36 hsum_lt3, hsum_eval ρ,
                                                hs0_eval ρ, ha_get, hb_get, evalLit_xor_one,
                                                Aig.evalLit_extend hg1 ha_lt_g,
                                                Aig.evalLit_extend hg1 hb_lt_g,
                                                Aig.evalLit_extend hg12 (by
                                                  have hlt := hcarry_wf1
                                                  rw [hinv1.aig_len_eq] at hlt
                                                  exact lit_toNat_lt_of_shift hlt),
                                                hcarry_eval1 ρ, bv_sub_diff_getLsbD _ _ hjlt,
                                                sliceVal_getLsbD hjlt, sliceVal_getLsbD hjlt]
                                            · have hklt : k < j := by omega
                                              have hne : out_off.toNat + k ≠ out_off.toNat + j := by
                                                omega
                                              dsimp only [lp2]
                                              rw [list_getD_set_ne hne.symm]
                                              have hg16 : g1 ≤ g6 :=
                                                Aig.extends_trans hg12
                                                  (Aig.extends_trans hg23 hg36)
                                              have hlit1 : (UInt32.ofBitVec
                                                  (lp1.getD (out_off.toNat + k) 0#32)).toNat <
                                                  2 * (g1.A + 1 + g1.nodes.size) := by
                                                have hlt := hwf1 k hklt
                                                rw [hinv1.aig_len_eq] at hlt
                                                exact lit_toNat_lt_of_shift hlt
                                              rw [Aig.evalLit_extend hg16 hlit1]
                                              exact heval1 k hklt ρ
                      · have hjge : j = w.toNat := by omega
                        clear hc
                        c0_hcall hΓ_not
                        dsimp only [bvAigNotSpec]
                        c0_hfast_nogrp
                        subst hjge
                        rw [← hf1.lits_ptr] at hm1
                        refine hpost (carry ^^^ 1#32) hdr1 g1 aw1 ht1 lp1 m1 hf1 hg1 hsz1 hinv1
                          hlen1 hagree1 (fun hne => absurd ho hne)
                          (fun _ _ _ _ _ _ _ _ => hoom1) (fun hne => absurd hoom1 hne)
                          (fun _ => ?_) (by framecalc)
                        refine ⟨⟨by rw [hf1.lits_len]; exact how, hwf1⟩, ?_, fun ρ => ?_⟩
                        · rw [aigLit_xor_one_shift]; exact hcarry_wf1
                        · constructor
                          · apply BitVec.eq_of_getLsbD_eq
                            intro i hi
                            rw [sliceVal_getLsbD hi, heval1 i hi ρ]
                          · rw [evalLit_xor_one, hcarry_eval1 ρ, BitVec.ult_eq_not_carry]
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
