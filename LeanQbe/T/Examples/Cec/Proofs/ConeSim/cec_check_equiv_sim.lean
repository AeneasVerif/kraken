/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_check_equiv_sim
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_map_cut_cone
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_chunk
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Cec.Src.ConeSim
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_check_equiv_sim` (`Cec.Proofs.ConeSim.cec_check_equiv_sim`)

Proves `cec_check_equiv_sim_wp` against `cecCheckEquivSimSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSim

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Src.ConeSim
open LeanQbe.T.Examples.Cec.Proofs.Common

private theorem bv32_xor_and1_ushr1_lt_sim {w o : BitVec 32} {n : Nat}
    (hw : w.toNat / 2 < n) : ((w ^^^ (o &&& 1#32)) >>> 1).toNat < n := by
  have h1 : ((w ^^^ (o &&& 1#32)) >>> 1) = (w >>> 1) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    by_cases hlt : i + 1 < 32 <;> simp [BitVec.getLsbD_ushiftRight]
  rw [h1]
  change (w >>> (1 : Nat)).toNat < n
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  exact hw

private theorem nChunks_pow2_le6 {nCut : BitVec 32} (hle : nCut.toNat ≤ 6) :
    2 ^ nCut.toNat ≤ (1#32).toNat * 64 := by
  have h6 : 2 ^ nCut.toNat ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) hle
  rw [show (2 : Nat) ^ 6 = 64 by decide] at h6
  rw [show (1#32 : BitVec 32).toNat = 1 from rfl]
  omega

private theorem nChunks_pow2_gt6 {nCut : BitVec 32} (hcut : nCut.toNat ≤ 12)
    (hgt : ¬ nCut.toNat ≤ 6) :
    2 ^ nCut.toNat ≤ ((1 : BitVec 32) <<< ((nCut - 6).toNat % 32)).toNat * 64 := by
  have hsub : (nCut - 6).toNat = nCut.toNat - 6 := by bv_omega
  have hmod : (nCut - 6).toNat % 32 = nCut.toNat - 6 := by omega
  rw [hmod, BitVec.toNat_shiftLeft, show (1 : BitVec 32).toNat = 1 from rfl, Nat.shiftLeft_eq]
  have hpow : 2 ^ (nCut.toNat - 6) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [show (2 : Nat) ^ 6 = 64 by decide] at hpow
  rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega), show 64 = 2 ^ 6 by decide, ← Nat.pow_add,
    show nCut.toNat - 6 + 6 = nCut.toNat by omega]
  exact Nat.le_refl _

private theorem wp_sim_chunks_tail {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hChunk : Γ.Has "cec_sim_chunk" cecSimChunkSpec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    (target refLit flags nCut nCone lhs rwLit nv : BitVec 32)
    (s s1 : CecCtxState) (newW : List (BitVec 64))
    (sub n2l1 l2n1 cone1 lits : List (BitVec 32))
    (dimBs hintsBs : List UInt8) (orig ng : Aig)
    (R : Mem 64 → Prop) (m1 : Mem 64)
    (htGt : s.n_pi.toNat < target.toNat)
    (htLt : target.toNat < s.cur.toNat)
    (hcut : nCut.toNat ≤ cecSimMaxCutNat)
    (hnvBound : 1 + nCut.toNat + nCone.toNat ≤ s.new_len.toNat)
    (hdimNeed : 8 * (1 + nCut.toNat + nCone.toNat) ≤ s.dimacs_cap.toNat)
    (hlhsEq : sub[target.toNat]? = some lhs)
    (hlhsLt : (lhs >>> 1).toNat < s.new_len.toNat)
    (hrwLt : (rwLit >>> 1).toNat < s.new_len.toNat)
    (hflg : (flags = 0#32 ∧ (refLit >>> 1).toNat < s.new_len.toNat) ∨
      (flags = 1#32 ∧ (refLit >>> 1).toNat < s.cur.toNat))
    (haig : NewAigInv s newW ng)
    (hsubInv : SubstInv s sub)
    (hsok : SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat)
    (hbufs1 : ConeSatBufsOk s1 l2n1 cone1 lits dimBs)
    (hs1Eq : s1 = { s with hints_pos := s1.hints_pos })
    (hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs)
    (hsim : SimCutConeInv s ng nCut.toNat nCone.toNat nv.toNat n2l1 l2n1 cone1)
    (hvl : ∃ vl, n2l1[(lhs >>> 1).toNat]? = some vl ∧ vl ≠ cecNone32)
    (hvr : ∃ vr, n2l1[(rwLit >>> 1).toNat]? = some vr ∧ vr ≠ cecNone32)
    (hm1 : (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBs ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m1)
    (hQ : ∀ (ok : Bool) (s' : CecCtxState)
      (sub' n2l' l2n' cone' : List (BitVec 32)) (dimBs' : List UInt8) m',
      s' = { s with hints_pos := s'.hints_pos } →
      SubstInv s' sub' →
      SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat →
      LocalClearInv s.new_cap.toNat n2l' →
      ConeSatBufsOk s' l2n' cone' lits dimBs' →
      StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
      (coneSatMem s' newW n2l' l2n' cone' lits dimBs' ⋆
        array (t := i32) s.subst sub' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
      (ok = true →
        s.n_pi.toNat < target.toNat ∧ target.toNat < s.cur.toNat ∧
        nCut.toNat ≤ cecSimMaxCutNat ∧
        ((flags = 0#32 ∧ (refLit >>> 1).toNat < s.new_len.toNat) ∨
         (flags = 1#32 ∧ (refLit >>> 1).toNat < s.cur.toNat)) ∧
        ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone') →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun (_J_1, ()) => Blocks.cons
          (fun (p_12, ()) =>
            Expr.group (sig := [[i32]])
              (fun (J_2, ()) => Blocks.cons
                (fun (p_13, ()) =>
                  Expr.let_ ⟨OpCode.cmp .ult i32 .bool rfl,
                    (Arg.var p_13, Arg.var p_12, ())⟩ fun p_14 =>
                  Expr.jnz (Arg.var (t := .bool) p_14.1)
                    (Expr.call (rs := [.bool])
                      (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool])
                      "cec_sim_chunk"
                      (Arg.var s.work_base, Arg.var lhs, Arg.var rwLit,
                        Arg.var nCut, Arg.var nCone, Arg.var p_13, ()) fun p_15 =>
                      Expr.jnz (Arg.var (t := .bool) p_15.1)
                        (Expr.let_ ⟨OpCode.add i32, (Arg.var p_13, Arg.imm (t := i32) 1, ())⟩
                          fun p => Expr.jump J_2 (Arg.var p.1, ()))
                        (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [])
                          "cec_clear_local" (Arg.var s.work_base, Arg.var nv, ()) fun _ =>
                          Expr.ret (Arg.imm (t := .bool) false, ())))
                    (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [])
                      "cec_clear_local" (Arg.var s.work_base, Arg.var nv, ()) fun _ =>
                      Expr.let_ ⟨OpCode.zext 32 64, (Arg.var target, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm (t := i64) 4, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var s.subst, Arg.var p.1, ())⟩ fun p =>
                      Expr.store (t := i32) (Arg.var rwLit) (Arg.var p.1)
                        (Expr.ret (Arg.imm (t := .bool) true, ()))))
                Blocks.nil)
              fun (J_2, ()) => Expr.jump J_2 (Arg.imm (t := i32) 0, ()))
          Blocks.nil)
        fun (J_1, ()) =>
          Expr.let_ ⟨OpCode.cmp .ule i32 .bool rfl,
            (Arg.var nCut, Arg.imm (t := i32) 6, ())⟩ fun p_10 =>
          Expr.jnz (Arg.var (t := .bool) p_10.1)
            (Expr.jump J_1 (Arg.imm (t := i32) 1, ()))
            (Expr.let_ ⟨OpCode.sub i32, (Arg.var nCut, Arg.imm (t := i32) 6, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.shl i32, (Arg.imm (t := i32) 1, Arg.var p.1, ())⟩ fun p_11 =>
              Expr.jump J_1 (Arg.var p_11.1, ()))) m1 := by
  have hs1_wb : s1.work_base = s.work_base := by rw [hs1Eq]
  have hs1_nl : s1.new_len = s.new_len := by rw [hs1Eq]
  have hs1_nc : s1.new_cap = s.new_cap := by rw [hs1Eq]
  have hs1_dc : s1.dimacs_cap = s.dimacs_cap := by rw [hs1Eq]
  have hs1_cur : s1.cur = s.cur := by rw [hs1Eq]
  have hs1_subInv : SubstInv s1 sub := by
    rcases hsubInv with ⟨hl, hg, hle, h0, hpis, hbd⟩
    rw [hs1Eq]; exact ⟨hl, hg, hle, h0, hpis, hbd⟩
  have hs1_sok : SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s1.cur.toNat := by
    rw [hs1_cur]; exact hsok
  have hs1_aig : NewAigInv s1 newW ng := by rw [hs1Eq]; exact haig
  have hpm1 : ConePartialMap s1.new_len.toNat s1.new_cap.toNat nv.toNat n2l1 l2n1 := by
    rw [hs1_nl, hs1_nc]; exact hsim.2.1
  have haig1_nv : SimCutConeInv s1 ng nCut.toNat nCone.toNat (1 + nCut.toNat + nCone.toNat)
      n2l1 l2n1 cone1 := by
    rcases hsim with ⟨hnv, _, hl2n0, hn2l0, hcb0, hok0⟩
    have hpm1' : ConePartialMap s1.new_len.toNat s1.new_cap.toNat
        (1 + nCut.toNat + nCone.toNat) n2l1 l2n1 := by rw [← hnv]; exact hpm1
    have hcb1 : ConeBufValid s1.n_pi.toNat s1.new_len.toNat nCone.toNat cone1 := by
      rw [show s1.n_pi = s.n_pi by rw [hs1Eq], hs1_nl]; exact hcb0
    exact ⟨rfl, hpm1', hl2n0, hn2l0, hcb1, hok0⟩
  refine wp_join_group (ts := [i32])
    (fun (nChunks, ()) ml =>
      2 ^ nCut.toNat ≤ nChunks.toNat * 64 ∧ ml = m1)
    (fun J_1 (nChunks, ()) ml ⟨hpow, hml_eq⟩ => by
      symm at hml_eq; subst hml_eq
      simp only [Blocks.get]
      sym =>
        fsteps_nogrp
        tactic =>
          refine wp_loop_inv (ts := [i32])
            (fun (c, ()) ml =>
              ∃ dimBsL : List UInt8,
                c.toNat ≤ nChunks.toNat ∧
                ConeSatBufsOk s1 l2n1 cone1 lits dimBsL ∧
                (∀ a, a < c.toNat * 64 →
                  evalSimLit ng n2l1 l2n1 nCut.toNat a (UInt32.ofBitVec lhs) =
                    evalSimLit ng n2l1 l2n1 nCut.toNat a (UInt32.ofBitVec rwLit)) ∧
                (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBsL ⋆
                  array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) ml)
            (fun (c, ()) _ => nChunks.toNat - c.toNat)
            (fun J_2 _ => by
              sym =>
                fsteps
                tactic =>
                  exact ⟨dimBs, Nat.zero_le _, hbufs1, fun a ha => by exfalso; simp at ha, hm1⟩)
            (fun J_2 (c, ()) ml ⟨dimBsL, hcLe, hbufsL, hagree, hml⟩ ih => by
              simp only [Blocks.get]
              have hclearFail : ∀ dimBsF mF,
                  ConeSatBufsOk s1 l2n1 cone1 lits dimBsF →
                  (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBsF ⋆
                    array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) mF →
                  wp Γ Q X
                    (Expr.call (rs := [.bool]) (as := [i64, i32]) (bs := [])
                      "cec_clear_local" (Arg.var s.work_base, Arg.var nv, ()) fun _ =>
                      Expr.ret (Arg.imm (t := .bool) false, ())) mF := by
                intro dimBsF mF hbufsF hmF
                apply wp_call_of_spec; apply hClear
                dsimp only [vals, Arg.val]
                have hclr_pre : (cecCtxMem s1.work_base s1 ⋆
                    array (t := i32) s1.node_to_local n2l1 ⋆
                    array (t := i32) s1.local_to_node l2n1 ⋆
                    (array64 s1.new_aig newW ⋆ array (t := i32) s1.cone_buf cone1 ⋆
                      array (t := i32) s1.lits_buf lits ⋆ bytesMem s1.dimacs_buf dimBsF ⋆
                      cecSubWorkMem s1.sub_work (s1.work_end.toNat - s1.sub_work.toNat)
                        (s1.kitten_ok != 0#32) s1.kissat_hdr s1.kitten_max_v.toNat ⋆
                      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R)) mF := by
                  unfold coneSatMem at hmF; framecalc using hmF
                rw [hs1_wb] at hclr_pre
                refine ⟨s1, n2l1, l2n1, _, hpm1, hclr_pre, ?_⟩
                intro n2l' m' hclr' hm'
                sym =>
                  fsteps
                  tactic =>
                    refine hQ false s1 sub n2l' l2n1 cone1 dimBsF m' hs1Eq hs1_subInv hs1_sok
                      (by rwa [← hs1_nc]) hbufsF hstr1 ?_ (fun h => by cases h)
                    unfold coneSatMem
                    rw [hs1_wb]
                    framecalc using hm'
              sym =>
                fsteps
                · tactic =>
                    have hcLt : c.toNat < nChunks.toNat := by bv_omega
                    have hm_ch : (cecCtxMem s1.work_base s1 ⋆ array64 s1.new_aig newW ⋆
                        array (t := i32) s1.node_to_local n2l1 ⋆
                        array (t := i32) s1.cone_buf cone1 ⋆
                        bytesMem s1.dimacs_buf dimBsL ⋆
                        (array (t := i32) s1.local_to_node l2n1 ⋆
                          array (t := i32) s1.lits_buf lits ⋆
                          cecSubWorkMem s1.sub_work (s1.work_end.toNat - s1.sub_work.toNat)
                            (s1.kitten_ok != 0#32) s1.kissat_hdr s1.kitten_max_v.toNat ⋆
                          array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R)) ml := by
                      unfold coneSatMem at hml; framecalc using hml
                    rw [hs1_wb] at hm_ch
                    apply wp_call_of_spec; apply hChunk
                    dsimp only [vals, Arg.val]
                    have hdimLenL : dimBsL.length = s1.dimacs_cap.toNat := hbufsL.2.2.2.2.2.1
                    have hdimFitL : dimBsL.length ≤ 2 ^ 64 := by
                      have := s1.dimacs_cap.isLt; omega
                    have hdimWrapL : s1.dimacs_buf.toNat + dimBsL.length < 2 ^ 64 := by
                      rw [hdimLenL]; exact hbufsL.2.2.2.2.1
                    refine ⟨s1, newW, n2l1, l2n1, cone1, dimBsL, ng, _,
                      hcut, by rw [hs1_nl]; exact hnvBound,
                      by rw [hdimLenL, hs1_dc]; exact hdimNeed,
                      hdimFitL, hdimWrapL, by rw [hs1_nl]; exact hlhsLt,
                      by rw [hs1_nl]; exact hrwLt, hs1_aig, haig1_nv, hvl, hvr, hm_ch, ?_⟩
                    intro okCh dimBs' m' hdim' hm' hch_ok
                    have hbufs' : ConeSatBufsOk s1 l2n1 cone1 lits dimBs' :=
                      ⟨hbufsL.1, hbufsL.2.1, hbufsL.2.2.1, hbufsL.2.2.2.1,
                        hbufsL.2.2.2.2.1, hdim'.trans hdimLenL, hbufsL.2.2.2.2.2.2⟩
                    have hm'_sat : (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBs' ⋆
                        array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' := by
                      unfold coneSatMem
                      rw [hs1_wb]
                      framecalc using hm'
                    sym =>
                      fsteps
                      · tactic => bv_omega
                      · tactic =>
                          have hc1 : (c + 1).toNat = c.toNat + 1 := by bv_omega
                          refine ⟨dimBs', by rw [hc1]; omega, hbufs', ?_, hm'_sat⟩
                          intro a ha
                          rw [hc1] at ha
                          by_cases ha_old : a < c.toNat * 64
                          · exact hagree a ha_old
                          · have hb : a - c.toNat * 64 < 64 := by omega
                            have heq_a : c.toNat * 64 + (a - c.toNat * 64) = a := by omega
                            simpa only [heq_a] using hch_ok ‹okCh = true› (a - c.toNat * 64) hb
                      · tactic => exact hclearFail dimBs' m' hbufs' hm'_sat
                · tactic =>
                    have hcEq : c.toNat = nChunks.toNat := by bv_omega
                    rw [hcEq] at hagree
                    have hall : ∀ a, a < 2 ^ nCut.toNat →
                        evalSimLit ng n2l1 l2n1 nCut.toNat a (UInt32.ofBitVec lhs) =
                          evalSimLit ng n2l1 l2n1 nCut.toNat a (UInt32.ofBitVec rwLit) :=
                      fun a ha => hagree a (Nat.lt_of_lt_of_le ha hpow)
                    have heq_ng : ∀ ρ : Nat → Bool,
                        ng.evalLit ρ (UInt32.ofBitVec lhs) =
                          ng.evalLit ρ (UInt32.ofBitVec rwLit) := fun ρ => by
                      rcases hvl with ⟨vl, hvlEq, hvlNe⟩
                      rcases hvr with ⟨vr, hvrEq, hvrNe⟩
                      have hvlN2l : (lhs >>> 1).toNat < s.new_cap.toNat := by
                        rw [← hsim.2.1.1]; exact (List.getElem?_eq_some_iff.mp hvlEq).1
                      have hvrN2l : (rwLit >>> 1).toNat < s.new_cap.toNat := by
                        rw [← hsim.2.1.1]; exact (List.getElem?_eq_some_iff.mp hvrEq).1
                      have hvlLt : vl.toNat < 1 + nCut.toNat + nCone.toNat := by
                        rw [← hsim.1]
                        exact conePartialMap_lookup_v_lt hsim.2.1 s.new_cap.isLt hvlN2l hvlEq hvlNe
                      have hvrLt : vr.toNat < 1 + nCut.toNat + nCone.toNat := by
                        rw [← hsim.1]
                        exact conePartialMap_lookup_v_lt hsim.2.1 s.new_cap.isLt hvrN2l hvrEq hvrNe
                      exact cut_sim_sound hsim.2.2.2.2.2 hvlEq hvlLt hvrEq hvrLt hall ρ
                    apply wp_call_of_spec; apply hClear
                    dsimp only [vals, Arg.val]
                    have hclr_pre : (cecCtxMem s1.work_base s1 ⋆
                        array (t := i32) s1.node_to_local n2l1 ⋆
                        array (t := i32) s1.local_to_node l2n1 ⋆
                        (array64 s1.new_aig newW ⋆ array (t := i32) s1.cone_buf cone1 ⋆
                          array (t := i32) s1.lits_buf lits ⋆ bytesMem s1.dimacs_buf dimBsL ⋆
                          cecSubWorkMem s1.sub_work (s1.work_end.toNat - s1.sub_work.toNat)
                            (s1.kitten_ok != 0#32) s1.kissat_hdr s1.kitten_max_v.toNat ⋆
                          array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R)) ml := by
                      unfold coneSatMem at hml; framecalc using hml
                    rw [hs1_wb] at hclr_pre
                    refine ⟨s1, n2l1, l2n1, _, hpm1, hclr_pre, ?_⟩
                    intro n2l' m' hclr' hm'
                    have htSub : target.toNat < sub.length := by
                      have := hsubInv.1; have := hsubInv.2.2.1; omega
                    have hm'_st : (array (t := i32) s.subst sub ⋆
                        (coneSatMem s1 newW n2l' l2n1 cone1 lits dimBsL ⋆
                          bytesMem s.hints_ptr hintsBs ⋆ R)) m' := by
                      unfold coneSatMem
                      rw [hs1_wb]
                      framecalc using hm'
                    clear hm'
                    sym =>
                      fsteps
                      tactic =>
                        rename_i m_f pk hpk _ hm_f
                        rw [hpk] at hm_f
                        have hs1_subInv' :=
                          substInv_set_target_sim hs1Eq hsubInv htGt htLt hrwLt
                        have hs1_sok' : SubstOk orig ng
                            ((sub.set target.toNat rwLit).map UInt32.ofBitVec).toArray
                            s1.cur.toNat := by
                          rw [hs1_cur]
                          exact substOk_set_target_sim haig hsok hsubInv.2.2.1 hsubInv.1 htLt
                            hlhsEq hrwLt heq_ng
                        have hm_ret : (coneSatMem s1 newW n2l' l2n1 cone1 lits dimBsL ⋆
                            array (t := i32) s.subst (sub.set target.toNat rwLit) ⋆
                            bytesMem s.hints_ptr hintsBs ⋆ R) m_f := by
                          framecalc using hm_f
                        exact hQ true s1 (sub.set target.toNat rwLit) n2l' l2n1 cone1 dimBsL m_f
                          hs1Eq hs1_subInv' hs1_sok' (by rwa [← hs1_nc]) hbufsL hstr1 hm_ret
                          (fun _ => ⟨htGt, htLt, hcut, hflg, hsim.2.2.2.2.1⟩)))
    (fun J_1 _ => by
      sym =>
        fsteps
        · tactic =>
            have hle : nCut.toNat ≤ 6 := by bv_omega
            exact ⟨nChunks_pow2_le6 hle, rfl⟩
        · tactic =>
            have hgt : ¬ nCut.toNat ≤ 6 := by bv_omega
            exact ⟨nChunks_pow2_gt6 (by unfold cecSimMaxCutNat at hcut; exact hcut) hgt, rfl⟩)

/-- WP soundness proof for `cec_check_equiv_sim` against `cecCheckEquivSimSpec`. -/
public theorem cec_check_equiv_sim_wp (Γ : Env)
    (hSubstLit : Γ.Has "cec_subst_lit" cecSubstLitSpec)
    (hMap : Γ.Has "cec_sim_map_cut_cone" cecSimMapCutConeSpec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    (hChunk : Γ.Has "cec_sim_chunk" cecSimChunkSpec) :
    ∀ xs m Q X, cecCheckEquivSimSpec xs m Q X →
      Func.wp Γ cec_check_equiv_sim_body xs m Q X := by
  rintro ⟨cxPtr, target, refLit, flags, nCut, nCone, ⟨⟩⟩ m Q X
    ⟨s, newW, sub, n2l, l2n, cone, lits, dimBs, hintsBs, orig, ng, R,
      hcx, haig, hsubInv, hsok, hclr, hbufs, hstr, hm, hQ⟩
  subst hcx
  have hFail : Q (false, ()) m :=
    hQ false s sub n2l l2n cone dimBs m rfl hsubInv hsok hclr hbufs hstr hm
      (fun h => False.elim (Bool.noConfusion h))
  have hm_at : (Eq ((toCecCtx s).toBytes.At s.work_base) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ array (t := i32) s.lits_buf lits ⋆
      bytesMem s.dimacs_buf dimBs ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m := by
    unfold coneSatMem at hm; rw [cecCtxMem_eq_At] at hm; framecalc using hm
  clear hm
  unfold Func.wp cec_check_equiv_sim_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic => exact hFail
    · tactic =>
        have hflLe : flags.toNat ≤ 1 := by bv_omega
        have htGt : s.n_pi.toNat < target.toNat := by bv_omega
        have htLt : target.toNat < s.cur.toNat := by bv_omega
        have hcut : nCut.toNat ≤ cecSimMaxCutNat := by
          unfold cecSimMaxCutNat; bv_omega
        have hnv64 : (1#64 + nCut.zeroExtend 64 + nCone.zeroExtend 64).toNat =
            1 + nCut.toNat + nCone.toNat := by
          have := nCone.isLt; bv_omega
        have hnvBound : 1 + nCut.toNat + nCone.toNat ≤ s.new_len.toNat := by
          rw [← hnv64]; bv_omega
        have hdimNeed : 8 * (1 + nCut.toNat + nCone.toNat) ≤ s.dimacs_cap.toNat := by
          have := s.new_len.isLt
          have := s.dimacs_cap.isLt
          have := nCut.isLt
          have := nCone.isLt
          bv_omega
        have htSub : target.toNat < sub.length := by
          have := hsubInv.1; have := hsubInv.2.2.1; omega
        obtain ⟨lhs, hlhsEq, hlhsLt⟩ := hsubInv.2.2.2.2.2 target.toNat htLt
        have hlhsGet : sub[target.toNat]'htSub = lhs :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem htSub, hlhsEq])
        refine wp_load_array (t := i32) (base := s.subst) (xs := sub) (i := target.toNat)
          (by decide) ?_ htSub (by framecalc using hm_at) ?_
        · dsimp only [Arg.val]
          rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, c0_u32_mul_ofNat]
          rfl
        · dsimp only
          rw [hlhsGet]
          apply wp_join_group (ts := [i32])
              (fun (rwLit, ()) ml =>
                (rwLit >>> 1).toNat < s.new_len.toNat ∧
                ((flags = 0#32 ∧ (refLit >>> 1).toNat < s.new_len.toNat) ∨
                 (flags = 1#32 ∧ (refLit >>> 1).toNat < s.cur.toNat)) ∧
                ml = m)
          ·
              rintro _J ⟨rwLit, ⟨⟩⟩ ml ⟨hrwLt, hflg, hml_eq⟩
              symm at hml_eq; subst hml_eq
              have hmap_pre : (cecCtxMem s.work_base s ⋆ array64 s.new_aig newW ⋆
                  array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
                  array (t := i32) s.cone_buf cone ⋆ bytesMem s.hints_ptr hintsBs ⋆
                  (array (t := i32) s.lits_buf lits ⋆ bytesMem s.dimacs_buf dimBs ⋆
                    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
                    array (t := i32) s.subst sub ⋆ R)) m := by
                rw [cecCtxMem_eq_At]; framecalc using hm_at
              sym =>
                fsteps
                tactic =>
                  apply wp_call_of_spec; apply hMap
                  dsimp only [vals, Arg.val]
                  refine ⟨s, newW, n2l, l2n, cone, hintsBs, ng, _,
                    by have := haig.2.1; have := haig.2.2.1; omega,
                    haig.2.2.2.1, hnvBound, haig, hclr, hbufs.1, hbufs.2.1, hstr, hmap_pre, ?_⟩
                  intro okMap nv s1 n2l1 l2n1 cone1 m1 hs1Eq hstr1 hl2n1 hcone1 hmapOk
                    hmapFail hm1
                  have hs1_wb : s1.work_base = s.work_base := by rw [hs1Eq]
                  have hs1_nc : s1.new_cap = s.new_cap := by rw [hs1Eq]
                  have hs1_cur : s1.cur = s.cur := by rw [hs1Eq]
                  have hs1_subInv : SubstInv s1 sub := by
                    rcases hsubInv with ⟨hl, hg, hle, h0, hpis, hbd⟩
                    rw [hs1Eq]; exact ⟨hl, hg, hle, h0, hpis, hbd⟩
                  have hs1_sok :
                      SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s1.cur.toNat := by
                    rw [hs1_cur]; exact hsok
                  have hbufs1 : ConeSatBufsOk s1 l2n1 cone1 lits dimBs := by
                    have hc : s1.new_cap = s.new_cap := by rw [hs1Eq]
                    have hdc : s1.dimacs_cap = s.dimacs_cap := by rw [hs1Eq]
                    have hdb : s1.dimacs_buf = s.dimacs_buf := by rw [hs1Eq]
                    have hsw : s1.sub_work = s.sub_work := by rw [hs1Eq]
                    have hwe : s1.work_end = s.work_end := by rw [hs1Eq]
                    exact ⟨by rw [hc]; exact hl2n1, by rw [hc]; exact hcone1,
                      hbufs.2.2.1, by rw [hdc]; exact hbufs.2.2.2.1,
                      by rw [hdb, hdc]; exact hbufs.2.2.2.2.1,
                      by rw [hdc]; exact hbufs.2.2.2.2.2.1,
                      by rw [hsw, hwe]; exact hbufs.2.2.2.2.2.2⟩
                  have hm1_sat : (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBs ⋆
                      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m1 := by
                    unfold coneSatMem
                    rw [hs1_wb, show s1.new_aig = s.new_aig by rw [hs1Eq],
                      show s1.node_to_local = s.node_to_local by rw [hs1Eq],
                      show s1.local_to_node = s.local_to_node by rw [hs1Eq],
                      show s1.cone_buf = s.cone_buf by rw [hs1Eq],
                      show s1.lits_buf = s.lits_buf by rw [hs1Eq],
                      show s1.dimacs_buf = s.dimacs_buf by rw [hs1Eq],
                      show s1.sub_work = s.sub_work by rw [hs1Eq],
                      show s1.work_end = s.work_end by rw [hs1Eq]]
                    framecalc using hm1
                  sym =>
                    fsteps
                    · tactic =>
                        have hsim := hmapOk ‹okMap = true›
                        have hlhsN2l : (lhs >>> 1).toNat < n2l1.length := by
                          rw [hsim.2.1.1]; have := hsim.2.1.2.2.2.1
                          simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                            Nat.pow_one]
                          omega
                        have hrwN2l : (rwLit >>> 1).toNat < n2l1.length := by
                          rw [hsim.2.1.1]; have := hsim.2.1.2.2.2.1; omega
                        have hm1_at : (Eq ((toCecCtx s1).toBytes.At s.work_base) ⋆
                            array (t := i32) s1.node_to_local n2l1 ⋆ array64 s1.new_aig newW ⋆
                            array (t := i32) s1.local_to_node l2n1 ⋆
                            array (t := i32) s1.cone_buf cone1 ⋆ array (t := i32) s1.lits_buf lits ⋆
                            bytesMem s1.dimacs_buf dimBs ⋆
                            cecSubWorkMem s1.sub_work (s1.work_end.toNat - s1.sub_work.toNat)
                              (s1.kitten_ok != 0#32) s1.kissat_hdr s1.kitten_max_v.toNat ⋆
                            array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆
                            R) m1 := by
                          unfold coneSatMem at hm1_sat
                          rw [cecCtxMem_eq_At, hs1_wb] at hm1_sat
                          framecalc using hm1_sat
                        clear hm1 hm1_sat
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            refine wp_join_group (ts := []) (fun () ml => ml = m1)
                              (fun _ () ml hml_eq => by
                                symm at hml_eq; subst hml_eq
                                dsimp only [Blocks.get]
                                apply wp_call_of_spec; apply hClear
                                dsimp only [vals, Arg.val]
                                have hpm1 : ConePartialMap s1.new_len.toNat s1.new_cap.toNat
                                    nv.toNat n2l1 l2n1 := by
                                  rw [show s1.new_len = s.new_len by rw [hs1Eq], hs1_nc]
                                  exact hsim.2.1
                                have hpre' : (cecCtxMem s.work_base s1 ⋆
                                    array (t := i32) s1.node_to_local n2l1 ⋆
                                    array (t := i32) s1.local_to_node l2n1 ⋆
                                    (array64 s1.new_aig newW ⋆ array (t := i32) s1.cone_buf cone1 ⋆
                                      array (t := i32) s1.lits_buf lits ⋆
                                      bytesMem s1.dimacs_buf dimBs ⋆
                                      cecSubWorkMem s1.sub_work
                                        (s1.work_end.toNat - s1.sub_work.toNat)
                                        (s1.kitten_ok != 0#32) s1.kissat_hdr
                                        s1.kitten_max_v.toNat ⋆
                                      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆
                                      R)) m1 := by
                                  rw [cecCtxMem_eq_At]; framecalc using hm1_at
                                exact ⟨s1, n2l1, l2n1, _, hpm1, hpre', fun n2l' m' _ hm' => by
                                  sym =>
                                    fsteps
                                    tactic =>
                                      exact hQ false s1 sub n2l' l2n1 cone1 dimBs m' hs1Eq
                                        hs1_subInv hs1_sok (by rwa [← hs1_nc]) hbufs1 hstr1
                                        (by unfold coneSatMem; rw [hs1_wb]; framecalc using hm')
                                        (fun h' => by cases h')⟩)
                              (fun _ _ => by
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact rfl
                                  · tactic => exact rfl
                                  · tactic =>
                                      have hvlNe :
                                          n2l1[(lhs >>> 1).toNat]? ≠ some cecNone32 := by
                                        have hne :
                                            n2l1[(lhs >>> 1).toNat]'hlhsN2l ≠ 4294967295#32 := by
                                          assumption
                                        intro heq; rw [List.getElem?_eq_getElem hlhsN2l] at heq
                                        exact hne (Option.some.inj heq)
                                      have hvrNe :
                                          n2l1[(rwLit >>> 1).toNat]? ≠ some cecNone32 := by
                                        have hne :
                                            n2l1[(rwLit >>> 1).toNat]'hrwN2l ≠ 4294967295#32 := by
                                          assumption
                                        intro heq; rw [List.getElem?_eq_getElem hrwN2l] at heq
                                        exact hne (Option.some.inj heq)
                                      have hvl : ∃ vl, n2l1[(lhs >>> 1).toNat]? = some vl ∧
                                          vl ≠ cecNone32 :=
                                        ⟨n2l1[(lhs >>> 1).toNat]'hlhsN2l,
                                          List.getElem?_eq_getElem hlhsN2l,
                                          fun h => hvlNe
                                            (by rw [List.getElem?_eq_getElem hlhsN2l, h])⟩
                                      have hvr : ∃ vr, n2l1[(rwLit >>> 1).toNat]? = some vr ∧
                                          vr ≠ cecNone32 :=
                                        ⟨n2l1[(rwLit >>> 1).toNat]'hrwN2l,
                                          List.getElem?_eq_getElem hrwN2l,
                                          fun h => hvrNe
                                            (by rw [List.getElem?_eq_getElem hrwN2l, h])⟩
                                      have hm1_sat' :
                                          (coneSatMem s1 newW n2l1 l2n1 cone1 lits dimBs ⋆
                                          array (t := i32) s.subst sub ⋆
                                          bytesMem s.hints_ptr hintsBs ⋆ R) m1 := by
                                        unfold coneSatMem
                                        rw [cecCtxMem_eq_At, hs1_wb]
                                        framecalc using hm1_at
                                      exact wp_sim_chunks_tail hChunk hClear target refLit flags
                                        nCut nCone lhs rwLit nv s s1 newW sub n2l1 l2n1 cone1 lits
                                        dimBs hintsBs orig ng R m1 htGt htLt hcut hnvBound hdimNeed
                                        hlhsEq hlhsLt hrwLt hflg haig hsubInv hsok hbufs1 hs1Eq
                                        hstr1 hsim hvl hvr hm1_sat' hQ)
                    · tactic =>
                        have hclr1 := hmapFail ‹okMap = false›
                        exact hQ false s1 sub n2l1 l2n1 cone1 dimBs m1 hs1Eq hs1_subInv hs1_sok
                          hclr1 hbufs1 hstr1 hm1_sat
                          (fun h => False.elim (Bool.noConfusion h))
          ·
              intro J hJ
              sym =>
                fsteps
                · tactic => exact hFail
                · tactic =>
                    have hrefCur : (refLit >>> 1).toNat < s.cur.toNat := by
                      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                        Nat.pow_one] at *
                      omega
                    have hrefSub : (refLit >>> 1).toNat < sub.length := by
                      have := hsubInv.1; have := hsubInv.2.2.1; omega
                    obtain ⟨w, hw, hwBd⟩ := hsubInv.2.2.2.2.2 _ hrefCur
                    apply wp_call_of_spec; apply hSubstLit
                    dsimp only [vals, Arg.val]
                    refine ⟨sub, w, _, hrefSub, hw, (by framecalc using hm_at), ?_⟩
                    have hrwNat : ((w ^^^ (refLit &&& 1#32)) >>> 1).toNat < s.new_len.toNat :=
                      bv32_xor_and1_ushr1_lt_sim hwBd
                    have hfl1 : flags = 1#32 := by bv_omega
                    dsimp only [vals, Arg.val]
                    exact hJ (w ^^^ (refLit &&& 1#32), ()) m ⟨hrwNat, Or.inr ⟨hfl1, hrefCur⟩, rfl⟩
                · tactic => exact hFail
                · tactic =>
                    have hfl0 : flags = 0#32 := by bv_omega
                    have hlt : (refLit >>> 1).toNat < s.new_len.toNat := by
                      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                        Nat.pow_one] at *
                      omega
                    exact ⟨hlt, Or.inl ⟨hfl0, hlt⟩, rfl⟩

end LeanQbe.T.Examples.Cec.Proofs.ConeSim
