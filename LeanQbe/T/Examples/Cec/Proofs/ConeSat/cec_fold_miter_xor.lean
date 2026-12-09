/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_fold_miter_xor
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_aig_xor
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_aig_or
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.ConeGate
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# WP Soundness Proof for `cec_fold_miter_xor` (`Cec.Proofs.ConeSat.cec_fold_miter_xor`)

Proves `cec_fold_miter_xor_wp` (`Γ`-parametric `Func.wp` soundness for `cec_fold_miter_xor`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Pure `NgExtends`, `substLit` & Gate-Word Helpers -/

private theorem ngExtends_rfl (g : Aig) : NgExtends g g :=
  ⟨rfl, Nat.le_refl _, fun _ _ _ => rfl⟩

private theorem ngExtends_trans {g0 g1 g2 : Aig}
    (h01 : NgExtends g0 g1) (h12 : NgExtends g1 g2) : NgExtends g0 g2 :=
  ⟨h12.1.trans h01.1, Nat.le_trans h01.2.1 h12.2.1, fun l hl ρ => by
    have hl1 : l.toNat / 2 < g1.A + 1 + g1.nodes.size := by
      have := h01.2.1
      rw [h01.1]; exact Nat.lt_of_lt_of_le hl (by omega)
    rw [h12.2.2 l hl1 ρ, h01.2.2 l hl ρ]⟩

private theorem ngExtends_len_le {g0 g1 : Aig} (h : NgExtends g0 g1) :
    g0.A + 1 + g0.nodes.size ≤ g1.A + 1 + g1.nodes.size := by
  have := h.2.1
  rw [h.1]; omega

private theorem u32_ofBitVec_lsr1 (x : BitVec 32) :
    (UInt32.ofBitVec x >>> 1).toNat = (x >>> 1).toNat := by
  change (x >>> (1 : Nat)).toNat = (x >>> (1 : Nat)).toNat
  rfl

private theorem substLit_ofBitVec_eq (sub : List (BitVec 32)) (w : BitVec 32) (l : UInt32)
    (hw : sub[(l.toBitVec >>> 1).toNat]? = some w) :
    substLit (sub.map UInt32.ofBitVec).toArray l =
      UInt32.ofBitVec (w ^^^ (l.toBitVec &&& 1#32)) := by
  unfold substLit
  have hl_eq : (l >>> 1).toNat = (l.toBitVec >>> 1).toNat := rfl
  have hget : (sub.map UInt32.ofBitVec).toArray.getD (l >>> 1).toNat 0 = UInt32.ofBitVec w := by
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      hl_eq, hw]
    rfl
  rw [hget]
  rfl

private theorem fmx_bv32_add1_lt {j n : BitVec 32} (h : j.toNat < n.toNat) :
    (j + 1).toNat = j.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem fmx_sub_succ_lt {j n : Nat} (h : j < n) : n - (j + 1) < n - j := by omega
private theorem fmx_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b := by omega
private theorem fmx_zero_lt_newLen {newLen A sz : Nat} (h : newLen = A + 1 + sz) :
    ((0 : BitVec 32) >>> 1).toNat < newLen := by
  rw [show ((0 : BitVec 32) >>> 1).toNat = 0 from rfl]; omega

private theorem fmx_u32_lsr1_eq (x : UInt32) : (x.toBitVec >>> 1).toNat = x.toNat / 2 := by
  change (x.toBitVec >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rfl

private theorem fmx_bv32_lsr1_eq (x : BitVec 32) : (x >>> 1).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem fmx_lit_bd_ext {w : BitVec 32} {x : UInt32} {s s_j : CecCtxState}
    {ng ng_j : Aig} (hw : w.toNat / 2 < s.new_len.toNat)
    (hext : NgExtends ng ng_j)
    (h0 : s.new_len.toNat = ng.A + 1 + ng.nodes.size)
    (hj : s_j.new_len.toNat = ng_j.A + 1 + ng_j.nodes.size) :
    ((w ^^^ (x.toBitVec &&& 1#32)) >>> 1).toNat < s_j.new_len.toNat := by
  rw [bv32_xor_and1_ushr1, fmx_bv32_lsr1_eq]
  have := ngExtends_len_le hext; omega

private theorem fmx_lit_ng_eval {sub : List (BitVec 32)} {w : BitVec 32} {o : UInt32}
    {s : CecCtxState} {ng ng_j : Aig}
    (hw : sub[(o.toBitVec >>> 1).toNat]? = some w)
    (hwBd : w.toNat / 2 < s.new_len.toNat)
    (hext : NgExtends ng ng_j)
    (h0 : s.new_len.toNat = ng.A + 1 + ng.nodes.size) (ρ : Nat → Bool) :
    ng_j.evalLit ρ (UInt32.ofBitVec (w ^^^ (o.toBitVec &&& 1#32))) =
      ng.evalLit ρ (substLit (sub.map UInt32.ofBitVec).toArray o) := by
  rw [substLit_ofBitVec_eq sub w o hw]
  exact hext.2.2 _ (by
    rw [← h0]
    change ((w ^^^ (o.toBitVec &&& 1#32)) >>> 1).toNat < s.new_len.toNat
    rw [bv32_xor_and1_ushr1, fmx_bv32_lsr1_eq]; exact hwBd) ρ

private theorem fmx_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

/-! ## `cec_fold_miter_xor_wp` -/

/-- WP soundness proof for `cec_fold_miter_xor` against `cecFoldMiterXorSpec`. -/
public theorem cec_fold_miter_xor_wp (Γ : Env)
    (hSubstLit : Γ.Has "cec_subst_lit" cecSubstLitSpec)
    (hAigXor : Γ.Has "cec_aig_xor" cecAigXorSpec)
    (hAigOr : Γ.Has "cec_aig_or" cecAigOrSpec) :
    ∀ xs m Q X, cecFoldMiterXorSpec xs m Q X →
      Func.wp Γ cec_fold_miter_xor_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X
    ⟨s, newW, outW, sub, ht, ng, outs, R,
      haig0, hht0, hsub_inv, hout_inv, hcur_eq, hm, hQ⟩
  unfold Func.wp cec_fold_miter_xor_body
  have hm_at : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.ht ht ⋆ array (t := i32) s.subst sub ⋆
      array64 s.out_pairs outW ⋆ R) m := by
    rw [cecCtxMem_eq_At] at hm; exact fmx_sep_of_eq hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    tactic =>
      fwhile (proj := fun st : Tup Val [i32, i32] => st)
        (μ := fun st => s.n_out.toNat - st.2.1.toNat)
        (inv := fun st => st.2.1.toNat ≤ s.n_out.toNat)
        (mem := fun st ml => ∃ (s_j : CecCtxState) (newW_j : List (BitVec 64))
            (ht_j : List (BitVec 32)) (ng_j : Aig),
          StrashInv s_j newW_j ht_j ng_j ∧
          NgExtends ng ng_j ∧
          s_j = { s with new_len := s_j.new_len } ∧
          (st.1 >>> 1).toNat < s_j.new_len.toNat ∧
          (∀ ρ : Nat → Bool, ng_j.evalLit ρ (UInt32.ofBitVec st.1) =
            (outs.take st.2.1.toNat).any (fun p => xor
              (ng.evalLit ρ (substLit (sub.map UInt32.ofBitVec).toArray p.1))
              (ng.evalLit ρ (substLit (sub.map UInt32.ofBitVec).toArray p.2)))) ∧
          (Eq ((toCecCtx s_j).toBytes.At cxPtr) ⋆ array64 s.new_aig newW_j ⋆
            array (t := i32) s.ht ht_j ⋆ array (t := i32) s.subst sub ⋆
            array64 s.out_pairs outW ⋆ R) ml)
        (R := emp)
      · sym =>
          fsteps_nogrp
          · tactic => exact Nat.zero_le _
          · tactic =>
              rw [Std.ExtHashMap.sep_emp]
              refine ⟨s, newW, ht, ng, ⟨haig0, hht0⟩, ngExtends_rfl ng, rfl,
                fmx_zero_lt_newLen haig0.2.2.1, fun _ => by simp [Aig.evalLit_zero], hm_at⟩
      · rename_i J st ml hj_le hml _ih
        rcases st with ⟨acc, j, ⟨⟩⟩
        rw [Std.ExtHashMap.sep_emp] at hml
        rcases hml with ⟨s_j, newW_j, ht_j, ng_j, ⟨haig_j, hht_j⟩, hext_j, hs_j, hacc_bd,
          hacc_ev, hml⟩
        dsimp only at hj_le hacc_bd hacc_ev
        have hs_j_nout : s_j.n_out = s.n_out := by rw [hs_j]
        have hs_j_outp : s_j.out_pairs = s.out_pairs := by rw [hs_j]
        have hs_j_sub : s_j.subst = s.subst := by rw [hs_j]
        have hs_j_new : s_j.new_aig = s.new_aig := by rw [hs_j]
        have hs_j_ht : s_j.ht = s.ht := by rw [hs_j]
        sym =>
          fstep; fstep; fstep; fstep
          · tactic =>
              have hj_lt : j.toNat < s.n_out.toNat := hs_j_nout ▸ ‹j.toNat < s_j.n_out.toNat›
              obtain ⟨⟨ol, or_⟩, houts_j, houtW_j, hol_bd, hor_bd⟩ :=
                hout_inv.2.2.2.2 j.toNat hj_lt
              have hj_outW : j.toNat < outW.length := (List.getElem?_eq_some_iff.mp houtW_j).1
              have houtW_get : outW[j.toNat]'hj_outW = encodeGate64 ol or_ :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hj_outW, houtW_j])
              have hlo_eq : BitVec.setWidth 32 (outW[j.toNat]'hj_outW &&& 4294967295) =
                  ol.toBitVec := by
                rw [houtW_get]; exact encodeGate64_lo_u32 ol or_
              have hhi_eq : BitVec.setWidth 32 (outW[j.toNat]'hj_outW >>> 32) =
                  or_.toBitVec := by
                rw [houtW_get]; exact encodeGate64_hi_u32 ol or_
              have hol_div := fmx_u32_lsr1_eq ol
              have hor_div := fmx_u32_lsr1_eq or_
              have hol_sub : (ol.toBitVec >>> 1).toNat < sub.length :=
                hol_div.symm ▸ hsub_inv.1.symm ▸ hol_bd
              have hor_sub : (or_.toBitVec >>> 1).toNat < sub.length :=
                hor_div.symm ▸ hsub_inv.1.symm ▸ hor_bd
              have hol_cur : (ol.toBitVec >>> 1).toNat < s.cur.toNat :=
                hol_div.symm ▸ hcur_eq.symm ▸ hol_bd
              have hor_cur : (or_.toBitVec >>> 1).toNat < s.cur.toNat :=
                hor_div.symm ▸ hcur_eq.symm ▸ hor_bd
              obtain ⟨wl, hwl, hwl_bd⟩ := hsub_inv.2.2.2.2.2 _ hol_cur
              obtain ⟨wr, hwr, hwr_bd⟩ := hsub_inv.2.2.2.2.2 _ hor_cur
              sym =>
                fsteps
                tactic =>
                  refine LeanQbe.T.wp_call_of_spec _ _ (hSubstLit _ _ _ _ ?_)
                  dsimp only [vals, Arg.val]
                  simp only [hlo_eq, hhi_eq]
                  refine ⟨sub, wl,
                    Eq ((toCecCtx s_j).toBytes.At cxPtr) ⋆ array64 s.new_aig newW_j ⋆
                      array (t := i32) s.ht ht_j ⋆ array64 s.out_pairs outW ⋆ R,
                    hol_sub, hwl, fmx_sep_of_eq hml (by ac_rfl), ?_⟩
                  sym =>
                    fsteps
                    tactic =>
                      refine LeanQbe.T.wp_call_of_spec _ _ (hSubstLit _ _ _ _ ?_)
                      dsimp only [vals, Arg.val]
                      refine ⟨sub, wr,
                        Eq ((toCecCtx s_j).toBytes.At cxPtr) ⋆ array64 s.new_aig newW_j ⋆
                          array (t := i32) s.ht ht_j ⋆ array64 s.out_pairs outW ⋆ R,
                        hor_sub, hwr, fmx_sep_of_eq hml (by ac_rfl), ?_⟩
                      have hnl_bd := fmx_lit_bd_ext (x := ol) hwl_bd hext_j
                        haig0.2.2.1 haig_j.2.2.1
                      have hnr_bd := fmx_lit_bd_ext (x := or_) hwr_bd hext_j
                        haig0.2.2.1 haig_j.2.2.1
                      have hml_str : (strashStateMem cxPtr s_j newW_j ht_j ⋆
                          (array (t := i32) s.subst sub ⋆ array64 s.out_pairs outW ⋆ R)) ml := by
                        unfold strashStateMem
                        rw [cecCtxMem_eq_At, hs_j_new, hs_j_ht]
                        exact fmx_sep_of_eq hml (by ac_rfl)
                      refine LeanQbe.T.wp_call_of_spec _ _ (hAigXor _ _ _ _ ?_)
                      dsimp only [vals, Arg.val]
                      refine ⟨s_j, newW_j, ht_j, ng_j, _, ⟨haig_j, hht_j⟩, hnl_bd, hnr_bd,
                        hml_str, ?_⟩
                      intro xOut s_x newW_x ht_x ng_x m_x hstr_x hpres_x hext_x hm_x hx_post
                      sym =>
                        fsteps
                        · tactic =>
                            have hxb : xOut = cecNone32 := ‹xOut = cecNone32›
                            subst hxb
                            have hsx_eq : s_x = { s with new_len := s_x.new_len } := by
                              rw [← hpres_x.1, hs_j]
                            have hm_ret : (cecCtxMem cxPtr s_x ⋆ array64 s.new_aig newW_x ⋆
                                array (t := i32) s.ht ht_x ⋆ array (t := i32) s.subst sub ⋆
                                array64 s.out_pairs outW ⋆ R) m_x := by
                              unfold strashStateMem at hm_x
                              have hna_x : s_x.new_aig = s.new_aig := by
                                rw [← hpres_x.1, hs_j_new]
                              have hht_x : s_x.ht = s.ht := by rw [← hpres_x.1, hs_j_ht]
                              rw [hna_x, hht_x] at hm_x
                              exact fmx_sep_of_eq hm_x (by ac_rfl)
                            exact hQ cecNone32 s_x newW_x ht_x ng_x m_x hstr_x.1 hstr_x.2
                              (ngExtends_trans hext_j hext_x) hsx_eq hm_ret
                              (fun h => absurd rfl h)
                        · tactic =>
                            have hx_ne : xOut ≠ cecNone32 := ‹xOut ≠ cecNone32›
                            obtain ⟨hx_bd, hx_ev⟩ := hx_post hx_ne
                            have hacc_x_bd : (acc >>> 1).toNat < s_x.new_len.toNat :=
                              Nat.lt_of_lt_of_le hacc_bd hpres_x.2
                            refine LeanQbe.T.wp_call_of_spec _ _ (hAigOr _ _ _ _ ?_)
                            dsimp only [vals, Arg.val]
                            refine ⟨s_x, newW_x, ht_x, ng_x, _, hstr_x, hacc_x_bd, hx_bd,
                              hm_x, ?_⟩
                            intro acc' s_o newW_o ht_o ng_o m_o hstr_o hpres_o hext_o hm_o ho_post
                            sym =>
                              fsteps
                              · tactic =>
                                  have hab : acc' = cecNone32 := ‹acc' = cecNone32›
                                  subst hab
                                  have hso_eq : s_o = { s with new_len := s_o.new_len } := by
                                    rw [← hpres_o.1, ← hpres_x.1, hs_j]
                                  have hm_ret : (cecCtxMem cxPtr s_o ⋆ array64 s.new_aig newW_o ⋆
                                      array (t := i32) s.ht ht_o ⋆ array (t := i32) s.subst sub ⋆
                                      array64 s.out_pairs outW ⋆ R) m_o := by
                                    unfold strashStateMem at hm_o
                                    have hna_o : s_o.new_aig = s.new_aig := by
                                      rw [← hpres_o.1, ← hpres_x.1, hs_j_new]
                                    have hht_o : s_o.ht = s.ht := by
                                      rw [← hpres_o.1, ← hpres_x.1, hs_j_ht]
                                    rw [hna_o, hht_o] at hm_o
                                    exact fmx_sep_of_eq hm_o (by ac_rfl)
                                  exact hQ cecNone32 s_o newW_o ht_o ng_o m_o hstr_o.1 hstr_o.2
                                    (ngExtends_trans hext_j (ngExtends_trans hext_x hext_o))
                                    hso_eq hm_ret (fun h => absurd rfl h)
                              · tactic =>
                                  rw [fmx_bv32_add1_lt hj_lt]
                                  exact fmx_sub_succ_lt hj_lt
                              · tactic =>
                                  rw [fmx_bv32_add1_lt hj_lt]
                                  exact Nat.succ_le_of_lt hj_lt
                              · tactic =>
                                  have ho_ne : acc' ≠ cecNone32 := ‹acc' ≠ cecNone32›
                                  obtain ⟨ho_bd, ho_ev⟩ := ho_post ho_ne
                                  have hj1_nat : (j + 1).toNat = j.toNat + 1 :=
                                    fmx_bv32_add1_lt hj_lt
                                  have hso_eq : s_o = { s with new_len := s_o.new_len } := by
                                    rw [← hpres_o.1, ← hpres_x.1, hs_j]
                                  have hm_next : (Eq ((toCecCtx s_o).toBytes.At cxPtr) ⋆
                                      array64 s.new_aig newW_o ⋆ array (t := i32) s.ht ht_o ⋆
                                      array (t := i32) s.subst sub ⋆
                                      array64 s.out_pairs outW ⋆ R) m_o := by
                                    unfold strashStateMem at hm_o
                                    have hna_o : s_o.new_aig = s.new_aig := by
                                      rw [← hpres_o.1, ← hpres_x.1, hs_j_new]
                                    have hht_o : s_o.ht = s.ht := by
                                      rw [← hpres_o.1, ← hpres_x.1, hs_j_ht]
                                    rw [cecCtxMem_eq_At, hna_o, hht_o] at hm_o
                                    exact fmx_sep_of_eq hm_o (by ac_rfl)
                                  rw [Std.ExtHashMap.sep_emp]
                                  refine ⟨s_o, newW_o, ht_o, ng_o, hstr_o,
                                    ngExtends_trans hext_j (ngExtends_trans hext_x hext_o),
                                    hso_eq, ho_bd, ?_, hm_next⟩
                                  intro ρ
                                  rw [hj1_nat, List.take_add_one, houts_j]
                                  simp only [Option.toList_some, List.any_append, List.any_cons,
                                    List.any_nil, Bool.or_false]
                                  rw [ho_ev ρ,
                                    hext_x.2.2 (UInt32.ofBitVec acc)
                                      (by rw [← haig_j.2.2.1]; exact hacc_bd) ρ,
                                    hacc_ev ρ, hx_ev ρ,
                                    fmx_lit_ng_eval hwl hwl_bd hext_j haig0.2.2.1 ρ,
                                    fmx_lit_ng_eval hwr hwr_bd hext_j haig0.2.2.1 ρ]
          · tactic =>
              have hj_eq : j.toNat = s.n_out.toNat :=
                fmx_eq_of_le_not_lt hj_le (hs_j_nout ▸ ‹¬ j.toNat < s_j.n_out.toNat›)
              have htake_all : outs.take j.toNat = outs := by
                rw [hj_eq, ← hout_inv.2.2.1]; simp
              have hm_ret : (cecCtxMem cxPtr s_j ⋆ array64 s.new_aig newW_j ⋆
                  array (t := i32) s.ht ht_j ⋆ array (t := i32) s.subst sub ⋆
                  array64 s.out_pairs outW ⋆ R) ml := by
                rw [cecCtxMem_eq_At]
                exact fmx_sep_of_eq hml (by ac_rfl)
              refine hQ acc s_j newW_j ht_j ng_j ml haig_j hht_j hext_j hs_j hm_ret ?_
              intro _
              refine ⟨hacc_bd, fun ρ => ?_⟩
              rw [hacc_ev ρ, htake_all]

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
