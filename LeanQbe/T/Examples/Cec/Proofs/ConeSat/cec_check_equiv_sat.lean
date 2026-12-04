/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_check_equiv_sat
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_check_equiv_sat` (`Cec.Proofs.ConeSat.cec_check_equiv_sat`)

Proves `cec_check_equiv_sat_wp` (`Γ`-parametric `Func.wp` soundness for `cec_check_equiv_sat`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Pure `SubstInv` & `SubstOk` Preservation Helpers -/

private theorem substInv_set_target {s s' : CecCtxState} {sub : List (BitVec 32)}
    {target rwLit : BitVec 32}
    (hs : s' = { s with hints_pos := s'.hints_pos, kissat_hdr := s'.kissat_hdr,
                        kitten_ok := s'.kitten_ok, kitten_max_v := s'.kitten_max_v })
    (hinv : SubstInv s sub)
    (hnpi : s.n_pi.toNat < target.toNat) (hcur : target.toNat < s.cur.toNat)
    (hrw : (rwLit >>> 1).toNat < s.new_len.toNat) :
    SubstInv s' (sub.set target.toNat rwLit) := by
  rcases hinv with ⟨hlen, hge, hle, h0, hpis, hbd⟩
  have hnpi_eq : s'.n_pi = s.n_pi := by rw [hs]
  have hcur_eq : s'.cur = s.cur := by rw [hs]
  have horig_eq : s'.orig_len = s.orig_len := by rw [hs]
  have hnew_eq : s'.new_len = s.new_len := by rw [hs]
  have ht_len : target.toNat < sub.length := by omega
  refine ⟨by rw [List.length_set, hlen, horig_eq],
    by rw [hnpi_eq, hcur_eq]; exact hge,
    by rw [hcur_eq, horig_eq]; exact hle,
    ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by omega : target.toNat ≠ 0)]; exact h0
  · intro i hi1 hi2
    rw [hnpi_eq] at hi2
    rw [List.getElem?_set_ne (by omega : target.toNat ≠ i)]
    exact hpis i hi1 hi2
  · intro i hi
    rw [hcur_eq] at hi
    by_cases heq : target.toNat = i
    · subst heq
      rw [List.getElem?_set_self ht_len]
      exact ⟨rwLit, rfl, by rw [hnew_eq]; exact hrw⟩
    · rw [List.getElem?_set_ne heq]
      obtain ⟨v, hv, hvb⟩ := hbd i hi
      exact ⟨v, hv, by rw [hnew_eq]; exact hvb⟩

private theorem substOk_set_target {orig ng : Aig} {s : CecCtxState}
    {sub : List (BitVec 32)} {newW : List (BitVec 64)} {target tw rwLit : BitVec 32}
    (haig : NewAigInv s newW ng)
    (hsok : SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat)
    (hcur_le : s.cur.toNat ≤ s.orig_len.toNat) (hlen : sub.length = s.orig_len.toNat)
    (ht_lt : target.toNat < s.cur.toNat)
    (htw : sub[target.toNat]? = some tw)
    (hrw_bd : (rwLit >>> 1).toNat < s.new_len.toNat)
    (heq : ∀ ρ : Nat → Bool,
      ng.evalLit ρ (UInt32.ofBitVec tw) = ng.evalLit ρ (UInt32.ofBitVec rwLit)) :
    SubstOk orig ng ((sub.set target.toNat rwLit).map UInt32.ofBitVec).toArray s.cur.toNat := by
  have hnew_len : s.new_len.toNat = ng.A + 1 + ng.nodes.size := haig.2.2.1
  have ht_sub : target.toNat < sub.length := by omega
  have hmap_sz : ((sub.set target.toNat rwLit).map UInt32.ofBitVec).toArray.size =
      orig.A + 1 + orig.nodes.size := by
    simp only [List.size_toArray, List.length_map, List.length_set]
    simpa [List.size_toArray, List.length_map] using hsok.subst_sz
  have hget_set : ∀ n,
      ((sub.set target.toNat rwLit).map UInt32.ofBitVec).toArray.getD n 0 =
        if target.toNat = n then UInt32.ofBitVec rwLit
        else (sub.map UInt32.ofBitVec).toArray.getD n 0 := by
    intro n
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.map_set,
      List.getElem?_map]
    by_cases h : target.toNat = n
    · subst h
      rw [List.getElem?_set_self (by simp; exact ht_sub)]
      simp
    · rw [List.getElem?_set_ne h]
      simp [h]
  refine ⟨hsok.orig_wf, hsok.new_wf, hsok.atoms_eq, hsok.cur_ge, hsok.cur_le,
    hmap_sz, ?_, ?_⟩
  · intro n hn
    rw [hget_set n]
    split
    · show (rwLit >>> 1).toNat < ng.A + 1 + ng.nodes.size
      omega
    · exact hsok.subst_bd n hn
  · intro n hn ρ
    rw [hget_set n]
    split
    · next htn =>
      subst htn
      have hsub_t : (sub.map UInt32.ofBitVec).toArray.getD target.toNat 0 =
          UInt32.ofBitVec tw := by
        simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, htw]
        rfl
      rw [← heq ρ, ← hsub_t]
      exact hsok.subst_ok target.toNat ht_lt ρ
    · exact hsok.subst_ok n hn ρ

private theorem bv32_xor_and1_ushr1_lt {w o : BitVec 32} {n : Nat}
    (hw : w.toNat / 2 < n) : ((w ^^^ (o &&& 1#32)) >>> 1).toNat < n := by
  have h1 : ((w ^^^ (o &&& 1#32)) >>> 1) = (w >>> 1) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    by_cases hlt : i + 1 < 32 <;> simp [BitVec.getLsbD_ushiftRight]
  rw [h1]
  change (w >>> (1 : Nat)).toNat < n
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  exact hw

/-! ## `cec_check_equiv_sat_wp` -/

/-- WP soundness proof for `cec_check_equiv_sat` against `cecCheckEquivSatSpec`. -/
public theorem cec_check_equiv_sat_wp (Γ : Env)
    (hSubstLit : Γ.Has "cec_subst_lit" cecSubstLitSpec)
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    (hRefute : Γ.Has "cec_cone_refute" cecConeRefuteSpec) :
    ∀ xs m Q X, cecCheckEquivSatSpec xs m Q X →
      Func.wp Γ cec_check_equiv_sat_body xs m Q X := by
  rintro ⟨cxPtr, target, refLit, flags, nCone, ⟨⟩⟩ m Q X
    ⟨s, newW, sub, n2l, l2n, cone, lits, dimBs, hintsBs, orig, ng, R,
      hcx, haig, hsub_inv, hsok, hclr, hbufs, hstr, hm, hQ⟩
  subst hcx
  have hm_at : (Eq ((toCecCtx s).toBytes.At s.work_base) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ array (t := i32) s.lits_buf lits ⋆
      bytesMem s.dimacs_buf dimBs ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m := by
    unfold coneSatMem at hm
    rw [cecCtxMem_eq_At] at hm
    framecalc using hm
  unfold Func.wp cec_check_equiv_sat_body
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hQ false s sub n2l l2n cone lits dimBs m rfl hsub_inv hsok hclr hbufs hstr hm
          (fun h => False.elim (Bool.noConfusion h))
    · tactic =>
        exact hQ false s sub n2l l2n cone lits dimBs m rfl hsub_inv hsok hclr hbufs hstr hm
          (fun h => False.elim (Bool.noConfusion h))
    · tactic =>
        have htarget_gt : s.n_pi.toNat < target.toNat := by bv_omega
        have htarget_lt : target.toNat < s.cur.toNat := by bv_omega
        refine wp_join_group (ts := [i64])
          (fun (_tickLim, ()) ml0 => ml0 = m)
          (fun _J0 (_tickLim, ()) ml0 hml0 => by
            dsimp only at hml0; symm at hml0; subst hml0
            sym =>
              fsteps_nogrp
              tactic =>
                refine wp_join_group (ts := [i32])
                  (fun (rwLit, ()) ml =>
                    (rwLit >>> 1).toNat < s.new_len.toNat ∧
                    (((flags &&& 1#32) = 0#32 ∧ (refLit >>> 1).toNat < s.new_len.toNat) ∨
                     ((flags &&& 1#32) = 1#32 ∧ (refLit >>> 1).toNat < s.cur.toNat)) ∧
                    ml = m)
                  (fun J (rwLit, ()) ml ⟨hrw_bd, hflg, hml_eq⟩ => by
                    symm at hml_eq; subst hml_eq
                    have hrc_pre : (cecCtxMem s.work_base s ⋆ array (t := i32) s.cone_buf cone ⋆
                        bytesMem s.hints_ptr hintsBs ⋆
                        (array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
                          array (t := i32) s.local_to_node l2n ⋆
                          array (t := i32) s.lits_buf lits ⋆
                          bytesMem s.dimacs_buf dimBs ⋆
                          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
                          array (t := i32) s.subst sub ⋆ R)) m := by
                      unfold coneSatMem at hm; framecalc using hm
                    clear hm hm_at
                    sym =>
                      fsteps
                      tactic =>
                        c0_call hReadCone
                        dsimp only [vals, Arg.val]
                        have hcone_le : s.new_len.toNat ≤ cone.length := by
                          rw [hbufs.2.1]; exact haig.2.2.2.1
                        refine ⟨s, hintsBs, cone, _, hstr, hcone_le, hrc_pre, ?_⟩
                        intro okRc s1 cone1 m1 hm1 hcone1_len hrc_ok hrc_fail
                        sym =>
                          fsteps
                          · tactic =>
                              obtain ⟨hpos1, hs1_eq, hread1⟩ := hrc_ok ‹okRc = true›
                              have hs1_eq' : s1 =
                                  { s with hints_pos := s1.hints_pos, kissat_hdr := s1.kissat_hdr,
                                           kitten_ok := s1.kitten_ok,
                                           kitten_max_v := s1.kitten_max_v } := by
                                rw [← hs1_eq]
                              have hs1_inv : SubstInv s1 sub := by
                                rcases hsub_inv with ⟨hl, hg, hl2, h0, hp, hb⟩
                                rw [← hs1_eq]
                                exact ⟨hl, hg, hl2, h0, hp, hb⟩
                              have hs1_str : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end
                                  hintsBs := by
                                rw [← hs1_eq]; dsimp only
                                have h4 : (4 * nCone.toNat) < 2 ^ 64 := by
                                  have := hread1.2.1; omega
                                have hpos_to : s1.hints_pos.toNat =
                                    s.hints_pos.toNat + 4 * nCone.toNat := by
                                  rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat]
                                  have := hread1.2.1; have := hstr.1; have := hstr.2.1
                                  have := hstr.2.2; have := s.hints_end.isLt
                                  rw [Nat.mod_eq_of_lt (by omega : 4 * nCone.toNat < 2 ^ 64)]
                                  exact Nat.mod_eq_of_lt (by omega)
                                refine ⟨by have := hstr.1; omega, ?_, hstr.2.2⟩
                                have := hread1.2.1; have := hstr.1; have := hstr.2.1
                                have := hstr.2.2; rw [hpos_to]; omega
                              have hs1_bufs : ConeSatBufsOk s1 l2n cone1 lits dimBs := by
                                have hcl : cone1.length = s.new_cap.toNat :=
                                  hcone1_len.trans hbufs.2.1
                                rw [← hs1_eq]
                                exact ⟨hbufs.1, hcl, hbufs.2.2⟩
                              have ht_sub : target.toNat < sub.length := by
                                have := hsub_inv.1; have := hsub_inv.2.2.1; omega
                              obtain ⟨tw, htw, htw_bd⟩ :=
                                hsub_inv.2.2.2.2.2 target.toNat htarget_lt
                              have htw_get : sub[target.toNat]'ht_sub = tw :=
                                Option.some.inj (by rw [← List.getElem?_eq_getElem ht_sub, htw])
                              have hs1_wb : s1.work_base = s.work_base := by rw [← hs1_eq]
                              have hs1_sub : s1.subst = s.subst := by rw [← hs1_eq]
                              have hs1_new : s1.new_aig = s.new_aig := by rw [← hs1_eq]
                              have hs1_n2l : s1.node_to_local = s.node_to_local := by rw [← hs1_eq]
                              have hs1_l2n : s1.local_to_node = s.local_to_node := by rw [← hs1_eq]
                              have hs1_cb : s1.cone_buf = s.cone_buf := by rw [← hs1_eq]
                              have hs1_lb : s1.lits_buf = s.lits_buf := by rw [← hs1_eq]
                              have hs1_db : s1.dimacs_buf = s.dimacs_buf := by rw [← hs1_eq]
                              have hs1_sw : s1.sub_work = s.sub_work := by rw [← hs1_eq]
                              have hs1_we : s1.work_end = s.work_end := by rw [← hs1_eq]
                              have hm1_at : (Eq ((toCecCtx s1).toBytes.At s.work_base) ⋆
                                  array (t := i32) s.subst sub ⋆ array (t := i32) s.cone_buf cone1 ⋆
                                  bytesMem s.hints_ptr hintsBs ⋆ array64 s.new_aig newW ⋆
                                  array (t := i32) s.node_to_local n2l ⋆
                                  array (t := i32) s.local_to_node l2n ⋆
                                  array (t := i32) s.lits_buf lits ⋆
                                  bytesMem s.dimacs_buf dimBs ⋆
                                  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                                    (s.kitten_ok != 0#32) s.kissat_hdr
                                    s.kitten_max_v.toNat ⋆ R) m1 := by
                                rw [cecCtxMem_eq_At] at hm1; framecalc using hm1
                              clear hm1
                              sym =>
                                fsteps
                                tactic =>
                                  have hm1_ref : (coneSatMem s1 newW n2l l2n cone1 lits dimBs ⋆
                                      (array (t := i32) s.subst sub ⋆
                                        bytesMem s.hints_ptr hintsBs ⋆ R)) m1 := by
                                    unfold coneSatMem
                                    rw [cecCtxMem_eq_At, hs1_wb, hs1_new, hs1_n2l, hs1_l2n,
                                      hs1_cb, hs1_lb, hs1_db, hs1_sw, hs1_we]
                                    rw [← hs1_eq]
                                    framecalc using hm1_at
                                  clear hm1_at
                                  c0_call hRefute
                                  dsimp only [vals, Arg.val]
                                  have hs1_base : s.work_base = s1.work_base := hs1_wb.symm
                                  have hs1_aig : NewAigInv s1 newW ng := by
                                    rw [← hs1_eq]; exact haig
                                  have hs1_clr : LocalClearInv s1.new_cap.toNat n2l := by
                                    rw [← hs1_eq]; exact hclr
                                  have hs1_dim_cap : 64 ≤ s1.dimacs_cap.toNat := hs1_bufs.2.2.2.1
                                  have hs1_dim_fit :
                                      s1.dimacs_buf.toNat + s1.dimacs_cap.toNat < 2 ^ 64 :=
                                    hs1_bufs.2.2.2.2.1
                                  have hs1_dim_len : dimBs.length = s1.dimacs_cap.toNat :=
                                    hs1_bufs.2.2.2.2.2.1
                                  have hs1_subw : s1.sub_work.toNat ≤ s1.work_end.toNat :=
                                    hs1_bufs.2.2.2.2.2.2
                                  have hs1_l2n_len : l2n.length = s1.new_cap.toNat := hs1_bufs.1
                                  have hs1_lits_len : lits.length = 4 := hs1_bufs.2.2.1
                                  have hs1_cbv : ConeBufValid s1.n_pi.toNat s1.new_len.toNat
                                      nCone.toNat cone1 := by
                                    rw [← hs1_eq]; exact hread1.2.2.1
                                  refine ⟨s1, newW, n2l, l2n, cone1, lits, dimBs, ng, _,
                                    hs1_base, hs1_aig, hs1_clr, hs1_l2n_len, hs1_lits_len,
                                    hs1_dim_cap, hs1_dim_fit, hs1_dim_len, hs1_subw, hs1_cbv,
                                    hm1_ref, ?_⟩
                                  intro okRef s2 n2l2 l2n2 lits2 dimBs2 m2
                                    hs2_eq hclr2 hl2n2 hlits2 hdim2 hm2 href_ok
                                  have hs2_eq' : s2 =
                                      { s with hints_pos := s2.hints_pos,
                                               kissat_hdr := s2.kissat_hdr,
                                               kitten_ok := s2.kitten_ok,
                                               kitten_max_v := s2.kitten_max_v } := by
                                    rw [hs2_eq, ← hs1_eq]
                                  have hs2_inv : SubstInv s2 sub := by
                                    rcases hs1_inv with ⟨hl, hg, hl2, h0, hp, hb⟩
                                    rw [hs2_eq]
                                    exact ⟨hl, hg, hl2, h0, hp, hb⟩
                                  have hs2_clr : LocalClearInv s.new_cap.toNat n2l2 := by
                                    have : s1.new_cap = s.new_cap := by rw [← hs1_eq]
                                    rwa [this] at hclr2
                                  have hs2_bufs : ConeSatBufsOk s2 l2n2 cone1 lits2 dimBs2 := by
                                    have h2_cap : s2.new_cap = s1.new_cap := by rw [hs2_eq]
                                    have h2_dc : s2.dimacs_cap = s1.dimacs_cap := by rw [hs2_eq]
                                    have h2_db : s2.dimacs_buf = s1.dimacs_buf := by rw [hs2_eq]
                                    have h2_sw : s2.sub_work = s1.sub_work := by rw [hs2_eq]
                                    have h2_we : s2.work_end = s1.work_end := by rw [hs2_eq]
                                    have hs1_ncap : s1.new_cap = s.new_cap := by rw [← hs1_eq]
                                    exact ⟨by rw [h2_cap]; exact hl2n2,
                                      by rw [h2_cap, hs1_ncap]; exact hcone1_len.trans hbufs.2.1,
                                      hlits2, by rw [h2_dc]; exact hs1_dim_cap,
                                      by rw [h2_db, h2_dc]; exact hs1_dim_fit,
                                      by rw [h2_dc]; exact hdim2,
                                      by rw [h2_sw, h2_we]; exact hs1_subw⟩
                                  have hs2_str :
                                      StreamReadable s2.hints_ptr s2.hints_pos s2.hints_end
                                      hintsBs := by
                                    rw [hs2_eq]; exact hs1_str
                                  have hs2_wb : s2.work_base = s.work_base := by rw [hs2_eq']
                                  have hs2_new_aig : s2.new_aig = s.new_aig := by rw [hs2_eq']
                                  have hs2_n2l :
                                      s2.node_to_local = s.node_to_local := by rw [hs2_eq']
                                  have hs2_l2n :
                                      s2.local_to_node = s.local_to_node := by rw [hs2_eq']
                                  have hs2_cb : s2.cone_buf = s.cone_buf := by rw [hs2_eq']
                                  have hs2_lb : s2.lits_buf = s.lits_buf := by rw [hs2_eq']
                                  have hs2_db : s2.dimacs_buf = s.dimacs_buf := by rw [hs2_eq']
                                  have hs2_sw : s2.sub_work = s.sub_work := by rw [hs2_eq']
                                  have hs2_we : s2.work_end = s.work_end := by rw [hs2_eq']
                                  sym =>
                                    fsteps
                                    · tactic =>
                                        have heq_tw := href_ok ‹okRef = true›
                                        rw [htw_get] at heq_tw
                                        have hs2_new : s2.new_len = s.new_len := by rw [hs2_eq']
                                        have hs2_cur : s2.cur = s.cur := by rw [hs2_eq']
                                        have hs2_sub : s2.subst = s.subst := by rw [hs2_eq']
                                        have hm2_st : (Eq ((toCecCtx s2).toBytes.At s.work_base) ⋆
                                            array (t := i32) s.subst sub ⋆ array64 s.new_aig newW ⋆
                                            array (t := i32) s.node_to_local n2l2 ⋆
                                            array (t := i32) s.local_to_node l2n2 ⋆
                                            array (t := i32) s.cone_buf cone1 ⋆
                                            array (t := i32) s.lits_buf lits2 ⋆
                                            bytesMem s.dimacs_buf dimBs2 ⋆
                                            cecSubWorkMem s.sub_work
                                              (s.work_end.toNat - s.sub_work.toNat)
                                              (s2.kitten_ok != 0#32) s2.kissat_hdr
                                              s2.kitten_max_v.toNat ⋆
                                            bytesMem s.hints_ptr hintsBs ⋆ R) m2 := by
                                          unfold coneSatMem at hm2
                                          rw [cecCtxMem_eq_At, hs2_wb, hs2_new_aig, hs2_n2l,
                                            hs2_l2n, hs2_cb, hs2_lb, hs2_db, hs2_sw, hs2_we] at hm2
                                          framecalc using hm2
                                        clear hm2
                                        sym =>
                                          fsteps
                                          tactic =>
                                            rename_i m3 pk hpk _ hm3
                                            rw [hpk] at hm3
                                            have hs2_inv' :
                                                SubstInv s2 (sub.set target.toNat rwLit) :=
                                              substInv_set_target (hs := hs2_eq') hsub_inv
                                                htarget_gt htarget_lt hrw_bd
                                            have hs2_sok' : SubstOk orig ng
                                                ((sub.set target.toNat rwLit).map
                                                  UInt32.ofBitVec).toArray s2.cur.toNat := by
                                              rw [hs2_cur]
                                              exact substOk_set_target haig hsok hsub_inv.2.2.1
                                                hsub_inv.1 htarget_lt htw hrw_bd heq_tw
                                            have hm3_ret :
                                                (coneSatMem s2 newW n2l2 l2n2 cone1 lits2 dimBs2 ⋆
                                                array (t := i32) s.subst
                                                  (sub.set target.toNat rwLit) ⋆
                                                bytesMem s.hints_ptr hintsBs ⋆ R) m3 := by
                                              simpa only [sep_assoc] using hm3
                                            exact hQ true s2 (sub.set target.toNat rwLit) n2l2
                                              l2n2 cone1 lits2 dimBs2 m3 hs2_eq' hs2_inv' hs2_sok'
                                              hs2_clr hs2_bufs hs2_str hm3_ret
                                              (fun _ => ⟨htarget_gt, htarget_lt,
                                                by rcases hflg with ⟨hf0, h⟩ | ⟨hf1, h⟩
                                                   · left; exact ⟨hf0, h⟩
                                                   · right; exact ⟨hf1, h⟩,
                                                hread1.2.2.1⟩)
                                    · tactic =>
                                        have hsok2 : SubstOk orig ng
                                            (sub.map UInt32.ofBitVec).toArray s2.cur.toNat := by
                                          rw [hs2_eq']; exact hsok
                                        have hm2_ret :
                                            (coneSatMem s2 newW n2l2 l2n2 cone1 lits2 dimBs2 ⋆
                                            array (t := i32) s.subst sub ⋆
                                            bytesMem s.hints_ptr hintsBs ⋆ R) m2 :=
                                          by simpa only [sep_assoc] using hm2
                                        exact hQ false s2 sub n2l2 l2n2 cone1 lits2 dimBs2 m2
                                          hs2_eq' hs2_inv hsok2 hs2_clr hs2_bufs hs2_str hm2_ret
                                          (fun h => False.elim (Bool.noConfusion h))
                          · tactic =>
                              obtain ⟨hs1_eq, hlo, hhi⟩ := hrc_fail ‹okRc = false›
                              have hs1_eq' : s1 =
                                  { s with hints_pos := s1.hints_pos, kissat_hdr := s1.kissat_hdr,
                                           kitten_ok := s1.kitten_ok,
                                           kitten_max_v := s1.kitten_max_v } := by
                                rw [← hs1_eq]
                              have hs1_inv : SubstInv s1 sub := by
                                rcases hsub_inv with ⟨hl, hg, hl2, h0, hp, hb⟩
                                rw [← hs1_eq]
                                exact ⟨hl, hg, hl2, h0, hp, hb⟩
                              have hs1_sok : SubstOk orig ng
                                  (sub.map UInt32.ofBitVec).toArray s1.cur.toNat := by
                                rw [← hs1_eq]; exact hsok
                              have hs1_str : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end
                                  hintsBs := by
                                rw [← hs1_eq]; exact ⟨hlo, hhi, hstr.2.2⟩
                              have hs1_bufs : ConeSatBufsOk s1 l2n cone1 lits dimBs := by
                                have hcl : cone1.length = s.new_cap.toNat :=
                                  hcone1_len.trans hbufs.2.1
                                rw [← hs1_eq]
                                exact ⟨hbufs.1, hcl, hbufs.2.2⟩
                              have hm1_ret : (coneSatMem s1 newW n2l l2n cone1 lits dimBs ⋆
                                  array (t := i32) s.subst sub ⋆
                                  bytesMem s.hints_ptr hintsBs ⋆ R) m1 := by
                                unfold coneSatMem
                                rw [cecCtxMem_eq_At] at hm1 ⊢
                                rw [show s1.work_base = s.work_base by rw [← hs1_eq],
                                  show s1.new_aig = s.new_aig by rw [← hs1_eq],
                                  show s1.node_to_local = s.node_to_local by rw [← hs1_eq],
                                  show s1.local_to_node = s.local_to_node by rw [← hs1_eq],
                                  show s1.cone_buf = s.cone_buf by rw [← hs1_eq],
                                  show s1.lits_buf = s.lits_buf by rw [← hs1_eq],
                                  show s1.dimacs_buf = s.dimacs_buf by rw [← hs1_eq],
                                  show s1.sub_work = s.sub_work by rw [← hs1_eq],
                                  show s1.work_end = s.work_end by rw [← hs1_eq]]
                                framecalc using hm1
                              exact hQ false s1 sub n2l l2n cone1 lits dimBs m1 hs1_eq' hs1_inv
                                hs1_sok hclr hs1_bufs hs1_str hm1_ret
                                (fun h => False.elim (Bool.noConfusion h)))
                  (fun J hJ => by
                    sym =>
                      fsteps
                      · tactic =>
                          exact hQ false s sub n2l l2n cone lits dimBs m rfl hsub_inv hsok hclr
                            hbufs hstr hm (fun h => False.elim (Bool.noConfusion h))
                      · tactic =>
                          have hlt : (refLit >>> 1).toNat < s.new_len.toNat := by
                            simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                              Nat.pow_one] at *
                            omega
                          exact ⟨hlt, Or.inl ⟨‹(flags &&& 1#32) = 0#32›, hlt⟩, rfl⟩
                      · tactic =>
                          exact hQ false s sub n2l l2n cone lits dimBs m rfl hsub_inv hsok hclr
                            hbufs hstr hm (fun h => False.elim (Bool.noConfusion h))
                      · tactic =>
                          have href_cur : (refLit >>> 1).toNat < s.cur.toNat := by
                            simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                              Nat.pow_one] at *
                            omega
                          have href_sub : (refLit >>> 1).toNat < sub.length := by
                            have := hsub_inv.1; have := hsub_inv.2.2.1; omega
                          obtain ⟨w, hw, hw_bd⟩ := hsub_inv.2.2.2.2.2 _ href_cur
                          c0_call hSubstLit
                          dsimp only [vals, Arg.val]
                          refine ⟨sub, w, _, href_sub, hw, (by framecalc using hm_at), ?_⟩
                          have hrw_nat :
                              ((w ^^^ (refLit &&& 1#32)) >>> 1).toNat < s.new_len.toNat :=
                            bv32_xor_and1_ushr1_lt hw_bd
                          have hflg1 : (flags &&& 1#32) = 1#32 := by
                            apply BitVec.eq_of_toNat_eq
                            have hle : (flags &&& 1#32).toNat ≤ 1 := by
                              rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
                              exact Nat.and_le_right
                            have hne : (flags &&& 1#32).toNat ≠ 0 := by
                              intro hz
                              exact ‹¬ (flags &&& 1#32) = 0#32› (BitVec.eq_of_toNat_eq hz)
                            change (flags &&& 1#32).toNat = 1
                            omega
                          dsimp only [vals, Arg.val]
                          exact hJ (w ^^^ (refLit &&& 1#32), ()) m
                            ⟨hrw_nat, Or.inr ⟨hflg1, href_cur⟩, rfl⟩))
          (fun _J0 hJ0 => by
            sym =>
              fsteps_nogrp
              · tactic => rfl
              · tactic =>
                  refine wp_join_group (ts := [i64]) (fun (_t2, ()) m2 => m2 = m)
                    (fun _Js (_t2, ()) _m2 hm2 => by
                      sym =>
                        fsteps
                        tactic => dsimp only at hm2; exact hm2)
                    (fun _Js hJs => by
                      sym =>
                        fsteps_nogrp
                        · tactic => rfl
                        · tactic => rfl))

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
