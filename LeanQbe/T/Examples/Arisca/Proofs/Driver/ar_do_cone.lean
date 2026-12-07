/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_load_rule
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_do_cone
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ConePhases
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# Cone Reducer Entry Point WP Proof (`Arisca.Proofs.Driver.ar_do_cone`)

Proves the `Γ`-parametric WP theorem `ar_do_cone_wp` for `ar_do_cone` (`0` `maxHeartbeats`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Proofs.Poly

/-- Top-level `Γ`-parametric WP soundness theorem for `ar_do_cone`. -/
public theorem ar_do_cone_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (hLoad : Γ.Has "ar_load_rule" arLoadRuleSpec)
    (hApply : Γ.Has "ar_apply" arApplySpec)
    (hStore : Γ.Has "ar_store_rule" arStoreRuleSpec) :
    ∀ xs m Q X, arDoConeSpec xs m Q X → Func.wp Γ ar_do_cone_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s, artBytes, ruleOff, ruleN, partnerArr, rsM, rsL, rsH, rsPool,
     tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1,
     qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip, Valid, R,
     hpc, htc, htcap30, hqcap16, hqcap32, hpcap32, hrcap30, hrpcap32, hrpcap4g,
     hnnets30, h2nnets32, hart64, hnw4,
     htm0_l, htm1_l, hts0_l, htl0_l, hth0_l, hts1_l, htl1_l, hth1_l, hp0_l, hp1_l,
     hqm_l, hqs_l, hql_l, hqh_l, hix_l, hix2_l, hix_eq, htbx_l, hbx_l, hvqo_l, hvq_l, hvqs_l,
     hmasks, hTot, hRsOk, hRsSorted, hValEx, hValRep, hm, hQ⟩
  obtain ⟨σ0, hV0⟩ := hValEx
  have hRep0 := (hValRep σ0 hV0).2
  have hrsn_le : s.rs_n.toNat ≤ s.rs_cap.toNat := hRep0.2.2.1
  have hrspt_le : s.rs_ptop.toNat ≤ s.rs_pcap.toNat := hRep0.2.2.2.1
  have hrn_len : s.n_nets.toNat ≤ ruleN.length := hRep0.2.1
  let a0 : ConeArrs := ⟨tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1,
    qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip⟩
  have hcap0 : ConeArrs.CapOk s a0 :=
    ⟨htm0_l, htm1_l, hts0_l, htl0_l, hth0_l, hts1_l, htl1_l, hth1_l, hp0_l, hp1_l,
     hqs_l, hql_l, hqh_l, hqm_l, hix_l, hix2_l, hbx_l, hvqo_l, hvq_l, hvqs_l, htbx_l, hix_eq⟩
  let Rbase : Mem 64 → Prop :=
    array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
    array (t := i32) s.partner partnerArr ⋆ rsMem s rsM rsL rsH rsPool ⋆
    a0.tMemOf s ⋆ a0.qMemOf s ⋆ R
  let hQ' : ConeQ cx s artBytes ruleOff ruleN partnerArr rsM rsPool rsL rsH a0 Valid R Q :=
    fun ok s' ro' rn' rm' rl' rh' rp' a' m' a b c d e f g h i j k l hl hix =>
    hQ ok s' ro' rn' rm' rl' rh' rp' a'.tm0 a'.tm1 a'.ts0 a'.tl0 a'.th0 a'.ts1 a'.tl1 a'.th1
      a'.pool0 a'.pool1 a'.qm a'.qs a'.ql a'.qh a'.ix a'.ix2 a'.bx a'.vqOff a'.vq a'.vqSkip m'
      a b c d e f g h i j k l
      hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2.1 hl.2.2.2.2.2.1 hl.2.2.2.2.2.2.1
      hl.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.1
      hl.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.1
      hl.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hix
      hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  ar_hsteps_nogrp
  dsimp only [Arg.val]; apply wp_call_of_spec
  refine hNW _ _ _ _ ⟨s, artBytes, Rbase, hart64, hnw4,
    by simp only [Arg.val, Rbase, ConeArrs.tMemOf, ConeArrs.qMemOf] at hm ⊢; framecalc using hm,
    fun ok1 root s1 m1 hif1 hm1 => ?_⟩
  cases hok1 : ok1
  · rw [hok1] at hif1
    dsimp only
    refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
    ar_hstraight
    have hs1_eq : s1 = s := by
      by_cases hlt : s.pos.toNat < s.nw.toNat <;> simp only [hlt, ↓reduceIte] at hif1
      · cases hif1.1
      · exact hif1.2.2
    have hm1' : (arCtxMem cx s1 ⋆ bytes s1.art artBytes ⋆
        array (t := i32) s1.rule_off ruleOff ⋆ array (t := i32) s1.rule_n ruleN ⋆
        array (t := i32) s1.partner partnerArr ⋆ rsMem s1 rsM rsL rsH rsPool ⋆
        tMem s1 tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s1 qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m1 := by
      rw [hs1_eq] at hm1 ⊢
      simp only [Arg.val, Rbase, ConeArrs.tMemOf, ConeArrs.qMemOf] at hm1 ⊢
      framecalc using hm1
    refine hQ' false s1 ruleOff ruleN rsM rsL rsH rsPool a0 m1
      (by rw [hs1_eq]; exact hpc) (by rw [hs1_eq]; exact htc)
      (by rw [hs1_eq]; exact hrsn_le) (by rw [hs1_eq]; exact hrspt_le)
      (fun h => by rw [hs1_eq]; exact h) (by rw [hs1_eq]) rfl rfl rfl rfl rfl rfl
      (coneArrs_lenEq_refl a0) (Or.inl ⟨by rw [hs1_eq], by rw [hs1_eq]⟩)
      (fun h => by cases h) hm1'
  · rw [hok1] at hif1
    dsimp only
    refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
    have hpos_lt1 : s.pos.toNat < s.nw.toNat := by
      by_cases hlt : s.pos.toNat < s.nw.toNat <;> simp only [hlt, ↓reduceIte] at hif1
      · exact hlt
      · cases hif1.1
    simp only [hpos_lt1, ↓reduceIte] at hif1
    rcases hif1 with ⟨_, _, hs1_eq⟩
    have hs1_pos : s1.pos.toNat ≤ s.nw.toNat := by
      have := s.nw.isLt
      rw [hs1_eq, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hs1_art : s1.art = s.art := by rw [hs1_eq]
    have hs1_nw : s1.nw = s.nw := by rw [hs1_eq]
    have hm1' : (arCtxMem cx s1 ⋆ bytes s1.art artBytes ⋆ Rbase) m1 := by
      rw [hs1_art]; exact hm1
    ar_hstraight
    apply wp_call_of_spec
    refine hNW _ _ _ _ ⟨s1, artBytes, Rbase,
      by rw [hs1_art]; exact hart64, by rw [hs1_nw]; exact hnw4, hm1',
      fun ok2 k s2 m2 hif2 hm2 => ?_⟩
    cases hok2 : ok2
    · rw [hok2] at hif2
      dsimp only
      refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
      ar_hstraight
      have hs2_eq : s2 = s1 := by
        by_cases hlt : s1.pos.toNat < s1.nw.toNat <;> simp only [hlt, ↓reduceIte] at hif2
        · cases hif2.1
        · exact hif2.2.2
      have hs2_s : s2 = { s with pos := s2.pos } := by rw [hs2_eq, hs1_eq]
      dsimp only [Rbase] at hm2
      rw [hs1_art, cone_rbase_pos_eq (s := s) (s' := s2) hs2_s] at hm2
      have hm2' : (arCtxMem cx s2 ⋆ bytes s2.art artBytes ⋆
          array (t := i32) s2.rule_off ruleOff ⋆ array (t := i32) s2.rule_n ruleN ⋆
          array (t := i32) s2.partner partnerArr ⋆ rsMem s2 rsM rsL rsH rsPool ⋆
          tMem s2 tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
          qMem s2 qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m2 := by
        rw [show s2.art = s.art by rw [hs2_s]]
        simp only [Arg.val, ConeArrs.tMemOf, ConeArrs.qMemOf] at hm2 ⊢
        framecalc using hm2
      refine hQ' false s2 ruleOff ruleN rsM rsL rsH rsPool a0 m2
        (by rw [hs2_s]; exact hpc) (by rw [hs2_s]; exact htc)
        (by rw [hs2_s]; exact hrsn_le) (by rw [hs2_s]; exact hrspt_le)
        (fun _ => by rw [hs2_eq]; exact hs1_pos)
        (by rw [hs2_s]) rfl rfl rfl rfl rfl rfl (coneArrs_lenEq_refl a0)
        (Or.inl ⟨by rw [hs2_s], by rw [hs2_s]⟩) (fun h => by cases h) hm2'
    · rw [hok2] at hif2
      dsimp only
      refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
      have hpos_lt2 : s1.pos.toNat < s1.nw.toNat := by
        by_cases hlt : s1.pos.toNat < s1.nw.toNat <;> simp only [hlt, ↓reduceIte] at hif2
        · exact hlt
        · cases hif2.1
      simp only [hpos_lt2, ↓reduceIte] at hif2
      rcases hif2 with ⟨_, _, hs2_eq⟩
      have hs2_s : s2 = { s with pos := s2.pos } := by rw [hs2_eq, hs1_eq]
      have hs2_pos : s2.pos.toNat ≤ s.nw.toNat := by
        have := s.nw.isLt
        rw [hs1_nw] at hpos_lt2
        rw [hs2_eq, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [hs1_art] at hm2
      have hm2_s : (arCtxMem cx s2 ⋆ bytes s.art artBytes ⋆ Rbase) m2 := hm2
      have hfail2 : (arCtxMem cx s2 ⋆ bytes s2.art artBytes ⋆
          array (t := i32) s2.rule_off ruleOff ⋆ array (t := i32) s2.rule_n ruleN ⋆
          array (t := i32) s2.partner partnerArr ⋆ rsMem s2 rsM rsL rsH rsPool ⋆
          tMem s2 tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
          qMem s2 qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m2 := by
        dsimp only [Rbase] at hm2_s
        rw [cone_rbase_pos_eq (s := s) (s' := s2) hs2_s] at hm2_s
        rw [show s2.art = s.art by rw [hs2_s]]
        simp only [ConeArrs.tMemOf, ConeArrs.qMemOf] at hm2_s ⊢
        framecalc using hm2_s
      have hs2_ret : ConeSame s s2 := by rw [hs2_s]
      have hq_fail2 : Q (false, ⟨⟩) m2 :=
        hQ' false s2 ruleOff ruleN rsM rsL rsH rsPool a0 m2
          (by rw [hs2_s]; exact hpc) (by rw [hs2_s]; exact htc)
          (by rw [hs2_s]; exact hrsn_le) (by rw [hs2_s]; exact hrspt_le) (fun _ => hs2_pos)
          hs2_ret rfl rfl rfl rfl rfl rfl (coneArrs_lenEq_refl a0)
          (Or.inl ⟨by rw [hs2_s], by rw [hs2_s]⟩) (fun h => by cases h) hfail2
      ar_hsteps_nogrp
      · exact hq_fail2
      · have hroot_lt : root.toNat < s.n_nets.toNat := by
          have h1 : ¬ s2.n_nets.toNat ≤ root.toNat := hc
          have h2 : s2.n_nets.toNat = s.n_nets.toNat := by rw [hs2_s]
          omega
        have hroot_rn : (BitVec.setWidth 64 root).toNat < ruleN.length := by
          rw [bv64_sw_toNat]; omega
        ar_hsteps_nogrp
        · exact hq_fail2
        · exact hq_fail2
        · refine hQ' true s2 ruleOff ruleN rsM rsL rsH rsPool a0 m2
            (by rw [hs2_s]; exact hpc) (by rw [hs2_s]; exact htc)
            (by rw [hs2_s]; exact hrsn_le) (by rw [hs2_s]; exact hrspt_le) (fun _ => hs2_pos)
            hs2_ret rfl rfl rfl rfl rfl rfl (coneArrs_lenEq_refl a0)
            (Or.inl ⟨by rw [hs2_s], by rw [hs2_s]⟩) (fun _ =>
              ⟨by rw [show s2.rs_n = s.rs_n by rw [hs2_s],
                 show s2.rs_ptop = s.rs_ptop by rw [hs2_s]]; exact hTot,
               (by rw [show s2.rs_n = s.rs_n by rw [hs2_s]]; exact id),
               fun i hi => by rw [show s2.rs_n = s.rs_n by rw [hs2_s]] at hi; exact hRsOk i hi,
               by rw [show s2.rs_n = s.rs_n by rw [hs2_s]]; exact hRsSorted,
               fun σ hV => by
                 rw [show s2.modW = s.modW by rw [hs2_s]; rfl]
                 exact cone_rulesRep_eq (s := s) (s' := s2) (by rw [hs2_s]) (by rw [hs2_s])
                   (by rw [hs2_s]) (by rw [hs2_s]) (by rw [hs2_s]) (hValRep σ hV).2⟩) hfail2
        · have hroot_ne : ruleN.getD root.toNat 0#32 ≠ cNone32 := by
            rw [getD_eq_getElem ruleN 0#32 (by omega)]
            have h1 : ruleN[(BitVec.setWidth 64 root).toNat]'hroot_rn ≠ 0xFFFFFFFF#32 := ‹_›
            simpa only [bv64_sw_toNat, cNone32] using h1
          have hk_le_rem : k.toNat ≤ s.nw.toNat - s2.pos.toNat := by
            have hsub : (s2.nw - s2.pos).toNat = s.nw.toNat - s2.pos.toNat := by
              rw [show s2.nw = s.nw by rw [hs2_s]]
              exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr hs2_pos)
            have h1 : ¬ (s2.nw - s2.pos).toNat < (BitVec.setWidth 64 k).toNat := ‹_›
            rw [bv64_sw_toNat, hsub] at h1; omega
          let Rload : Mem 64 → Prop := bytes s.art artBytes ⋆
            array (t := i32) s.partner partnerArr ⋆
            qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R
          have hm2_load : (arCtxMem cx s2 ⋆ array (t := i32) s2.rule_off ruleOff ⋆
              array (t := i32) s2.rule_n ruleN ⋆ rsMem s2 rsM rsL rsH rsPool ⋆
              tMem s2 tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆ Rload) m2 := by
            dsimp only [Rbase] at hm2_s
            rw [cone_rbase_pos_eq (s := s) (s' := s2) hs2_s,
              show s.art = s2.art by rw [hs2_s]] at hm2_s
            dsimp only [Rload]
            rw [show s.art = s2.art by rw [hs2_s], show s.partner = s2.partner by rw [hs2_s],
              cone_qMem_eq (s := s2) (s' := s) (by rw [hs2_s]) (by rw [hs2_s]) (by rw [hs2_s])
                (by rw [hs2_s]) (by rw [hs2_s]) (by rw [hs2_s]) (by rw [hs2_s]) (by rw [hs2_s])
                (by rw [hs2_s]) (by rw [hs2_s])]
            simp only [ConeArrs.tMemOf, ConeArrs.qMemOf] at hm2_s ⊢
            framecalc using hm2_s
          have hValRep2 : ∀ σ, Valid σ →
              RulesRep s2.modW σ s2 ruleOff ruleN rsM rsL rsH rsPool := fun σ hV => by
            rw [show s2.modW = s.modW by rw [hs2_s]; rfl]
            exact cone_rulesRep_eq (s := s) (s' := s2) (by rw [hs2_s]) (by rw [hs2_s])
              (by rw [hs2_s]) (by rw [hs2_s]) (by rw [hs2_s]) (hValRep σ hV).2
          apply wp_call_of_spec
          refine hLoad _ _ _ _ ⟨s2, ruleOff, ruleN, rsM, rsL, rsH, rsPool,
            tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1, Valid, Rload,
            by rw [hs2_s]; exact hpc, by rw [hs2_s]; exact htc,
            by rw [hs2_s]; exact hroot_lt, hroot_ne,
            by rw [hs2_s]; exact htcap30, by rw [hs2_s]; exact hpcap32,
            by rw [hs2_s]; exact hrpcap32,
            by rw [hs2_s]; exact htm0_l, by rw [hs2_s]; exact htm1_l,
            by rw [hs2_s]; exact hts0_l, by rw [hs2_s]; exact htl0_l, by rw [hs2_s]; exact hth0_l,
            by rw [hs2_s]; exact hts1_l, by rw [hs2_s]; exact htl1_l, by rw [hs2_s]; exact hth1_l,
            by rw [hs2_s]; exact hp0_l, by rw [hs2_s]; exact hp1_l,
            ⟨σ0, hV0⟩, hValRep2, by rw [hs2_s]; exact hRsSorted,
            by rw [hs2_s]; exact hRsOk, hm2_load,
            fun okL s3 tm0_3 tm1_3 ts0_3 tl0_3 th0_3 ts1_3 tl1_3 th1_3 pool0_3 pool1_3 m3
              htn3 hpt3 hs3_eq htm0_3 htm1_3 hts0_3 htl0_3 hth0_3 hts1_3 htl1_3 hth1_3
              hp0_3 hp1_3 hokL hm3 => ?_⟩
          have hs3_s : s3 = { s with pos := s2.pos, tn := s3.tn, ptop := s3.ptop, qn := 0#32 } :=
            by rw [hs3_eq, hs2_s]
          have hm3_norm : (arCtxMem cx s3 ⋆ bytes s3.art artBytes ⋆
              array (t := i32) s3.rule_off ruleOff ⋆ array (t := i32) s3.rule_n ruleN ⋆
              array (t := i32) s3.partner partnerArr ⋆ rsMem s3 rsM rsL rsH rsPool ⋆
              tMem s3 tm0_3 tm1_3 ts0_3 tl0_3 th0_3 ts1_3 tl1_3 th1_3 pool0_3 pool1_3 ⋆
              qMem s3 qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m3 := by
            have hq3 := cone_qMem_eq (s := s) (s' := s3) (qm := qm) (qs := qs) (ql := ql)
              (qh := qh) (ix := ix) (ix2 := ix2) (bx := bx) (vqOff := vqOff) (vq := vq)
              (vqSkip := vqSkip) (by rw [hs3_s]) (by rw [hs3_s]) (by rw [hs3_s]) (by rw [hs3_s])
              (by rw [hs3_s]) (by rw [hs3_s]) (by rw [hs3_s]) (by rw [hs3_s]) (by rw [hs3_s])
              (by rw [hs3_s])
            simp only [Arg.val, Rload] at hm3
            rw [show s3.partner = s.partner by rw [hs3_s], hq3,
              show s3.art = s.art by rw [hs3_s]]
            framecalc using hm3
          cases hokL_b : okL
          · dsimp only
            refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
            ar_hstraight
            let a3 : ConeArrs := ⟨tm0_3, tm1_3, ts0_3, tl0_3, th0_3, ts1_3, tl1_3, th1_3,
              pool0_3, pool1_3, qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip⟩
            have hlen3 : ConeArrs.LenEq a3 a0 :=
              ⟨htm0_3, htm1_3, hts0_3, htl0_3, hth0_3, hts1_3, htl1_3, hth1_3, hp0_3, hp1_3,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            exact hQ' false s3 ruleOff ruleN rsM rsL rsH rsPool a3 m3
              (by rw [hs3_s]; exact hpc) (by rw [hs3_s]; exact htc)
              (by rw [hs3_s]; exact hrsn_le) (by rw [hs3_s]; exact hrspt_le)
              (fun _ => by rw [hs3_s]; exact hs2_pos) (by rw [hs3_s]) rfl rfl rfl rfl rfl rfl
              hlen3 (Or.inl ⟨by rw [hs3_s], by rw [hs3_s]⟩) (fun h => by cases h) hm3_norm
          · dsimp only
            refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
            obtain ⟨hSl3, hSorted3, hSig3, hTot3, hSy3, hPoly3⟩ := hokL hokL_b
            ar_hstraight
            change wp Γ Q X (coneLoopExpr cx root k) m3
            have hs3_pos : s3.pos = s2.pos := by rw [hs3_s]
            have hs3_loop : s3 = { s with
                pos := s3.pos, tn := s3.tn, ptop := s3.ptop, qn := 0#32 } := by
              rw [hs3_pos]; exact hs3_s
            let a3 : ConeArrs := ⟨tm0_3, tm1_3, ts0_3, tl0_3, th0_3, ts1_3, tl1_3, th1_3,
              pool0_3, pool1_3, qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip⟩
            have hlen3 : ConeArrs.LenEq a3 a0 :=
              ⟨htm0_3, htm1_3, hts0_3, htl0_3, hth0_3, hts1_3, htl1_3, hth1_3, hp0_3, hp1_3,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            exact ar_do_cone_loop_wp hNW hApply hStore hpc htc htcap30 hqcap16 hqcap32 hpcap32
              hrcap30 hrpcap32 hnnets30 h2nnets32 hart64 hnw4 hroot_lt hrsn_le hrspt_le
              (by rw [hs3_s]; exact hk_le_rem) (by rw [hs3_s]; exact hs2_pos) hs3_loop
              (by rw [show s2.tcap = s.tcap by rw [hs2_s]] at htn3; exact htn3)
              (by rw [show s2.pcap = s.pcap by rw [hs2_s]] at hpt3; exact hpt3)
              hcap0 hlen3 hmasks hrpcap4g hTot hRsOk hRsSorted ⟨σ0, hV0⟩ hValRep
              hSl3 hSorted3 hSig3 hTot3 (fun hSb => hSy3 s.n_nets.toNat (by
                rw [show s2.rs_n = s.rs_n by rw [hs2_s]]; exact hSb))
              (fun σ hV => by rw [show s.modW = s2.modW by rw [hs2_s]; rfl]; exact hPoly3 σ hV)
              hm3_norm hQ'

end LeanQbe.T.Examples.Arisca.Proofs.Driver
