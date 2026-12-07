/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_assign_at_level`

(`Proofs/Backtrack/kissat_assign_at_level.lean`, `set_option framecalc.check true`,
`0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
  ProofUtil
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Src.Backtrack
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem cfg_unass (h : FullHdr) (x : BitVec 64) :
    (h.set_unassigned x).cfg = h.cfg := by cases h; rfl
private theorem prob_unass (h : FullHdr) (x : BitVec 64) :
    (h.set_unassigned x).probing = h.probing := by cases h; rfl
private theorem te_unass (h : FullHdr) (x : BitVec 64) :
    (h.set_unassigned x).trail_end = h.trail_end := by cases h; rfl
private theorem unfl_unass (h : FullHdr) (x : BitVec 64) :
    (h.set_unassigned x).unflushed = h.unflushed := by cases h; rfl
private theorem set_unass_self (h : FullHdr) : h.set_unassigned h.unassigned = h := by
  cases h; rfl

private theorem cfg_unfl (h : FullHdr) (x : BitVec 64) :
    (h.set_unflushed x).cfg = h.cfg := by cases h; rfl
private theorem te_unfl (h : FullHdr) (x : BitVec 64) :
    (h.set_unflushed x).trail_end = h.trail_end := by cases h; rfl
private theorem set_unfl_self (h : FullHdr) : h.set_unflushed h.unflushed = h := by
  cases h; rfl

private theorem cfg_te (h : FullHdr) (x : BitVec 64) :
    (h.set_trail_end x).cfg = h.cfg := by cases h; rfl

private theorem hdr_assign_repack (h : FullHdr) (unass' unfl' te' : BitVec 64) :
    ((h.set_unassigned unass').set_unflushed unfl').set_trail_end te' =
      ((h.set_trail_end te').set_unassigned unass').set_unflushed unfl' := by
  cases h; rfl

private theorem assignMem_split {p : BitVec 64} {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    {vals ph : List (BitVec 8)} {fl lvl rsns trl tpos : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AssignMem p h1 vals ph fl lvl rsns trl tpos ⋆ R) m) :
    (Eq (h1.toBytes.At p) ⋆ (array (t := i8) h2.values vals ⋆
      (array (t := i8) h2.phases ph ⋆ (array (t := i32) h2.flags fl ⋆
      (array (t := i32) h2.level lvl ⋆ (array (t := i32) h2.reason rsns ⋆
      (array (t := i32) h2.trail trl ⋆ (array (t := i32) h2.trail_pos tpos ⋆ R)))))))) m := by
  have hv := congrArg FullHdrCfg.values hcfg
  have hph := congrArg FullHdrCfg.phases hcfg
  have hfl := congrArg FullHdrCfg.flags hcfg
  have hlv := congrArg FullHdrCfg.level hcfg
  have hrs := congrArg FullHdrCfg.reason hcfg
  have htr := congrArg FullHdrCfg.trail hcfg
  have htp := congrArg FullHdrCfg.trail_pos hcfg
  dsimp only [FullHdr.cfg] at hv hph hfl hlv hrs htr htp
  unfold AssignMem at hm
  dsimp only [FullHdr.At] at hm
  rw [hv, hph, hfl, hlv, hrs, htr, htp] at hm
  exact sep_ac hm

private theorem assignMem_repack_deact {p : BitVec 64} {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    {vals ph : List (BitVec 8)} {fl lvl rsns trl tpos qp qn qs hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h1.toBytes.At p) ⋆ (array (t := i8) h2.values vals ⋆
      (array (t := i8) h2.phases ph ⋆ (array (t := i32) h2.flags fl ⋆
      (array (t := i32) h2.level lvl ⋆ (array (t := i32) h2.reason rsns ⋆
      (array (t := i32) h2.trail trl ⋆ (array (t := i32) h2.trail_pos tpos ⋆
      (array (t := i32) h2.q_prev qp ⋆ (array (t := i32) h2.q_next qn ⋆
      (array (t := i32) h2.q_stamp qs ⋆ (array (t := i32) h2.heap hp ⋆
      (array (t := i32) h2.pos ps ⋆ (array64 h2.score sc ⋆ R)))))))))))))) m) :
    (AssignMem p h1 vals ph fl lvl rsns trl tpos ⋆
      (AssignDeactExtraMem h2 qp qn qs hp ps sc ⋆ R)) m := by
  have hv := congrArg FullHdrCfg.values hcfg
  have hph := congrArg FullHdrCfg.phases hcfg
  have hfl := congrArg FullHdrCfg.flags hcfg
  have hlv := congrArg FullHdrCfg.level hcfg
  have hrs := congrArg FullHdrCfg.reason hcfg
  have htr := congrArg FullHdrCfg.trail hcfg
  have htp := congrArg FullHdrCfg.trail_pos hcfg
  dsimp only [FullHdr.cfg] at hv hph hfl hlv hrs htr htp
  unfold AssignMem AssignDeactExtraMem
  dsimp only [FullHdr.At]
  rw [hv, hph, hfl, hlv, hrs, htr, htp]
  exact sep_ac hm

private theorem assignMem_repack {p : BitVec 64} {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    {vals ph : List (BitVec 8)} {fl lvl rsns trl tpos : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h1.toBytes.At p) ⋆ (array (t := i8) h2.values vals ⋆
      (array (t := i8) h2.phases ph ⋆ (array (t := i32) h2.flags fl ⋆
      (array (t := i32) h2.level lvl ⋆ (array (t := i32) h2.reason rsns ⋆
      (array (t := i32) h2.trail trl ⋆ (array (t := i32) h2.trail_pos tpos ⋆ R)))))))) m) :
    (AssignMem p h1 vals ph fl lvl rsns trl tpos ⋆ R) m := by
  have hv := congrArg FullHdrCfg.values hcfg
  have hph := congrArg FullHdrCfg.phases hcfg
  have hfl := congrArg FullHdrCfg.flags hcfg
  have hlv := congrArg FullHdrCfg.level hcfg
  have hrs := congrArg FullHdrCfg.reason hcfg
  have htr := congrArg FullHdrCfg.trail hcfg
  have htp := congrArg FullHdrCfg.trail_pos hcfg
  dsimp only [FullHdr.cfg] at hv hph hfl hlv hrs htr htp
  unfold AssignMem
  dsimp only [FullHdr.At]
  rw [hv, hph, hfl, hlv, hrs, htr, htp]
  exact sep_ac hm

private def assignTailExpr (p : BitVec 64) (h : FullHdr) (lit : BitVec 32) :
    Expr Val Cont [] :=
  .let_ { sig := [i32], code := .zext 32 64, args := (.var (lit >>> (1 : Nat)), ()) } fun p_2 =>
  .let_ { sig := [i64, i64], code := .mul i64, args := (.var p_2.1, .imm 4#64, ()) } fun p_3 =>
  .let_ { sig := [i64, i64], code := .add i64,
          args := (.var h.trail_pos, .var p_3.1, ()) } fun p_4 =>
  .let_ { sig := [i64, i64], code := .add i64, args := (.var p, .imm 144#64, ()) } fun p_5 =>
  .load i64 (.var p_5.1) fun ld =>
  .let_ { sig := [i64], code := .trunc 64 32, args := (.var ld, ()) } fun p_6 =>
  .store (t := i32) (.var p_6.1) (.var p_4.1)
    (.let_ { sig := [i64, i64], code := .add i64, args := (.var p, .imm 144#64, ()) } fun p_7 =>
    .load i64 (.var p_7.1) fun ld =>
    .let_ { sig := [i64, i64], code := .mul i64, args := (.var ld, .imm 4#64, ()) } fun p_8 =>
    .let_ { sig := [i64, i64], code := .add i64,
            args := (.var h.trail, .var p_8.1, ()) } fun p_9 =>
    .store (t := i32) (.var lit) (.var p_9.1)
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var p, .imm 144#64, ()) } fun p_10 =>
      .load i64 (.var p_10.1) fun ld =>
      .let_ { sig := [i64, i64], code := .add i64, args := (.var ld, .imm 1#64, ()) } fun p_11 =>
      .let_ { sig := [i64, i64], code := .add i64, args := (.var p, .imm 144#64, ()) } fun p =>
      .store (t := i64) (.var p_11.1) (.var p.1) (.ret ())))

private theorem assign_tail_wp (Γ : Env) (Q : Post []) (X : XPost)
    (p : BitVec 64) (h h_a : FullHdr) (lit : BitVec 32)
    (vals ph : List (BitVec 8)) (fl lvl rsns trl tpos : List (BitVec 32))
    (R : Mem 64 → Prop) (m_a : Mem 64)
    (hcfg_a : h_a.cfg = h.cfg)
    (hmax_lt : h.max_vars.toNat < 2 ^ 31)
    (htpos_len : h.cur_vars.toNat ≤ tpos.length)
    (htrl_len : h.max_vars.toNat ≤ trl.length)
    (hlit_div : ((lit >>> 1#32).setWidth 64).toNat = lit.toNat / 2)
    (hdiv_nat : (lit >>> (1 : Nat)).toNat = lit.toNat / 2)
    (hncv : ¬h.cur_vars.toNat ≤ lit.toNat / 2)
    (hnte : ¬h.max_vars.toNat ≤ h.trail_end.toNat)
    (hte_eq : h_a.trail_end = h.trail_end)
    (hm_a : (Eq (h_a.toBytes.At p) ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i8) h.phases ph ⋆ (array (t := i32) h.flags fl ⋆
      (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsns ⋆
      (array (t := i32) h.trail trl ⋆ (array (t := i32) h.trail_pos tpos ⋆ R)))))))) m_a)
    (hPost : ∀ m', (AssignMem p (h_a.set_trail_end (h.trail_end + 1#64)) vals ph fl lvl rsns
      (trl.set h.trail_end.toNat lit)
      (tpos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)) ⋆ R) m' → Q () m') :
    wp Γ Q X (assignTailExpr p h lit) m_a := by
  have hcfg_fin : (h_a.set_trail_end (h.trail_end + 1#64)).cfg = h.cfg := by
    rw [cfg_te, hcfg_a]
  unfold assignTailExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pk_tp pk_htp _ _ _ pk_trl pk_htrl _ _ _ hm_trl
        rw [pk_htp, pk_htrl, hte_eq,
          show BitVec.setWidth 32 h.trail_end = BitVec.ofNat 32 h.trail_end.toNat by grind,
          show (h.trail_end * 4#64).toNat / 4 = h.trail_end.toNat by grind] at hm_trl
        exact assignMem_repack hcfg_fin hm_trl

private theorem hdr_assign_lvl0_repack (h : FullHdr)
    (u0 unass' qsi' qss' qf' ql' hl' : BitVec 64) :
    ((((((((h.set_unassigned u0).set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
      qss').set_q_first qf').set_q_last ql').set_heap_len hl').set_unflushed
      (h.unflushed + 1#64)).set_trail_end (h.trail_end + 1#64) =
    assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl' := by
  cases h; rfl

private theorem assignDeactExtra_congr_cfg {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    (qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) :
    AssignDeactExtraMem h1 qp qn qs hp ps sc = AssignDeactExtraMem h2 qp qn qs hp ps sc := by
  have hqp : h1.q_prev = h2.q_prev := congrArg (·.q_prev) hcfg
  have hqn : h1.q_next = h2.q_next := congrArg (·.q_next) hcfg
  have hqs : h1.q_stamp = h2.q_stamp := congrArg (·.q_stamp) hcfg
  have hhp : h1.heap = h2.heap := congrArg (·.heap) hcfg
  have hps : h1.pos = h2.pos := congrArg (·.pos) hcfg
  have hsc : h1.score = h2.score := congrArg (·.score) hcfg
  rw [AssignDeactExtraMem, hqp, hqn, hqs, hhp, hps, hsc]

private theorem kissat_assign_at_level_lvl0_wp (Γ : Env)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    {p : BitVec 64} {lit rsn : BitVec 32}
    {h : FullHdr} {vals ph : List (BitVec 8)}
    {fl lvl rsns trl tpos qp qn qs hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hok : AssignOk h vals ph fl lvl rsns trl tpos)
    (hdeact : AssignDeactOk h qp qn qs hp ps sc)
    (hcv_lt : lit.toNat / 2 < h.cur_vars.toNat)
    (hte_lt : h.trail_end.toNat < h.max_vars.toNat)
    (hval0 : vals[lit.toNat]?.getD 0#8 = 0#8)
    (hm : (AssignMem p h vals ph fl lvl rsns trl tpos ⋆
      AssignDeactExtraMem h qp qn qs hp ps sc ⋆ R) m)
    (hPost : ∀ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m',
      fl'.length = fl.length → qp'.length = qp.length → qn'.length = qn.length →
      hp'.length = hp.length → ps'.length = ps.length →
      assignPostLvl0Mem p h vals ph lvl rsns trl tpos lit
        unass' qsi' qss' qf' ql' hl' fl' qp' qn' qs hp' ps' sc R m' →
      Q () m') :
    Func.wp Γ kissat_assign_at_level_body (p, lit, rsn, 0#32, ()) m Q X := by
  unfold kissat_assign_at_level_body
  dsimp only [Func.wp]
  have hmax_lt : h.max_vars.toNat < 2 ^ 31 := hok.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hvals_len : 2 * h.cur_vars.toNat ≤ vals.length := hok.vals_len
  have hph_len : h.cur_vars.toNat ≤ ph.length := hok.ph_len
  have hfl_len : h.cur_vars.toNat ≤ fl.length := hok.fl_len
  have hlvl_len : h.cur_vars.toNat ≤ lvl.length := hok.lvl_len
  have hrsns_len : h.cur_vars.toNat ≤ rsns.length := hok.rsns_len
  have htpos_len : h.cur_vars.toNat ≤ tpos.length := hok.tpos_len
  have htrl_len : h.max_vars.toNat ≤ trl.length := hok.trl_len
  have hlit_div : ((lit >>> 1#32).setWidth 64).toNat = lit.toNat / 2 := by grind
  have hdiv_nat : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := by grind
  have hxor : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by grind
  have hxor_div : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := nat_xor1_div2 lit.toNat
  have hm0 : (AssignMem p h vals ph fl lvl rsns trl tpos ⋆
      (AssignDeactExtraMem h qp qn qs hp ps sc ⋆ R)) m := sep_ac hm
  clear hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : lit.toNat < vals.length := by omega
        have h0 : vals[lit.toNat] = 0#8 := by simpa [hlt] using hval0
        have := hc; grind
    · ftactic =>
        rename_i hncv hnte _ pk0 hpk0 _ _ _ pk1 hpk1 _ hm_val
        rw [show pk1 = (vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8 by grind] at hm_val
        clear hpk1 hpk0
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_group (ts := []) (fun _ m_u =>
                ∃ (h_u : FullHdr), h_u = h.set_unassigned
                  (if (fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat
                   then h.unassigned - 1#64 else h.unassigned) ∧
                  (AssignMem p h_u ((vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)
                    ph fl lvl rsns trl tpos ⋆ (AssignDeactExtraMem h qp qn qs hp ps sc ⋆ R)) m_u)
                ?_ ?_
              · rintro _ ⟨⟩ m_u ⟨h_u, hh_u, hm_u⟩
                have hprob_u : h_u.probing = h.probing := by rw [hh_u, prob_unass]
                have hcfg_u : h_u.cfg = h.cfg := by rw [hh_u, cfg_unass]
                have hte_u : h_u.trail_end = h.trail_end := by rw [hh_u, te_unass]
                have hunf_u : h_u.unflushed = h.unflushed := by rw [hh_u, unfl_unass]
                have hm_u' := assignMem_split hcfg_u hm_u
                clear hm_u
                refine wp_join_group (ts := []) (fun _ m_p =>
                  ∃ ph_g : List (BitVec 8),
                    ph_g = (if h.probing = 0#64 then
                      ph.set (lit.toNat / 2) (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
                      else ph) ∧
                    (AssignMem p h_u ((vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)
                      ph_g fl lvl rsns trl tpos ⋆
                      (AssignDeactExtraMem h qp qn qs hp ps sc ⋆ R)) m_p) ?_ ?_
                · rintro _ ⟨⟩ m_p ⟨ph_g, hph_g, hm_p⟩
                  have hph_g_len : h.cur_vars.toNat ≤ ph_g.length := by
                    rw [hph_g]; split <;> simp [hph_len]
                  have hm_p' := assignMem_split (by rw [hh_u, cfg_unass]) hm_p
                  clear hm_p
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hm_g3
                        try rw [v1] at hm_g3
                        try rw [v2] at hm_g3
                        try rw [v3] at hm_g3
                        try rw [v4] at hm_g3
                        try rw [v5] at hm_g3
                        try rw [v6] at hm_g3
                        try rw [v7] at hm_g3
                        try rw [v8] at hm_g3
                        try rw [v9] at hm_g3
                        try rw [v10] at hm_g3
                        try rw [v11] at hm_g3
                        try rw [v12] at hm_g3
                        try clear v1
                        try clear v2
                        try clear v3
                        try clear v4
                        try clear v5
                        try clear v6
                        try clear v7
                        try clear v8
                        try clear v9
                        try clear v10
                        try clear v11
                        try clear v12
                        let vals' := (vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
                        let lvl' := lvl.set (lit.toNat / 2) 0#32
                        let rsns' := rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
                        have hvals'_len : 2 * h_u.cur_vars.toNat ≤ vals'.length := by
                          rw [show h_u.cur_vars = h.cur_vars by rw [hh_u]; cases h; rfl]
                          simp [vals', hvals_len]
                        have hcv_u : h_u.cur_vars = h.cur_vars := by rw [hh_u]; cases h; rfl
                        have hdeact_m_of : ∀ {m_x},
                            (Eq (h_u.toBytes.At p) ⋆
                              (array (t := i8) h_u.values vals' ⋆
                              (array (t := i8) h_u.phases ph_g ⋆
                              (array (t := i32) h_u.flags fl ⋆
                              (array (t := i32) h_u.level lvl' ⋆
                              (array (t := i32) h_u.reason rsns' ⋆
                              (array (t := i32) h_u.trail trl ⋆
                              (array (t := i32) h_u.trail_pos tpos ⋆
                              (array (t := i32) h.q_prev qp ⋆ (array (t := i32) h.q_next qn ⋆
                              (array (t := i32) h.q_stamp qs ⋆ (array (t := i32) h.heap hp ⋆
                              (array (t := i32) h.pos ps ⋆
                              (array64 h.score sc ⋆ R)))))))))))))) m_x →
                            (deactivateMem p h_u vals' fl qp qn qs hp ps sc ⋆
                              (array (t := i8) h_u.phases ph_g ⋆ array (t := i32) h_u.level lvl' ⋆
                              array (t := i32) h_u.reason rsns' ⋆ array (t := i32) h_u.trail trl ⋆
                              array (t := i32) h_u.trail_pos tpos ⋆ R)) m_x := by
                          intro m_x hm_x
                          have hqp := congrArg FullHdrCfg.q_prev hcfg_u
                          have hqn := congrArg FullHdrCfg.q_next hcfg_u
                          have hqs := congrArg FullHdrCfg.q_stamp hcfg_u
                          have hhp := congrArg FullHdrCfg.heap hcfg_u
                          have hps := congrArg FullHdrCfg.pos hcfg_u
                          have hsc := congrArg FullHdrCfg.score hcfg_u
                          dsimp only [FullHdr.cfg] at hqp hqn hqs hhp hps hsc
                          rw [← hqp, ← hqn, ← hqs, ← hhp, ← hps, ← hsc] at hm_x
                          dsimp only [deactivateMem, FullHdr.At]
                          exact sep_ac hm_x
                        rw [← hh_u] at hm_g3
                        try rw [hdiv_nat] at hm_g3
                        clear hm0 hm_u' hm_p'
                        have hrsns_u : h_u.cur_vars.toNat ≤ rsns.length := by
                          rw [hcv_u]; exact hrsns_len
                        have hcv_u_lt : lit.toNat / 2 < h_u.cur_vars.toNat := by
                          rw [hcv_u]; exact hcv_lt
                        refine wp_join_group (ts := []) (fun _ m_a =>
                          ∃ (unass' qsi' qss' qf' ql' hl' : BitVec 64)
                            (fl' qp' qn' hp' ps' : List (BitVec 32)),
                            fl'.length = fl.length ∧ qp'.length = qp.length ∧
                            qn'.length = qn.length ∧ hp'.length = hp.length ∧
                            ps'.length = ps.length ∧
                            let h_d := (((((h_u.set_unassigned unass').set_q_search_idx
                              qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
                              ql').set_heap_len hl'
                            let h_a := h_d.set_unflushed (h.unflushed + 1#64)
                            (AssignMem p h_a vals' ph_g fl' lvl' rsns' trl tpos ⋆
                              (AssignDeactExtraMem h_d qp' qn' qs hp' ps' sc ⋆ R)) m_a) ?_ ?_
                        · rintro _ ⟨⟩ m_a ⟨unass', qsi', qss', qf', ql', hl', fl', qp', qn',
                            hp', ps', hfl', hqp', hqn', hhp', hps', hm_a⟩
                          let h_d := (((((h_u.set_unassigned unass').set_q_search_idx
                            qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
                            ql').set_heap_len hl'
                          let h_a := h_d.set_unflushed (h.unflushed + 1#64)
                          have hcfg_d : h_d.cfg = h.cfg :=
                            (by dsimp only [h_d]; cases h_u; rfl : h_d.cfg = h_u.cfg).trans hcfg_u
                          have hte_a_eq : h_a.trail_end = h.trail_end := by
                            dsimp only [h_a, h_d]; rw [te_unfl]; cases h_u; exact hte_u
                          have hcfg_a : h_a.cfg = h.cfg := by
                            dsimp only [h_a]; rw [cfg_unfl, hcfg_d]
                          have hfl'_len : h.cur_vars.toNat ≤ fl'.length := by omega
                          have hm_a' := assignMem_split hcfg_a hm_a
                          rw [Blocks.get_here]
                          refine assign_tail_wp Γ Q X p h h_a lit vals' ph_g fl' lvl' rsns'
                            trl tpos (AssignDeactExtraMem h_d qp' qn' qs hp' ps' sc ⋆ R) m_a
                            hcfg_a hmax_lt htpos_len htrl_len hlit_div hdiv_nat
                            (by omega) hnte hte_a_eq hm_a' ?_
                          intro m_f hm_f
                          have hhdr : h_a.set_trail_end (h.trail_end + 1#64) =
                              assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl' := by
                            dsimp only [h_a, h_d]
                            rw [hh_u, hdr_assign_lvl0_repack]
                          rw [hhdr] at hm_f
                          have hcfg_f : (assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl').cfg =
                              h_d.cfg := by
                            dsimp only [h_d]; rw [hcfg_d]; cases h; rfl
                          have hm_f' : assignPostLvl0Mem p h vals ph lvl rsns trl tpos lit
                              unass' qsi' qss' qf' ql' hl' fl' qp' qn' qs hp' ps' sc R m_f := by
                            unfold assignPostLvl0Mem
                            rw [hph_g] at hm_f
                            rw [assignDeactExtra_congr_cfg hcfg_f]
                            exact sep_ac hm_f
                          exact hPost unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m_f
                            hfl' hqp' hqn' hhp' hps' hm_f'
                        · intro Js hJs
                          sym =>
                          fsteps_nogrp
                          · ftactic =>
                            sym =>
                            fsteps_nogrp
                            ftactic =>
                            rename_i pk_1 hpk_1 _ pk_2 hpk_2 _ pk_r hpk_r _ hm_g3'
                            rw [hpk_1, hpk_2, hpk_r] at hm_g3'
                            try rw [hdiv_nat] at hm_g3'
                            have hdeact_m := hdeact_m_of hm_g3'
                            refine wp_call_of_spec _ _ ?_
                            dsimp only [LeanQbe.T.vals, Arg.val]
                            apply hDeact
                            refine ⟨h_u, vals', fl, qp, qn, qs, hp, ps, sc, _,
                              (by rw [hcv_u]; omega), hvals'_len,
                              (by rw [hcv_u]; exact hfl_len), (by rw [hcv_u]; exact hdeact.qp_len),
                              (by rw [hcv_u]; exact hdeact.qn_len),
                              (by rw [hcv_u]; exact hdeact.qs_len),
                              (by rw [hcv_u]; exact hdeact.hp_len),
                              (by rw [hcv_u]; exact hdeact.ps_len),
                              (by rw [hcv_u]; exact hdeact.sc_len), hdeact_m, ?_⟩
                            have hnot_d : ¬ h_u.cur_vars.toNat ≤ (lit >>> (1 : Nat)).toNat := by
                              rw [hcv_u, hdiv_nat]; omega
                            rw [ite_eq_right hnot_d]
                            intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m_d
                              h_d hfl' hqp' hqn' hhp' hps' hm_d
                            have hcfg_d : h_d.cfg = h.cfg :=
                              (by dsimp only [h_d]; cases h_u; rfl :
                                h_d.cfg = h_u.cfg).trans hcfg_u
                            have h_d_unf : h_d.unflushed = h.unflushed :=
                              (by dsimp only [h_d]; cases h_u; rfl :
                                h_d.unflushed = h_u.unflushed).trans hunf_u
                            have hm_d' : (Eq (h_d.toBytes.At p) ⋆
                                (array (t := i8) h.values vals' ⋆
                                (array (t := i8) h.phases ph_g ⋆
                                (array (t := i32) h.flags fl' ⋆
                                (array (t := i32) h.level lvl' ⋆
                                (array (t := i32) h.reason rsns' ⋆
                                (array (t := i32) h.trail trl ⋆
                                (array (t := i32) h.trail_pos tpos ⋆
                                (AssignDeactExtraMem h_d qp' qn' qs hp' ps' sc ⋆
                                  R))))))))) m_d := by
                              dsimp only [deactivateMem, AssignDeactExtraMem, FullHdr.At] at hm_d ⊢
                              have h1 : array (t := i8) h_d.values vals' =
                                  array (t := i8) h.values vals' :=
                                congrArg (fun c => array (t := i8) c.values vals') hcfg_d
                              have h2 : array (t := i8) h_u.phases ph_g =
                                  array (t := i8) h.phases ph_g :=
                                congrArg (fun c => array (t := i8) c.phases ph_g) hcfg_u
                              have h3 : array (t := i32) h_d.flags fl' =
                                  array (t := i32) h.flags fl' :=
                                congrArg (fun c => array (t := i32) c.flags fl') hcfg_d
                              have h4 : array (t := i32) h_u.level lvl' =
                                  array (t := i32) h.level lvl' :=
                                congrArg (fun c => array (t := i32) c.level lvl') hcfg_u
                              have h5 : array (t := i32) h_u.reason rsns' =
                                  array (t := i32) h.reason rsns' :=
                                congrArg (fun c => array (t := i32) c.reason rsns') hcfg_u
                              have h6 : array (t := i32) h_u.trail trl =
                                  array (t := i32) h.trail trl :=
                                congrArg (fun c => array (t := i32) c.trail trl) hcfg_u
                              have h7 : array (t := i32) h_u.trail_pos tpos =
                                  array (t := i32) h.trail_pos tpos :=
                                congrArg (fun c => array (t := i32) c.trail_pos tpos) hcfg_u
                              rw [h1, h2, h3, h4, h5, h6, h7] at hm_d
                              exact sep_ac hm_d
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                let h_a := h_d.set_unflushed (h.unflushed + 1#64)
                                have hcfg_a : h_a.cfg = h.cfg :=
                                  (by dsimp only [h_a, h_d]; cases h_u; rfl :
                                    h_a.cfg = h_u.cfg).trans hcfg_u
                                rename_i hm_a
                                rw [h_d_unf] at hm_a
                                refine ⟨unass', qsi', qss', qf', ql', hl', fl',
                                  qp', qn', hp', ps', hfl', hqp', hqn', hhp', hps', ?_⟩
                                have hv := congrArg FullHdrCfg.values hcfg_a
                                have hph := congrArg FullHdrCfg.phases hcfg_a
                                have hfl := congrArg FullHdrCfg.flags hcfg_a
                                have hlv := congrArg FullHdrCfg.level hcfg_a
                                have hrs := congrArg FullHdrCfg.reason hcfg_a
                                have htr := congrArg FullHdrCfg.trail hcfg_a
                                have htp := congrArg FullHdrCfg.trail_pos hcfg_a
                                dsimp only [FullHdr.cfg, h_a, h_d] at hv hph hfl hlv hrs htr htp
                                rw [hv, hph, hfl, hlv, hrs, htr, htp]
                                exact sep_ac hm_a
                · intro J2 hJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hpr0 : h.probing = 0#64 := by rw [← hprob_u]; exact hc
                        refine wp_join_group (ts := [i32]) (fun res m_in =>
                          res = ((if (lit &&& 1#32) ≠ 0#32 then 0xFFFFFFFF#32 else 1#32), ()) ∧
                          (Eq (h_u.toBytes.At p) ⋆
                            (array (t := i8) h.values
                              ((vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8) ⋆
                            (array (t := i8) h.phases ph ⋆
                            (array (t := i32) h.flags fl ⋆ (array (t := i32) h.level lvl ⋆
                            (array (t := i32) h.reason rsns ⋆ (array (t := i32) h.trail trl ⋆
                            (array (t := i32) h.trail_pos tpos ⋆
                              (AssignDeactExtraMem h qp qn qs hp ps sc ⋆ R))))))))) m_in) ?_ ?_
                        · rintro _ ⟨v32, ⟨⟩⟩ m_in ⟨hv32, hm_in⟩
                          simp only [Prod.mk.injEq, and_true] at hv32
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i pk_v pk_hv _ pk_ph pk_hph _ hm_g2
                                refine ⟨ph.set (lit.toNat / 2)
                                  (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8),
                                  by simp only [hpr0, ↓reduceIte], ?_⟩
                                rw [pk_hv, pk_hph, hv32] at hm_g2
                                have htr8 :
                                    (if (lit &&& 1#32) ≠ 0#32 then 0xFFFFFFFF#32
                                     else 1#32).setWidth 8 =
                                    (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) := by
                                  split <;> decide
                                rw [htr8, hdiv_nat] at hm_g2
                                exact assignMem_repack_deact (by rw [hh_u, cfg_unass]) hm_g2
                        · intro J2b hJ2b
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hne : (lit &&& 1#32) ≠ 0#32 := hc
                                refine ⟨?_, hm_u'⟩
                                simp only [hne, Prod.mk.injEq, and_true]
                                decide
                            · ftactic =>
                                have heq0 : (lit &&& 1#32) = 0#32 := hc
                                refine ⟨?_, hm_u'⟩
                                simp only [heq0, Prod.mk.injEq, and_true]
                                decide
                    · ftactic =>
                        have hnp0 : h.probing ≠ 0#64 := by rw [← hprob_u]; exact hc
                        refine ⟨ph, by simp only [hnp0, ↓reduceIte],
                          assignMem_repack (by rw [hh_u, cfg_unass]) hm_u'⟩
              · intro J1 hJ1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i hfl_ne _ pk_u pk_hu hpk_u hm_g1
                      rw [pk_hu] at hm_g1
                      refine ⟨h.set_unassigned (h.unassigned - 1#64), by grind,
                        assignMem_repack_deact (cfg_unass h _) hm_g1⟩
                  · ftactic =>
                      rename_i hfl_ne
                      refine ⟨h, by grind [set_unass_self], assignMem_repack_deact rfl hm_val⟩
                  · ftactic =>
                      refine ⟨h, by grind [set_unass_self], assignMem_repack_deact rfl hm_val⟩

private theorem kissat_assign_at_level_pos_wp (Γ : Env)
    {p : BitVec 64} {lit rsn alvl : BitVec 32} {m : Mem 64}
    {Q : Unit → Mem 64 → Prop} {X : XPost}
    {h : FullHdr} {vals ph : List (BitVec 8)}
    {fl lvl rsns trl tpos : List (BitVec 32)} {R : Mem 64 → Prop}
    (hcond : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vals[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32)
    (hok : AssignOk h vals ph fl lvl rsns trl tpos)
    (hm : (AssignMem p h vals ph fl lvl rsns trl tpos ⋆ R) m)
    (hPost : if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vals[lit.toNat]?.getD 0#8 ≠ 0#8 then Q () m
        else ∀ m', assignPostMem p h vals ph fl lvl rsns trl tpos lit rsn alvl R m' → Q () m') :
    Func.wp Γ kissat_assign_at_level_body (p, lit, rsn, alvl, ()) m Q X := by
  unfold kissat_assign_at_level_body
  dsimp only [Func.wp]
  have hmax_lt : h.max_vars.toNat < 2 ^ 31 := hok.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hvals_len : 2 * h.cur_vars.toNat ≤ vals.length := hok.vals_len
  have hph_len : h.cur_vars.toNat ≤ ph.length := hok.ph_len
  have hfl_len : h.cur_vars.toNat ≤ fl.length := hok.fl_len
  have hlvl_len : h.cur_vars.toNat ≤ lvl.length := hok.lvl_len
  have hrsns_len : h.cur_vars.toNat ≤ rsns.length := hok.rsns_len
  have htpos_len : h.cur_vars.toNat ≤ tpos.length := hok.tpos_len
  have htrl_len : h.max_vars.toNat ≤ trl.length := hok.trl_len
  have hlit_div : ((lit >>> 1#32).setWidth 64).toNat = lit.toNat / 2 := by grind
  have hdiv_nat : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := by grind
  have hxor : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by grind
  have hxor_div : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := nat_xor1_div2 lit.toNat
  sym =>
    fsteps_nogrp
    · ftactic => grind
    · ftactic =>
        simp [hc] at hPost; exact hPost
    · ftactic => grind
    · ftactic =>
        rename_i hncv hnte _ pk0 hpk0 _ _ _ pk1 hpk1 _ hm_val
        have hval0 := hc
        have hncv : ¬h.cur_vars.toNat ≤ lit.toNat / 2 := by grind
        rw [show pk1 = (vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8 by grind] at hm_val
        clear hpk1 hpk0
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_group (ts := []) (fun _ m_u =>
                ∃ (h_u : FullHdr), h_u = h.set_unassigned
                  (if (fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat
                   then h.unassigned - 1#64 else h.unassigned) ∧
                  (AssignMem p h_u ((vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)
                    ph fl lvl rsns trl tpos ⋆ R) m_u) ?_ ?_
              · rintro _ ⟨⟩ m_u ⟨h_u, hh_u, hm_u⟩
                have hprob_u : h_u.probing = h.probing := by rw [hh_u, prob_unass]
                have hcfg_u : h_u.cfg = h.cfg := by rw [hh_u, cfg_unass]
                have hte_u : h_u.trail_end = h.trail_end := by rw [hh_u, te_unass]
                have hunf_u : h_u.unflushed = h.unflushed := by rw [hh_u, unfl_unass]
                have hm_u' := assignMem_split hcfg_u hm_u
                clear hm_u
                refine wp_join_group (ts := []) (fun _ m_p =>
                  ∃ ph_g : List (BitVec 8),
                    ph_g = (if h.probing = 0#64 then
                      ph.set (lit.toNat / 2) (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
                      else ph) ∧
                    (AssignMem p h_u ((vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)
                      ph_g fl lvl rsns trl tpos ⋆ R) m_p) ?_ ?_
                · rintro _ ⟨⟩ m_p ⟨ph_g, hph_g, hm_p⟩
                  have hph_g_len : h.cur_vars.toNat ≤ ph_g.length := by
                    rw [hph_g]; split <;> simp [hph_len]
                  have hm_p' := assignMem_split (by rw [hh_u, cfg_unass]) hm_p
                  clear hm_p
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_group (ts := []) (fun _ m_a =>
                          ∃ (h_a : FullHdr) (fl_g rsns_g : List (BitVec 32)),
                            h_a = h_u.set_unflushed
                              (if alvl = 0#32 then h.unflushed + 1#64 else h.unflushed) ∧
                            fl_g = (if alvl = 0#32 then
                              fl.set (lit.toNat / 2) (fl[lit.toNat / 2]?.getD 0#32 &&& ~~~1#32)
                              else fl) ∧
                            rsns_g = rsns.set (lit.toNat / 2)
                              (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn) ∧
                            (AssignMem p h_a
                              ((vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)
                              ph_g fl_g (lvl.set (lit.toNat / 2) alvl) rsns_g trl tpos ⋆ R)
                              m_a) ?_ ?_
                        · rintro _ ⟨⟩ m_a ⟨h_a, fl_g, rsns_g, hh_a, hfl_g, hrsns_g, hm_a⟩
                          have hte_a_eq : h_a.trail_end = h.trail_end := by
                            rw [hh_a, te_unfl, hte_u]
                          have hcfg_a : h_a.cfg = h.cfg := by
                            rw [hh_a, hh_u, cfg_unfl, cfg_unass]
                          have hm_a' := assignMem_split hcfg_a hm_a
                          clear hm_a
                          rw [Blocks.get_here]
                          refine assign_tail_wp Γ Q X p h h_a lit
                            ((vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8) ph_g fl_g
                            (lvl.set (lit.toNat / 2) alvl) rsns_g trl tpos R m_a hcfg_a
                            hmax_lt htpos_len htrl_len hlit_div hdiv_nat
                            hncv hnte hte_a_eq hm_a' ?_
                          intro m' hm'
                          have hnot : ¬(h.cur_vars.toNat ≤ lit.toNat / 2 ∨
                              h.max_vars.toNat ≤ h.trail_end.toNat ∨
                              vals[lit.toNat]?.getD 0#8 ≠ 0#8) := by grind
                          split at hPost
                          · exfalso; exact hnot ‹_›
                          · apply hPost
                            unfold assignPostMem assignHdrSet
                            rw [hfl_g, hrsns_g, hph_g] at hm'
                            have hhdr : h_a.set_trail_end (h.trail_end + 1#64) =
                                ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned
                                  (if ¬fl[lit.toNat / 2]?.getD 0#32 &&& 1#32 = 0#32 ∧
                                      0 < h.unassigned.toNat
                                   then h.unassigned - 1#64 else h.unassigned)).set_unflushed
                                  (if alvl = 0#32 then h.unflushed + 1#64
                                   else h.unflushed) := by
                              rw [hh_a, hh_u, hdr_assign_repack]
                            rw [← hhdr]
                            exact hm'
                        · intro J3 hJ3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hc0 : alvl = 0#32 := hc
                                exfalso
                                rcases hcond with h1 | h2 | h3 | h4
                                · exact hncv (by grind)
                                · exact hnte (by grind)
                                · exact h3 (by grind)
                                · exact h4 hc0
                            · ftactic =>
                                rename_i pk_v pk_hv _ pk_l pk_hl _ _ _ pk_r pk_hr _ hm_g3
                                have hne0 : alvl ≠ 0#32 := hc
                                refine ⟨h_u, fl, rsns.set (lit.toNat / 2) rsn,
                                  by simp only [hne0, ↓reduceIte, ← hunf_u, set_unfl_self],
                                  by simp only [hne0, ↓reduceIte],
                                  by simp only [hne0, ↓reduceIte], ?_⟩
                                rw [pk_hv, pk_hl, pk_hr] at hm_g3
                                exact assignMem_repack (by rw [hh_u]) hm_g3
                · intro J2 hJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hpr0 : h.probing = 0#64 := by rw [← hprob_u]; exact hc
                        refine wp_join_group (ts := [i32]) (fun res m_in =>
                          res = ((if (lit &&& 1#32) ≠ 0#32 then 0xFFFFFFFF#32 else 1#32), ()) ∧
                          (Eq (h_u.toBytes.At p) ⋆
                            (array (t := i8) h.values
                              ((vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8) ⋆
                            (array (t := i8) h.phases ph ⋆
                            (array (t := i32) h.flags fl ⋆ (array (t := i32) h.level lvl ⋆
                            (array (t := i32) h.reason rsns ⋆ (array (t := i32) h.trail trl ⋆
                            (array (t := i32) h.trail_pos tpos ⋆ R)))))))) m_in) ?_ ?_
                        · rintro _ ⟨v32, ⟨⟩⟩ m_in ⟨hv32, hm_in⟩
                          simp only [Prod.mk.injEq, and_true] at hv32
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i pk_v pk_hv _ pk_ph pk_hph _ hm_g2
                                refine ⟨ph.set (lit.toNat / 2)
                                  (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8),
                                  by simp only [hpr0, ↓reduceIte], ?_⟩
                                rw [pk_hv, pk_hph, hv32] at hm_g2
                                have htr8 :
                                    (if (lit &&& 1#32) ≠ 0#32 then 0xFFFFFFFF#32
                                     else 1#32).setWidth 8 =
                                    (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) := by
                                  split <;> decide
                                rw [htr8, hdiv_nat] at hm_g2
                                exact assignMem_repack (by rw [hh_u, cfg_unass]) hm_g2
                        · intro J2b hJ2b
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hne : (lit &&& 1#32) ≠ 0#32 := hc
                                refine ⟨?_, hm_u'⟩
                                simp only [hne, Prod.mk.injEq, and_true]
                                decide
                            · ftactic =>
                                have heq0 : (lit &&& 1#32) = 0#32 := hc
                                refine ⟨?_, hm_u'⟩
                                simp only [heq0, Prod.mk.injEq, and_true]
                                decide
                    · ftactic =>
                        have hnp0 : h.probing ≠ 0#64 := by rw [← hprob_u]; exact hc
                        refine ⟨ph, by simp only [hnp0, ↓reduceIte],
                          assignMem_repack (by rw [hh_u, cfg_unass]) hm_u'⟩
              · intro J1 hJ1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i hfl_ne _ pk_u pk_hu hpk_u hm_g1
                      rw [pk_hu] at hm_g1
                      refine ⟨h.set_unassigned (h.unassigned - 1#64), by grind,
                        assignMem_repack (cfg_unass h _) hm_g1⟩
                  · ftactic =>
                      rename_i hfl_ne
                      refine ⟨h, by grind [set_unass_self], assignMem_repack rfl hm_val⟩
                  · ftactic =>
                      refine ⟨h, by grind [set_unass_self], assignMem_repack rfl hm_val⟩

/-- WP soundness proof for `kissat_assign_at_level`. -/
public theorem kissat_assign_at_level_wp (Γ : Env)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec) :
    ∀ a m Q X, assignAtLevelSpec a m Q X →
      Func.wp Γ kissat_assign_at_level_body a m Q X := by
  rintro ⟨p, lit, rsn, alvl, ⟨⟩⟩ m Q X
    ⟨h, vals, ph, fl, lvl, rsns, trl, tpos, R, hok, hBranch⟩
  by_cases hcond : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vals[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32
  · rw [ite_eq_left hcond] at hBranch
    rcases hBranch with ⟨hm, hPost⟩
    exact kissat_assign_at_level_pos_wp Γ hcond hok hm hPost
  · rw [ite_eq_right hcond] at hBranch
    rcases hBranch with ⟨qp, qn, qs, hp, ps, sc, hdeact, hm, hPost⟩
    have halvl0 : alvl = 0#32 := by
      by_cases hne : alvl = 0#32
      · exact hne
      · exact absurd (Or.inr (Or.inr (Or.inr hne))) hcond
    have hcv_lt : lit.toNat / 2 < h.cur_vars.toNat :=
      Nat.lt_of_not_le (fun hle => hcond (Or.inl hle))
    have hte_lt : h.trail_end.toNat < h.max_vars.toNat :=
      Nat.lt_of_not_le (fun hle => hcond (Or.inr (Or.inl hle)))
    have hval0 : vals[lit.toNat]?.getD 0#8 = 0#8 := by
      by_cases hne : vals[lit.toNat]?.getD 0#8 = 0#8
      · exact hne
      · exact absurd (Or.inr (Or.inr (Or.inl hne))) hcond
    subst halvl0
    exact kissat_assign_at_level_lvl0_wp Γ hDeact hok hdeact hcv_lt hte_lt hval0 hm hPost

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
