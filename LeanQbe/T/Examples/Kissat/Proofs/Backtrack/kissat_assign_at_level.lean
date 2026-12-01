/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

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
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Src.Backtrack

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

private theorem bv8_signExtend32_eq_zero {x : BitVec 8}
    (h : BitVec.signExtend 32 x = 0#32) : x = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun b => b.getLsbD i) h
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_zero] at h1
  simp only [hi, show i < 32 from by omega, decide_true, Bool.true_and, ↓reduceIte] at h1
  rw [BitVec.getLsbD_zero]
  exact h1

private theorem mul4_div4_64 (x : BitVec 64) (hx : x.toNat < 2 ^ 31) :
    (x * 4#64).toNat / 4 = x.toNat := by
  have hmul : (x * 4#64).toNat = (x.toNat * 4) % 2 ^ 64 := by
    simp [BitVec.toNat_mul]
  rw [hmul, Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]

private theorem list_getElem_congr32 {xs : List (BitVec 32)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i = j) : xs[i] = xs[j] := by
  subst hij; rfl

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
        rw [pk_htp, pk_htrl, hte_eq, bv32_trunc64_eq_ofNat,
          mul4_div4_64 h.trail_end (by omega)] at hm_trl
        exact assignMem_repack hcfg_fin hm_trl

/-- WP soundness proof for `kissat_assign_at_level`. -/
public theorem kissat_assign_at_level_wp (Γ : Env) :
    ∀ a m Q X, assignAtLevelSpec a m Q X →
      Func.wp Γ kissat_assign_at_level_body a m Q X := by
  rintro ⟨p, lit, rsn, alvl, ⟨⟩⟩ m Q X
    ⟨h, vals, ph, fl, lvl, rsns, trl, tpos, R, hok, hm, hPost⟩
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
  have hlit_div : ((lit >>> 1#32).setWidth 64).toNat = lit.toNat / 2 :=
    bv32_zext64_lshr1_toNat lit
  have hdiv_nat : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hxor : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := bv32_xor1_toNat lit
  have hxor_div : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := nat_xor1_div2 lit.toNat
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : (lit >>> (1 : Nat)).toNat < 2 ^ 64 :=
          Nat.lt_trans (lit >>> (1 : Nat)).isLt (by decide)
        rw [Nat.mod_eq_of_lt hlt, hdiv_nat] at hc
        simp [hc] at hPost; exact hPost
    · ftactic =>
        simp [hc] at hPost; exact hPost
    · ftactic =>
        rename_i hncv _
        have hlt : (lit >>> (1 : Nat)).toNat < 2 ^ 64 :=
          Nat.lt_trans (lit >>> (1 : Nat)).isLt (by decide)
        rw [Nat.mod_eq_of_lt hlt, hdiv_nat] at hncv
        have hne : vals[lit.toNat]?.getD 0#8 ≠ 0#8 := fun h0 => by
          rw [list_getD_eq_getElem (by omega : lit.toNat < vals.length)] at h0
          apply hc; rw [h0]; rfl
        simp [hne] at hPost; exact hPost
    · ftactic =>
        rename_i hncv hnte _ pk0 hpk0 _ _ _ pk1 hpk1 _ hm_val
        have hval0 := hc
        have hlt : (lit >>> (1 : Nat)).toNat < 2 ^ 64 :=
          Nat.lt_trans (lit >>> (1 : Nat)).isLt (by decide)
        rw [Nat.mod_eq_of_lt hlt, hdiv_nat] at hncv
        have hvals1 : pk1 = (vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8 := by
          rw [hpk1, hpk0, hxor]
        rw [hvals1] at hm_val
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
                              vals[lit.toNat]?.getD 0#8 ≠ 0#8) := by
                            rw [list_getD_eq_getElem (by omega : lit.toNat < vals.length)]
                            exact not_or.mpr ⟨hncv, not_or.mpr ⟨hnte, fun hbad =>
                              hbad (bv8_signExtend32_eq_zero hval0)⟩⟩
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
                                rename_i pk_v pk_hv _ pk_l pk_hl _ _ _ pk_r pk_hr _
                                  _ _ pk_fl pk_hfl _ _ _ hm_g3
                                have hc0 : alvl = 0#32 := hc
                                refine ⟨h_u.set_unflushed (h.unflushed + 1#64),
                                  fl.set (lit.toNat / 2) (fl[lit.toNat / 2]?.getD 0#32 &&& ~~~1#32),
                                  rsns.set (lit.toNat / 2) 0xFFFFFFFF#32,
                                  by simp only [hc0, ↓reduceIte],
                                  by simp only [hc0, ↓reduceIte],
                                  by simp only [hc0, ↓reduceIte], ?_⟩
                                rw [pk_hv, pk_hl, pk_hr, pk_hfl] at hm_g3
                                have hfl_v :
                                    fl[lit.toNat / 2]?.getD 0#32 = fl[(lit >>> (1 : Nat)).toNat] :=
                                  by
                                    rw [list_getD_eq_getElem (by omega)]
                                    exact list_getElem_congr32 (by omega) (by omega) hdiv_nat.symm
                                rw [hfl_v]
                                rw [hunf_u] at hm_g3
                                have hcfg_3 : (h_u.set_unflushed (h.unflushed + 1#64)).cfg =
                                    (h.set_unassigned
                                      (if ¬fl[lit.toNat / 2]?.getD 0#32 &&& 1#32 = 0#32 ∧
                                          0 < h.unassigned.toNat
                                       then h.unassigned - 1#64 else h.unassigned)).cfg := by
                                  rw [cfg_unfl, hh_u]
                                exact assignMem_repack hcfg_3 hm_g3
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
                                rw [htr8] at hm_g2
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
                      have hfl_at :
                          fl[(lit >>> (1 : Nat)).toNat] = fl[lit.toNat / 2]?.getD 0#32 := by
                        rw [list_getD_eq_getElem (by omega)]
                        exact list_getElem_congr32 (by omega) (by omega) hdiv_nat
                      have hcond : ¬(fl[lit.toNat / 2]?.getD 0#32 &&& 1#32 = 0#32) ∧
                          0 < h.unassigned.toNat :=
                        ⟨by rw [← hfl_at]; exact hfl_ne, hc⟩
                      refine ⟨h.set_unassigned (h.unassigned - 1#64),
                        ?_, assignMem_repack (cfg_unass h _) hm_g1⟩
                      rw [ite_eq_left]
                      exact hcond
                  · ftactic =>
                      rename_i hfl_ne
                      have hcond : ¬((fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧
                          0 < h.unassigned.toNat) := fun h2 => hc h2.2
                      refine ⟨h, by simp only [hcond, ↓reduceIte, set_unass_self],
                        assignMem_repack rfl hm_val⟩
                  · ftactic =>
                      have hfl_at :
                          fl[(lit >>> (1 : Nat)).toNat] = fl[lit.toNat / 2]?.getD 0#32 := by
                        rw [list_getD_eq_getElem (by omega)]
                        exact list_getElem_congr32 (by omega) (by omega) hdiv_nat
                      have hcond : ¬((fl[lit.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧
                          0 < h.unassigned.toNat) := fun h2 => by
                        rw [← hfl_at] at h2; exact h2.1 hc
                      refine ⟨h, by simp only [hcond, ↓reduceIte, set_unass_self],
                        assignMem_repack rfl hm_val⟩

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
