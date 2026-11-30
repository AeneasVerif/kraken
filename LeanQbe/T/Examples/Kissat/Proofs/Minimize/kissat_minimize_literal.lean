/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_literal
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_mark
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.MinDfsHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.MinDfsSteps
import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `kissat_minimize_literal` FrameCalc WP Soundness (`Proofs.Minimize`)

Proves `Func.wp Γ kissat_minimize_literal_body args m Q X` against
`Spec.Minimize.kissatMinimizeLiteralSpec`, consuming `kissatMinimizeMarkSpec`.
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Src.Minimize

private theorem dfs_false_post {h : FullHdr} {mrk0 : List (BitVec 8)}
    {mclr0 wsort0 lvl rsns sstk ar trl : List (BitVec 32)} {keepSet : List Nat}
    {root_lit : BitVec 32} {hp : Val i64} {R : Mem 64 → Prop} {Q : Post [.bool]}
    {d_f : DfsScratch} {m_f : Mem 64}
    (hQ : ∀ (ok : Bool) (mrk' : List (BitVec 8)) (mclr' wsort' : List (BitVec 32))
        (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
      let h' := minDfsHdrUpd h mcl' mcf' ticks'
      MinMarkPost h mrk0 mrk' mclr0 mclr' wsort0 wsort' trl lvl rsns ar mcl' mcf' keepSet →
      (ok = true →
        (∀ keep', (∀ l ∈ keepSet, l = root_lit.toNat ∨ l ∈ keep') →
          MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
            mcl'.toNat mcf' mrk' mclr' trl lvl rsns ar keep') ∧
        MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
          (minMarkHdr h' mrk' (root_lit.toNat / 2) 2#8).min_clr_len.toNat
          (minMarkHdr h' mrk' (root_lit.toNat / 2) 2#8).min_clr_full
          (minMarkMrk h' mrk' (root_lit.toNat / 2) 2#8)
          (minMarkMclr h' mrk' mclr' (root_lit.toNat / 2) 2#8) trl lvl rsns ar keepSet) →
      (Eq (h'.At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark mrk' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.shrink_stk sstk ⋆
       array (t := i32) h.min_clr mclr' ⋆ R) m' →
      Q (ok, ()) m')
    (hsi_f : d_f.Inv h mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hm_f : DfsMem hp h d_f rsns lvl ar sstk R m_f) :
    Q (false, ()) m_f :=
  hQ false d_f.mrk d_f.min_clr d_f.wsort d_f.mcl d_f.mcf d_f.ticks m_f hsi_f
    (fun hc => by cases hc) hm_f

private theorem dfs_init_entry {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)} {root_lit : BitVec 32}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hrl : root_lit.toNat < 2 * h.cur_vars.toNat)
    (hval : vals[root_lit.toNat]?.getD 0#8 = 0xFF#8)
    (hrl_lvl : (lvl[root_lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hrl_rsns : ((root_lit >>> 1).setWidth 64 * 4#64).toNat / 4 < rsns.length)
    (hrsn_some : rsns[((root_lit >>> 1).setWidth 64 * 4#64).toNat / 4]'hrl_rsns ≠
      0xFFFFFFFF#32) :
    ∃ idx0, idx0 < h.trail_end.toNat ∧ (trl[idx0]?.getD 0#32).toNat = root_lit.toNat ^^^ 1 ∧
      (trl[idx0]?.getD 0#32).toNat / 2 = root_lit.toNat / 2 ∧
      (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
      rsns[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
  obtain ⟨idx0, hi0, hi0_eq⟩ := (htr.vals_false_iff root_lit.toNat hrl).mp hval
  have hrv : (trl[idx0]?.getD 0#32).toNat / 2 = root_lit.toNat / 2 := by
    have hl := litVar_litNeg root_lit.toNat; unfold litVar litNeg at hl; rw [hi0_eq, hl]
  refine ⟨idx0, hi0, hi0_eq, hrv, by rw [hrv]; exact hrl_lvl, ?_⟩
  have hidx_eq : ((root_lit >>> 1).setWidth 64 * 4#64).toNat / 4 = root_lit.toNat / 2 := by
    have hlt := (root_lit >>> 1).isLt
    rw [← bv32_lshr_1]
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : (root_lit >>> 1).toNat < 2 ^ 64),
      show (4#64 : BitVec 64).toNat = 4 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hrv, ← hidx_eq, List.getElem?_eq_getElem hrl_rsns, Option.getD_some]
  exact hrsn_some

private theorem dfs_init_lp_entry {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns sstk ar trl : List (BitVec 32)}
    {keepSet : List Nat} {root_lit : BitVec 32} {idx0 : Nat} {hp : Val i64}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns sstk wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hsi_init : (DfsScratch.ofHdr h mrk0 wsort0 mclr0).Inv h mrk0 mclr0 wsort0 trl lvl rsns ar
      keepSet)
    (hmd_pos : 1 ≤ h.min_depth.toNat) (hcv_pos : 0 < h.cur_vars.toNat)
    (hi0 : idx0 < h.trail_end.toNat)
    (hrv_root : (trl[idx0]?.getD 0#32).toNat / 2 = root_lit.toNat / 2)
    (hi0_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hrsn_ne0 : rsns[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hm1 : DfsMem hp h { DfsScratch.ofHdr h mrk0 wsort0 mclr0 with
        wsort := (wsort0.set (BitVec.signExtend 64 (0 : BitVec 32)).toNat
          (root_lit >>> 1)).set (BitVec.signExtend 64 (1 : BitVec 32)).toNat 0#32 }
        rsns lvl ar sstk R m1) :
    DfsMinLpInv hp h mrk0 mclr0 wsort0 lvl rsns sstk ar trl keepSet idx0 R
      (dfsMinLitMaxSteps h) (0#64, 0#64, 0#64, ()) m1 := by
  have hstk0 := dfsMinLit_init_stk0 (mrk0 := mrk0) htr hb.wsort_len hcv_pos hb.cv_le hi0 hrv_root
    hi0_lvl hrsn_ne0
  have hwl0 : ((wsort0.set (BitVec.signExtend 64 (0 : BitVec 32)).toNat (root_lit >>> 1)).set
      (BitVec.signExtend 64 (1 : BitVec 32)).toNat 0#32).length = wsort0.length := by
    simp
  have hsi0 := minMarkPost_with_wsort hsi_init hwl0
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  have hmv_pos : 0 < h.max_vars.toNat := by have := hb.cv_le; omega
  unfold DfsMinLpInv
  exact ⟨by rw [h0]; exact hmv_pos, by rw [h0]; exact hmd_pos, by rw [h0]; exact Nat.zero_le _,
    by rw [h0, Nat.sub_zero], _, [idx0], hsi0, hm1, hstk0⟩

public theorem kissat_minimize_literal_wp (Γ : Env)
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec) :
    ∀ args m Q X, kissatMinimizeLiteralSpec args m Q X →
      Func.wp Γ kissat_minimize_literal_body args m Q X := by
  rintro ⟨hp, root_lit, minimizing, check_used, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vals, mrk, mclr, lvl, rsns, sstk, wsort, ar, trl, keepSet, R,
      hpre, hm, hQ⟩
  have hb := hpre.bounds
  have htr := hpre.trail_inv
  have hmv := hb.mv_lt
  have hcv := hb.cv_le
  have hal := hb.alen_lt
  have hsi_init : (DfsScratch.ofHdr h mrk wsort mclr).Inv h mrk mclr wsort trl lvl rsns ar
      keepSet :=
    dfsScratch_inv_init hb.mcl_le hpre.min_inv
  have hm_post_false : ∀ (d_f : DfsScratch) m_f,
      d_f.Inv h mrk mclr wsort trl lvl rsns ar keepSet →
      DfsMem hp h d_f rsns lvl ar sstk R m_f → Q (false, ()) m_f :=
    fun d_f m_f hsi_f hm_f => dfs_false_post hQ hsi_f hm_f
  have hrsn_bd : ((root_lit >>> 1).setWidth 64 * 4#64).toNat / 4 < rsns.length := by
    have := hpre.lit_lt; have := hb.rsns_len; rw [← bv32_lshr_1] at *; bv_omega
  have hrl_lvl_bd : ((root_lit >>> 1).setWidth 64 * 4#64).toNat / 4 < lvl.length := by
    have := hpre.lit_lt; have := hb.lvl_len; rw [← bv32_lshr_1] at *; bv_omega
  unfold Func.wp kissat_minimize_literal_body
  dsimp only [kissat_minimize_literal_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        exfalso
        have hlt := hpre.lit_lt
        have hge : h.cur_vars.toNat ≤ (root_lit >>> 1).toNat % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt (by have := (root_lit >>> 1).isLt; omega), bv32_lshr_1] at hge
        omega
    · ftactic => exact hm_post_false (DfsScratch.ofHdr h mrk wsort mclr) m hsi_init hm
    · ftactic => exact hm_post_false (DfsScratch.ofHdr h mrk wsort mclr) m hsi_init hm
    · ftactic =>
        have hmd_ne : ¬h.min_depth = 0#64 := by assumption
        have hmd_pos : 1 ≤ h.min_depth.toNat :=
          Nat.pos_of_ne_zero fun h0 => hmd_ne (BitVec.eq_of_toNat_eq h0)
        have hidx_rsn : ((root_lit >>> 1).setWidth 64 * 4#64).toNat / 4 =
            (root_lit >>> 1).toNat := by
          have := (root_lit >>> 1).isLt; bv_omega
        have hrsn_some : rsns[((root_lit >>> 1).setWidth 64 * 4#64).toNat / 4]'hrsn_bd ≠
            0xFFFFFFFF#32 := by
          have hrsn_congr : rsns[((root_lit >>> 1).setWidth 64 * 4#64).toNat / 4]'hrsn_bd =
              rsns[(root_lit >>> 1).toNat] := by congr 1
          rw [hrsn_congr]; assumption
        refine wp_join_group (ts := []) (fun _ m0 => m0 = m) ?_ ?_
        · rintro _ ⟨⟩ m0 rfl
          rw [Blocks.get_here]
          have hcv_pos : 0 < h.cur_vars.toNat := by have := hpre.lit_lt; omega
          have hwl := hb.wsort_len
          have hw0_bd : (BitVec.signExtend 64 (0 : BitVec 32) * 4#64).toNat / 4 < wsort.length := by
            show 0 < wsort.length; omega
          have hw1_bd : (BitVec.signExtend 64 (1 : BitVec 32) * 4#64).toNat / 4 <
              (wsort.set ((BitVec.signExtend 64 (0 : BitVec 32) * 4#64).toNat / 4)
                (root_lit >>> 1)).length := by
            show 1 < _; rw [List.length_set]; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              obtain ⟨idx0, hi0, hi0_eq, hrv_root, hi0_lvl, hrsn_ne0⟩ :=
                dfs_init_entry htr hpre.lit_lt hpre.lit_false hpre.lvl_lt hrsn_bd hrsn_some
              let d0 : DfsScratch :=
                { DfsScratch.ofHdr h mrk wsort mclr with
                  wsort := (wsort.set (BitVec.signExtend 64 (0 : BitVec 32)).toNat
                    (root_lit >>> 1)).set (BitVec.signExtend 64 (1 : BitVec 32)).toNat 0#32 }
              let maxSteps := dfsMinLitMaxSteps h
              let BrkPost := DfsMinBrkPost hp h mrk mclr wsort lvl rsns sstk ar trl keepSet
                root_lit idx0 R
              let LpInv := DfsMinLpInv hp h mrk mclr wsort lvl rsns sstk ar trl keepSet idx0 R
              refine wp_loop_break_group (brkTs := [i64, i64, .bool, i64])
                (lpTs := [i64, i64, i64]) BrkPost LpInv ?_ ?_ ?_
              · rintro B ⟨sp_b, cd_b, ok_b, steps_b, ⟨⟩⟩ m_b hB
                rw [Blocks.get_here]
                exact dfs_brk_wp hMm hb htr hi0 hi0_eq hrv_root hpre.lvl_lt hpre.no_bit8
                  hQ hm_post_false hB
              · rintro B L n ⟨sp, cd, steps, ⟨⟩⟩ m' hB hL
                  ⟨hsp_lt, hcd_lt, hsteps_le, rfl, d, idxs, hsi, hm', hstk⟩
                rw [Blocks.get_here]
                dsimp only [DfsMem, DfsScratch.hdr, minDfsHdrUpd] at hm'
                have hsp_idxs : sp.toNat < idxs.length := by rw [hstk.len]; omega
                have hstk_ev :
                    ((sp <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)) *
                      4#64).toNat / 4 < d.wsort.length := by
                  rw [BitVec.toNat_mul, m8_bv64_shl1_toNat (by omega), hsi.wsort_len]
                  have := hb.wsort_len; simp only [show (4#64 : BitVec 64).toNat = 4 from rfl]
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hidx_ev :
                    ((sp <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)) *
                      4#64).toNat / 4 = 2 * sp.toNat := by
                  rw [BitVec.toNat_mul, m8_bv64_shl1_toNat (by omega)]
                  simp only [show (4#64 : BitVec 64).toNat = 4 from rfl]
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hstk_od :
                    (((sp <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) + 1) *
                      4#64).toNat / 4) < d.wsort.length := by
                  rw [BitVec.toNat_mul, m8_bv64_shl1_add1_toNat (by omega), hsi.wsort_len]
                  have := hb.wsort_len; simp only [show (4#64 : BitVec 64).toNat = 4 from rfl]
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hidx_od :
                    (((sp <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) + 1) *
                      4#64).toNat / 4) = 2 * sp.toNat + 1 := by
                  rw [BitVec.toNat_mul, m8_bv64_shl1_add1_toNat (by omega)]
                  simp only [show (4#64 : BitVec 64).toNat = 4 from rfl]
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exfalso
                      have hslot := (hstk.slot sp.toNat hsp_idxs).1
                      rw [List.getElem?_eq_getElem
                        (by rw [hsi.wsort_len]; have := hb.wsort_len; omega),
                        Option.getD_some] at hslot
                      have hlt1 := htr.trail_lits_lt _ (hstk.bd sp.toNat hsp_idxs)
                      have hv_c : (d.wsort[(sp <<< 1).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                          have := hstk_ev; bv_omega)).toNat =
                          (trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2 := by
                        have hidx1 : (sp <<< 1).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                            2 * sp.toNat := by bv_omega
                        have hcongr : d.wsort[(sp <<< 1).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                            have := hstk_ev; bv_omega) =
                            d.wsort[2 * sp.toNat]'(by rw [← hidx_ev]; exact hstk_ev) := by congr 1
                        rw [hcongr, hslot]
                      have hge : h.cur_vars.toNat ≤
                          (d.wsort[(sp <<< 1).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                            have := hstk_ev; bv_omega)).toNat % 2 ^ 64 := by assumption
                      rw [hv_c, Nat.mod_eq_of_lt (by omega)] at hge
                      omega
                  · ftactic =>
                      have hms_eq :=
                        dfsMinLit_maxSteps_toNat hb.alen_lt hb.cv_le (by have := hb.mv_lt; omega)
                      have hlt_st : steps.toNat < maxSteps := by
                        dsimp only [maxSteps]; rw [← hms_eq]
                        have hst : steps.toNat <
                            ((h.arena_len.toNat + h.cur_vars.toNat) % 2 ^ 64 *
                              (4#64 : BitVec 64).toNat + (64#64 : BitVec 64).toNat) % 2 ^ 64 := by
                          assumption
                        bv_omega
                      have hsteps1 : (steps + 1).toNat = steps.toNat + 1 := by
                        dsimp only [maxSteps, dfsMinLitMaxSteps] at hlt_st; bv_omega
                      have hdec_n : maxSteps - (steps + 1).toNat < maxSteps - steps.toNat := by
                        omega
                      let v := d.wsort[((sp <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat %
                        64)) * 4#64).toNat / 4]'hstk_ev
                      let pword := d.wsort[((sp <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat %
                        64) + 1) * 4#64).toNat / 4]'hstk_od
                      let pos := pword &&& 0x7FFFFFFF#32
                      have hv_nat : v.toNat =
                          (trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2 := by
                        have hslot := (hstk.slot sp.toNat hsp_idxs).1
                        rw [List.getElem?_eq_getElem
                          (by rw [hsi.wsort_len]; have := hb.wsort_len; omega),
                          Option.getD_some] at hslot
                        dsimp only [v]; simp only [hidx_ev]; exact hslot
                      have hv_lt : v.toNat < h.cur_vars.toNat := by
                        rw [hv_nat]; have := htr.trail_lits_lt _ (hstk.bd sp.toNat hsp_idxs); omega
                      have hpos_nat : pos.toNat =
                          (d.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat := by
                        dsimp only [pos, pword]; simp only [hidx_od]
                        rw [List.getElem?_eq_getElem
                          (by rw [hsi.wsort_len]; have := hb.wsort_len; omega),
                          Option.getD_some]
                      have hrsn_bd_sp :
                          (trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2 < rsns.length := by
                        have := hb.rsns_len
                        have := htr.trail_lits_lt _ (hstk.bd sp.toNat hsp_idxs)
                        omega
                      have hidx_hc_eq :
                          (d.wsort[(sp <<< 1).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                            have h1 : (sp <<< 1).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                ((sp <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)) *
                                  4#64).toNat / 4 := by
                              rw [BitVec.toNat_mul]; rfl
                            rwa [h1])).toNat =
                            (trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2 := by
                        rw [← hv_nat]; dsimp only [v]; congr 1
                      have hrsn_hc_bd :
                          (d.wsort[(sp <<< 1).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                            have h1 : (sp <<< 1).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                ((sp <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)) *
                                  4#64).toNat / 4 := by
                              rw [BitVec.toNat_mul]; rfl
                            rwa [h1])).toNat < rsns.length := by
                        rw [hidx_hc_eq]; exact hrsn_bd_sp
                      let rsn_hc :=
                        rsns[(d.wsort[(sp <<< 1).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                          have h1 : (sp <<< 1).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                              ((sp <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)) *
                                4#64).toNat / 4 := by
                            rw [BitVec.toNat_mul]; rfl
                          rwa [h1])).toNat]'hrsn_hc_bd
                      have hrsn_hc_eq : rsn_hc = rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
                          0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
                        dsimp only [rsn_hc]
                        rw [List.getElem?_eq_getElem hrsn_bd_sp, Option.getD_some]
                        congr 1
                      have hrsn_goal_bd :
                          (d.wsort[(sp <<< 1 * 4#64).toNat / 4]'hstk_ev).toNat <
                            rsns.length := by
                        have h1 : (d.wsort[(sp <<< 1 * 4#64).toNat / 4]'hstk_ev).toNat =
                            v.toNat := rfl
                        rw [h1, hv_nat]; exact hrsn_bd_sp
                      let rsn_g :=
                        rsns[(d.wsort[(sp <<< 1 * 4#64).toNat / 4]'hstk_ev).toNat]'hrsn_goal_bd
                      have hrsn_g_hc : rsn_g = rsn_hc := by
                        dsimp only [rsn_g, rsn_hc]; congr 1
                      have hrsn_eq : rsn_g = rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
                          0#32).toNat / 2]?.getD 0xFFFFFFFF#32 :=
                        hrsn_g_hc.trans hrsn_hc_eq
                      have hcov_sp := (hstk.cov rfl sp.toNat hsp_idxs).2
                      have hilen := hstk.len
                      simp only [show sp.toNat + 1 = idxs.length by omega, ↓reduceIte,
                        ← hpos_nat] at hcov_sp
                      sym =>
                        fstep
                        fstep
                        fstep
                        fstep
                        fstep
                        fstep
                        · ftactic =>
                            have hbin' : (rsn_g &&& 0x80000000#32) ≠ 0#32 := by
                              rw [hrsn_g_hc]
                              intro heq
                              have hnz : (rsn_hc &&& 2147483648#32) ≠ 0#32 := by assumption
                              exact hnz heq
                            exact dfs_bin_wp hMm hb htr hrv_root hi0_lvl hpre.no_bit8 hB hL
                              hsp_lt hcd_lt hlt_st hsteps1 hdec_n hsp_idxs hsi hstk hv_nat
                              hv_lt hpos_nat rfl hrsn_eq hcov_sp hbin' hm'
                        · ftactic =>
                            have hbin_f : ¬(rsn_g &&& 0x80000000#32) ≠ 0#32 := by
                              rw [hrsn_g_hc]
                              have hz : (rsn_hc &&& 2147483648#32) = 0#32 := by assumption
                              intro hne; exact hne hz
                            exact dfs_big_wp hMm hb htr hrv_root hi0_lvl hpre.no_bit8 hB hL
                              hsp_lt hcd_lt hlt_st hsteps1 hdec_n hsp_idxs hsi hstk hv_nat
                              hv_lt hpos_nat rfl hrsn_eq hcov_sp hbin_f hm'
                  · ftactic =>
                      exact ⟨d, hsi, hm', hsp_lt, idxs,
                        ⟨hstk.len, hstk.idx0_eq, hstk.bd, hstk.dec, hstk.lvl_le_root,
                          fun j hj => hstk.slot j hj, fun hc => by cases hc⟩⟩
              · intro B L hB hL
                sym =>
                  fsteps
                  ftactic =>
                    refine hL maxSteps (0#64, 0#64, 0#64, ()) _
                      (dfs_init_lp_entry hb htr hsi_init hmd_pos hcv_pos hi0 hrv_root hi0_lvl
                        hrsn_ne0 ?_)
                    dsimp only [DfsMem, DfsScratch.hdr, minDfsHdrUpd, d0, DfsScratch.ofHdr]
                    rw [show (BitVec.signExtend 64 (0 : BitVec 32)).toNat = 0 / 4 from rfl,
                      show (BitVec.signExtend 64 (1 : BitVec 32)).toNat = 4 / 4 from rfl]
                    framecalc
        · rintro Jinit hJinit
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hrl_ss :
                    ((lvl[((root_lit >>> 1).setWidth 64 * 4#64).toNat / 4]'hrl_lvl_bd).setWidth 64 *
                      4#64).toNat / 4 < sstk.length := by
                  have h_eq : lvl[((root_lit >>> 1).setWidth 64 * 4#64).toNat / 4]?.getD 0#32 =
                      lvl[root_lit.toNat / 2]?.getD 0#32 := by
                    have hi : ((root_lit >>> 1).setWidth 64 * 4#64).toNat / 4 =
                        root_lit.toNat / 2 := by
                      have := hpre.lit_lt; rw [← bv32_lshr_1] at *; bv_omega
                    rw [hi]
                  rw [List.getElem?_eq_getElem hrl_lvl_bd, Option.getD_some] at h_eq
                  have hlt_cv : (lvl[root_lit.toNat / 2]?.getD 0#32).toNat < h.cur_vars.toNat := by
                    have := hpre.lvl_lt; have := htr.cur_level_le; have := hb.trl_end_le; omega
                  have := hb.sstk_len
                  bv_omega
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hm_post_false (DfsScratch.ofHdr h mrk wsort mclr) m hsi_init hm
                  · ftactic => exact rfl
            · ftactic => exact rfl
            · ftactic => exact rfl
            · ftactic => exact rfl
            · ftactic => exact rfl

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
