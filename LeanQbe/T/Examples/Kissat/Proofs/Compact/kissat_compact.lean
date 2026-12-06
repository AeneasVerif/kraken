/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.CompactWitness
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Canonical FrameCalc WP Proof for `kissat_compact` (`Proofs.Compact.kissat_compact`)

Verifies `Src.Compact.kissat_compact_body` against both framed `compactSpecWith F` (using
`CompactCallees Γ F`) and small-footprint `compactSpec` (`set_option framecalc.check true`,
`0` `FullMem`, `0` `Proof.*`, `0` `@[expose]` theorems).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Framed Top-Level Contract & Post-Compaction Phase Helpers -/

/-- Framed M6 + `ArrSet` (`28` arrays + `swpSchedRegion`) contract for `kissat_compact(h)`. -/
@[expose] public def compactSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ CompactHdrBounds h ∧
      ArrLensOk h compactArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FrameDecOk h vs.frame_dec ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h compactArrs vs ⋆
        swpSchedRegion h ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        CompactHdrFrame h h' → CompactHdrBounds h' →
        ArrLensOk h' compactArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FrameDecOk h' vs'.frame_dec →
        h'.dense_mode = 0#64 →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.cur_vars.toNat ≤ h.cur_vars.toNat →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
          (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆
          swpSchedRegion h' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

private theorem compactHdrBounds_set_oom {h : FullHdr} {oom : BitVec 64}
    (hb : CompactHdrBounds h) : CompactHdrBounds (h.set_oom oom) :=
  ⟨⟨hb.dense.max_vars_lt, hb.dense.arena_cap_lt, hb.dense.wcap_lt,
    hb.dense.cur_vars_le, hb.dense.arena_len_le, hb.dense.wlen_le,
    hb.dense.trail_end_le, hb.dense.propagated_le⟩,
   hb.extend_cap_lt, hb.extend_len_le, hb.delayed_cap_lt⟩

private theorem compactHdrBounds_set_inconsistent {h : FullHdr} {inc : BitVec 64}
    (hb : CompactHdrBounds h) : CompactHdrBounds (h.set_inconsistent inc) :=
  ⟨⟨hb.dense.max_vars_lt, hb.dense.arena_cap_lt, hb.dense.wcap_lt,
    hb.dense.cur_vars_le, hb.dense.arena_len_le, hb.dense.wlen_le,
    hb.dense.trail_end_le, hb.dense.propagated_le⟩,
   hb.extend_cap_lt, hb.extend_len_le, hb.delayed_cap_lt⟩

private theorem compactUnmapBinSliceOk_relocate {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk wstk' : List (BitVec 32)} {nlit p p' rem : Nat}
    (hs : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : CompactUnmapBinSliceOk ncv inv F_cur wstk nlit p rem) :
    CompactUnmapBinSliceOk ncv inv F_cur wstk' nlit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hw hm hn hlt hent _ ih =>
    refine .bin ?_ hm hn hlt hent (ih (p' := p' + 1) fun k hk => ?_)
    · simpa only [Nat.add_zero] using (hs 0 (Nat.zero_lt_succ rem)).trans hw
    · simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hs (k + 1) (Nat.succ_lt_succ hk)

private theorem coreWitnessInv_of_work_ext {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {ws1 ws2 ext : List (BitVec 32)}
    (hcv : h'.cur_vars = h.cur_vars := by rfl)
    (hal : h'.arena_len = h.arena_len := by rfl)
    (hwl : h'.wlen = h.wlen := by rfl)
    (hdm : h'.dense_mode = h.dense_mode := by rfl)
    (hcl : h'.cur_level = h.cur_level := by rfl)
    (hte : h'.trail_end = h.trail_end := by rfl)
    (hinc : h'.inconsistent = h.inconsistent := by rfl) :
    CoreWitnessInv F0 F_cur h' { vs with work_stk1 := ws1, work_stk2 := ws2, extend_stk := ext } :=
  ⟨hcv ▸ hw.ext_sound, fun hi => hw.inconsistent_sound (hinc ▸ hi),
   hcv ▸ hal ▸ hw.arena, hcv ▸ hal ▸ hwl ▸ hdm ▸ hw.watches,
   hcl ▸ hte ▸ hw.cur_level_le, hte ▸ hcv ▸ hw.trail_lits_lt,
   hte ▸ hw.trail_vars_nodup, hcv ▸ hw.vals_domain,
   hcv ▸ hw.vals_neg_iff, hte ▸ hw.trail_vals_true,
   hcv ▸ hte ▸ hw.vals_pos_on_trail, hcv ▸ hcl ▸ hw.vals_lvl_le,
   hte ▸ hw.dec_earliest, hcl ▸ hte ▸ hw.levels_inhabited,
   hcv ▸ hw.vals_level0_sound, hte ▸ hw.trail_pos_inv,
   hcv ▸ hw.vals_level0_rsn_none,
   hcl ▸ hte ▸ hw.frame_trail_lt, hcl ▸ hw.frame_trail_mono,
   hcl ▸ hw.frame_trail_before_lt, hte ▸ hcv ▸ hal ▸ hw.reason_inv,
   hte ▸ hw.reason_lit_mem, hal ▸ hw.srch_ok⟩

private theorem compactUnmapBinSliceOk_no_large {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk : List (BitVec 32)} {nlit : Nat} :
    ∀ {p rem : Nat}, CompactUnmapBinSliceOk ncv inv F_cur wstk nlit p rem →
      ∀ j < rem, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
  | _, 0, .empty, j, hj => nomatch hj
  | p, _ + 1, .bin hp hmsb _ _ _ _, 0, _ => by
      simp only [Nat.add_zero, hp, Option.getD_some]; exact hmsb
  | p, _ + 1, .bin _ _ _ _ _ htail, j + 1, hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        compactUnmapBinSliceOk_no_large htail j (Nat.lt_of_succ_lt_succ hj)

private theorem denseWatchLargeOk_of_unmapBins {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {old_cv : Nat} {h : FullHdr} {vs : ArrVals}
    (hbin : CompactUnmapBinsOk ncv inv F_cur old_cv h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hcv : h.cur_vars.toNat = ncv) : DenseWatchLargeOk h vs :=
  Proofs.Dense.denseWatchLargeOk_of_no_large fun _ l hl =>
    Proofs.Dense.arenaWatchLargePairs_eq_nil_of_bin
      (compactUnmapBinSliceOk_no_large (hbin.slices l (hcv ▸ hl)))

private theorem compact_post_arena {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hrw : Γ.Has "kissat_rewatch_arena" (compactRewatchSpecWith F))
    {hp : BitVec 64} {h h9 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs2 vs9 : ArrVals} {R : Mem 64 → Prop}
    {old_cv ncv ast : BitVec 64} {m9 : Mem 64}
    (hmx_lt : h9.max_vars.toNat < 2 * dimacsBound)
    (hac_lt : h9.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h9.wcap.toNat < 2 * dimacsBound)
    (hext_cap : h9.extend_cap.toNat < dimacsBound)
    (hdel_cap : h9.delayed_cap.toNat < dimacsBound)
    (hcv_le_m : h9.cur_vars.toNat ≤ h9.max_vars.toNat)
    (hal_le_c : h9.arena_len.toNat ≤ h9.arena_cap.toNat)
    (hwl_le_c : h9.wlen.toNat ≤ h9.wcap.toNat)
    (hte_eq0 : h9.trail_end = 0#64) (hpr_eq0 : h9.propagated = 0#64)
    (hcl_eq0 : h9.cur_level = 0#64) (hinc_eq0 : h9.inconsistent = 0#64)
    (hdm_eq0 : h9.dense_mode = 0#64)
    (hcv_eq : h9.cur_vars = ncv) (hncv_le_old : ncv.toNat ≤ old_cv.toNat)
    (hncv_le_h : ncv.toNat ≤ h.cur_vars.toNat)
    (hcl_le_h : h9.cur_level.toNat ≤ h.cur_level.toNat)
    (hfu_le : h9.fuel.toNat ≤ h.fuel.toNat)
    (hel_le : h9.extend_len.toNat ≤ h9.extend_cap.toNat)
    (hw2a : M6ExtW2aRel ext ext1) (hm6g : M6Geom hp ext1)
    (hfr9 : CompactHdrFrame h h9)
    (hlen9 : ArrLensOk h9 compactArrs vs9)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hast_2 : ast = 2#64 → F0.Unsat)
    (hbin9 : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur old_cv.toNat h9.wlen.toNat
      vs9.watch_vec vs9.watch_stk)
    (har9 : CompactArenaOk ncv.toNat vs2.work_stk2 F_cur h9.arena_len.toNat vs9.arena)
    (hll9 : LastLearnedWf h9.arena_len.toNat vs9.arena vs9.last_learned)
    (hfd9 : FrameDecOk h9 vs9.frame_dec)
    (hft0 : (vs9.frame_trail[0]?.getD 0#32).toNat = 0)
    (hgu9 : (vs9.glue_used[23]?.getD 0#32).toNat ≤ h9.max_vars.toNat + 1)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0#8 ∨ vs9.values[l]?.getD 0#8 = 1#8 ∨
      vs9.values[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0xFF#8 ↔ vs9.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hlvl0_9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0)
    (hrsn0_9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → vs9.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit vs2.work_stk2 l]))
    (hm9 : (Eq (h9.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ ArrSet h9 compactArrs vs9 ⋆
      swpSchedRegion h9 ⋆ F hp h9 ⋆ R) m9)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' →
      CompactHdrFrame h h' → CompactHdrBounds h' → ArrLensOk h' compactArrs vs' →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FrameDecOk h' vs'.frame_dec → h'.dense_mode = 0#64 →
      h'.cur_level.toNat ≤ h.cur_level.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      h'.cur_vars.toNat ≤ h.cur_vars.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
        (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆
        swpSchedRegion h' ⋆ F hp h' ⋆ R) m' →
      Q (r, ()) m') :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var ast, Arg.imm 2, ())⟩ fun p_17 =>
       Expr.jnz (Arg.var p_17.fst)
       (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 1024, ())⟩ fun p =>
        Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 20, ())))
       (Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          (Arg.var ast, Arg.imm 3, ())⟩ fun p_18 =>
        Expr.jnz (Arg.var p_18.fst)
        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())))
        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 48, ())⟩ fun p_19 =>
         Expr.load i64 (Arg.var p_19.fst) fun ld =>
         Expr.call (as := [i64, i64]) (bs := [.bool]) "kissat_rewatch_arena"
           (Arg.var hp, Arg.var ld, ()) fun p_20 =>
         Expr.jnz (Arg.var p_20.fst)
         (Expr.ret (Arg.imm 1, ()))
         (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())))))) m9 := by
  have hb9 : CompactHdrBounds h9 :=
    ⟨⟨hmx_lt, hac_lt, hwc_lt, hcv_le_m, hal_le_c, hwl_le_c,
      by rw [hte_eq0]; exact Nat.zero_le _, by rw [hpr_eq0, hte_eq0]; exact Nat.le_refl _⟩,
     hext_cap, hel_le, hdel_cap⟩
  have hcv_nat : h9.cur_vars.toNat = ncv.toNat := by rw [hcv_eq]
  have hnd9 : ArenaVarsNodup h9.arena_len.toNat vs9.arena := fun r hr _ => har9.nodup r hr
  have hfr_step : ∀ {h' : FullHdr}, h9.CfgEq h' →
      h'.tmp_len = h9.tmp_len → h'.min_clr_len = h9.min_clr_len →
      h'.delayed_len = h9.delayed_len → h'.d.cur = h9.d.cur → h'.d.val = h9.d.val →
      CompactHdrFrame h h' := fun {h'} hcfg htl hmc hdl hdc hdv =>
    ⟨hfr9.compat.trans (CompactCfgCompat.of_cfgEq hcfg), htl.trans hfr9.tmp_len,
     hmc.trans hfr9.min_clr_len, hdl.trans hfr9.delayed_len, hdc.trans hfr9.d_cur,
     hdv.trans hfr9.d_val⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hast2 : ast = 2#64 := hc
        rename_i m10 hm10
        let h10 := h9.set_inconsistent 1#64
        have hfr10 := hfr_step (h' := h10) rfl rfl rfl rfl rfl rfl
        have hlen10 : ArrLensOk h10 compactArrs vs9 := by
          intro a ha
          rw [(CompactCfgCompat.of_cfgEq (show h9.CfgEq h10 from rfl)).expectedArrLen_eq a]
          exact hlen9 a ha
        have hw10 := coreWitnessInv_compact_unsat (hast_2 hast2) (h := h10) hbin9 har9 hcv_nat
          hncv_le_old hdm_eq0 hte_eq0 hcl_eq0 hft0 hdom9 hneg9 hlvl0_9 hrsn0_9
        have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h10 compactArrs vs9 ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10 := by
          rw [ArrSet.congr_hdr (show h10.CfgEq h9 from rfl)]
          have hsw : (F hp h9 ⋆ (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h9 compactArrs vs9 ⋆ swpSchedRegion h10 ⋆ R)) m10 := sep_cast hm10 (by ac_rfl)
          exact sep_cast (sep_mono (fun y hy => hF hp h9 h10 y
            (CompactFrameRel.of_set_inconsistent h9 1#64) hy) hsw) (by ac_rfl)
        exact hQ 20#64 h10 ext1 vs9 m10 hm6g hw2a hfr10
          (compactHdrBounds_set_inconsistent hb9) hlen10 ⟨[[]], hw10⟩
          (denseWatchLargeOk_of_unmapBins hbin9 hcv_nat)
          hnd9 hll9 hfd9 hdm_eq0 hcl_le_h (Or.inr (Or.inr rfl))
          (by rw [show h10.cur_vars = ncv from hcv_eq]; exact hncv_le_h)
          hfu_le (fun _ => hast_2 hast2) (fun _ => hgu9) hm10'
    · ftactic =>
        rename_i m10 hm10
        let h10 := h9.set_oom 1#64
        have hfr10 := hfr_step (h' := h10) rfl rfl rfl rfl rfl rfl
        have hlen10 : ArrLensOk h10 compactArrs vs9 := by
          intro a ha
          rw [(CompactCfgCompat.of_cfgEq (show h9.CfgEq h10 from rfl)).expectedArrLen_eq a]
          exact hlen9 a ha
        have hw10 := coreWitnessInv_compact_build hext_u (h := h10) hbin9 har9 hcv_nat
          hncv_le_old hinc_eq0 hdm_eq0 hte_eq0 hcl_eq0 hft0 hdom9 hneg9 hlvl0_9 hrsn0_9 hsound9
        have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h10 compactArrs vs9 ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10 := by
          rw [ArrSet.congr_hdr (show h10.CfgEq h9 from rfl)]
          have hsw : (F hp h9 ⋆ (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h9 compactArrs vs9 ⋆ swpSchedRegion h10 ⋆ R)) m10 := sep_cast hm10 (by ac_rfl)
          exact sep_cast (sep_mono (fun y hy => hF hp h9 h10 y
            (CompactFrameRel.of_set_oom h9 1#64) hy) hsw) (by ac_rfl)
        exact hQ 0#64 h10 ext1 vs9 m10 hm6g hw2a hfr10 (compactHdrBounds_set_oom hb9) hlen10
          ⟨stateClausesCore h10 vs9, hw10⟩
          (denseWatchLargeOk_of_unmapBins hbin9 hcv_nat)
          hnd9 hll9 hfd9 hdm_eq0 hcl_le_h (Or.inl rfl)
          (by rw [show h10.cur_vars = ncv from hcv_eq]; exact hncv_le_h)
          hfu_le (fun h20 => by cases h20) (fun _ => hgu9) hm10'
    · ftactic =>
        have hw9 := coreWitnessInv_compact_build hext_u hbin9 har9 hcv_nat hncv_le_old
          hinc_eq0 hdm_eq0 hte_eq0 hcl_eq0 hft0 hdom9 hneg9 hlvl0_9 hrsn0_9 hsound9
        have hm9_rw : (Eq (h9.At hp) ⋆ ArrSet h9 compactArrs vs9 ⋆ F hp h9 ⋆
            (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h9 ⋆ R)) m9 :=
          sep_cast hm9 (by ac_rfl)
        refine wp_call_of_spec _ _ (hrw _ _ _ X ?_)
        have hwb9 : Watch.WatchArenaBounds h9 :=
          ⟨⟨hmx_lt, hwc_lt, hcv_le_m, hwl_le_c⟩, hac_lt, hal_le_c⟩
        refine ⟨h9, stateClausesCore h9 vs9, vs9,
          array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h9 ⋆ R,
          hwb9, hlen9, rfl, hdm_eq0, hnd9,
          fun r hr => by
            have hwf := har9.refs_wf r hr
            have h2 := har9.srch_2 r hr
            unfold arenaClauseSize at hwf; omega,
          denseWatchLargeOk_of_unmapBins hbin9 hcv_nat,
          fun l hl => Proofs.Dense.arenaWatchLargePairs_eq_nil_of_bin
            (compactUnmapBinSliceOk_no_large (hbin9.slices l (hcv_nat ▸ hl))),
          hw9.arena,
          (by have hw := hw9.watches
              simp only [ModeWatchesInv, hdm_eq0, ↓reduceIte] at hw; exact hw),
          fun r hr =>
            ⟨by unfold arenaClauseGarb; simp [har9.no_garb r hr], har9.no_shrk r hr⟩,
          hm9_rw, ?_⟩
        · intro ok arena10 wvec10 wstk10 ws10 wlen10 wu10 oom10 m10 h10 vs10
            hwb10 hlen10 har10 hwat10 hperm10 _hhdr10 hsrch10 hdwl10 _hoom0 _hoom1 hm10
          have hcfg10 : h9.CfgEq h10 := by
            dsimp only [h10, Spec.Collect.collectRewatchHdr]; cases h9; rfl
          have hfr10 := hfr_step (h' := h10) hcfg10 rfl rfl rfl rfl rfl
          have hnd10 : ArenaVarsNodup h10.arena_len.toNat vs10.arena := fun r hr _ => by
            rw [show h10.arena_len.toNat = h9.arena_len.toNat from rfl] at hr
            have hr0 := hperm10.1 ▸ hr
            have hng9 : arenaClauseGarb vs9.arena r = false := by
              unfold arenaClauseGarb; simp [har9.no_garb r hr0]
            exact ((hperm10.2 r hr0).2.2.map _).nodup_iff.mpr (hnd9 r hr0 hng9)
          have hll10 : LastLearnedWf h10.arena_len.toNat vs10.arena vs10.last_learned := by
            intro i hi
            rcases hll9 i hi with hz | hmem
            · exact Or.inl hz
            · right
              change (vs9.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈
                arenaClauseRefs vs10.arena h10.arena_len.toNat
              rw [show h10.arena_len.toNat = h9.arena_len.toNat from rfl, hperm10.1]; exact hmem
          have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h10 compactArrs vs10 ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10 :=
            sep_cast hm10 (by ac_rfl)
          have hb10 : CompactHdrBounds h10 :=
            ⟨⟨hwb10.hdr.max_vars_lt, hwb10.arena_cap_lt, hwb10.hdr.wcap_lt,
              hwb10.hdr.cur_vars_le, hwb10.arena_len_le, hwb10.hdr.wlen_le,
              by rw [show h10.trail_end = 0#64 from hte_eq0]; exact Nat.zero_le _,
              by rw [show h10.propagated = 0#64 from hpr_eq0,
                     show h10.trail_end = 0#64 from hte_eq0]; exact Nat.le_refl _⟩,
             hext_cap, hel_le, hdel_cap⟩
          have hwat10' : ModeWatchesInv (stateClausesCore h9 vs9) h10.cur_vars.toNat
              h10.arena_len.toNat h10.wlen.toNat h10.dense_mode vs10.arena
              vs10.watch_vec vs10.watch_stk := by
            have hdm10 : h10.dense_mode = 0#64 := hdm_eq0
            simp only [ModeWatchesInv, hdm10, ↓reduceIte]; exact hwat10
          have hw10 : CoreWitnessInv F0 (stateClausesCore h9 vs9) h10 vs10 :=
            { hw9 with
              arena := har10,
              watches := hwat10',
              reason_inv := fun _ hi => by
                have : h10.trail_end.toNat = 0 := by
                  rw [show h10.trail_end = 0#64 from hte_eq0]; rfl
                omega,
              reason_lit_mem := fun _ hi => by
                have : h10.trail_end.toNat = 0 := by
                  rw [show h10.trail_end = 0#64 from hte_eq0]; rfl
                omega,
              srch_ok := hsrch10 }
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hQ 1#64 h10 ext1 vs10 m10 hm6g hw2a hfr10 hb10 hlen10
                  ⟨stateClausesCore h9 vs9, hw10⟩ hdwl10 hnd10 hll10 hfd9 hdm_eq0 hcl_le_h
                  (Or.inr (Or.inl rfl))
                  (by rw [show h10.cur_vars = ncv from hcv_eq]; exact hncv_le_h)
                  hfu_le (fun h20 => by cases h20) (fun _ => hgu9) hm10'
            · ftactic =>
                rename_i m11 hm11
                let h11 := h10.set_oom 1#64
                have hfr11 := hfr_step (h' := h11) hcfg10 rfl rfl rfl rfl rfl
                have hlen11 : ArrLensOk h11 compactArrs vs10 := by
                  intro a ha
                  rw [(CompactCfgCompat.of_cfgEq (show h10.CfgEq h11 from rfl)).expectedArrLen_eq a]
                  exact hlen10 a ha
                have hwat11 : ModeWatchesInv (stateClausesCore h9 vs9) h11.cur_vars.toNat
                    h11.arena_len.toNat h11.wlen.toNat h11.dense_mode vs10.arena
                    vs10.watch_vec vs10.watch_stk := hw10.watches
                have hw11 : CoreWitnessInv F0 (stateClausesCore h9 vs9) h11 vs10 :=
                  { hw10 with watches := hwat11 }
                have hm11' : (Eq (h11.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                    ArrSet h11 compactArrs vs10 ⋆ swpSchedRegion h11 ⋆ F hp h11 ⋆ R) m11 := by
                  rw [ArrSet.congr_hdr (show h11.CfgEq h10 from rfl)]
                  have hsw : (F hp h10 ⋆ (Eq (h11.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                      ArrSet h10 compactArrs vs10 ⋆ swpSchedRegion h11 ⋆ R)) m11 :=
                    sep_cast hm11 (by ac_rfl)
                  exact sep_cast (sep_mono (fun y hy => hF hp h10 h11 y
                    (CompactFrameRel.of_set_oom h10 1#64) hy) hsw) (by ac_rfl)
                exact hQ 0#64 h11 ext1 vs10 m11 hm6g hw2a hfr11 (compactHdrBounds_set_oom hb10)
                  hlen11 ⟨stateClausesCore h9 vs9, hw11⟩
                  (Proofs.Dense.denseWatchLargeOk_set_oom hdwl10)
                  hnd10 hll10 hfd9 hdm_eq0 hcl_le_h (Or.inl rfl)
                  (by rw [show h11.cur_vars = ncv from hcv_eq]; exact hncv_le_h)
                  hfu_le (fun h20 => by cases h20) (fun _ => hgu9) hm11'

private theorem compact_post_vars_phase {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hcal : CompactCallees Γ F)
    {hp : BitVec 64} {h h1 h7 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs2 vs6 vs7 : ArrVals} {R : Mem 64 → Prop}
    {ncv ast al6 wl6 : BitVec 64} {m7 : Mem 64}
    (hmx_lt : h7.max_vars.toNat < 2 * dimacsBound)
    (hac_lt : h7.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h7.wcap.toNat < 2 * dimacsBound)
    (hext_cap : h7.extend_cap.toNat < dimacsBound)
    (hdel_cap : h7.delayed_cap.toNat < dimacsBound)
    (hncv_max : ncv.toNat ≤ h7.max_vars.toNat)
    (hal_le : al6.toNat ≤ h7.arena_cap.toNat)
    (hwl_le : wl6.toNat ≤ h7.wcap.toNat)
    (h7_cv : h7.cur_vars = ncv) (h7_al : h7.arena_len = al6) (h7_wl : h7.wlen = wl6)
    (hte7 : h7.trail_end = 0#64) (hpr7 : h7.propagated = 0#64) (hcl7 : h7.cur_level = 0#64)
    (hinc7 : h7.inconsistent = 0#64) (hdm7 : h7.dense_mode = h1.dense_mode)
    (hfu7 : h7.fuel.toNat ≤ h.fuel.toNat) (hel7 : h7.extend_len.toNat ≤ h7.extend_cap.toNat)
    (hdm1 : h1.dense_mode = 0#64)
    (hncv_le : ncv.toNat ≤ h1.cur_vars.toNat)
    (hncv_h : ncv.toNat ≤ h.cur_vars.toNat)
    (hcl_le_h : h7.cur_level.toNat ≤ h.cur_level.toNat)
    (hw2a_1 : M6ExtW2aRel ext ext1) (hm6_1 : M6Geom hp ext1)
    (hfr7 : CompactHdrFrame h h7)
    (hlen7 : ArrLensOk h7 compactArrs vs7)
    (hext_u : ExtUnsatSound F0 h1.cur_vars.toNat F_cur)
    (hpost6_u : ast = 2#64 → F0.Unsat)
    (hpost6_bin : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur
      h1.cur_vars.toNat wl6.toNat vs6.watch_vec vs6.watch_stk)
    (hpost6_ar : CompactArenaOk ncv.toNat vs2.work_stk2 F_cur al6.toNat vs6.arena)
    (hpost6_ll : LastLearnedWf al6.toNat vs6.arena vs6.last_learned)
    (hwv7 : vs7.watch_vec = vs6.watch_vec) (hws7 : vs7.watch_stk = vs6.watch_stk)
    (har7 : vs7.arena = vs6.arena) (hll7 : vs7.last_learned = vs6.last_learned)
    (hft7 : (vs7.frame_trail[0]?.getD 0#32).toNat = 0)
    (hgu7 : (vs7.glue_used[23]?.getD 0#32).toNat ≤ h7.max_vars.toNat + 1)
    (hdom7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 0#8 ∨ vs7.values[l]?.getD 0#8 = 1#8 ∨
      vs7.values[l]?.getD 0#8 = 0xFF#8)
    (hneg7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 0xFF#8 ↔ vs7.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hlvl0_7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat = 0)
    (hrsn0_7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → vs7.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit vs2.work_stk2 l]))
    (hm7 : (Eq (h7.At hp) ⋆ ArrSet h7 compactArrs vs7 ⋆ F hp h7 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R)) m7)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' →
      CompactHdrFrame h h' → CompactHdrBounds h' → ArrLensOk h' compactArrs vs' →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FrameDecOk h' vs'.frame_dec → h'.dense_mode = 0#64 →
      h'.cur_level.toNat ≤ h.cur_level.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      h'.cur_vars.toNat ≤ h.cur_vars.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
        (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆
        swpSchedRegion h' ⋆ F hp h' ⋆ R) m' →
      Q (r, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := []) "kissat_compact_queue"
         (Arg.var hp, Arg.var ncv, ()) fun _ =>
       Expr.call (as := [i64, i64]) (bs := []) "kissat_compact_heap"
         (Arg.var hp, Arg.var ncv, ()) fun _ =>
       Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var ast, Arg.imm 2, ())⟩ fun p_17 =>
       Expr.jnz (Arg.var p_17.fst)
        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 1024, ())⟩ fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 20, ())))
        (Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
           (Arg.var ast, Arg.imm 3, ())⟩ fun p_18 =>
         Expr.jnz (Arg.var p_18.fst)
         (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())))
         (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 48, ())⟩ fun p_19 =>
          Expr.load i64 (Arg.var p_19.fst) fun ld =>
          Expr.call (as := [i64, i64]) (bs := [.bool]) "kissat_rewatch_arena"
            (Arg.var hp, Arg.var ld, ()) fun p_20 =>
          Expr.jnz (Arg.var p_20.fst)
          (Expr.ret (Arg.imm 1, ()))
          (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
           Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))))))
      m7 := by
  have hq_ok7 : CompactQueueOk ncv vs7.q_stamp vs7.q_prev vs7.q_next vs7.wsort vs7.flags := by
    have hqs7 : vs7.q_stamp.length = h7.max_vars.toNat := hlen7 .q_stamp (by decide)
    have hqp7 : vs7.q_prev.length = h7.max_vars.toNat := hlen7 .q_prev (by decide)
    have hqn7 : vs7.q_next.length = h7.max_vars.toNat := hlen7 .q_next (by decide)
    have hws7' : vs7.wsort.length = 2 * h7.max_vars.toNat := hlen7 .wsort (by decide)
    have hfl7 : vs7.flags.length = h7.max_vars.toNat := hlen7 .flags (by decide)
    have hd7 := hmx_lt; unfold dimacsBound at hd7
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hncv_le_q : ncv.toNat ≤ h7.cur_vars.toNat := by rw [h7_cv]; exact Nat.le_refl _
  refine wp_call_of_spec _ _ (hcal.queue _ _ _ X ?_)
  refine ⟨h7, vs7, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R, hncv_le_q, hq_ok7, hlen7,
    hm7, fun qf8 ql8 qsi8 qss8 qcs8 qs8 qp8 qn8 ws8 m8 hqs8 hqp8 hqn8 hws8 hm8 => ?_⟩
  dsimp only [Arg.val] at hm8
  let h8 := compactQueueUpdHdr h7 qf8 ql8 qsi8 qss8 qcs8
  let vs8 : ArrVals :=
    { vs7 with q_stamp := qs8, q_prev := qp8, q_next := qn8, wsort := ws8 }
  have hlen8 : ArrLensOk h8 compactArrs vs8 := by
    intro a ha
    have hcmp78 : CompactCfgCompat h7 h8 := CompactCfgCompat.of_cfgEq rfl
    rw [hcmp78.expectedArrLen_eq a]
    cases a with
    | q_stamp => exact hqs8.trans (hlen7 .q_stamp (by decide))
    | q_prev => exact hqp8.trans (hlen7 .q_prev (by decide))
    | q_next => exact hqn8.trans (hlen7 .q_next (by decide))
    | wsort => exact hws8.trans (hlen7 .wsort (by decide))
    | _ => exact hlen7 _ ha
  have hhp_ok8 : CompactHeapOk h8 ncv vs8.score vs8.heap vs8.pos vs8.flags vs8.work_stk1 := by
    have hcv_le_m8 : h8.cur_vars.toNat ≤ h8.max_vars.toNat := by
      dsimp only [h8, compactQueueUpdHdr]; rw [h7_cv]; exact hncv_max
    have hsc8 : vs8.score.length = h8.max_vars.toNat := hlen8 .score (by decide)
    have hhp8 : vs8.heap.length = h8.max_vars.toNat := hlen8 .heap (by decide)
    have hps8 : vs8.pos.length = h8.max_vars.toNat := hlen8 .pos (by decide)
    have hfl8 : vs8.flags.length = h8.max_vars.toNat := hlen8 .flags (by decide)
    have hws1_8 : vs8.work_stk1.length = 2 * h8.max_vars.toNat := hlen8 .work_stk1 (by decide)
    exact ⟨hmx_lt, hcv_le_m8, hncv_max, hsc8, hhp8, hps8, hfl8, hws1_8⟩
  have hncv_le_hp : ncv.toNat ≤ h8.cur_vars.toNat := hncv_le_q
  refine wp_call_of_spec _ _ (hcal.heap _ _ _ X ?_)
  refine ⟨h8, vs8, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R, hncv_le_hp, hhp_ok8, hlen8,
    hm8, fun hlen9 hparr9 ps9 m9 hhp9 hps9 hm9 => ?_⟩
  dsimp only [Arg.val] at hm9
  let h9 := h8.set_heap_len hlen9
  let vs9 : ArrVals := { vs8 with heap := hparr9, pos := ps9 }
  have hlen9 : ArrLensOk h9 compactArrs vs9 := by
    intro a ha
    have hcmp89 : CompactCfgCompat h8 h9 := CompactCfgCompat.of_cfgEq rfl
    rw [hcmp89.expectedArrLen_eq a]
    cases a with
    | heap => exact hhp9.trans (hlen8 .heap (by decide))
    | pos => exact hps9.trans (hlen8 .pos (by decide))
    | _ => exact hlen8 _ ha
  have hswp9 : swpSchedRegion h9 = swpSchedRegion h7 := rfl
  have hm9' : (Eq (h9.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h9 compactArrs vs9 ⋆ swpSchedRegion h9 ⋆ F hp h9 ⋆ R) m9 := by
    rw [hswp9]; exact sep_cast hm9 (by ac_rfl)
  have hfr9 : CompactHdrFrame h h9 :=
    hfr7.trans (CompactHdrFrame.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have h9_cv : h9.cur_vars = ncv := by
    dsimp only [h9, h8]; unfold compactQueueUpdHdr; exact h7_cv
  have h9_al : h9.arena_len = al6 := by
    dsimp only [h9, h8]; unfold compactQueueUpdHdr; exact h7_al
  have h9_wl : h9.wlen = wl6 := by
    dsimp only [h9, h8]; unfold compactQueueUpdHdr; exact h7_wl
  have hcmp79 : CompactCfgCompat h7 h9 := by
    dsimp only [h9, h8]; unfold compactQueueUpdHdr; exact CompactCfgCompat.of_cfgEq rfl
  have hfd9 : FrameDecOk h9 vs9.frame_dec := by
    intro L h1L hle
    have hcl9 : h9.cur_level.toNat = 0 := by
      have : h9.cur_level = 0#64 := hcl7; rw [this]; rfl
    omega
  refine compact_post_arena hcal.frame hcal.rewatch
    (h := h) (h9 := h9) (vs := vs) (vs2 := vs2) (vs9 := vs9)
    (hmx_lt := hcmp79.max_vars_eq ▸ hmx_lt)
    (hac_lt := hcmp79.arena_cap_eq ▸ hac_lt)
    (hwc_lt := hcmp79.wcap_eq ▸ hwc_lt)
    (hext_cap := hcmp79.extend_cap_eq ▸ hext_cap)
    (hdel_cap := hcmp79.delayed_cap_eq ▸ hdel_cap)
    (by rw [h9_cv, hcmp79.max_vars_eq]; exact hncv_max)
    (by rw [h9_al, hcmp79.arena_cap_eq]; exact hal_le)
    (by rw [h9_wl, hcmp79.wcap_eq]; exact hwl_le) hte7 hpr7 hcl7 hinc7
    (hdm7.trans hdm1) h9_cv hncv_le hncv_h hcl_le_h hfu7 hel7 hw2a_1 hm6_1 hfr9 hlen9
    hext_u hpost6_u ?_ ?_ ?_ hfd9 hft7 (by simpa only [hcmp79.max_vars_eq] using hgu7)
    hdom7 hneg7 hlvl0_7 hrsn0_7 hsound7 hm9' hQ
  · change CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur
      h1.cur_vars.toNat h9.wlen.toNat vs9.watch_vec vs9.watch_stk
    rw [hwv7, hws7, h9_wl]; exact hpost6_bin
  · change CompactArenaOk ncv.toNat vs2.work_stk2 F_cur h9.arena_len.toNat vs9.arena
    rw [har7, h9_al]; exact hpost6_ar
  · change LastLearnedWf h9.arena_len.toNat vs9.arena vs9.last_learned
    rw [har7, hll7, h9_al]; exact hpost6_ll

/-! ## 2. Framed & Unframed Top-Level WP Theorems -/

/-- Framed canonical FrameCalc WP proof for `kissat_compact` (`compactSpecWith F`). -/
public theorem kissat_compact_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hcal : CompactCallees Γ F) :
    ∀ a m Q X, compactSpecWith F a m Q X → Func.wp Γ kissat_compact_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd, hll, hfd, hdm, hm, hQ⟩
  unfold Func.wp kissat_compact_body
  have hdm_nz : h.dense_mode = 0#64 := hdm
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm_fl : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          ArrSet h compactArrs vs ⋆ F hp h ⋆ (swpSchedRegion h ⋆ R)) m :=
        sep_cast hm (by ac_rfl)
      refine wp_call_of_spec _ _ (hcal.flush _ _ _ X ?_)
      refine ⟨h, F0, ext, vs, swpSchedRegion h ⋆ R, hm6, hb.dense, hb.delayed_cap_lt, hlen, hw,
        hwat, hnd, hll, hdm, hm_fl, ?_⟩
      intro r1 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_1 hb1 hlen1 hpres1 hw1 hwat1 hnd1 hll1 hdm1
        hcl1 hr1 hfu1 h20_1 h1_1 hgu1 hm1
      dsimp only [Arg.val] at hm1 hm6_1
      have hcmp_h1 : CompactCfgCompat h h1 := CompactCfgCompat.of_cfgEq hfr_1.cfg
      have hfr_c1 : CompactHdrFrame h h1 := CompactHdrFrame.of_dense hfr_1
      have hcv1_eq : h1.cur_vars = h.cur_vars := hfr_1.cur_vars
      have hel1_le : h1.extend_len.toNat ≤ h1.extend_cap.toNat := by
        change h1.extend_len.toNat ≤ h1.extend_cap.toNat
        rw [hfr_1.extend_len, show h1.extend_cap = h.extend_cap from hcmp_h1.extend_cap_eq]
        exact hb.extend_len_le
      have hb1_c : CompactHdrBounds h1 :=
        ⟨hb1, hcmp_h1.extend_cap_eq ▸ hb.extend_cap_lt, hel1_le,
          hcmp_h1.delayed_cap_eq ▸ hb.delayed_cap_lt⟩
      have hfd1_eq : vs1.frame_dec = vs.frame_dec := hpres1 .frame_dec (by decide) (by decide)
      have hfd1 : FrameDecOk h1 vs1.frame_dec := by
        intro L h1L hle
        rw [hfd1_eq, hcv1_eq]
        exact hfd L h1L (Nat.le_trans hle hcl1)
      have hgu_1 : (vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
          (vs1.glue_used[23]?.getD 0#32).toNat ≤ h1.max_vars.toNat + 1 := by
        intro hgin; rw [hgu1, hcmp_h1.max_vars_eq]; exact hgin
      have hm1' : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
          ArrSet h1 compactArrs vs1 ⋆ swpSchedRegion h1 ⋆ F hp h1 ⋆ R) m1 := by
        rw [hcmp_h1.swpSchedRegion_eq]; exact sep_cast hm1 (by ac_rfl)
      clear hm1
      sym =>
        fsteps_nogrp
        · ftactic =>
            rcases hr1 with rfl | rfl | rfl
            · exact hQ 0#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1 hll1
                hfd1 hdm1 hcl1 (Or.inl rfl) (hcv1_eq ▸ Nat.le_refl _) hfu1
                (fun h20 => by cases h20) hgu_1 hm1'
            · exact absurd rfl (by assumption)
            · exact hQ 20#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1 hll1
                hfd1 hdm1 hcl1 (Or.inr (Or.inr rfl)) (hcv1_eq ▸ Nat.le_refl _) hfu1 h20_1 hgu_1 hm1'
        · ftactic =>
            exact hQ 1#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1 hll1
              hfd1 hdm1 hcl1 (Or.inr (Or.inl rfl)) (hcv1_eq ▸ Nat.le_refl _) hfu1
              (fun h20 => by cases h20) hgu_1 hm1'
        · ftactic =>
            have hr1_eq1 : r1 = 1#64 := by assumption
            obtain ⟨hcl_eq0, hte_eq0, _, hinc_eq0⟩ := h1_1 hr1_eq1
            obtain ⟨F_cur, hw1c⟩ := hw1
            have hmx_1 := hb1_c.dense.max_vars_lt
            have hac_1 := hb1_c.dense.arena_cap_lt
            have hwc_1 := hb1_c.dense.wcap_lt
            have hcv1_le := hb1_c.dense.cur_vars_le
            have hal1_le := hb1_c.dense.arena_len_le
            have hwl1_le := hb1_c.dense.wlen_le
            have hcv1_lt32 : h1.cur_vars.toNat < 2 * dimacsBound := by
              unfold dimacsBound at hmx_1 ⊢; omega
            have hm1_carve : (Eq (h1.At hp) ⋆ ArrSet h1 compactArrs vs1 ⋆ F hp h1 ⋆
                (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) m1 :=
              sep_cast hm1' (by ac_rfl)
            refine wp_call_of_spec _ _ (hcal.map _ _ _ X ?_)
            have hmp_ok : CompactAssignMapOk h1 vs1.values vs1.flags vs1.level vs1.work_stk1
                vs1.work_stk2 := by
              have hvl1 : vs1.values.length = 2 * h1.max_vars.toNat := hlen1 .values (by decide)
              have hfl1 : vs1.flags.length = h1.max_vars.toNat := hlen1 .flags (by decide)
              have hlv1 : vs1.level.length = h1.max_vars.toNat := hlen1 .level (by decide)
              have hw1_1 : vs1.work_stk1.length = 2 * h1.max_vars.toNat :=
                hlen1 .work_stk1 (by decide)
              have hw2_1 : vs1.work_stk2.length = 2 * h1.max_vars.toNat :=
                hlen1 .work_stk2 (by decide)
              unfold dimacsBound at hmx_1
              exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                by omega, by omega, by omega, by omega⟩
            refine ⟨h1, vs1, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R, hmp_ok, hlen1,
              hm1_carve, fun ncv ws1_2 ws2_2 m2 hws1_2 hws2_2 hbij2 _ hm2 => ?_⟩
            dsimp only [Arg.val] at hbij2 hm2
            let vs2 := { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 }
            have hlen2 : ArrLensOk h1 compactArrs vs2 := by
              intro a ha
              cases a <;> first
                | exact hlen1 _ ha
                | exact hws1_2.trans (hlen1 .work_stk1 (by decide))
                | exact hws2_2.trans (hlen1 .work_stk2 (by decide))
            have hncv_le : ncv.toNat ≤ h1.cur_vars.toNat := hbij2.ncv_le
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hm2' : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                      ArrSet h1 compactArrs vs2 ⋆ swpSchedRegion h1 ⋆ F hp h1 ⋆ R) m2 :=
                    sep_cast hm2 (by ac_rfl)
                  exact hQ 1#64 h1 ext1 vs2 m2 hm6_1 hw2a_1 hfr_c1 hb1_c hlen2
                    ⟨F_cur, coreWitnessInv_of_work_ext hw1c⟩
                    (Proofs.Dense.denseWatchLargeOk_congr hwat1 rfl rfl rfl rfl rfl rfl rfl)
                    hnd1 hll1 hfd1 hdm1 hcl1 (Or.inr (Or.inl rfl))
                    (hcv1_eq ▸ Nat.le_refl _) hfu1 (fun h20 => by cases h20) hgu_1 hm2'
              · ftactic =>
                  refine wp_call_of_spec _ _ (hcal.ext _ _ _ X ?_)
                  have hre_ok : CompactRecordExtOk h1 h1.cur_vars ncv vs2.values vs2.level
                      vs2.work_stk2 vs2.extend_stk := by
                    have hvl2 : vs2.values.length = 2 * h1.max_vars.toNat :=
                      hlen2 .values (by decide)
                    have hlv2 : vs2.level.length = h1.max_vars.toNat :=
                      hlen2 .level (by decide)
                    have hw2_2 : vs2.work_stk2.length = 2 * h1.max_vars.toNat :=
                      hlen2 .work_stk2 (by decide)
                    have hes2 : vs2.extend_stk.length = h1.extend_cap.toNat :=
                      hlen2 .extend_stk (by decide)
                    have hec := hb1_c.extend_cap_lt
                    unfold dimacsBound at hmx_1 hec
                    exact ⟨by omega, hb1_c.extend_cap_lt, rfl, hncv_le, hb1_c.extend_len_le,
                      by omega, by omega, by omega, by omega, by omega, by omega, hes2⟩
                  refine ⟨h1, vs2, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
                    hre_ok, hlen2, hm2, fun ok3 elen3 extStk3 m3 hext3 hel3 _ hm3 => ?_⟩
                  dsimp only [Arg.val] at hm3
                  let h3 := h1.set_extend_len elen3
                  let vs3 := { vs2 with extend_stk := extStk3 }
                  have hlen3 : ArrLensOk h3 compactArrs vs3 := by
                    intro a ha
                    have hcmp : CompactCfgCompat h1 h3 := CompactCfgCompat.of_cfgEq rfl
                    rw [hcmp.expectedArrLen_eq a]
                    cases a <;> first
                      | exact hlen2 _ ha
                      | exact hext3.trans (hlen2 .extend_stk (by decide))
                  have hfr3 : CompactHdrFrame h h3 :=
                    hfr_c1.trans ⟨CompactCfgCompat.of_cfgEq rfl, rfl, rfl, rfl, rfl, rfl⟩
                  have hb3 : CompactHdrBounds h3 :=
                    ⟨⟨hmx_1, hac_1, hwc_1, hcv1_le, hal1_le, hwl1_le,
                      hb1_c.dense.trail_end_le, hb1_c.dense.propagated_le⟩,
                     hb1_c.extend_cap_lt, hel3, hb1_c.delayed_cap_lt⟩
                  have hwat1_w : WatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat
                      h1.wlen.toNat vs1.arena vs1.watch_vec vs1.watch_stk := by
                    have hw := hw1c.watches; simp only [ModeWatchesInv, hdm1, ↓reduceIte] at hw
                    exact hw
                  have hcl3_0 : h3.cur_level = 0#64 := hcl_eq0
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join0
                          (fun mJ => (Eq (h3.At hp) ⋆ ArrSet h3 compactArrs vs3 ⋆ F hp h3 ⋆
                            (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) mJ)
                          ?_ fun J hJ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hm3
                        intro J mJ hmJ
                        rw [Blocks.get_here]; dsimp only
                        refine wp_call_of_spec _ _ (hcal.bins _ _ _ X ?_)
                        have hbn_ok : CompactBinsOk h3 h1.cur_vars ncv vs3.values vs3.level
                            vs3.work_stk1 vs3.watch_vec vs3.watch_stk :=
                          ⟨hmx_1, hwc_1, rfl, hcv1_le, hncv_le, hwl1_le,
                           hlen3 .values (by decide), hlen3 .level (by decide),
                           hlen3 .work_stk1 (by decide), hlen3 .watch_vec (by decide),
                           hlen3 .watch_stk (by decide)⟩
                        refine ⟨h3, F_cur, vs2.work_stk2, vs3,
                          array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
                          hbn_ok, hbij2, hwat1_w, hlen3, hmJ,
                          fun wu4 nb4 wvec4 wstk4 m4 hwv4 hws4 hbin4 hm4 => ?_⟩
                        dsimp only [Arg.val] at hbin4 hm4
                        let h4 := (h3.set_wusable wu4).set_num_binary nb4
                        let vs4 := { vs3 with watch_vec := wvec4, watch_stk := wstk4 }
                        have hlen4 : ArrLensOk h4 compactArrs vs4 := by
                          intro a ha
                          have hcmp : CompactCfgCompat h3 h4 := CompactCfgCompat.of_cfgEq rfl
                          rw [hcmp.expectedArrLen_eq a]
                          cases a <;> first
                            | exact hlen3 _ ha
                            | exact hwv4.trans (hlen3 .watch_vec (by decide))
                            | exact hws4.trans (hlen3 .watch_stk (by decide))
                        refine wp_call_of_spec _ _ (hcal.defrag _ _ _ X ?_)
                        have hws_ok4 : Learn.WatchSortLengthsOk h4 vs4 :=
                          ⟨hmx_1, hwc_1, hcv1_le, hwl1_le,
                           hlen4 .watch_vec (by decide), hlen4 .watch_stk (by decide),
                           hlen4 .wsort (by decide)⟩
                        have hlay4 : Learn.WatchStackLayout h4 vs4.watch_vec vs4.watch_stk :=
                          ⟨fun l hl => hbin4.layout.bounds l hl,
                           fun l hl hp0 => hbin4.layout.pos_off l hl hp0,
                           fun l1 l2 h1' h2' hn p1 p2 =>
                             hbin4.layout.disjoint l1 l2 h1' h2' hn p1 p2,
                           fun l hl idx hi => hbin4.layout.no_sentinel l hl idx hi⟩
                        refine ⟨h4, vs4, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
                          hws_ok4, hlay4, hlen4, hm4,
                          fun wvec5 wstk5 wsort5 wlen5 m5 hws_ok5 hlay5 _ hpres5 hm5 => ?_⟩
                        dsimp only [Arg.val] at hm5
                        let h5 := Learn.defragHdr h4 wlen5
                        let vs5 : ArrVals :=
                          { vs4 with watch_vec := wvec5, watch_stk := wstk5, wsort := wsort5 }
                        have hlen5 : ArrLensOk h5 compactArrs vs5 := by
                          intro a ha
                          have hcmp : CompactCfgCompat h4 h5 := CompactCfgCompat.of_cfgEq rfl
                          rw [hcmp.expectedArrLen_eq a]
                          cases a with
                          | watch_vec => exact hws_ok5.watch_vec_len
                          | watch_stk => exact hws_ok5.watch_stk_len
                          | wsort => exact hws_ok5.wsort_len
                          | _ => exact hlen4 _ ha
                        have hbin5 : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur
                            h1.cur_vars.toNat wlen5.toNat wvec5 wstk5 :=
                          ⟨⟨fun l hl => hlay5.bounds l hl,
                            fun l hl hp0 => hlay5.pos_off l hl hp0,
                            fun l1 l2 h1' h2' hn p1 p2 =>
                              hlay5.disjoint l1 l2 h1' h2' hn p1 p2,
                            fun l hl idx hi => hlay5.no_sentinel l hl idx hi⟩,
                           fun l hl1 hl2 => (hpres5 l hl2).1.trans (hbin4.empty_hi l hl1 hl2),
                           fun l hl => by
                             have hlt4 : l < 2 * h4.cur_vars.toNat := by
                               change l < 2 * h1.cur_vars.toNat; omega
                             rw [(hpres5 l hlt4).1]
                             exact compactUnmapBinSliceOk_relocate
                               (hpres5 l hlt4).2 (hbin4.slices l hl)⟩
                        have hrpre5 : CompactReasonPre h1.cur_vars.toNat h5.arena_len.toNat
                            vs5.arena vs5.values vs5.level vs5.reason vs5.work_stk1 := by
                          dsimp only [CompactReasonPre]
                          intro v hv s hs h1v hpos _ _
                          have hle := hw1c.vals_lvl_le (2 * v + s) (by omega) h1v
                          have hdiv : (2 * v + s) / 2 = v := by omega
                          rw [hdiv, hcl_eq0] at hle
                          change 0 < (vs1.level[v]?.getD 0#32).toNat at hpos
                          have hz : (0#64 : BitVec 64).toNat = 0 := rfl
                          omega
                        have har5_pre : CompactArenaPre F0 F_cur ncv.toNat vs2.work_stk2 h5
                            h1.cur_vars vs5.arena vs5.values vs5.level vs5.reason vs5.work_stk1
                            vs5.watch_vec vs5.watch_stk vs5.last_learned vs5.wsort :=
                          ⟨hmx_1, hac_1, hwc_1, rfl, hcv1_le, hal1_le, hws_ok5.wlen_le,
                           hlen5 .arena (by decide), hlen5 .values (by decide),
                           hlen5 .level (by decide), hlen5 .reason (by decide),
                           hlen5 .work_stk1 (by decide), hlen5 .watch_vec (by decide),
                           hlen5 .watch_stk (by decide), hlen5 .last_learned (by decide),
                           hlen5 .wsort (by decide), hw1c.ext_sound, hw1c.arena, hnd1, hdm1,
                           hncv_le, hbij2, hw1c.vals_domain,
                           fun l hl hf => coreWitnessInv_vals_false_entails hw1c hcl_eq0 hl hf,
                           hbin5, hrpre5⟩
                        refine wp_call_of_spec _ _ (hcal.arena _ _ _ X ?_)
                        refine ⟨h5, F0, F_cur, ncv.toNat, vs2.work_stk2, vs5,
                          array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
                          har5_pre, hlen5, hm5,
                          fun ast al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6 ar6 rsns6 wvec6 wstk6 ll6
                            ws6 m6 hpost6 hm6 => ?_⟩
                        dsimp only [Arg.val] at hm6
                        let h6 := compactArenaUpdHdr h5 al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6
                        let vs6 : ArrVals :=
                          { vs5 with
                            arena := ar6, reason := rsns6, watch_vec := wvec6,
                            watch_stk := wstk6, last_learned := ll6, wsort := ws6 }
                        have hlen6 : ArrLensOk h6 compactArrs vs6 := by
                          intro a ha
                          have hcmp : CompactCfgCompat h5 h6 := CompactCfgCompat.of_cfgEq rfl
                          rw [hcmp.expectedArrLen_eq a]
                          cases a with
                          | arena => exact hpost6.ar_len.trans (hlen5 .arena (by decide))
                          | reason => exact hpost6.rsns_len.trans (hlen5 .reason (by decide))
                          | watch_vec => exact hpost6.wvec_len.trans (hlen5 .watch_vec (by decide))
                          | watch_stk => exact hpost6.wstk_len.trans (hlen5 .watch_stk (by decide))
                          | last_learned => exact hpost6.ll_len
                          | wsort => exact hpost6.ws_len.trans (hlen5 .wsort (by decide))
                          | _ => exact hlen5 _ ha
                        have hinv_b : ∀ nv < ncv.toNat,
                            nv ≤ (vs6.work_stk2[nv]?.getD 0#32).toNat ∧
                            (vs6.work_stk2[nv]?.getD 0#32).toNat < h1.cur_vars.toNat := by
                          intro nv hnv
                          obtain ⟨ov, hov, hnv_le, hinv_ov, _⟩ := hbij2.inv_ok nv hnv
                          change nv ≤ (vs2.work_stk2[nv]?.getD 0#32).toNat ∧
                            (vs2.work_stk2[nv]?.getD 0#32).toNat < h1.cur_vars.toNat
                          rw [hinv_ov, Option.getD_some,
                            bv32_ofNat_toNat (by unfold dimacsBound at hmx_1; omega)]
                          exact ⟨hnv_le, hov⟩
                        have hm6' : (Eq (h6.At hp) ⋆ ArrSet h6 compactArrs vs6 ⋆ swpSchedRegion h6 ⋆
                            F hp h6 ⋆ (array64 (hp - 2304#64) ext1 ⋆ R)) m6 := by
                          have hsw : swpSchedRegion h6 = swpSchedRegion h1 := rfl
                          rw [hsw]; exact sep_cast hm6 (by ac_rfl)
                        refine wp_call_of_spec _ _ (hcal.vars _ _ _ X ?_)
                        refine ⟨h6, vs6, array64 (hp - 2304#64) ext1 ⋆ R, hmx_1, rfl, hcv1_le,
                          hncv_le,
                          by rw [show h6.trail_end = 0#64 from hte_eq0]; exact Nat.zero_le _,
                          by rw [show h6.cur_level = 0#64 from hcl_eq0]; exact Nat.zero_le _,
                          hlen6, hinv_b, fun hpos => by
                            have h0 : h6.cur_level.toNat = 0 := by
                              rw [show h6.cur_level = 0#64 from hcl_eq0]; rfl
                            omega,
                          hm6', fun tgt7 bst7 n_unass7 qsi7 vs7 m7 hlen7 hpres7 hft7 _ _
                            hlvl7 hrsn7 _ _ _ hgu7 hm7 => ?_⟩
                        dsimp only [Arg.val] at hm7
                        let h7 := compactVarsUpdHdr h6 ncv tgt7 bst7 n_unass7 qsi7
                        have hncv_max : ncv.toNat ≤ h6.max_vars.toNat :=
                          Nat.le_trans hncv_le hcv1_le
                        have hcmp67 : CompactCfgCompat h6 h7 := compactVarsUpdHdr_compat hncv_max
                        have hmx_7 : h7.max_vars.toNat < 2 * dimacsBound :=
                          hcmp67.max_vars_eq ▸ hmx_1
                        have h6_cfg : h3.CfgEq h6 := rfl
                        have hf36 : CompactHdrFrame h3 h6 :=
                          ⟨CompactCfgCompat.of_cfgEq h6_cfg, rfl, rfl, rfl, rfl, rfl⟩
                        have hfr67 : CompactHdrFrame h6 h7 :=
                          ⟨hcmp67,
                           by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl,
                           by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl,
                           by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl,
                           by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl,
                           by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl⟩
                        have hfr7 : CompactHdrFrame h h7 := (hfr3.trans hf36).trans hfr67
                        have h7_cv : h7.cur_vars = ncv := by
                          dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl
                        have h7_al : h7.arena_len = al6 := by
                          dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl
                        have h7_wl : h7.wlen = wl6 := by
                          dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl
                        have hte7 : h7.trail_end = 0#64 := by
                          dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only
                          split <;> simp [show h6.cur_level = 0#64 from hcl_eq0]
                        have hpr7 : h7.propagated = 0#64 := by
                          dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only
                          split <;> simp [show h6.cur_level = 0#64 from hcl_eq0]
                        have hcl7 : h7.cur_level = 0#64 := by
                          dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only
                          split <;> exact hcl_eq0
                        have hinc7 : h7.inconsistent = 0#64 := by
                          dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only
                          split <;> exact hinc_eq0
                        have hdm7 : h7.dense_mode = h1.dense_mode := by
                          dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl
                        have hfu7 : h7.fuel.toNat ≤ h.fuel.toNat := by
                          dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only
                          split <;> exact hfu1
                        have hel7 : h7.extend_len.toNat ≤ h7.extend_cap.toNat := by
                          have : h7.extend_len = h6.extend_len := by
                            dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl
                          rw [this, hcmp67.extend_cap_eq]; exact hel3
                        have hft_len : 0 < vs6.frame_trail.length := by
                          have h0 : vs6.frame_trail.length = h6.max_vars.toNat + 1 :=
                            hlen6 .frame_trail (by decide)
                          omega
                        have hm7' : (Eq (h7.At hp) ⋆ ArrSet h7 compactArrs vs7 ⋆ F hp h7 ⋆
                            (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R)) m7 :=
                          sep_cast hm7 (by ac_rfl)
                        obtain ⟨hdom7, hneg7, hlvl0_7, hrsn0_7, hsound7⟩ :=
                          compactVars_witness_vals hw1c (vs5 := vs6) rfl hcl_eq0 rfl rfl
                            (fun nv hnv => (hinv_b nv hnv).2) hlvl7
                            (fun nv hnv hc => by simpa [hc] using hrsn7 nv hnv)
                        refine compact_post_vars_phase hcal (h := h) (h1 := h1) (h7 := h7)
                          (vs := vs) (vs2 := vs2) (vs6 := vs6) (vs7 := vs7)
                          hmx_7 (hcmp67.arena_cap_eq ▸ hac_1) (hcmp67.wcap_eq ▸ hwc_1)
                          (hcmp67.extend_cap_eq ▸ hb1_c.extend_cap_lt)
                          (hcmp67.delayed_cap_eq ▸ hb1_c.delayed_cap_lt)
                          (hcmp67.max_vars_eq ▸ hncv_max)
                          (hcmp67.arena_cap_eq ▸ hpost6.al_le)
                          (hcmp67.wcap_eq ▸ hpost6.wl_le)
                          h7_cv h7_al h7_wl hte7 hpr7 hcl7 hinc7 hdm7 hfu7 hel7 hdm1 hncv_le
                          (by rw [← hcv1_eq]; exact hncv_le)
                          (by rw [show h7.cur_level = 0#64 from hcl7]; exact Nat.zero_le _)
                          hw2a_1 hm6_1 hfr7 hlen7 hw1c.ext_sound hpost6.unsat_of_2 hpost6.bins_ok
                          hpost6.arena_ok hpost6.last_learned_wf
                          (hpres7 .watch_vec (by decide) (by decide))
                          (hpres7 .watch_stk (by decide) (by decide))
                          (hpres7 .arena (by decide) (by decide))
                          (hpres7 .last_learned (by decide) (by decide))
                          (by rw [hft7, List.getElem?_set_self hft_len, Option.getD_some]; rfl)
                          hgu7 hdom7 hneg7 hlvl0_7 hrsn0_7 hsound7 hm7' hQ
                    · ftactic =>
                        have hm3' : (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                            ArrSet h3 compactArrs vs3 ⋆ swpSchedRegion h3 ⋆ F hp h3 ⋆ R) m3 := by
                          have hsw : swpSchedRegion h3 = swpSchedRegion h1 := rfl
                          rw [hsw]; exact sep_cast hm3 (by ac_rfl)
                        exact hQ 1#64 h3 ext1 vs3 m3 hm6_1 hw2a_1 hfr3 hb3 hlen3
                          ⟨F_cur, coreWitnessInv_of_work_ext hw1c⟩
                          (Proofs.Dense.denseWatchLargeOk_congr hwat1 rfl rfl rfl rfl rfl rfl rfl)
                          hnd1 hll1 hfd1 hdm1 hcl1 (Or.inr (Or.inl rfl))
                          (hcv1_eq ▸ Nat.le_refl _) hfu1 (fun h20 => by cases h20) hgu_1 hm3'

/-- Canonical FrameCalc WP proof for `kissat_compact` (`compactSpec`). -/
public theorem kissat_compact_wp (Γ : Env)
    (hfl : Γ.Has "kissat_compact_flush_trail" compactFlushSpec)
    (hmp : Γ.Has "kissat_compact_assign_map" compactAssignMapSpec)
    (hre : Γ.Has "kissat_compact_record_extend" compactRecordExtSpec)
    (hmr : Γ.Has "kissat_mark_reason_clauses_impl" Spec.Collect.markReasonsSpec)
    (hbn : Γ.Has "kissat_compact_binaries" compactBinsSpec)
    (hdf : Γ.Has "kissat_defrag_vectors" Learn.defragVectorsSpec)
    (har : Γ.Has "kissat_compact_arena" compactArenaSpec)
    (hvr : Γ.Has "kissat_compact_variables" compactVarsSpec)
    (hqu : Γ.Has "kissat_compact_queue" compactQueueSpec)
    (hhp : Γ.Has "kissat_compact_heap" compactHeapSpec)
    (hrw : Γ.Has "kissat_rewatch_arena" Spec.Collect.rewatchArenaSpec) :
    ∀ a m Q X, compactSpec a m Q X → Func.wp Γ kissat_compact_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd, hll, hfd, hdm, hm, hQ⟩
  refine kissat_compact_wp_framed Γ compactEmpFrame
    (compactCallees_emp hfl hmp hre hmr hbn hdf har hvr hqu hhp hrw)
    (hp, ()) m Q X
    ⟨h, F0, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd, hll, hfd, hdm, ?_, ?_⟩
  · simpa only [compactEmpFrame, sep_emp, Std.ExtHashMap.sep_assoc] using hm
  · intro r h' ext' vs' m' hm6' hw2a hfr hb' hlen' hw' hwat' hnd' hll' hfd' hdm' hcl hr hcv
      hfu h20 hgu hm'
    refine hQ r h' ext' vs' m' hm6' hw2a hfr hb' hlen' hw' hwat' hnd' hll' hfd' hdm' hcl hr hcv
      hfu h20 hgu ?_
    simpa only [compactEmpFrame, sep_emp, Std.ExtHashMap.sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Compact
