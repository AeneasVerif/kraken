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
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Canonical FrameCalc WP Proof for `kissat_compact` (`Proofs.Compact.kissat_compact`)

Verifies `Src.Compact.kissat_compact_body` against both framed `compactSpecWith F` (using
`CompactCallees Γ F`) and small-footprint `compactSpec` (`set_option framecalc.check true`,
`0` `FullMem`, `0` `Proof.*`, `0` `public section`).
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

/-! ## 1. Framed Top-Level Contract & Post-Compaction Phase Helper -/

/-- Framed M6 + `ArrSet` (`27` arrays) contract for top-level `kissat_compact(h)`. -/
@[expose] public def compactSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (needWit : Bool := false)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      compactBridgeReq needWit h vs ∧
      M6Geom hp ext ∧ CompactHdrBounds h ∧
      ArrLensOk h compactArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h compactArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        (if needWit then CompactCfgCompat h h' else CompactHdrFrame h h') →
        CompactHdrBounds h' →
        ArrLensOk h' compactArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.dense_mode = 0#64 →
        (if needWit then
          ∀ L, 1 ≤ L → L ≤ h'.cur_level.toNat →
            (vs'.frame_dec[L]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat
         else
          h'.cur_level = 0#64 ∨
            (h'.cur_level.toNat ≤ h.cur_level.toNat ∧ h'.cur_vars = h.cur_vars ∧
              vs'.frame_dec = vs.frame_dec)) →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.cur_vars.toNat ≤ h.cur_vars.toNat →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → h'.cur_level = 0#64) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆ F hp h' ⋆
          R) m' →
        Q (r, ()) m'

private theorem compactHdrBounds_set_wlen_wusable {h : FullHdr} {wl wu : BitVec 64}
    (hb : CompactHdrBounds h) (hwl : wl.toNat ≤ h.wcap.toNat) :
    CompactHdrBounds ((h.set_wlen wl).set_wusable wu) :=
  ⟨⟨hb.dense.max_vars_lt, hb.dense.arena_cap_lt, hb.dense.wcap_lt,
    hb.dense.cur_vars_le, hb.dense.arena_len_le, hwl, hb.dense.trail_end_le,
    hb.dense.propagated_le⟩,
   hb.extend_cap_lt, hb.extend_len_le, hb.delayed_cap_lt⟩

private theorem compactHdrBounds_rewatch_upd {h : FullHdr} {wl wu oom : BitVec 64}
    (hb : CompactHdrBounds h) (hwl : wl.toNat ≤ h.wcap.toNat) :
    CompactHdrBounds (((h.set_wlen wl).set_wusable wu).set_oom oom) :=
  ⟨⟨hb.dense.max_vars_lt, hb.dense.arena_cap_lt, hb.dense.wcap_lt,
    hb.dense.cur_vars_le, hb.dense.arena_len_le, hwl, hb.dense.trail_end_le,
    hb.dense.propagated_le⟩,
   hb.extend_cap_lt, hb.extend_len_le, hb.delayed_cap_lt⟩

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

private theorem compactHdrBounds_of_post {h0 h1 : FullHdr}
    (hcmp : CompactCfgCompat h0 h1) (hb0 : CompactHdrBounds h0)
    (hcv : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (hal : h1.arena_len.toNat ≤ h1.arena_cap.toNat)
    (hwl : h1.wlen.toNat ≤ h1.wcap.toNat)
    (hte : h1.trail_end.toNat ≤ h1.cur_vars.toNat)
    (hpr : h1.propagated.toNat ≤ h1.trail_end.toNat)
    (hel : h1.extend_len.toNat ≤ h1.extend_cap.toNat) :
    CompactHdrBounds h1 :=
  ⟨⟨hcmp.max_vars_eq ▸ hb0.dense.max_vars_lt, hcmp.arena_cap_eq ▸ hb0.dense.arena_cap_lt,
    hcmp.wcap_eq ▸ hb0.dense.wcap_lt, hcv, hal, hwl, hte, hpr⟩,
   hcmp.extend_cap_eq ▸ hb0.extend_cap_lt, hel, hcmp.delayed_cap_eq ▸ hb0.delayed_cap_lt⟩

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
   hcv ▸ hte ▸ hw.vals_true_iff, hcv ▸ hte ▸ hw.vals_false_iff,
   hte ▸ hcl ▸ hw.lvl_le, hte ▸ hw.dec_earliest,
   hcl ▸ hte ▸ hw.levels_inhabited, hte ▸ hw.level0_sound,
   hte ▸ hw.trail_pos_inv, hte ▸ hw.level0_rsn_none,
   hcl ▸ hte ▸ hw.frame_trail_lt, hcl ▸ hw.frame_trail_mono,
   hcl ▸ hw.frame_trail_before_lt, hte ▸ hcv ▸ hal ▸ hw.reason_inv,
   hte ▸ hw.reason_lit_mem, hal ▸ hw.srch_ok⟩

private theorem compactUnmapBinSliceOk_no_large {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk : List (BitVec 32)} {nlit : Nat} :
    ∀ {p rem : Nat}, CompactUnmapBinSliceOk ncv inv F_cur wstk nlit p rem →
      ∀ j < rem, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
  | _, 0, .empty, j, hj => nomatch hj
  | p, _ + 1, .bin hp hmsb _ _ _ htail, 0, _ => by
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
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F) {needWit : Bool}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hrw : Γ.Has "kissat_rewatch_arena" (compactRewatchSpecWith F))
    {hp : BitVec 64} {h h10 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs3 vs10 : ArrVals} {R : Mem 64 → Prop}
    {old_cv ncv ast : BitVec 64} {m10 : Mem 64}
    (hmx_lt : h10.max_vars.toNat < 2 * dimacsBound)
    (hac_lt : h10.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h10.wcap.toNat < 2 * dimacsBound)
    (hext_cap : h10.extend_cap.toNat < dimacsBound)
    (hdel_cap : h10.delayed_cap.toNat < dimacsBound)
    (hcv_le_m : h10.cur_vars.toNat ≤ h10.max_vars.toNat)
    (hal_le_c : h10.arena_len.toNat ≤ h10.arena_cap.toNat)
    (hwl_le_c : h10.wlen.toNat ≤ h10.wcap.toNat)
    (hte_eq0 : h10.trail_end = 0#64) (hpr_eq0 : h10.propagated = 0#64)
    (hcl_eq0 : h10.cur_level = 0#64) (hinc_eq0 : h10.inconsistent = 0#64)
    (hdm_eq0 : h10.dense_mode = 0#64)
    (hcv_eq : h10.cur_vars = ncv) (hncv_le_old : ncv.toNat ≤ old_cv.toNat)
    (hncv_le_h : ncv.toNat ≤ h.cur_vars.toNat) (hfu_le : h10.fuel.toNat ≤ h.fuel.toNat)
    (hel_le : h10.extend_len.toNat ≤ h10.extend_cap.toNat)
    (hw2a : ExtRel ext ext1) (hm6g : M6Geom hp ext1)
    (hfr10 : if needWit then CompactCfgCompat h h10 else CompactHdrFrame h h10)
    (hlen10 : ArrLensOk h10 compactArrs vs10)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hast_2 : ast = 2#64 → F0.Unsat)
    (hbin10 : CompactUnmapBinsOk ncv.toNat vs3.work_stk2 F_cur old_cv.toNat h10.wlen.toNat
      vs10.watch_vec vs10.watch_stk)
    (har10 : CompactArenaOk ncv.toNat vs3.work_stk2 F_cur h10.arena_len.toNat vs10.arena)
    (hll10 : LastLearnedWf h10.arena_len.toNat vs10.arena vs10.last_learned)
    (hft0 : (vs10.frame_trail[0]?.getD 0#32).toNat = 0)
    (hvals10 : ∀ l < 2 * ncv.toNat, vs10.values[l]?.getD 0#8 = 0#8)
    (hm10 : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ ArrSet h10 compactArrs vs10 ⋆
      F hp h10 ⋆ R) m10)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → ExtRel ext ext' →
      (if needWit then CompactCfgCompat h h' else CompactHdrFrame h h') →
      CompactHdrBounds h' → ArrLensOk h' compactArrs vs' →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned → h'.dense_mode = 0#64 →
      (if needWit then
        ∀ L, 1 ≤ L → L ≤ h'.cur_level.toNat →
          (vs'.frame_dec[L]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat
       else
        h'.cur_level = 0#64 ∨
          (h'.cur_level.toNat ≤ h.cur_level.toNat ∧ h'.cur_vars = h.cur_vars ∧
            vs'.frame_dec = vs3.frame_dec)) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      h'.cur_vars.toNat ≤ h.cur_vars.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) → (r = 1#64 → h'.cur_level = 0#64) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆ F hp h' ⋆ R) m' →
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
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())))))) m10 := by
  have hb10 : CompactHdrBounds h10 :=
    ⟨⟨hmx_lt, hac_lt, hwc_lt, hcv_le_m, hal_le_c, hwl_le_c,
      by rw [hte_eq0]; exact Nat.zero_le _, by rw [hpr_eq0, hte_eq0]; exact Nat.le_refl _⟩,
     hext_cap, hel_le, hdel_cap⟩
  have hcv_nat : h10.cur_vars.toNat = ncv.toNat := by rw [hcv_eq]
  have hnd10 : ArenaVarsNodup h10.arena_len.toNat vs10.arena := fun r hr _ => har10.nodup r hr
  have hcl_post : ∀ {h' : FullHdr} {vs' : ArrVals}, h'.cur_level = 0#64 →
      (if needWit then
        ∀ L, 1 ≤ L → L ≤ h'.cur_level.toNat →
          (vs'.frame_dec[L]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat
       else
        h'.cur_level = 0#64 ∨
          (h'.cur_level.toNat ≤ h.cur_level.toNat ∧ h'.cur_vars = h.cur_vars ∧
            vs'.frame_dec = vs3.frame_dec)) := by
    intro h' vs' h0
    cases needWit
    · exact Or.inl h0
    · intro L h1l hle
      have h0n : h'.cur_level.toNat = 0 := by rw [h0]; rfl
      omega
  have hfr_step : ∀ {h' : FullHdr}, h10.CfgEq h' →
      h'.tmp_len = h10.tmp_len → h'.min_clr_len = h10.min_clr_len →
      h'.delayed_len = h10.delayed_len → h'.d.cur = h10.d.cur → h'.d.val = h10.d.val →
      (if needWit then CompactCfgCompat h h' else CompactHdrFrame h h') := by
    intro h' hcfg htl hmc hdl hdc hdv
    cases needWit <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfr10 ⊢
    · exact ⟨hfr10.compat.trans (CompactCfgCompat.of_cfgEq hcfg), htl.trans hfr10.tmp_len,
        hmc.trans hfr10.min_clr_len, hdl.trans hfr10.delayed_len, hdc.trans hfr10.d_cur,
        hdv.trans hfr10.d_val⟩
    · exact hfr10.trans (CompactCfgCompat.of_cfgEq hcfg)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hast2 : ast = 2#64 := hc
        have hm10' := hm10
        rename_i m11 hm11
        let h11 := h10.set_inconsistent 1#64
        have hfr11 := hfr_step (h' := h11) rfl rfl rfl rfl rfl rfl
        have hlen11 : ArrLensOk h11 compactArrs vs10 := by
          intro a ha
          rw [(CompactCfgCompat.of_cfgEq (show h10.CfgEq h11 from rfl)).expectedArrLen_eq a]
          exact hlen10 a ha
        have hw11 := coreWitnessInv_compact_unsat (hast_2 hast2) (h := h11) hbin10 har10 hcv_nat
          hncv_le_old hdm_eq0 hte_eq0 hcl_eq0 hft0 hvals10
        have hm11' : (Eq (h11.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h11 compactArrs vs10 ⋆ F hp h11 ⋆ R) m11 := by
          rw [ArrSet.congr_hdr (show h11.CfgEq h10 from rfl)]
          have hsw : (F hp h10 ⋆ (Eq (h11.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h10 compactArrs vs10 ⋆ R)) m11 := sep_cast hm11 (by ac_rfl)
          exact sep_cast (sep_mono (fun y hy => hF hp h10 h11 y
            (CompactFrameRel.of_set_inconsistent h10 1#64) hy) hsw) (by ac_rfl)
        exact hQ 20#64 h11 ext1 vs10 m11 hm6g hw2a hfr11
          (compactHdrBounds_set_inconsistent hb10) hlen11 ⟨[[]], hw11⟩
          (denseWatchLargeOk_of_unmapBins hbin10 hcv_nat)
          hnd10 hll10 hdm_eq0
          (hcl_post hcl_eq0) (Or.inr (Or.inr rfl))
          (by rw [show h11.cur_vars = ncv from hcv_eq]; exact hncv_le_h)
          hfu_le (fun _ => hast_2 hast2) (fun h20 => by cases h20) hm11'
    · ftactic =>
        rename_i m11 hm11
        let h11 := h10.set_oom 1#64
        have hfr11 := hfr_step (h' := h11) rfl rfl rfl rfl rfl rfl
        have hlen11 : ArrLensOk h11 compactArrs vs10 := by
          intro a ha
          rw [(CompactCfgCompat.of_cfgEq (show h10.CfgEq h11 from rfl)).expectedArrLen_eq a]
          exact hlen10 a ha
        have hw11 := coreWitnessInv_compact_build hext_u (h := h11) hbin10 har10 hcv_nat
          hncv_le_old hinc_eq0 hdm_eq0 hte_eq0 hcl_eq0 hft0 hvals10
        have hm11' : (Eq (h11.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h11 compactArrs vs10 ⋆ F hp h11 ⋆ R) m11 := by
          rw [ArrSet.congr_hdr (show h11.CfgEq h10 from rfl)]
          have hsw : (F hp h10 ⋆ (Eq (h11.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h10 compactArrs vs10 ⋆ R)) m11 := sep_cast hm11 (by ac_rfl)
          exact sep_cast (sep_mono (fun y hy => hF hp h10 h11 y
            (CompactFrameRel.of_set_oom h10 1#64) hy) hsw) (by ac_rfl)
        exact hQ 0#64 h11 ext1 vs10 m11 hm6g hw2a hfr11 (compactHdrBounds_set_oom hb10) hlen11
          ⟨stateClausesCore h11 vs10, hw11⟩
          (denseWatchLargeOk_of_unmapBins hbin10 hcv_nat)
          hnd10 hll10 hdm_eq0 (hcl_post hcl_eq0) (Or.inl rfl)
          (by rw [show h11.cur_vars = ncv from hcv_eq]; exact hncv_le_h)
          hfu_le (fun h20 => by cases h20) (fun h1c => by cases h1c) hm11'
    · ftactic =>
        have hw10 := coreWitnessInv_compact_build hext_u hbin10 har10 hcv_nat hncv_le_old
          hinc_eq0 hdm_eq0 hte_eq0 hcl_eq0 hft0 hvals10
        have hm10_rw : (Eq (h10.At hp) ⋆ ArrSet h10 compactArrs vs10 ⋆ F hp h10 ⋆
            (array64 (hp - 2304#64) ext1 ⋆ R)) m10 := by
          exact sep_cast hm10 (by ac_rfl)
        refine wp_call_of_spec _ _ (hrw _ _ _ X ?_)
        refine ⟨h10, F0, stateClausesCore h10 vs10, vs10, array64 (hp - 2304#64) ext1 ⋆ R,
          hb10, hlen10, hw10, hnd10, hdm_eq0, hcl_eq0, rfl,
          fun l hl => Proofs.Dense.arenaWatchLargePairs_eq_nil_of_bin
            (compactUnmapBinSliceOk_no_large (hbin10.slices l (hcv_nat ▸ hl))),
          ?_, hm10_rw, ?_⟩
        · intro r hr
          exact ⟨by have hng := har10.no_garb r hr; exact hng, har10.no_shrk r hr⟩
        · intro ok wlen11 wu11 oom11 arena11 wvec11 wstk11 ws11 m11 _h11 _vs11
            hb11 hlen11 hw11 hwat11 hnd11 href11 _ _ hm11
          let h11 := ((h10.set_wlen wlen11).set_wusable wu11).set_oom oom11
          let vs11 : ArrVals :=
            { vs10 with arena := arena11, watch_vec := wvec11, watch_stk := wstk11, wsort := ws11 }
          have hfr11 := hfr_step (h' := h11) rfl rfl rfl rfl rfl rfl
          have hll11 : LastLearnedWf h11.arena_len.toNat vs11.arena vs11.last_learned := by
            intro i hi
            rcases hll10 i hi with hz | hmem
            · exact Or.inl hz
            · right
              change (vs10.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈
                arenaClauseRefs vs11.arena h11.arena_len.toNat
              rw [href11]; exact hmem
          have hm11' : (Eq (h11.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h11 compactArrs vs11 ⋆ F hp h11 ⋆ R) m11 :=
            sep_cast hm11 (by ac_rfl)
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hQ 1#64 h11 ext1 vs11 m11 hm6g hw2a hfr11 hb11 hlen11
                  ⟨stateClausesCore h10 vs10, hw11⟩ hwat11 (hnd11 hnd10) hll11 hdm_eq0
                  (hcl_post hcl_eq0) (Or.inr (Or.inl rfl))
                  (by rw [show h11.cur_vars = ncv from hcv_eq]; exact hncv_le_h)
                  hfu_le (fun h20 => by cases h20) (fun _ => hcl_eq0) hm11'
            · ftactic =>
                rename_i m12 hm12
                let h12 := h11.set_oom 1#64
                have hfr12 := hfr_step (h' := h12) rfl rfl rfl rfl rfl rfl
                have hlen12 : ArrLensOk h12 compactArrs vs11 := by
                  intro a ha
                  rw [(CompactCfgCompat.of_cfgEq (show h11.CfgEq h12 from rfl)).expectedArrLen_eq a]
                  exact hlen11 a ha
                have hwat12 : ModeWatchesInv (stateClausesCore h10 vs10) h12.cur_vars.toNat
                    h12.arena_len.toNat h12.wlen.toNat h12.dense_mode vs11.arena
                    vs11.watch_vec vs11.watch_stk := hw11.watches
                have hw12 : CoreWitnessInv F0 (stateClausesCore h10 vs10) h12 vs11 :=
                  { hw11 with watches := hwat12 }
                have hm12' : (Eq (h12.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                    ArrSet h12 compactArrs vs11 ⋆ F hp h12 ⋆ R) m12 := by
                  rw [ArrSet.congr_hdr (show h12.CfgEq h11 from rfl)]
                  have hsw : (F hp h11 ⋆ (Eq (h12.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                      ArrSet h11 compactArrs vs11 ⋆ R)) m12 := sep_cast hm12 (by ac_rfl)
                  exact sep_cast (sep_mono (fun y hy => hF hp h11 h12 y
                    (CompactFrameRel.of_set_oom h11 1#64) hy) hsw) (by ac_rfl)
                exact hQ 0#64 h12 ext1 vs11 m12 hm6g hw2a hfr12 (compactHdrBounds_set_oom hb11)
                  hlen12 ⟨stateClausesCore h10 vs10, hw12⟩
                  (Proofs.Dense.denseWatchLargeOk_set_oom hwat11)
                  (hnd11 hnd10) hll11 hdm_eq0
                  (hcl_post hcl_eq0) (Or.inl rfl)
                  (by rw [show h12.cur_vars = ncv from hcv_eq]; exact hncv_le_h)
                  hfu_le (fun h20 => by cases h20) (fun h1c => by cases h1c) hm12'

private theorem compact_post_vars_phase {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {needWit : Bool}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hcal : CompactCallees Γ F needWit ExtRel)
    {hp : BitVec 64} {h h1 h8 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs3 vs7 vs8 : ArrVals} {R : Mem 64 → Prop}
    {ncv ast al7 wl7 : BitVec 64} {m8 : Mem 64}
    (hmx_lt : h8.max_vars.toNat < 2 * dimacsBound)
    (hac_lt : h8.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h8.wcap.toNat < 2 * dimacsBound)
    (hext_cap : h8.extend_cap.toNat < dimacsBound)
    (hdel_cap : h8.delayed_cap.toNat < dimacsBound)
    (hncv_max : ncv.toNat ≤ h8.max_vars.toNat)
    (hal_le : al7.toNat ≤ h8.arena_cap.toNat)
    (hwl_le : wl7.toNat ≤ h8.wcap.toNat)
    (h8_cv : h8.cur_vars = ncv) (h8_al : h8.arena_len = al7) (h8_wl : h8.wlen = wl7)
    (hte8 : h8.trail_end = 0#64) (hpr8 : h8.propagated = 0#64) (hcl8 : h8.cur_level = 0#64)
    (hinc8 : h8.inconsistent = 0#64) (hdm8 : h8.dense_mode = h1.dense_mode)
    (hfu8 : h8.fuel.toNat ≤ h.fuel.toNat) (hel8 : h8.extend_len.toNat ≤ h8.extend_cap.toNat)
    (hdm1 : h1.dense_mode = 0#64)
    (hncv_le : ncv.toNat ≤ h1.cur_vars.toNat)
    (hncv_h : ncv.toNat ≤ h.cur_vars.toNat)
    (hw2a_1 : ExtRel ext ext1) (hm6_1 : M6Geom hp ext1)
    (hfr8 : if needWit then CompactCfgCompat h h8 else CompactHdrFrame h h8)
    (hlen8 : ArrLensOk h8 compactArrs vs8)
    (hext_u : ExtUnsatSound F0 h1.cur_vars.toNat F_cur)
    (hpost7_u : ast = 2#64 → F0.Unsat)
    (hpost7_bin : CompactUnmapBinsOk ncv.toNat vs3.work_stk2 F_cur
      h1.cur_vars.toNat wl7.toNat vs7.watch_vec vs7.watch_stk)
    (hpost7_ar : CompactArenaOk ncv.toNat vs3.work_stk2 F_cur al7.toNat vs7.arena)
    (hpost7_ll : LastLearnedWf al7.toNat vs7.arena vs7.last_learned)
    (hwv8 : vs8.watch_vec = vs7.watch_vec) (hws8 : vs8.watch_stk = vs7.watch_stk)
    (har8 : vs8.arena = vs7.arena) (hll8 : vs8.last_learned = vs7.last_learned)
    (hft8 : (vs8.frame_trail[0]?.getD 0#32).toNat = 0)
    (hvals8 : ∀ l < 2 * ncv.toNat, vs8.values[l]?.getD 0#8 = 0#8)
    (hm8 : (Eq (h8.At hp) ⋆ ArrSet h8 compactArrs vs8 ⋆ F hp h8 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ R)) m8)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → ExtRel ext ext' →
      (if needWit then CompactCfgCompat h h' else CompactHdrFrame h h') →
      CompactHdrBounds h' → ArrLensOk h' compactArrs vs' →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned → h'.dense_mode = 0#64 →
      (if needWit then
        ∀ L, 1 ≤ L → L ≤ h'.cur_level.toNat →
          (vs'.frame_dec[L]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat
       else
        h'.cur_level = 0#64 ∨
          (h'.cur_level.toNat ≤ h.cur_level.toNat ∧ h'.cur_vars = h.cur_vars ∧
            vs'.frame_dec = vs3.frame_dec)) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      h'.cur_vars.toNat ≤ h.cur_vars.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) → (r = 1#64 → h'.cur_level = 0#64) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆ F hp h' ⋆ R) m' →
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
      m8 := by
  have hq_ok8 : CompactQueueOk ncv vs8.q_stamp vs8.q_prev vs8.q_next vs8.wsort := by
    have hqs8 : vs8.q_stamp.length = h8.max_vars.toNat := hlen8 .q_stamp (by decide)
    have hqp8 : vs8.q_prev.length = h8.max_vars.toNat := hlen8 .q_prev (by decide)
    have hqn8 : vs8.q_next.length = h8.max_vars.toNat := hlen8 .q_next (by decide)
    have hws8' : vs8.wsort.length = 2 * h8.max_vars.toNat := hlen8 .wsort (by decide)
    have hd8 := hmx_lt; unfold dimacsBound at hd8
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hncv_le_q : ncv.toNat ≤ h8.cur_vars.toNat := by rw [h8_cv]; exact Nat.le_refl _
  refine wp_call_of_spec _ _ (hcal.queue _ _ _ X ?_)
  cases needWit
  · refine ⟨h8, vs8, array64 (hp - 2304#64) ext1 ⋆ R, trivial, hncv_le_q, hq_ok8, hlen8, hm8,
      fun qf9 ql9 qsi9 qss9 qcs9 qs9 qp9 qn9 ws9 m9 hqs9 hqp9 hqn9 hws9 hm9 => ?_⟩
    dsimp only [Arg.val] at hm9
    let h9 := compactQueueUpdHdr h8 qf9 ql9 qsi9 qss9 qcs9
    let vs9 : ArrVals :=
      { vs8 with q_stamp := qs9, q_prev := qp9, q_next := qn9, wsort := ws9 }
    have hlen9 : ArrLensOk h9 compactArrs vs9 := by
      intro a ha
      have hcmp89 : CompactCfgCompat h8 h9 := CompactCfgCompat.of_cfgEq rfl
      rw [hcmp89.expectedArrLen_eq a]
      cases a with
      | q_stamp => exact hqs9.trans (hlen8 .q_stamp (by decide))
      | q_prev => exact hqp9.trans (hlen8 .q_prev (by decide))
      | q_next => exact hqn9.trans (hlen8 .q_next (by decide))
      | wsort => exact hws9.trans (hlen8 .wsort (by decide))
      | _ => exact hlen8 _ ha
    have hhp_ok9 : CompactHeapOk ncv vs9.score vs9.heap vs9.pos := by
      have hsc9 : vs9.score.length = h9.max_vars.toNat := hlen9 .score (by decide)
      have hhp9 : vs9.heap.length = h9.max_vars.toNat := hlen9 .heap (by decide)
      have hps9 : vs9.pos.length = h9.max_vars.toNat := hlen9 .pos (by decide)
      have hncv_9 : ncv.toNat ≤ h9.max_vars.toNat := hncv_max
      have hd9 : h9.max_vars.toNat < 2 * dimacsBound := hmx_lt
      unfold dimacsBound at hd9
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hncv_le_hp : ncv.toNat ≤ h9.cur_vars.toNat := hncv_le_q
    refine wp_call_of_spec _ _ (hcal.heap _ _ _ X ?_)
    refine ⟨h9, vs9, array64 (hp - 2304#64) ext1 ⋆ R, trivial, hncv_le_hp, hhp_ok9, hlen9, hm9,
      fun hp10 ps10 m10 hhp10 hps10 hm10 => ?_⟩
    dsimp only [Arg.val] at hm10
    let h10 := h9.set_heap_len ncv
    let vs10 := { vs9 with heap := hp10, pos := ps10 }
    have hlen10 : ArrLensOk h10 compactArrs vs10 := by
      intro a ha
      have hcmp910 : CompactCfgCompat h9 h10 := CompactCfgCompat.of_cfgEq rfl
      rw [hcmp910.expectedArrLen_eq a]
      cases a with
      | heap => exact hhp10.trans (hlen9 .heap (by decide))
      | pos => exact hps10.trans (hlen9 .pos (by decide))
      | _ => exact hlen9 _ ha
    have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet h10 compactArrs vs10 ⋆ F hp h10 ⋆ R) m10 := sep_cast hm10 (by ac_rfl)
    have hfr10 : CompactHdrFrame h h10 :=
      hfr8.trans (CompactHdrFrame.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have h10_cv : h10.cur_vars = ncv := by
      dsimp only [h10, h9]; unfold compactQueueUpdHdr; exact h8_cv
    have h10_al : h10.arena_len = al7 := by
      dsimp only [h10, h9]; unfold compactQueueUpdHdr; exact h8_al
    have h10_wl : h10.wlen = wl7 := by
      dsimp only [h10, h9]; unfold compactQueueUpdHdr; exact h8_wl
    have hcmp810 : CompactCfgCompat h8 h10 := by
      dsimp only [h10, h9]; unfold compactQueueUpdHdr; exact CompactCfgCompat.of_cfgEq rfl
    refine compact_post_arena hcal.frame (needWit := false) hcal.rewatch
      (h := h) (h10 := h10) (vs3 := vs3) (vs10 := vs10)
      (hmx_lt := hcmp810.max_vars_eq ▸ hmx_lt)
      (hac_lt := hcmp810.arena_cap_eq ▸ hac_lt)
      (hwc_lt := hcmp810.wcap_eq ▸ hwc_lt)
      (hext_cap := hcmp810.extend_cap_eq ▸ hext_cap)
      (hdel_cap := hcmp810.delayed_cap_eq ▸ hdel_cap)
      (by rw [h10_cv, hcmp810.max_vars_eq]; exact hncv_max)
      (by rw [h10_al, hcmp810.arena_cap_eq]; exact hal_le)
      (by rw [h10_wl, hcmp810.wcap_eq]; exact hwl_le) hte8 hpr8 hcl8 hinc8
      (hdm8.trans hdm1) h10_cv hncv_le hncv_h hfu8 hel8 hw2a_1 hm6_1 hfr10 hlen10
      hext_u hpost7_u ?_ ?_ ?_ ?_ ?_ hm10' hQ
    · change CompactUnmapBinsOk ncv.toNat vs3.work_stk2 F_cur
        h1.cur_vars.toNat h10.wlen.toNat vs10.watch_vec vs10.watch_stk
      rw [hwv8, hws8, h10_wl]; exact hpost7_bin
    · change CompactArenaOk ncv.toNat vs3.work_stk2 F_cur h10.arena_len.toNat vs10.arena
      rw [har8, h10_al]; exact hpost7_ar
    · change LastLearnedWf h10.arena_len.toNat vs10.arena vs10.last_learned
      rw [har8, hll8, h10_al]; exact hpost7_ll
    · exact hft8
    · exact hvals8
  · have hb8_d : DenseHdrBounds h8 :=
      ⟨hmx_lt, hac_lt, hwc_lt, h8_cv ▸ hncv_max, h8_al ▸ hal_le, h8_wl ▸ hwl_le,
       hte8 ▸ Nat.zero_le _, hpr8 ▸ hte8 ▸ Nat.le_refl _⟩
    refine ⟨h8, vs8, array64 (hp - 2304#64) ext1 ⋆ R, hb8_d, hncv_le_q, hq_ok8, hlen8, hm8,
      fun h9 vs9 m9 hlen9 hpres9 hm9 => ?_⟩
    dsimp only [Arg.val] at hm9
    have hcmp89 : CompactCfgCompat h8 h9 := CompactCfgCompat.of_cfgEq hpres9.cfg
    have hmx_9 : h9.max_vars.toNat < 2 * dimacsBound := hcmp89.max_vars_eq ▸ hmx_lt
    have hhp_ok9 : CompactHeapOk ncv vs9.score vs9.heap vs9.pos := by
      have hsc9 : vs9.score.length = h9.max_vars.toNat := hlen9 .score (by decide)
      have hhp9 : vs9.heap.length = h9.max_vars.toNat := hlen9 .heap (by decide)
      have hps9 : vs9.pos.length = h9.max_vars.toNat := hlen9 .pos (by decide)
      have hncv_9 : ncv.toNat ≤ h9.max_vars.toNat := hcmp89.max_vars_eq ▸ hncv_max
      have hd9 := hmx_9; unfold dimacsBound at hd9
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hncv_le_hp : ncv.toNat ≤ h9.cur_vars.toNat := by
      rw [hpres9.cur_vars]; exact hncv_le_q
    have hb9_d : DenseHdrBounds h9 :=
      ⟨hmx_9, hcmp89.arena_cap_eq ▸ hac_lt, hcmp89.wcap_eq ▸ hwc_lt,
       hpres9.cur_vars ▸ h8_cv ▸ hcmp89.max_vars_eq ▸ hncv_max,
       hpres9.arena_len ▸ h8_al ▸ hcmp89.arena_cap_eq ▸ hal_le,
       hpres9.wlen ▸ h8_wl ▸ hcmp89.wcap_eq ▸ hwl_le,
       hpres9.trail_end ▸ hte8 ▸ Nat.zero_le _,
       (by rw [hpres9.propagated, hpres9.trail_end, hpr8, hte8]; exact Nat.le_refl _)⟩
    refine wp_call_of_spec _ _ (hcal.heap _ _ _ X ?_)
    refine ⟨h9, vs9, array64 (hp - 2304#64) ext1 ⋆ R, hb9_d, hncv_le_hp, hhp_ok9, hlen9, hm9,
      fun h10 vs10 m10 hlen10 hpres10 hm10 => ?_⟩
    dsimp only [Arg.val] at hm10
    have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet h10 compactArrs vs10 ⋆ F hp h10 ⋆ R) m10 := sep_cast hm10 (by ac_rfl)
    have hcmp810 : CompactCfgCompat h8 h10 :=
      hcmp89.trans (CompactCfgCompat.of_cfgEq hpres10.cfg)
    have hcmp_h10 : CompactCfgCompat h h10 := hfr8.trans hcmp810
    have hmx_10 : h10.max_vars.toNat < 2 * dimacsBound := hcmp810.max_vars_eq ▸ hmx_lt
    have hac_10 : h10.arena_cap.toNat < 2 * dimacsBound := hcmp810.arena_cap_eq ▸ hac_lt
    have hwc_10 : h10.wcap.toNat < 2 * dimacsBound := hcmp810.wcap_eq ▸ hwc_lt
    have hext_10 : h10.extend_cap.toNat < dimacsBound := hcmp810.extend_cap_eq ▸ hext_cap
    have hdel_10 : h10.delayed_cap.toNat < dimacsBound := hcmp810.delayed_cap_eq ▸ hdel_cap
    have hcv10 : h10.cur_vars = ncv := hpres10.cur_vars.trans (hpres9.cur_vars.trans h8_cv)
    have hal10 : h10.arena_len = al7 := hpres10.arena_len.trans (hpres9.arena_len.trans h8_al)
    have hwl10 : h10.wlen = wl7 := hpres10.wlen.trans (hpres9.wlen.trans h8_wl)
    have hte10 : h10.trail_end = 0#64 := hpres10.trail_end.trans (hpres9.trail_end.trans hte8)
    have hpr10 : h10.propagated = 0#64 :=
      hpres10.propagated.trans (hpres9.propagated.trans hpr8)
    have hcl10 : h10.cur_level = 0#64 := hpres10.cur_level.trans (hpres9.cur_level.trans hcl8)
    have hinc10 : h10.inconsistent = 0#64 :=
      hpres10.inconsistent.trans (hpres9.inconsistent.trans hinc8)
    have hdm10 : h10.dense_mode = 0#64 :=
      hpres10.dense_mode.trans (hpres9.dense_mode.trans (hdm8.trans hdm1))
    have hfu10 : h10.fuel.toNat ≤ h.fuel.toNat := by
      rw [hpres10.fuel, hpres9.fuel]; exact hfu8
    have hel10 : h10.extend_len.toNat ≤ h10.extend_cap.toNat := by
      rw [hpres10.extend_len, hpres9.extend_len, hcmp810.extend_cap_eq]; exact hel8
    refine compact_post_arena hcal.frame (needWit := true) hcal.rewatch
      (h := h) (h10 := h10) (vs3 := vs3) (vs10 := vs10)
      hmx_10 hac_10 hwc_10 hext_10 hdel_10
      (by rw [hcv10, hcmp810.max_vars_eq]; exact hncv_max)
      (by rw [hal10, hcmp810.arena_cap_eq]; exact hal_le)
      (by rw [hwl10, hcmp810.wcap_eq]; exact hwl_le)
      hte10 hpr10 hcl10 hinc10 hdm10 hcv10 hncv_le hncv_h hfu10 hel10
      hw2a_1 hm6_1 hcmp_h10 hlen10 hext_u hpost7_u ?_ ?_ ?_ ?_ ?_ hm10' hQ
    · change CompactUnmapBinsOk ncv.toNat vs3.work_stk2 F_cur
        h1.cur_vars.toNat h10.wlen.toNat vs10.watch_vec vs10.watch_stk
      rw [hpres10.watch_vec, hpres9.watch_vec, hwv8,
        hpres10.watch_stk, hpres9.watch_stk, hws8, hwl10]
      exact hpost7_bin
    · change CompactArenaOk ncv.toNat vs3.work_stk2 F_cur h10.arena_len.toNat vs10.arena
      rw [hpres10.arena, hpres9.arena, har8, hal10]; exact hpost7_ar
    · change LastLearnedWf h10.arena_len.toNat vs10.arena vs10.last_learned
      rw [hpres10.arena, hpres9.arena, har8,
        hpres10.last_learned, hpres9.last_learned, hll8, hal10]
      exact hpost7_ll
    · rw [hpres10.frame_trail0, hpres9.frame_trail0]; exact hft8
    · intro l hl; rw [hpres10.values, hpres9.values]; exact hvals8 l hl

/-! ## 2. Framed & Unframed Top-Level WP Theorems -/

private theorem compact_flush_post_hdr {h h1 : FullHdr} {vs vs1 : ArrVals} {needWit : Bool}
    (hb : CompactHdrBounds h) (hb1 : DenseHdrBounds h1)
    (hfr_1 : if needWit then h.CfgEq h1 ∧ h1.cur_vars = h.cur_vars ∧
      h1.extend_len.toNat ≤ h1.extend_cap.toNat else DenseHdrFrame h h1)
    (hpres1 : if needWit then
      ∀ L, 1 ≤ L → L ≤ h1.cur_level.toNat →
        (vs1.frame_dec[L]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat
     else ∀ a ∈ compactArrs, a ∉ compactFlushArrs → vs1 a = vs a)
    (hcl1 : if needWit then True else h1.cur_level.toNat ≤ h.cur_level.toNat) :
    (if needWit then CompactCfgCompat h h1 else CompactHdrFrame h h1) ∧
    h1.cur_vars = h.cur_vars ∧ h1.extend_len.toNat ≤ h1.extend_cap.toNat ∧
    CompactHdrBounds h1 ∧
    (if needWit then
      ∀ L, 1 ≤ L → L ≤ h1.cur_level.toNat →
        (vs1.frame_dec[L]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat
     else
      h1.cur_level = 0#64 ∨
        (h1.cur_level.toNat ≤ h.cur_level.toNat ∧ h1.cur_vars = h.cur_vars ∧
          vs1.frame_dec = vs.frame_dec)) ∧
    (∀ (_ : h1.cur_level = 0#64), if needWit then
      ∀ L, 1 ≤ L → L ≤ h1.cur_level.toNat →
        (vs1.frame_dec[L]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat
     else
      h1.cur_level = 0#64 ∨
        (h1.cur_level.toNat ≤ h.cur_level.toNat ∧ h1.cur_vars = h.cur_vars ∧
          vs1.frame_dec = vs.frame_dec)) := by
  have hfr_c1 : if needWit then CompactCfgCompat h h1 else CompactHdrFrame h h1 := by
    cases needWit <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfr_1 ⊢
    · exact CompactHdrFrame.of_dense hfr_1
    · exact CompactCfgCompat.of_cfgEq hfr_1.1
  have hcv1_eq : h1.cur_vars = h.cur_vars := by
    cases needWit <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfr_1
    · exact hfr_1.cur_vars
    · exact hfr_1.2.1
  have hel1_le : h1.extend_len.toNat ≤ h1.extend_cap.toNat := by
    cases needWit <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfr_1
    · change h1.extend_len.toNat ≤ h1.extend_cap.toNat
      rw [hfr_1.extend_len, show h1.extend_cap = h.extend_cap from
        congrArg FullHdrCfg.extend_cap hfr_1.cfg]
      exact hb.extend_len_le
    · exact hfr_1.2.2
  have hb1_c : CompactHdrBounds h1 := by
    have hc1 : h.CfgEq h1 := by
      cases needWit <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfr_1
      · exact hfr_1.cfg
      · exact hfr_1.1
    have hext_eq : h1.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hc1
    have hdel_eq : h1.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc1
    exact ⟨hb1, hext_eq.symm ▸ hb.extend_cap_lt, hel1_le, hdel_eq.symm ▸ hb.delayed_cap_lt⟩
  have hcl_ret : if needWit then
      ∀ L, 1 ≤ L → L ≤ h1.cur_level.toNat →
        (vs1.frame_dec[L]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat
     else
      h1.cur_level = 0#64 ∨
        (h1.cur_level.toNat ≤ h.cur_level.toNat ∧ h1.cur_vars = h.cur_vars ∧
          vs1.frame_dec = vs.frame_dec) := by
    cases needWit <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpres1 hcl1 ⊢
    · exact Or.inr ⟨hcl1, hcv1_eq, hpres1 .frame_dec (by decide) (by decide)⟩
    · exact hpres1
  have hcl_0_ret : ∀ (h_ret : h1.cur_level = 0#64), if needWit then
      ∀ L, 1 ≤ L → L ≤ h1.cur_level.toNat →
        (vs1.frame_dec[L]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat
     else
      h1.cur_level = 0#64 ∨
        (h1.cur_level.toNat ≤ h.cur_level.toNat ∧ h1.cur_vars = h.cur_vars ∧
          vs1.frame_dec = vs.frame_dec) := by
    intro h_ret
    cases needWit
    · exact Or.inl h_ret
    · intro L h1l hle
      have h0n : h1.cur_level.toNat = 0 := by rw [h_ret]; rfl
      omega
  exact ⟨hfr_c1, hcv1_eq, hel1_le, hb1_c, hcl_ret, hcl_0_ret⟩

/-- Framed canonical FrameCalc WP proof for `kissat_compact` (`compactSpecWith F needWit`). -/
public theorem kissat_compact_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) {needWit : Bool}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hcal : CompactCallees Γ F needWit ExtRel) :
    ∀ a m Q X, compactSpecWith F needWit ExtRel a m Q X →
      Func.wp Γ kissat_compact_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hreq, hm6, hb, hlen, hw, hwat, hnd, hll, hdm, hm, hQ⟩
  unfold Func.wp kissat_compact_body
  have h1016 : h.dense_mode = 0#64 := hdm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hcal.flush _ _ _ X ?_)
      refine ⟨h, F0, ext, vs, R, hreq, hm6, hb.dense, hb.delayed_cap_lt, hlen, hw, hwat,
        hnd, hll, hdm, hm, ?_⟩
      intro r1 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_1 hb1 hlen1 hpres1 hw1 hwat1 hnd1 hll1 hdm1 hcl1 hr1
        hfu1 h20_1 h1_1 hm1
      dsimp only [Arg.val] at hm1 hm6_1
      obtain ⟨hfr_c1, hcv1_eq, _, hb1_c, hcl_ret, hcl_0_ret⟩ :=
        compact_flush_post_hdr hb hb1 hfr_1 hpres1 hcl1
      sym =>
        fsteps_nogrp
        · ftactic =>
            rcases hr1 with rfl | rfl | rfl
            · exact hQ 0#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1 hll1 hdm1
                hcl_ret (Or.inl rfl)
                (hcv1_eq ▸ Nat.le_refl _) hfu1 (fun h20 => by cases h20) (fun h1c => by cases h1c)
                hm1
            · exact absurd rfl (by assumption)
            · exact hQ 20#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1 hll1 hdm1
                hcl_ret (Or.inr (Or.inr rfl))
                (hcv1_eq ▸ Nat.le_refl _) hfu1 h20_1 (fun h1c => by cases h1c) hm1
        · ftactic =>
            have hr1_eq1 : r1 = 1#64 := by assumption
            obtain ⟨hcl_eq0, _⟩ := h1_1 hr1_eq1
            exact hQ 1#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1
              hll1 hdm1 (hcl_0_ret hcl_eq0) (Or.inr (Or.inl rfl))
              (hcv1_eq ▸ Nat.le_refl _) hfu1 (fun h20 => by cases h20) (fun _ => hcl_eq0) hm1
        · ftactic =>
            have hr1_eq1 : r1 = 1#64 := by assumption
            obtain ⟨hcl_eq0, hinc_eq0⟩ := h1_1 hr1_eq1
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
                (array64 (hp - 2304#64) ext1 ⋆ R)) m1 :=
              sep_cast hm1 (by ac_rfl)
            refine wp_call_of_spec _ _ (hcal.mark _ _ _ X ?_)
            have hwat1_w : WatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat
                vs1.arena vs1.watch_vec vs1.watch_stk := by
              have hw := hw1c.watches
              simp only [ModeWatchesInv, hdm1, ↓reduceIte] at hw
              exact hw
            have hml_ok : CompactMarkLiveOk h1 vs1.values vs1.flags vs1.watch_vec
                vs1.watch_stk vs1.arena vs1.work_stk1 :=
              ⟨hmx_1, hac_1, hwc_1, hcv1_le, hal1_le, hwl1_le,
               hlen1 .values (by decide), hlen1 .flags (by decide),
               hlen1 .watch_vec (by decide), hlen1 .watch_stk (by decide),
               hlen1 .arena (by decide), hlen1 .work_stk1 (by decide),
               fun l hl => hwat1_w.layout.bounds l hl⟩
            have hreq1 : compactBridgeReq needWit h1 vs1 := by
              cases needWit
              · trivial
              · exact ⟨⟨F0, F_cur, hw1c⟩, hwat1, fun L h1l hle => by
                  have : h1.cur_level.toNat = 0 := by rw [hcl_eq0]; rfl
                  omega, hnd1, hll1, hdm1, hb1_c.extend_len_le⟩
            refine ⟨h1, vs1, array64 (hp - 2304#64) ext1 ⋆ R, hreq1, hml_ok, hlen1, hm1_carve,
              fun ws1_2 m2 hws1_2 hm2 => ?_⟩
            dsimp only [Arg.val] at hm2
            let vs2 := { vs1 with work_stk1 := ws1_2 }
            have hlen2 : ArrLensOk h1 compactArrs vs2 := by
              intro a ha
              cases a <;> first
                | exact hlen1 _ ha
                | exact hws1_2.trans (hlen1 .work_stk1 (by decide))
            refine wp_call_of_spec _ _ (hcal.map _ _ _ X ?_)
            have hmp_ok : CompactAssignMapOk h1 vs2.values vs2.work_stk1 vs2.work_stk2 := by
              have hvl2 : vs2.values.length = 2 * h1.max_vars.toNat := hlen2 .values (by decide)
              have hw1_2 : vs2.work_stk1.length = 2 * h1.max_vars.toNat :=
                hlen2 .work_stk1 (by decide)
              have hw2_2 : vs2.work_stk2.length = 2 * h1.max_vars.toNat :=
                hlen2 .work_stk2 (by decide)
              unfold dimacsBound at hmx_1
              exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
            refine ⟨h1, vs2, array64 (hp - 2304#64) ext1 ⋆ R,
              (by cases needWit <;> first | trivial | exact hb1_c.dense), hmp_ok, hlen2, hm2,
              fun ncv ws1_3 ws2_3 m3 hws1_3 hws2_3 hbij3 hm3 => ?_⟩
            dsimp only [Arg.val] at hbij3 hm3
            let vs3 := { vs2 with work_stk1 := ws1_3, work_stk2 := ws2_3 }
            have hlen3 : ArrLensOk h1 compactArrs vs3 := by
              intro a ha
              cases a <;> first
                | exact hlen2 _ ha
                | exact hws1_3.trans (hlen2 .work_stk1 (by decide))
                | exact hws2_3.trans (hlen2 .work_stk2 (by decide))
            have hncv_le : ncv.toNat ≤ h1.cur_vars.toNat := hbij3.ncv_le
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hm3' : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                      ArrSet h1 compactArrs vs3 ⋆ F hp h1 ⋆ R) m3 :=
                    sep_cast hm3 (by ac_rfl)
                  exact hQ 1#64 h1 ext1 vs3 m3 hm6_1 hw2a_1 hfr_c1 hb1_c hlen3
                    ⟨F_cur, coreWitnessInv_of_work_ext hw1c⟩
                    (Proofs.Dense.denseWatchLargeOk_congr hwat1 rfl rfl rfl rfl rfl rfl rfl)
                    hnd1 hll1 hdm1 (hcl_0_ret hcl_eq0) (Or.inr (Or.inl rfl))
                    (hcv1_eq ▸ Nat.le_refl _) hfu1 (fun h20 => by cases h20) (fun _ => hcl_eq0) hm3'
              · ftactic =>
                  refine wp_call_of_spec _ _ (hcal.ext _ _ _ X ?_)
                  have hre_ok : CompactRecordExtOk h1 h1.cur_vars ncv vs3.values vs3.work_stk2
                      vs3.extend_stk := by
                    have hvl3 : vs3.values.length = 2 * h1.max_vars.toNat :=
                      hlen3 .values (by decide)
                    have hw2_3 : vs3.work_stk2.length = 2 * h1.max_vars.toNat :=
                      hlen3 .work_stk2 (by decide)
                    have hes3 : vs3.extend_stk.length = h1.extend_cap.toNat :=
                      hlen3 .extend_stk (by decide)
                    have hec := hb1_c.extend_cap_lt
                    unfold dimacsBound at hmx_1 hec
                    exact ⟨by omega, hb1_c.extend_cap_lt, rfl, hncv_le, hb1_c.extend_len_le,
                      by omega, by omega, by omega, by omega, hes3⟩
                  refine ⟨h1, vs3, array64 (hp - 2304#64) ext1 ⋆ R,
                    (by cases needWit <;> first | trivial | exact hb1_c.dense), hre_ok, hlen3, hm3,
                    fun ok4 elen4 extStk4 m4 hext4 hel4 _ hm4 => ?_⟩
                  dsimp only [Arg.val] at hm4
                  let h4 := h1.set_extend_len elen4
                  let vs4 := { vs3 with extend_stk := extStk4 }
                  have hlen4 : ArrLensOk h4 compactArrs vs4 := by
                    intro a ha
                    have hcmp : CompactCfgCompat h1 h4 := CompactCfgCompat.of_cfgEq rfl
                    rw [hcmp.expectedArrLen_eq a]
                    cases a <;> first
                      | exact hlen3 _ ha
                      | exact hext4.trans (hlen3 .extend_stk (by decide))
                  have hfr4 : if needWit then CompactCfgCompat h h4 else CompactHdrFrame h h4 := by
                    cases needWit <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfr_c1 ⊢
                    · exact hfr_c1.trans ⟨CompactCfgCompat.of_cfgEq rfl, rfl, rfl, rfl, rfl, rfl⟩
                    · exact hfr_c1.trans (CompactCfgCompat.of_cfgEq rfl)
                  have hb4 : CompactHdrBounds h4 :=
                    ⟨⟨hmx_1, hac_1, hwc_1, hcv1_le, hal1_le, hwl1_le,
                      hb1_c.dense.trail_end_le, hb1_c.dense.propagated_le⟩,
                     hb1_c.extend_cap_lt, hel4, hb1_c.delayed_cap_lt⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_call_of_spec _ _ (hcal.bins _ _ _ X ?_)
                        have hbn_ok : CompactBinsOk h4 h1.cur_vars ncv vs4.values
                            vs4.work_stk1 vs4.watch_vec vs4.watch_stk :=
                          ⟨hmx_1, hwc_1, rfl, hcv1_le, hncv_le, hwl1_le,
                           hlen4 .values (by decide), hlen4 .work_stk1 (by decide),
                           hlen4 .watch_vec (by decide), hlen4 .watch_stk (by decide)⟩
                        have hreq4 : (if needWit then vs3.work_stk2 = vs4.work_stk2 ∧
                            DenseHdrBounds h4 ∧ CompactBridgeInv h4 vs4 ∧
                            (∃ F0, CoreWitnessInv F0 F_cur h4 vs4) else True) := by
                          cases needWit
                          · trivial
                          · exact ⟨rfl, hb4.dense, ⟨⟨F0, F_cur, coreWitnessInv_of_work_ext hw1c⟩,
                              Proofs.Dense.denseWatchLargeOk_congr hwat1 rfl rfl rfl rfl rfl rfl
                                rfl,
                              fun L h1l hle => by
                                have hcl4 : h4.cur_level.toNat = 0 := by
                                  rw [show h4.cur_level = 0#64 from hcl_eq0]; rfl
                                omega, hnd1, hll1, hdm1, hb4.extend_len_le⟩,
                             ⟨F0, coreWitnessInv_of_work_ext hw1c⟩⟩
                        refine ⟨h4, F_cur, vs3.work_stk2, vs4,
                          array64 (hp - 2304#64) ext1 ⋆ R, hreq4, hbn_ok, hbij3, hwat1_w, hlen4,
                            hm4,
                          fun wu5 nb5 wvec5 wstk5 m5 hwv5 hws5 hbin5 hm5 => ?_⟩
                        dsimp only [Arg.val] at hbin5 hm5
                        let h5 := (h4.set_wusable wu5).set_num_binary nb5
                        let vs5 := { vs4 with watch_vec := wvec5, watch_stk := wstk5 }
                        have hlen5 : ArrLensOk h5 compactArrs vs5 := by
                          intro a ha
                          have hcmp : CompactCfgCompat h4 h5 := CompactCfgCompat.of_cfgEq rfl
                          rw [hcmp.expectedArrLen_eq a]
                          cases a <;> first
                            | exact hlen4 _ ha
                            | exact hwv5.trans (hlen4 .watch_vec (by decide))
                            | exact hws5.trans (hlen4 .watch_stk (by decide))
                        refine wp_call_of_spec _ _ (hcal.defrag _ _ _ X ?_)
                        have hws_ok5 : Learn.WatchSortLengthsOk h5 vs5 :=
                          ⟨hmx_1, hwc_1, hcv1_le, hwl1_le,
                           hlen5 .watch_vec (by decide), hlen5 .watch_stk (by decide),
                           hlen5 .wsort (by decide)⟩
                        have hlay5 : Learn.WatchStackLayout h5 vs5.watch_vec vs5.watch_stk :=
                          ⟨fun l hl => hbin5.layout.bounds l hl,
                           fun l hl hp0 => hbin5.layout.pos_off l hl hp0,
                           fun l1 l2 h1' h2' hn p1 p2 =>
                             hbin5.layout.disjoint l1 l2 h1' h2' hn p1 p2,
                           fun l hl idx hi => hbin5.layout.no_sentinel l hl idx hi⟩
                        have hb5_d : DenseHdrBounds h5 :=
                          ⟨hmx_1, hac_1, hwc_1, hcv1_le, hal1_le, hwl1_le,
                           hb1_c.dense.trail_end_le, hb1_c.dense.propagated_le⟩
                        refine ⟨h5, vs5, array64 (hp - 2304#64) ext1 ⋆ R,
                          (by cases needWit <;> first | trivial | exact hb5_d),
                          hws_ok5, hlay5, hlen5, hm5,
                          fun wvec6 wstk6 wsort6 wlen6 m6 hws_ok6 hlay6 _ hpres6 hm6 => ?_⟩
                        dsimp only [Arg.val] at hm6
                        let h6 := Learn.defragHdr h5 wlen6
                        let vs6 : ArrVals :=
                          { vs5 with watch_vec := wvec6, watch_stk := wstk6, wsort := wsort6 }
                        have hlen6 : ArrLensOk h6 compactArrs vs6 := by
                          intro a ha
                          have hcmp : CompactCfgCompat h5 h6 := CompactCfgCompat.of_cfgEq rfl
                          rw [hcmp.expectedArrLen_eq a]
                          cases a with
                          | watch_vec => exact hws_ok6.watch_vec_len
                          | watch_stk => exact hws_ok6.watch_stk_len
                          | wsort => exact hws_ok6.wsort_len
                          | _ => exact hlen5 _ ha
                        have hbin6 : CompactUnmapBinsOk ncv.toNat vs3.work_stk2 F_cur
                            h1.cur_vars.toNat wlen6.toNat wvec6 wstk6 :=
                          ⟨⟨fun l hl => hlay6.bounds l hl,
                            fun l hl hp0 => hlay6.pos_off l hl hp0,
                            fun l1 l2 h1' h2' hn p1 p2 =>
                              hlay6.disjoint l1 l2 h1' h2' hn p1 p2,
                            fun l hl idx hi => hlay6.no_sentinel l hl idx hi⟩,
                           fun l hl1 hl2 => (hpres6 l hl2).1.trans (hbin5.empty_hi l hl1 hl2),
                           fun l hl => by
                             have hlt5 : l < 2 * h5.cur_vars.toNat := by
                               change l < 2 * h1.cur_vars.toNat; omega
                             rw [(hpres6 l hlt5).1]
                             exact compactUnmapBinSliceOk_relocate
                               (hpres6 l hlt5).2 (hbin5.slices l hl)⟩
                        have har6_pre : CompactArenaPre F0 F_cur ncv.toNat vs3.work_stk2 h6
                            h1.cur_vars vs6.arena vs6.values vs6.work_stk1 vs6.watch_vec
                            vs6.watch_stk vs6.last_learned vs6.wsort :=
                          ⟨hmx_1, hac_1, hwc_1, rfl, hcv1_le, hal1_le, hws_ok6.wlen_le,
                           hlen6 .arena (by decide), hlen6 .values (by decide),
                           hlen6 .work_stk1 (by decide), hlen6 .watch_vec (by decide),
                           hlen6 .watch_stk (by decide), hlen6 .last_learned (by decide),
                           hlen6 .wsort (by decide), hw1c.ext_sound, hw1c.arena, hnd1, hdm1,
                           hcl_eq0, hncv_le, hbij3, hw1c.vals_domain,
                           fun l hl hf =>
                             coreWitnessInv_vals_false_entails hw1c hcl_eq0 hl hf,
                           hbin6⟩
                        refine wp_call_of_spec _ _ (hcal.arena _ _ _ X ?_)
                        refine ⟨h6, F0, F_cur, ncv.toNat, vs3.work_stk2, vs6,
                          array64 (hp - 2304#64) ext1 ⋆ R,
                          (by cases needWit <;> first | trivial | rfl), har6_pre, hlen6, hm6,
                          fun ast al7 fred7 ni7 nr7 wl7 wu7 nb7 oom7 ar7 wvec7 wstk7 ll7 ws7
                            m7 hpost7 hm7 => ?_⟩
                        dsimp only [Arg.val] at hm7
                        let h7 := compactArenaUpdHdr h6 al7 fred7 ni7 nr7 wl7 wu7 nb7 oom7
                        let vs7 : ArrVals :=
                          { vs6 with
                            arena := ar7, watch_vec := wvec7, watch_stk := wstk7,
                            last_learned := ll7, wsort := ws7 }
                        have hlen7 : ArrLensOk h7 compactArrs vs7 := by
                          intro a ha
                          have hcmp : CompactCfgCompat h6 h7 := CompactCfgCompat.of_cfgEq rfl
                          rw [hcmp.expectedArrLen_eq a]
                          cases a with
                          | arena => exact hpost7.ar_len.trans (hlen6 .arena (by decide))
                          | watch_vec =>
                              exact hpost7.wvec_len.trans (hlen6 .watch_vec (by decide))
                          | watch_stk =>
                              exact hpost7.wstk_len.trans (hlen6 .watch_stk (by decide))
                          | last_learned => exact hpost7.ll_len
                          | wsort => exact hpost7.ws_len.trans (hlen6 .wsort (by decide))
                          | _ => exact hlen6 _ ha
                        refine wp_call_of_spec _ _ (hcal.vars _ _ _ X ?_)
                        have hinv_lt : ∀ nv < ncv.toNat,
                            (vs7.work_stk2[nv]?.getD 0#32).toNat < h1.cur_vars.toNat := by
                          intro nv hnv
                          obtain ⟨ov, hov, _, _, hinv_ov, _⟩ := hbij3.inv_ok nv hnv
                          change (vs3.work_stk2[nv]?.getD 0#32).toNat < h1.cur_vars.toNat
                          rw [hinv_ov, Option.getD_some,
                            bv32_ofNat_toNat (by unfold dimacsBound at hmx_1; omega)]
                          exact hov
                        have h7_cfg : h4.CfgEq h7 := by
                          dsimp only [h7, h6, h5, compactArenaUpdHdr, Learn.defragHdr]; rfl
                        have h7_mv : h7.max_vars = h1.max_vars := by
                          dsimp only [h7, h6, h5, compactArenaUpdHdr, Learn.defragHdr]; rfl
                        cases needWit
                        · refine ⟨h7, vs7, array64 (hp - 2304#64) ext1 ⋆ R, trivial, hmx_1, rfl,
                            hcv1_le, hncv_le, hlen7, hinv_lt, hm7,
                            fun tgt8 bst8 vs8 m8 hlen8 hpres8 hft8 _ hvals8 hws2_8 hm8 => ?_⟩
                          dsimp only [Arg.val] at hm8
                          let h8 := compactVarsUpdHdr h7 ncv tgt8 bst8
                          have hncv_max : ncv.toNat ≤ h7.max_vars.toNat :=
                            Nat.le_trans hncv_le hcv1_le
                          have hcmp78 : CompactCfgCompat h7 h8 :=
                            compactVarsUpdHdr_compat hncv_max
                          have hmx_8 : h8.max_vars.toNat < 2 * dimacsBound :=
                            hcmp78.max_vars_eq ▸ hmx_1
                          have hf47 : CompactHdrFrame h4 h7 :=
                            ⟨CompactCfgCompat.of_cfgEq h7_cfg,
                             by dsimp only [h7, h6, h5, compactArenaUpdHdr, Learn.defragHdr]; rfl,
                             by dsimp only [h7, h6, h5, compactArenaUpdHdr, Learn.defragHdr]; rfl,
                             by dsimp only [h7, h6, h5, compactArenaUpdHdr, Learn.defragHdr]; rfl,
                             by dsimp only [h7, h6, h5, compactArenaUpdHdr, Learn.defragHdr]; rfl,
                             by dsimp only [h7, h6, h5, compactArenaUpdHdr, Learn.defragHdr]; rfl⟩
                          have hfr78 : CompactHdrFrame h7 h8 :=
                            ⟨hcmp78,
                             by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> rfl,
                             by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> rfl,
                             by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> rfl,
                             by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> rfl,
                             by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> rfl⟩
                          have hfr8 : CompactHdrFrame h h8 := (hfr4.trans hf47).trans hfr78
                          have h8_cv : h8.cur_vars = ncv := by
                            dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl
                          have h8_al : h8.arena_len = al7 := by
                            dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl
                          have h8_wl : h8.wlen = wl7 := by
                            dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl
                          have hft_len : 0 < vs7.frame_trail.length := by
                            have h0 : vs7.frame_trail.length = h7.max_vars.toNat + 1 :=
                              hlen7 .frame_trail (by decide)
                            omega
                          refine compact_post_vars_phase (needWit := false) hcal
                            (h := h) (h1 := h1) (h8 := h8)
                            (vs3 := vs3) (vs7 := vs7) (vs8 := vs8)
                            hmx_8 (hcmp78.arena_cap_eq ▸ hac_1) (hcmp78.wcap_eq ▸ hwc_1)
                            (hcmp78.extend_cap_eq ▸ hb1_c.extend_cap_lt)
                            (hcmp78.delayed_cap_eq ▸ hb1_c.delayed_cap_lt)
                            (hcmp78.max_vars_eq ▸ hncv_max)
                            (hcmp78.arena_cap_eq ▸ hpost7.al_le)
                            (hcmp78.wcap_eq ▸ hpost7.wl_le)
                            h8_cv h8_al h8_wl
                            (by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> rfl)
                            (by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> rfl)
                            (by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> rfl)
                            (by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> exact hinc_eq0)
                            (by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> rfl)
                            (by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> exact hfu1)
                            (by dsimp only [h8]; unfold compactVarsUpdHdr; dsimp only
                                split <;> exact hel4)
                            hdm1 hncv_le (by rw [← hcv1_eq]; exact hncv_le) hw2a_1 hm6_1
                            hfr8 hlen8 hw1c.ext_sound hpost7.unsat_of_2 hpost7.bins_ok
                            hpost7.arena_ok hpost7.last_learned_wf
                            (hpres8 .watch_vec (by decide) (by decide))
                            (hpres8 .watch_stk (by decide) (by decide))
                            (hpres8 .arena (by decide) (by decide))
                            (hpres8 .last_learned (by decide) (by decide))
                            (by rw [hft8, List.getElem?_set_self hft_len, Option.getD_some]; rfl)
                            (fun l hl => hvals8 l
                              (by rw [h7_mv]
                                  exact Nat.lt_of_lt_of_le hl
                                    (Nat.mul_le_mul_left 2 (Nat.le_trans hncv_le hcv1_le)))
                              (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hncv_le)))
                            hm8 (fun r h' ext' vs' m' hg hw2a' hfr' hb' hlen' hw' hwat' hnd' hll'
                              hdm' hcl' hr hcv' hfu' h20' h1' hm' => by
                              have hfd1_eq : vs1.frame_dec = vs.frame_dec := by
                                simp only [Bool.false_eq_true, ↓reduceIte] at hpres1
                                exact hpres1 .frame_dec (by decide) (by decide)
                              exact hQ r h' ext' vs' m' hg hw2a' hfr' hb' hlen' hw' hwat' hnd' hll'
                                hdm' (hcl'.imp id fun x => ⟨x.1, x.2.1, x.2.2.trans hfd1_eq⟩)
                                hr hcv' hfu' h20' h1' hm')
                        · have hb7_d : DenseHdrBounds h7 :=
                            ⟨hmx_1, hac_1, hwc_1, hcv1_le, hpost7.al_le, hpost7.wl_le,
                             hb1_c.dense.trail_end_le, hb1_c.dense.propagated_le⟩
                          refine ⟨h7, vs7, array64 (hp - 2304#64) ext1 ⋆ R, hb7_d, hmx_1, rfl,
                            hcv1_le, hncv_le, hlen7, hinv_lt, hm7,
                            fun h8 vs8 m8 hlen8 hpost8 hm8 => ?_⟩
                          dsimp only [Arg.val] at hm8
                          have hcmp78 := hpost8.compat
                          have hncv_max : ncv.toNat ≤ h8.max_vars.toNat := by
                            rw [hcmp78.max_vars_eq]; exact Nat.le_trans hncv_le hcv1_le
                          have hfu8 : h8.fuel.toNat ≤ h.fuel.toNat := by
                            rw [hpost8.fuel]; exact hfu1
                          have hel8 : h8.extend_len.toNat ≤ h8.extend_cap.toNat := by
                            rw [hpost8.extend_len, hcmp78.extend_cap_eq]; exact hel4
                          have hfr4_t : CompactCfgCompat h h4 := by
                            simpa only [Bool.false_eq_true, ↓reduceIte] using hfr4
                          refine compact_post_vars_phase (needWit := true) hcal
                            (h := h) (h1 := h1) (h8 := h8)
                            (vs3 := vs3) (vs7 := vs7) (vs8 := vs8)
                            (hcmp78.max_vars_eq ▸ hmx_1)
                            (hcmp78.arena_cap_eq ▸ hac_1) (hcmp78.wcap_eq ▸ hwc_1)
                            (hcmp78.extend_cap_eq ▸ hb1_c.extend_cap_lt)
                            (hcmp78.delayed_cap_eq ▸ hb1_c.delayed_cap_lt)
                            hncv_max (hcmp78.arena_cap_eq ▸ hpost7.al_le)
                            (hcmp78.wcap_eq ▸ hpost7.wl_le)
                            hpost8.cur_vars hpost8.arena_len hpost8.wlen hpost8.trail_end
                            hpost8.propagated hpost8.cur_level
                            (hpost8.inconsistent.trans hinc_eq0)
                            hpost8.dense_mode hfu8 hel8 hdm1 hncv_le
                            (by rw [← hcv1_eq]; exact hncv_le) hw2a_1 hm6_1
                            (hfr4_t.trans ((CompactCfgCompat.of_cfgEq h7_cfg).trans hcmp78))
                            hlen8 hw1c.ext_sound hpost7.unsat_of_2 hpost7.bins_ok
                            hpost7.arena_ok hpost7.last_learned_wf
                            hpost8.watch_vec hpost8.watch_stk hpost8.arena hpost8.last_learned
                            hpost8.frame_trail0
                            (fun l hl => hpost8.vals_zero l
                              (by rw [h7_mv]
                                  exact Nat.lt_of_lt_of_le hl
                                    (Nat.mul_le_mul_left 2 (Nat.le_trans hncv_le hcv1_le)))
                              (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hncv_le)))
                            hm8 hQ
                    · ftactic =>
                        have hm4' : (Eq (h4.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                            ArrSet h4 compactArrs vs4 ⋆ F hp h4 ⋆ R) m4 :=
                          sep_cast hm4 (by ac_rfl)
                        have hcl_r : if needWit then
                            ∀ L, 1 ≤ L → L ≤ h4.cur_level.toNat →
                              (vs4.frame_dec[L]?.getD 0#32).toNat < 2 * h4.cur_vars.toNat
                           else
                            h4.cur_level = 0#64 ∨
                              (h4.cur_level.toNat ≤ h.cur_level.toNat ∧ h4.cur_vars = h.cur_vars ∧
                                vs4.frame_dec = vs.frame_dec) := by
                          cases needWit
                          · exact Or.inl hcl_eq0
                          · intro L h1l hle
                            have h0n : h4.cur_level.toNat = 0 := by
                              change h1.cur_level.toNat = 0; rw [hcl_eq0]; rfl
                            omega
                        exact hQ 1#64 h4 ext1 vs4 m4 hm6_1 hw2a_1 hfr4 hb4 hlen4
                          ⟨F_cur, coreWitnessInv_of_work_ext hw1c⟩
                          (Proofs.Dense.denseWatchLargeOk_congr hwat1 rfl rfl rfl rfl rfl rfl rfl)
                          hnd1 hll1 hdm1 hcl_r (Or.inr (Or.inl rfl))
                          (show h4.cur_vars.toNat ≤ h.cur_vars.toNat from hcv1_eq ▸ Nat.le_refl _)
                          hfu1 (fun h20 => by cases h20) (fun _ => hcl_eq0) hm4'

/-- Canonical FrameCalc WP proof for `kissat_compact` (`compactSpec`). -/
public theorem kissat_compact_wp (Γ : Env)
    (hfl : Γ.Has "kissat_compact_flush_trail" compactFlushSpec)
    (hmk : Γ.Has "kissat_compact_mark_live" compactMarkLiveSpec)
    (hmp : Γ.Has "kissat_compact_assign_map" compactAssignMapSpec)
    (hre : Γ.Has "kissat_compact_record_extend" compactRecordExtSpec)
    (hbn : Γ.Has "kissat_compact_binaries" compactBinsSpec)
    (hdf : Γ.Has "kissat_defrag_vectors" Learn.defragVectorsSpec)
    (har : Γ.Has "kissat_compact_arena" compactArenaSpec)
    (hvr : Γ.Has "kissat_compact_variables" compactVarsSpec)
    (hqu : Γ.Has "kissat_compact_queue" compactQueueSpec)
    (hhp : Γ.Has "kissat_compact_heap" compactHeapSpec)
    (hrw : Γ.Has "kissat_rewatch_arena" compactRewatchSpec) :
    ∀ a m Q X, compactSpec a m Q X → Func.wp Γ kissat_compact_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd, hll, hdm, hm, hQ⟩
  refine kissat_compact_wp_framed Γ compactEmpFrame (needWit := false)
    (compactCallees_emp hfl hmk hmp hre hbn hdf har hvr hqu hhp hrw)
    (hp, ()) m Q X
    ⟨h, F0, ext, vs, R, trivial, hm6, hb, hlen, hw, hwat, hnd, hll, hdm, ?_, ?_⟩
  · simpa only [compactEmpFrame, sep_emp, Std.ExtHashMap.sep_assoc] using hm
  · intro r h' ext' vs' m' hm6' hw2a hfr hb' hlen' hw' hwat' hnd' hll' hdm' hcl hr hcv
      hfu h20 h1 hm'
    refine hQ r h' ext' vs' m' hm6' hw2a hfr hb' hlen' hw' hwat' hnd' hll' hdm' hcl hr hcv
      hfu h20 h1 ?_
    simpa only [compactEmpFrame, sep_emp, Std.ExtHashMap.sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Compact
