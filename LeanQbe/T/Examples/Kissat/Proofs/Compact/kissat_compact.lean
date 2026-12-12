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
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Compact.CompactTrail0
import LeanQbe.T.Examples.Kissat.Proofs.Compact.CompactPosGuard
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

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
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem csep_upd_frame {H E A S F0 F1 R : Mem 64 → Prop} {m : Mem 64}
    (hF : ∀ y, F0 y → F1 y)
    (hm : (H ⋆ (E ⋆ (A ⋆ (S ⋆ (F0 ⋆ R))))) m) :
    (H ⋆ E ⋆ A ⋆ S ⋆ F1 ⋆ R) m := by
  have hsw : (F0 ⋆ (H ⋆ E ⋆ A ⋆ S ⋆ R)) m := sep_cast hm (by ac_rfl)
  exact sep_cast (sep_mono hF hsw) (by ac_rfl)

private theorem csep_to_callee {H E A S F R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ E ⋆ A ⋆ S ⋆ F ⋆ R) m) :
    (H ⋆ A ⋆ F ⋆ (E ⋆ S ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem csep_from_callee {H E A S F R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A ⋆ F ⋆ (E ⋆ S ⋆ R)) m) :
    (H ⋆ E ⋆ A ⋆ S ⋆ F ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private theorem csep_to_vars {H E A S F R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A ⋆ F ⋆ (E ⋆ S ⋆ R)) m) :
    (H ⋆ A ⋆ S ⋆ F ⋆ (E ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem csep_from_vars {H E A S F R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A ⋆ S ⋆ F ⋆ (E ⋆ R)) m) :
    (H ⋆ A ⋆ F ⋆ (E ⋆ S ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem csep_to_flush {H E A S F R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ E ⋆ A ⋆ S ⋆ F ⋆ R) m) :
    (H ⋆ E ⋆ A ⋆ F ⋆ (S ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem csep_from_flush {H E A S F R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ E ⋆ A ⋆ F ⋆ (S ⋆ R)) m) :
    (H ⋆ E ⋆ A ⋆ S ⋆ F ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private theorem csep_to_clr_loop {H E V L Rsn A S F R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ E ⋆ ((V ⋆ (L ⋆ Rsn)) ⋆ A) ⋆ S ⋆ F ⋆ R) m) :
    (V ⋆ L ⋆ Rsn ⋆ (H ⋆ (E ⋆ A ⋆ S ⋆ F ⋆ R))) m :=
  sep_cast hm (by ac_rfl)

private theorem csep_clr_to_hdr {V L Rsn H Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (V ⋆ L ⋆ Rsn ⋆ (H ⋆ Rest)) m) :
    (H ⋆ (V ⋆ L ⋆ Rsn ⋆ Rest)) m :=
  sep_cast hm (by ac_rfl)

private theorem csep_from_clr_hdr {H V L Rsn E A S F R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (V ⋆ L ⋆ Rsn ⋆ (E ⋆ A ⋆ S ⋆ F ⋆ R))) m) :
    (H ⋆ (E ⋆ (V ⋆ (L ⋆ (Rsn ⋆ (A ⋆ (S ⋆ (F ⋆ R)))))))) m :=
  sep_cast hm (by ac_rfl)

/-! ## 1. Framed Top-Level Contract & Post-Compaction Phase Helpers -/

/-- Framed M6 + `ArrSet` (`28` arrays + `swpSchedRegion`) contract for `kissat_compact(h)`. -/
private noncomputable def compactSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ CompactHdrBounds h ∧
      ArrLensOk h compactArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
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
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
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


private theorem compact_post_root_finish {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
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
    (hte_le : h9.trail_end.toNat ≤ h9.cur_vars.toNat)
    (hpr_le : h9.propagated.toNat ≤ h9.trail_end.toNat)
    (hinc_eq0 : h9.inconsistent = 0#64) (hdm_eq0 : h9.dense_mode = 0#64)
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
    (htw9 : CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h9 vs9)
    (hll9 : LastLearnedWf h9.arena_len.toNat vs9.arena vs9.last_learned)
    (hfro9 : FirstReducibleOk h9.arena_len.toNat h9.first_reducible vs9.arena)
    (hfd9 : FrameDecOk h9 vs9.frame_dec)
    (hgu9 : (vs9.glue_used[23]?.getD 0#32).toNat ≤ h9.max_vars.toNat + 1)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0#8 ∨ vs9.values[l]?.getD 0#8 = 1#8 ∨
      vs9.values[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0xFF#8 ↔ vs9.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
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
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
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
        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())))) m9 := by
  have hb9 : CompactHdrBounds h9 :=
    ⟨⟨hmx_lt, hac_lt, hwc_lt, hcv_le_m, hal_le_c, hwl_le_c, hte_le, hpr_le⟩,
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
        have htw10 : CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h10 vs9 :=
          compactTrailWitness_congr htw9 rfl rfl rfl
        have hw10 := coreWitnessInv_compact_unsat (hast_2 hast2) (h := h10) hbin9 har9 htw10
          hcv_nat hncv_le_old hdm_eq0 hdom9 hneg9
        have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h10 compactArrs vs9 ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10 := by
          rw [ArrSet.congr_hdr (show h10.CfgEq h9 from rfl)]
          exact csep_upd_frame
            (fun y hy => hF hp h9 h10 y (CompactFrameRel.of_set_inconsistent h9 1#64) hy) hm10
        exact hQ 20#64 h10 ext1 vs9 m10 hm6g hw2a hfr10
          (compactHdrBounds_set_inconsistent hb9) hlen10 ⟨[[]], hw10⟩
          (denseWatchLargeOk_of_unmapBins hbin9 hcv_nat)
          hnd9 hll9 hfro9 hfd9 hdm_eq0 hcl_le_h (Or.inr (Or.inr rfl))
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
        have htw10 : CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h10 vs9 :=
          compactTrailWitness_congr htw9 rfl rfl rfl
        have hw10 := coreWitnessInv_compact_build hext_u (h := h10) hbin9 har9 htw10
          hcv_nat hncv_le_old hinc_eq0 hdm_eq0 hdom9 hneg9 hsound9
        have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h10 compactArrs vs9 ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10 := by
          rw [ArrSet.congr_hdr (show h10.CfgEq h9 from rfl)]
          exact csep_upd_frame
            (fun y hy => hF hp h9 h10 y (CompactFrameRel.of_set_oom h9 1#64) hy) hm10
        exact hQ 0#64 h10 ext1 vs9 m10 hm6g hw2a hfr10 (compactHdrBounds_set_oom hb9) hlen10
          ⟨stateClausesCore h10 vs9, hw10⟩
          (denseWatchLargeOk_of_unmapBins hbin9 hcv_nat)
          hnd9 hll9 hfro9 hfd9 hdm_eq0 hcl_le_h (Or.inl rfl)
          (by rw [show h10.cur_vars = ncv from hcv_eq]; exact hncv_le_h)
          hfu_le (fun h20 => by cases h20) (fun _ => hgu9) hm10'

private theorem compact_post_rewatch {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hrw : Γ.Has "kissat_rewatch_arena" (compactRewatchSpecWith F))
    {hp : BitVec 64} {h h9 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs2 vs9 : ArrVals} {R : Mem 64 → Prop}
    {old_cv ncv : BitVec 64} {m9 : Mem 64}
    (hmx_lt : h9.max_vars.toNat < 2 * dimacsBound)
    (hac_lt : h9.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h9.wcap.toNat < 2 * dimacsBound)
    (hext_cap : h9.extend_cap.toNat < dimacsBound)
    (hdel_cap : h9.delayed_cap.toNat < dimacsBound)
    (hcv_le_m : h9.cur_vars.toNat ≤ h9.max_vars.toNat)
    (hal_le_c : h9.arena_len.toNat ≤ h9.arena_cap.toNat)
    (hwl_le_c : h9.wlen.toNat ≤ h9.wcap.toNat)
    (hte_le : h9.trail_end.toNat ≤ h9.cur_vars.toNat)
    (hpr_le : h9.propagated.toNat ≤ h9.trail_end.toNat)
    (hinc_eq0 : h9.inconsistent = 0#64) (hdm_eq0 : h9.dense_mode = 0#64)
    (hcv_eq : h9.cur_vars = ncv) (hncv_le_old : ncv.toNat ≤ old_cv.toNat)
    (hncv_le_h : ncv.toNat ≤ h.cur_vars.toNat)
    (hcl_le_h : h9.cur_level.toNat ≤ h.cur_level.toNat)
    (hfu_le : h9.fuel.toNat ≤ h.fuel.toNat)
    (hel_le : h9.extend_len.toNat ≤ h9.extend_cap.toNat)
    (hw2a : M6ExtW2aRel ext ext1) (hm6g : M6Geom hp ext1)
    (hfr9 : CompactHdrFrame h h9)
    (hlen9 : ArrLensOk h9 compactArrs vs9)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hbin9 : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur old_cv.toNat h9.wlen.toNat
      vs9.watch_vec vs9.watch_stk)
    (har9 : CompactArenaOk ncv.toNat vs2.work_stk2 F_cur h9.arena_len.toNat vs9.arena)
    (htw9 : CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h9 vs9)
    (hll9 : LastLearnedWf h9.arena_len.toNat vs9.arena vs9.last_learned)
    (hfro9 : FirstReducibleOk h9.arena_len.toNat h9.first_reducible vs9.arena)
    (hfd9 : FrameDecOk h9 vs9.frame_dec)
    (hgu9 : (vs9.glue_used[23]?.getD 0#32).toNat ≤ h9.max_vars.toNat + 1)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0#8 ∨ vs9.values[l]?.getD 0#8 = 1#8 ∨
      vs9.values[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0xFF#8 ↔ vs9.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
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
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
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
      (Expr.call (as := [i64, i64]) (bs := [.bool]) "kissat_rewatch_arena"
         (Arg.var hp, Arg.var h9.arena_len, ()) fun p_20 =>
       Expr.jnz (Arg.var p_20.fst)
       (Expr.ret (Arg.imm 1, ()))
       (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
        Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())))) m9 := by
  have hb9 : CompactHdrBounds h9 :=
    ⟨⟨hmx_lt, hac_lt, hwc_lt, hcv_le_m, hal_le_c, hwl_le_c, hte_le, hpr_le⟩,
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
  have hw9 := coreWitnessInv_compact_build hext_u hbin9 har9 htw9 hcv_nat hncv_le_old
    hinc_eq0 hdm_eq0 hdom9 hneg9 hsound9
  all_goals
      have hm9_rw : (Eq (h9.At hp) ⋆ ArrSet h9 compactArrs vs9 ⋆ F hp h9 ⋆
          (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h9 ⋆ R)) m9 :=
        csep_to_callee hm9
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
        have hfro10 : FirstReducibleOk h10.arena_len.toNat h10.first_reducible vs10.arena := by
          rcases hfro9 with hz | hmem
          · exact Or.inl hz
          · right
            change h9.first_reducible.toNat ∈ arenaClauseRefs vs10.arena h10.arena_len.toNat
            rw [show h10.arena_len.toNat = h9.arena_len.toNat from rfl, hperm10.1]; exact hmem
        have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h10 compactArrs vs10 ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10 :=
          csep_from_callee hm10
        have hb10 : CompactHdrBounds h10 :=
          ⟨⟨hwb10.hdr.max_vars_lt, hwb10.arena_cap_lt, hwb10.hdr.wcap_lt,
            hwb10.hdr.cur_vars_le, hwb10.arena_len_le, hwb10.hdr.wlen_le,
            by change h9.trail_end.toNat ≤ h9.cur_vars.toNat; exact hte_le,
            by change h9.propagated.toNat ≤ h9.trail_end.toNat; exact hpr_le⟩,
           hext_cap, hel_le, hdel_cap⟩
        have hwat10' : ModeWatchesInv (stateClausesCore h9 vs9) h10.cur_vars.toNat
            h10.arena_len.toNat h10.wlen.toNat h10.dense_mode vs10.arena
            vs10.watch_vec vs10.watch_stk := by
          have hdm10 : h10.dense_mode = 0#64 := hdm_eq0
          simp only [ModeWatchesInv, hdm10, ↓reduceIte]; exact hwat10
        have hw10 : CoreWitnessInv F0 (stateClausesCore h9 vs9) h10 vs10 :=
          coreWitnessInv_rewatch_arena hw9 har10 hwat10' hsrch10 hperm10
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hQ 1#64 h10 ext1 vs10 m10 hm6g hw2a hfr10 hb10 hlen10
                ⟨stateClausesCore h9 vs9, hw10⟩ hdwl10 hnd10 hll10 hfro10 hfd9 hdm_eq0 hcl_le_h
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
                exact csep_upd_frame
                  (fun y hy => hF hp h10 h11 y (CompactFrameRel.of_set_oom h10 1#64) hy) hm11
              exact hQ 0#64 h11 ext1 vs10 m11 hm6g hw2a hfr11 (compactHdrBounds_set_oom hb10)
                hlen11 ⟨stateClausesCore h9 vs9, hw11⟩
                (Proofs.Dense.denseWatchLargeOk_set_oom hdwl10)
                hnd10 hll10 hfro10 hfd9 hdm_eq0 hcl_le_h (Or.inl rfl)
                (by rw [show h11.cur_vars = ncv from hcv_eq]; exact hncv_le_h)
                hfu_le (fun h20 => by cases h20) (fun _ => hgu9) hm11'

private def compactRootPost (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hp ncv al6 wl6 : BitVec 64) (F_cur : List (List Nat))
    (ext1 : List (BitVec 64)) (h9 : FullHdr) (vs2 vs9 : ArrVals)
    (R : Mem 64 → Prop) (m10 : Mem 64) : Prop :=
  ∃ (h10 : FullHdr) (vs10 : ArrVals),
    h10.CfgEq h9 ∧
    h10.tmp_len = h9.tmp_len ∧
    h10.min_clr_len = h9.min_clr_len ∧
    h10.delayed_len = h9.delayed_len ∧
    h10.d.cur = h9.d.cur ∧ h10.d.val = h9.d.val ∧
    h10.cur_vars = ncv ∧ h10.arena_len = al6 ∧ h10.wlen = wl6 ∧
    h10.trail_end = 0#64 ∧ h10.propagated = 0#64 ∧ h10.cur_level = 0#64 ∧
    h10.inconsistent = 0#64 ∧ h10.dense_mode = 0#64 ∧
    h10.fuel = h9.fuel ∧ h10.extend_len = h9.extend_len ∧
    h10.first_reducible = h9.first_reducible ∧
    ArrLensOk h10 compactArrs vs10 ∧
    vs10.watch_vec = vs9.watch_vec ∧ vs10.watch_stk = vs9.watch_stk ∧
    vs10.arena = vs9.arena ∧ vs10.last_learned = vs9.last_learned ∧
    vs10.frame_dec = vs9.frame_dec ∧ vs10.frame_trail = vs9.frame_trail ∧
    vs10.glue_used = vs9.glue_used ∧
    (∀ l < 2 * ncv.toNat,
      vs10.values[l]?.getD 0#8 = 0#8 ∨ vs10.values[l]?.getD 0#8 = 1#8 ∨
      vs10.values[l]?.getD 0#8 = 0xFF#8) ∧
    (∀ l < 2 * ncv.toNat,
      vs10.values[l]?.getD 0#8 = 0xFF#8 ↔
        vs10.values[l ^^^ 1]?.getD 0#8 = 1#8) ∧
    (∀ l < 2 * ncv.toNat,
      vs10.values[l]?.getD 0#8 = 1#8 →
        (vs10.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs10.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [compactUnmapLit vs2.work_stk2 l])) ∧
    (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h10 compactArrs vs10 ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10

private noncomputable def compactClearExitStoresExpr (hp : Val i64) (J : Cont []) :
    Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 160, ())⟩ fun p_26 =>
  Expr.store (t := i64) (Arg.imm 0) (Arg.var p_26.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 144, ())⟩ fun p_27 =>
     Expr.store (t := i64) (Arg.imm 0) (Arg.var p_27.fst)
       (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 152, ())⟩ fun p =>
        Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst) (Expr.jump J ())))

private noncomputable def compactClearLoopExpr (ncv valsP lvlP rsnP : Val i64)
    (after : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js_1 =>
    Blocks.cons (fun p_24 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
        (Arg.var p_24.fst, Arg.var ncv, ())⟩ fun p_25 =>
      Expr.jnz (Arg.var p_25.fst)
        (Expr.group (sig := [[]]) (fun _Js =>
          Blocks.cons (fun _p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var p_24.fst, Arg.imm 1, ())⟩ fun p =>
            Expr.jump Js_1.fst (Arg.var p.fst, ()))
          Blocks.nil) fun Js =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_24.fst, Arg.imm 4, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var lvlP, Arg.var p.fst, ())⟩ fun p =>
         Expr.load i32 (Arg.var p.fst) fun ld_3 =>
         Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool rfl, (Arg.var ld_3, Arg.imm 0, ())⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.shl i64, (Arg.var p_24.fst, Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_26 =>
            Expr.store (Arg.var p_26.fst) (Arg.var p.fst)
              (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.shl i64, (Arg.var p_24.fst, Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.or i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_27 =>
               Expr.store (Arg.var p_27.fst) (Arg.var p.fst)
                 (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_24.fst, Arg.imm 4, ())⟩ fun p =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var lvlP, Arg.var p.fst, ())⟩ fun p =>
                  Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
                    (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_24.fst, Arg.imm 4, ())⟩ fun p =>
                     Expr.let_ ⟨OpCode.add i64, (Arg.var rsnP, Arg.var p.fst, ())⟩ fun p =>
                     Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
                       (Expr.jump Js.fst ())))))
           (Expr.jump Js.fst ()))
        after)
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private noncomputable def compactPostRootClearExpr (hp ncv : Val i64) (J : Cont []) :
    Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 160, ())⟩ fun p_19 =>
  Expr.load i64 (Arg.var p_19.fst) fun ld =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, (Arg.var ld, Arg.imm 0, ())⟩ fun p_20 =>
  Expr.jnz (Arg.var p_20.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 64, ())⟩ fun p_21 =>
     Expr.load i64 (Arg.var p_21.fst) fun ld =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 80, ())⟩ fun p_22 =>
     Expr.load i64 (Arg.var p_22.fst) fun ld_1 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 88, ())⟩ fun p_23 =>
     Expr.load i64 (Arg.var p_23.fst) fun ld_2 =>
     compactClearLoopExpr ncv ld ld_1 ld_2 (compactClearExitStoresExpr hp J))
    (Expr.jump J ())

private noncomputable def compactPostHeapExpr (hp ast ncv : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool rfl, (Arg.var ast, Arg.imm 0, ())⟩ fun p_18 =>
  Expr.jnz (Arg.var p_18.fst) (Expr.group (sig := [[]]) (fun _Js =>
    Blocks.cons (fun _p_19 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var ast, Arg.imm 2, ())⟩ fun p_20 =>
      Expr.jnz (Arg.var p_20.fst)
        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 1024, ())⟩ fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 20, ())))
        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))))
    Blocks.nil) fun Js =>
    compactPostRootClearExpr hp ncv Js.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 48, ())⟩ fun p_19 =>
     Expr.load i64 (Arg.var p_19.fst) fun ld =>
     Expr.call (as := [i64, i64]) (bs := [.bool]) "kissat_rewatch_arena"
       (Arg.var hp, Arg.var ld, ()) fun p_20 =>
     Expr.jnz (Arg.var p_20.fst) (Expr.ret (Arg.imm 1, ()))
       (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
        Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))))

private def CompactClearRestBox (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hp : BitVec 64) (h9 : FullHdr) (ext1 : List (BitVec 64)) (vs9 : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext1 ⋆
    ArrSet h9 (compactArrs.filter (· ∉ [.values, .level, .reason])) vs9 ⋆
    swpSchedRegion h9 ⋆ F hp h9 ⋆ R

private def CompactClearLoopInv
    (ncv valsP lvlP rsnP : BitVec 64)
    (F_cur : List (List Nat)) (inv : List (BitVec 32))
    (vals0 : List (BitVec 8)) (lvl0 rsn0 : List (BitVec 32))
    (R_clr : Mem 64 → Prop) (n : Nat) (mL : Mem 64) : Prop :=
  ∃ (valsL : List (BitVec 8)) (lvlL rsnL : List (BitVec 32)),
    valsL.length = vals0.length ∧
    lvlL.length = lvl0.length ∧
    rsnL.length = rsn0.length ∧
    (∀ i, n ≤ i → i < ncv.toNat →
      lvlL[i]? = lvl0[i]? ∧ rsnL[i]? = rsn0[i]? ∧
      valsL[2 * i]? = vals0[2 * i]? ∧
      valsL[2 * i + 1]? = vals0[2 * i + 1]?) ∧
    (∀ i < n,
      (lvlL[i]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔
          valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 1#8 →
          rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [compactUnmapLit inv (2 * i + s)]))) ∧
    (array (t := i8) valsP valsL ⋆ array (t := i32) lvlP lvlL ⋆
      array (t := i32) rsnP rsnL ⋆ R_clr) mL

private theorem compact_clear_step_tail
    {ncv valsP lvlP rsnP : BitVec 64}
    {F_cur : List (List Nat)} {inv : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)} {R_clr : Mem 64 → Prop}
    {n : Nat} {valsL valsN : List (BitVec 8)} {lvlL rsnL lvlN rsnN : List (BitVec 32)}
    {mN : Mem 64}
    (hloL : ∀ i < n,
      (lvlL[i]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔
          valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 1#8 →
          rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [compactUnmapLit inv (2 * i + s)])))
    (hvN : valsN.length = vals0.length)
    (hlN : lvlN.length = lvl0.length)
    (hrN : rsnN.length = rsn0.length)
    (hhiN : ∀ i, n + 1 ≤ i → i < ncv.toNat →
      lvlN[i]? = lvl0[i]? ∧ rsnN[i]? = rsn0[i]? ∧
      valsN[2 * i]? = vals0[2 * i]? ∧ valsN[2 * i + 1]? = vals0[2 * i + 1]?)
    (hprvN : ∀ i < n,
      lvlN[i]? = lvlL[i]? ∧ rsnN[i]? = rsnL[i]? ∧
      valsN[2 * i]? = valsL[2 * i]? ∧ valsN[2 * i + 1]? = valsL[2 * i + 1]?)
    (hcurN : (lvlN[n]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsN[2 * n + s]?.getD 0#8 = 0#8 ∨
          valsN[2 * n + s]?.getD 0#8 = 1#8 ∨
          valsN[2 * n + s]?.getD 0#8 = 0xFF#8) ∧
        (valsN[2 * n + s]?.getD 0#8 = 0xFF#8 ↔
          valsN[(2 * n + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsN[2 * n + s]?.getD 0#8 = 1#8 →
          rsnN[n]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [compactUnmapLit inv (2 * n + s)])))
    (hmN : (array (t := i8) valsP valsN ⋆ array (t := i32) lvlP lvlN ⋆
      array (t := i32) rsnP rsnN ⋆ R_clr) mN) :
    CompactClearLoopInv ncv valsP lvlP rsnP F_cur inv vals0 lvl0 rsn0 R_clr (n + 1) mN := by
  refine ⟨valsN, lvlN, rsnN, hvN, hlN, hrN, hhiN, fun i hi => ?_, hmN⟩
  by_cases hlt_i : i < n
  · obtain ⟨hl_eq, hr_eq, hv0_eq, hv1_eq⟩ := hprvN i hlt_i
    have hlo_i := hloL i hlt_i
    refine ⟨by rw [hl_eq]; exact hlo_i.1, fun s hs => ?_⟩
    have hs_i := hlo_i.2 s hs
    rcases Nat.lt_trichotomy s 1 with hs0 | hs1 | hs2
    · have hs_z : s = 0 := by omega
      subst hs_z
      simp only [Nat.add_zero, two_mul_xor1_c] at hs_i ⊢
      rw [hv0_eq, hv1_eq]
      exact ⟨hs_i.1, hs_i.2.1, fun h1v => by
        have h1_res := hs_i.2.2 h1v
        exact ⟨by rw [hr_eq]; exact h1_res.1, h1_res.2⟩⟩
    · subst hs1
      simp only [two_mul_add1_xor1_c] at hs_i ⊢
      rw [hv0_eq, hv1_eq]
      refine ⟨hs_i.1, hs_i.2.1, fun h1v => ?_⟩
      have h1_res := hs_i.2.2 h1v
      exact ⟨by rw [hr_eq]; exact h1_res.1, h1_res.2⟩
    · omega
  · have hieq : i = n := by omega
    subst hieq; exact hcurN

private theorem compact_clear_step_upd
    {mx : Nat} {ncv valsP lvlP rsnP : BitVec 64}
    {F_cur : List (List Nat)} {inv : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)} {R_clr : Mem 64 → Prop}
    {n : Nat} {valsL : List (BitVec 8)} {lvlL rsnL : List (BitVec 32)} {m_upd : Mem 64}
    (hvl_len : valsL.length = 2 * mx)
    (hll_len : lvlL.length = mx)
    (hst_max : n < mx)
    (hvlL : valsL.length = vals0.length)
    (hllL : lvlL.length = lvl0.length)
    (hrlL : rsnL.length = rsn0.length)
    (hhiL : ∀ i, n ≤ i → i < ncv.toNat →
      lvlL[i]? = lvl0[i]? ∧ rsnL[i]? = rsn0[i]? ∧
      valsL[2 * i]? = vals0[2 * i]? ∧ valsL[2 * i + 1]? = vals0[2 * i + 1]?)
    (hloL : ∀ i < n,
      (lvlL[i]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔
          valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 1#8 →
          rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [compactUnmapLit inv (2 * i + s)])))
    (hm_upd' : (array (t := i8) valsP ((valsL.set (2 * n) 0#8).set (2 * n + 1) 0#8) ⋆
      array (t := i32) lvlP (lvlL.set n 0#32) ⋆
      array (t := i32) rsnP (rsnL.set n 0xFFFFFFFF#32) ⋆ R_clr) m_upd) :
    CompactClearLoopInv ncv valsP lvlP rsnP F_cur inv vals0 lvl0 rsn0 R_clr (n + 1) m_upd :=
  compact_clear_step_tail hloL (by simp [hvlL]) (by simp [hllL]) (by simp [hrlL])
    (fun i hi1 hi2 => by
      have hhi := hhiL i (by omega) hi2
      refine ⟨by rw [List.getElem?_set_ne (by omega)]; exact hhi.1,
        by rw [List.getElem?_set_ne (by omega)]; exact hhi.2.1,
        by rw [List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)]; exact hhi.2.2.1,
        by rw [List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)]; exact hhi.2.2.2⟩)
    (fun i hi =>
      ⟨List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        (List.getElem?_set_ne (by omega)).trans (List.getElem?_set_ne (by omega)),
        (List.getElem?_set_ne (by omega)).trans (List.getElem?_set_ne (by omega))⟩)
    ⟨by rw [List.getElem?_set_self (by omega), Option.getD_some]; rfl,
     fun s hs => by
      have hv0 : ((valsL.set (2 * n) 0#8).set (2 * n + 1) 0#8)[2 * n]? = some 0#8 := by
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
      have hv1 : ((valsL.set (2 * n) 0#8).set (2 * n + 1) 0#8)[2 * n + 1]? = some 0#8 := by
        rw [List.getElem?_set_self (by simp only [List.length_set]; omega)]
      rcases Nat.lt_trichotomy s 1 with hs0 | hs1 | hs2
      · have hs_z : s = 0 := by omega
        subst hs_z
        simp only [Nat.add_zero, two_mul_xor1_c]
        rw [hv0, hv1, Option.getD_some]
        refine ⟨Or.inl rfl, ⟨fun h => by cases h;, fun h => by cases h⟩, fun h => by cases h⟩
      · subst hs1
        simp only [two_mul_add1_xor1_c]
        rw [hv0, hv1, Option.getD_some]
        refine ⟨Or.inl rfl, ⟨fun h => by cases h;, fun h => by cases h⟩, fun h => by cases h⟩
      · omega⟩
    hm_upd'

private theorem compact_clear_step_keep
    {ncv valsP lvlP rsnP : BitVec 64}
    {F_cur : List (List Nat)} {inv : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)} {R_clr : Mem 64 → Prop}
    {n : Nat} {valsL : List (BitVec 8)} {lvlL rsnL : List (BitVec 32)} {mL : Mem 64}
    (hst_lt : n < ncv.toNat)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 0#8 ∨ vals0[l]?.getD 0#8 = 1#8 ∨
      vals0[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 0xFF#8 ↔ vals0[l ^^^ 1]?.getD 0#8 = 1#8)
    (hrsn0_9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 1#8 → (lvl0[l / 2]?.getD 0#32).toNat = 0 →
      rsn0[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 1#8 → (lvl0[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit inv l]))
    (hvlL : valsL.length = vals0.length)
    (hllL : lvlL.length = lvl0.length)
    (hrlL : rsnL.length = rsn0.length)
    (hhiL : ∀ i, n ≤ i → i < ncv.toNat →
      lvlL[i]? = lvl0[i]? ∧ rsnL[i]? = rsn0[i]? ∧
      valsL[2 * i]? = vals0[2 * i]? ∧ valsL[2 * i + 1]? = vals0[2 * i + 1]?)
    (hloL : ∀ i < n,
      (lvlL[i]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔
          valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 1#8 →
          rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [compactUnmapLit inv (2 * i + s)])))
    (hl0_cur : (lvlL[n]?.getD 0#32).toNat = 0)
    (hmL : (array (t := i8) valsP valsL ⋆ array (t := i32) lvlP lvlL ⋆
      array (t := i32) rsnP rsnL ⋆ R_clr) mL) :
    CompactClearLoopInv ncv valsP lvlP rsnP F_cur inv vals0 lvl0 rsn0 R_clr (n + 1) mL := by
  have hcur_eq := hhiL n (Nat.le_refl _) hst_lt
  exact compact_clear_step_tail hloL hvlL hllL hrlL
    (fun i hi1 hi2 => hhiL i (by omega) hi2)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)
    ⟨hl0_cur, fun s hs => by
      have hlt_l : 2 * n + s < 2 * ncv.toNat := by omega
      have hl_9 : (lvl0[n]?.getD 0#32).toNat = 0 := by rw [← hcur_eq.1]; exact hl0_cur
      have hdom_l := hdom9 (2 * n + s) hlt_l
      have hneg_l := hneg9 (2 * n + s) hlt_l
      rcases Nat.lt_trichotomy s 1 with hs0 | hs1 | hs2
      · have hs_z : s = 0 := by omega
        subst hs_z
        simp only [Nat.add_zero, two_mul_xor1_c] at hdom_l hneg_l ⊢
        rw [hcur_eq.2.2.1, hcur_eq.2.2.2]
        refine ⟨hdom_l, hneg_l, fun h1v => ?_⟩
        rw [hcur_eq.2.1]
        refine ⟨by simpa only [show 2 * n / 2 = n from by omega] using
            hrsn0_9 (2 * n) (by omega) h1v (by rw [show 2 * n / 2 = n from by omega]; exact hl_9),
          hsound9 (2 * n) (by omega) h1v (by rw [show 2 * n / 2 = n from by omega]; exact hl_9)⟩
      · subst hs1
        simp only [two_mul_add1_xor1_c] at hdom_l hneg_l ⊢
        rw [hcur_eq.2.2.1, hcur_eq.2.2.2]
        refine ⟨hdom_l, hneg_l, fun h1v => ?_⟩
        rw [hcur_eq.2.1]
        have hdiv_n : (2 * n + 1) / 2 = n := by omega
        refine ⟨by simpa only [hdiv_n] using hrsn0_9 (2 * n + 1) (by omega) h1v (by rwa [hdiv_n]),
          hsound9 (2 * n + 1) (by omega) h1v (by rwa [hdiv_n])⟩
      · omega⟩
    hmL

private theorem compact_clear_exit_post
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF_clr : ∀ hp h m, F hp h m →
      F hp (((h.set_cur_level 0#64).set_trail_end 0#64).set_propagated 0#64) m)
    {hp ncv al6 wl6 : BitVec 64} {h9 : FullHdr} {F_cur : List (List Nat)}
    {ext1 : List (BitVec 64)} {vs2 vs9 : ArrVals} {R : Mem 64 → Prop}
    {n : Nat} {valsL : List (BitVec 8)} {lvlL rsnL : List (BitVec 32)} {m10 : Mem 64}
    (hst_eq : n = ncv.toNat)
    (hinc9 : h9.inconsistent = 0#64) (hdm9 : h9.dense_mode = 0#64)
    (h9_cv : h9.cur_vars = ncv) (h9_al : h9.arena_len = al6) (h9_wl : h9.wlen = wl6)
    (hlen9 : ArrLensOk h9 compactArrs vs9)
    (hvlL : valsL.length = vs9.values.length)
    (hllL : lvlL.length = vs9.level.length)
    (hrlL : rsnL.length = vs9.reason.length)
    (hloL : ∀ i < n,
      (lvlL[i]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔
          valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 1#8 →
          rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [compactUnmapLit vs2.work_stk2 (2 * i + s)])))
    (hm10 : (Eq ((((h9.set_cur_level 0#64).set_trail_end 0#64).set_propagated 0#64).toBytes.At hp) ⋆
      (array64 (hp - 2304#64) ext1 ⋆
        (array (t := i8) h9.values valsL ⋆
          (array (t := i32) h9.level lvlL ⋆
            (array (t := i32) h9.reason rsnL ⋆
              (ArrSet h9 (compactArrs.filter (· ∉ [.values, .level, .reason])) vs9 ⋆
                (swpSchedRegion h9 ⋆ (F hp h9 ⋆ R)))))))) m10) :
    compactRootPost F hp ncv al6 wl6 F_cur ext1 h9 vs2 vs9 R m10 := by
  have hsubClr : ([.values, .level, .reason] : List ArrayFieldTag) ⊆ compactArrs := by decide
  let h10 := ((h9.set_cur_level 0#64).set_trail_end 0#64).set_propagated 0#64
  let vsL := { vs9 with values := valsL, level := lvlL, reason := rsnL }
  have hlenL : ArrLensOk h9 compactArrs vsL := by
    intro a ha
    cases a with
    | values => exact hvlL.trans (hlen9 .values (by decide))
    | level => exact hllL.trans (hlen9 .level (by decide))
    | reason => exact hrlL.trans (hlen9 .reason (by decide))
    | _ => exact hlen9 _ ha
  have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h10 compactArrs vsL ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10 := by
    rw [ArrSet.carve [.values, .level, .reason] hsubClr compactArrs_nodup (by decide)]
    simp only [ArrSet.congr_hdr (show h10.CfgEq h9 from rfl)]
    rw [← ArrSet.congr_vals
      (as := compactArrs.filter (· ∉ [.values, .level, .reason]))
      (vs := vsL) (vs' := vs9) (fun a ha => by
        simp only [List.mem_filter, decide_eq_true_eq] at ha
        obtain ⟨_, hna⟩ := ha
        cases a <;> first | rfl | exact absurd (by decide) hna)]
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
    dsimp only [vsL]
    have hswp10 : swpSchedRegion h10 = swpSchedRegion h9 := rfl
    rw [hswp10]
    rw [show (((h9.set_cur_level 0#64).set_trail_end 0#64).set_propagated
        0#64).toBytes.At hp = h10.At hp from rfl] at hm10
    have hm10_f := sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r
      (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r
        (fun _ => sep_mono_r (fun _ =>
          sep_mono (hF_clr hp h9)))))))) hm10
    simpa only [sep_assoc] using hm10_f
  exact ⟨h10, vsL, rfl, rfl, rfl, rfl, rfl, rfl,
    h9_cv, h9_al, h9_wl, rfl, rfl, rfl, hinc9, hdm9,
    rfl, rfl, rfl, hlenL, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun l hl => (hloL (l / 2) (by omega)).2 (l % 2) (by omega) |>.1 |> fun h0 => by
      rw [show 2 * (l / 2) + l % 2 = l from by omega] at h0; exact h0,
    fun l hl => by
      have h0 := ((hloL (l / 2) (by omega)).2 (l % 2) (by omega)).2.1
      rw [show 2 * (l / 2) + l % 2 = l from by omega] at h0; exact h0,
    fun l hl h1v => by
      have hlv_i := (hloL (l / 2) (by omega)).1
      have h1v' : valsL[2 * (l / 2) + l % 2]?.getD 0#8 = 1#8 := by
        rw [show 2 * (l / 2) + l % 2 = l from by omega]; exact h1v
      have h0 := ((hloL (l / 2) (by omega)).2 (l % 2) (by omega)).2.2 h1v'
      rw [show 2 * (l / 2) + l % 2 = l from by omega] at h0
      exact ⟨hlv_i, h0.1, h0.2⟩,
    hm10'⟩

private theorem compact_clear_exit_stores_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h9 : FullHdr} {R_hdr : Mem 64 → Prop} {mL : Mem 64} {Js_root : Cont []}
    (hmL : (Eq (h9.At hp) ⋆ R_hdr) mL)
    (hJs : ∀ m10,
      (Eq ((((h9.set_cur_level 0#64).set_trail_end 0#64).set_propagated 0#64).toBytes.At hp) ⋆
        R_hdr) m10 → Js_root () m10) :
    wp Γ Q X (compactClearExitStoresExpr hp Js_root) mL := by
  unfold compactClearExitStoresExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m10 hm10
      exact hm10

private theorem compact_clear_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mx : Nat} {ncv valsP lvlP rsnP : BitVec 64}
    {F_cur : List (List Nat)} {inv : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)}
    {R_clr : Mem 64 → Prop} {m9 : Mem 64} {after : Expr Val Cont [i64]}
    (hmx : mx < 2 * dimacsBound) (hncv_max : ncv.toNat ≤ mx)
    (hv0 : vals0.length = 2 * mx) (hl0 : lvl0.length = mx) (hr0 : rsn0.length = mx)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 0#8 ∨ vals0[l]?.getD 0#8 = 1#8 ∨ vals0[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 0xFF#8 ↔ vals0[l ^^^ 1]?.getD 0#8 = 1#8)
    (hrsn0_9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 1#8 → (lvl0[l / 2]?.getD 0#32).toNat = 0 →
      rsn0[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 1#8 → (lvl0[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit inv l]))
    (hm9 : (array (t := i8) valsP vals0 ⋆ array (t := i32) lvlP lvl0 ⋆
      array (t := i32) rsnP rsn0 ⋆ R_clr) m9)
    (hAfter : ∀ (n : Nat) (valsL : List (BitVec 8)) (lvlL rsnL : List (BitVec 32)) (mL : Mem 64),
      n = ncv.toNat →
      valsL.length = vals0.length → lvlL.length = lvl0.length → rsnL.length = rsn0.length →
      (∀ i < n,
        (lvlL[i]?.getD 0#32).toNat = 0 ∧
        ∀ s < 2,
          (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
            valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
            valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
          (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔
            valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
          (valsL[2 * i + s]?.getD 0#8 = 1#8 →
            rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause [compactUnmapLit inv (2 * i + s)]))) →
      (array (t := i8) valsP valsL ⋆ array (t := i32) lvlP lvlL ⋆
        array (t := i32) rsnP rsnL ⋆ R_clr) mL →
      wp Γ Q X after mL) :
    wp Γ Q X (compactClearLoopExpr ncv valsP lvlP rsnP after) m9 := by
  have hncv_60 : ncv.toNat < 2 ^ 60 := by unfold dimacsBound at hmx; omega
  unfold compactClearLoopExpr
  let ClearInv : { n : Nat // n ≤ ncv.toNat } → Mem 64 → Prop :=
    fun st mL => CompactClearLoopInv ncv valsP lvlP rsnP F_cur inv vals0 lvl0 rsn0 R_clr st.1 mL
  refine wp_while_state (ts := [i64])
    (fun st : { n : Nat // n ≤ ncv.toNat } => (BitVec.ofNat 64 st.1, ()))
    (fun st => ncv.toNat - st.1) ClearInv ?_ ?_
  · intro J_lp hJ_lp
    sym =>
      fstep
      ftactic =>
        exact hJ_lp ⟨0, Nat.zero_le _⟩ m9
          ⟨vals0, lvl0, rsn0, rfl, rfl, rfl,
           fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
           fun _ h0 => absurd h0 (Nat.not_lt_zero _), hm9⟩
  · intro J_lp st mL ⟨valsL, lvlL, rsnL, hvlL, hllL, hrlL, hhiL, hloL, hmL⟩ ih
    dsimp only
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hst_lt : st.1 < ncv.toNat := by
            have h32 : st.1 < 2 ^ 64 := by have := st.2; omega
            rw [Nat.mod_eq_of_lt h32] at hc; exact hc
          refine wp_join0 (fun m_next => ClearInv ⟨st.1 + 1, by omega⟩ m_next) ?_ ?_
          · rintro _ m_next hm_next
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                have h32 : st.1 + 1 < 2 ^ 64 := by have := st.2; omega
                have hnext : BitVec.ofNat 64 st.1 + 1 = BitVec.ofNat 64 (st.1 + 1) := by
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                  have : (1 : BitVec 64).toNat = 1 := rfl
                  omega
                have hst_next_le : st.1 + 1 ≤ ncv.toNat := by omega
                have hmu_lt : ncv.toNat - (st.1 + 1) < ncv.toNat - st.1 := by omega
                simpa only [hnext] using ih ⟨st.1 + 1, hst_next_le⟩ m_next hmu_lt hm_next
          · intro Js_step hJs_step
            have h32 : st.1 < 2 ^ 64 := by have := st.2; omega
            have hst_max : st.1 < mx := Nat.lt_of_lt_of_le hst_lt hncv_max
            have hvl_len : valsL.length = 2 * mx := hvlL.trans hv0
            have hll_len : lvlL.length = mx := hllL.trans hl0
            have hrl_len : rsnL.length = mx := hrlL.trans hr0
            have hst_mod : (BitVec.ofNat 64 st.1).toNat = st.1 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
            have hst_lvl : (BitVec.ofNat 64 st.1).toNat < lvlL.length := by omega
            have hst_rsn : (BitVec.ofNat 64 st.1).toNat < rsnL.length := by omega
            have hst_mul4 : (BitVec.ofNat 64 st.1).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = st.1 := by
              rw [hst_mod]
              exact Common.idx_mul4_div4 (by unfold dimacsBound at hmx; omega)
            have hshl1 : ((BitVec.ofNat 64 st.1 <<<
                BitVec.signExtend 64 1#32 : BitVec 64)).toNat = 2 * st.1 := by
              have h60 : st.1 < 2 ^ 60 := by have := st.2; omega
              have hse : BitVec.signExtend 64 1#32 = 1#64 := rfl
              simp [hse, BitVec.toNat_shiftLeft, hst_mod, Nat.shiftLeft_eq]
              omega
            have hor1 : (((BitVec.ofNat 64 st.1 <<<
                BitVec.signExtend 64 1#32) ||| 1#64 : BitVec 64)).toNat = 2 * st.1 + 1 := by
              have hse : BitVec.signExtend 64 1#32 = 1#64 := rfl
              have h60 : st.1 < 2 ^ 60 := by have := st.2; omega
              rw [hse, Common.bv64_shl1_bv_or1_toNat
                (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hshl1_lt : (BitVec.ofNat 64 st.1 <<<
                BitVec.signExtend 64 1#32).toNat < valsL.length := by rw [hshl1]; omega
            have hor1_lt :
                ((BitVec.ofNat 64 st.1 <<< BitVec.signExtend 64 1#32) ||| 1#64).toNat <
                  valsL.length := by rw [hor1]; omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i pk_v0 hv0_eq _ _ _ pk_v1 hv1_eq _ _ _
                    pk_l hl_eq _ _ m_upd pk_r hr_eq _ hm_upd
                  subst hv1_eq; subst hv0_eq; subst hl_eq; subst hr_eq
                  have hshl1_s : (BitVec.ofNat 64 st.1 <<< 1).toNat / 1 = 2 * st.1 := by
                    rw [Nat.div_one]; exact hshl1
                  have hor1_s : ((BitVec.ofNat 64 st.1 <<< 1) ||| 1#64).toNat / 1 =
                      2 * st.1 + 1 := by
                    rw [Nat.div_one]; exact hor1
                  have hmul4_lit : (BitVec.ofNat 64 st.1 * 4#64).toNat / 4 = st.1 := by
                    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 % 2 ^ 64 from rfl]
                    exact hst_mul4
                  have hm_upd' : (array (t := i8) valsP
                      ((valsL.set (2 * st.1) 0#8).set (2 * st.1 + 1) 0#8) ⋆
                    array (t := i32) lvlP (lvlL.set st.1 0#32) ⋆
                    array (t := i32) rsnP (rsnL.set st.1 0xFFFFFFFF#32) ⋆ R_clr) m_upd := by
                    rw [hshl1_s, hor1_s, hmul4_lit] at hm_upd
                    simpa only [sep_assoc] using hm_upd
                  exact compact_clear_step_upd hvl_len hll_len hst_max hvlL hllL hrlL
                    hhiL hloL hm_upd'
              · ftactic =>
                  have hl0_cur : (lvlL[st.1]?.getD 0#32).toNat = 0 := by
                    have hidx : st.1 % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = st.1 := by
                      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32] using hst_mul4
                    simp only [hidx] at hc
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                    have hz : (0 : BitVec 32).toNat = 0 := rfl
                    omega
                  exact compact_clear_step_keep hst_lt hdom9 hneg9 hrsn0_9 hsound9
                    hvlL hllL hrlL hhiL hloL hl0_cur hmL
      · ftactic =>
          have hst_eq : st.1 = ncv.toNat := by
            have h32 : st.1 < 2 ^ 64 := by have := st.2; omega
            rw [Nat.mod_eq_of_lt h32] at hc
            have hle := st.2; omega
          exact hAfter st.1 valsL lvlL rsnL mL hst_eq hvlL hllL hrlL hloL hmL

private theorem compact_post_heap_clear_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF_clr : ∀ hp h m, F hp h m →
      F hp (((h.set_cur_level 0#64).set_trail_end 0#64).set_propagated 0#64) m)
    {hp ncv al6 wl6 : BitVec 64} {h9 : FullHdr} {F_cur : List (List Nat)}
    {ext1 : List (BitVec 64)} {vs2 vs9 : ArrVals} {R : Mem 64 → Prop} {m9 : Mem 64}
    {Js_root : Cont []}
    (hmx_9 : h9.max_vars.toNat < 2 * dimacsBound)
    (hncv_max9 : h9.cur_vars.toNat ≤ h9.max_vars.toNat)
    (hinc9 : h9.inconsistent = 0#64) (hdm9 : h9.dense_mode = 0#64)
    (h9_cv : h9.cur_vars = ncv) (h9_al : h9.arena_len = al6) (h9_wl : h9.wlen = wl6)
    (hlen9 : ArrLensOk h9 compactArrs vs9)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0#8 ∨ vs9.values[l]?.getD 0#8 = 1#8 ∨
      vs9.values[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0xFF#8 ↔ vs9.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hlvl_le9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat ≤ h9.cur_level.toNat)
    (hrsn0_9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
      vs9.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit vs2.work_stk2 l]))
    (h9_cl0 : h9.cur_level = 0#64 → h9.trail_end = 0#64 ∧ h9.propagated = 0#64)
    (hm9' : (Eq (h9.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ ArrSet h9 compactArrs vs9 ⋆
      swpSchedRegion h9 ⋆ F hp h9 ⋆ R) m9)
    (hJs_root : ∀ m10, compactRootPost F hp ncv al6 wl6 F_cur ext1 h9 vs2 vs9 R m10 →
      Js_root () m10) :
    wp Γ Q X (compactPostRootClearExpr hp ncv Js_root) m9 := by
  have hsubClr : ([.values, .level, .reason] : List ArrayFieldTag) ⊆ compactArrs := by decide
  unfold compactPostRootClearExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hm9_clr : (array (t := i8) h9.values vs9.values ⋆
            array (t := i32) h9.level vs9.level ⋆ array (t := i32) h9.reason vs9.reason ⋆
            (Eq (h9.At hp) ⋆ CompactClearRestBox F hp h9 ext1 vs9 R)) m9 := by
          have hm9c := hm9'
          rw [ArrSet.carve [.values, .level, .reason] hsubClr compactArrs_nodup (by decide)] at hm9c
          simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm9c
          unfold CompactClearRestBox
          exact csep_to_clr_loop hm9c
        clear hm9'
        refine compact_clear_loop_wp hmx_9 (h9_cv ▸ hncv_max9)
          (hlen9 .values (by decide)) (hlen9 .level (by decide)) (hlen9 .reason (by decide))
          hdom9 hneg9 hrsn0_9 hsound9 hm9_clr
          fun n valsL lvlL rsnL mL hst_eq hvlL hllL hrlL hloL hmL => ?_
        clear hm9_clr
        refine compact_clear_exit_stores_wp (csep_clr_to_hdr hmL) fun m10 hm10 => ?_
        unfold CompactClearRestBox at hm10
        exact hJs_root m10 (compact_clear_exit_post hF_clr hst_eq hinc9 hdm9 h9_cv h9_al h9_wl
          hlen9 hvlL hllL hrlL hloL (csep_from_clr_hdr hm10))
    · ftactic =>
        have hcl0_9 : h9.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by
          have hz : (0 : BitVec 64).toNat = 0 := rfl
          have hz2 : (0#64 : BitVec 64).toNat = 0 := rfl
          omega)
        have ⟨hte0, hpr0⟩ := h9_cl0 hcl0_9
        refine ⟨h9, vs9, rfl, rfl, rfl, rfl, rfl, rfl,
          h9_cv, h9_al, h9_wl, hte0, hpr0, hcl0_9, hinc9,
          hdm9, rfl, rfl, rfl, hlen9, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, hdom9, hneg9, ?_, hm9'⟩
        intro l hl h1v
        have hlv0 : (vs9.level[l / 2]?.getD 0#32).toNat = 0 := by
          have := hlvl_le9 l hl h1v
          rw [hcl0_9] at this
          have hz : (0#64 : BitVec 64).toNat = 0 := rfl
          omega
        exact ⟨hlv0, hrsn0_9 l hl h1v hlv0, hsound9 l hl h1v hlv0⟩

private theorem compact_post_heap {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp ast ncv old_cv al6 wl6 : BitVec 64} {h h9 : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs2 vs9 : ArrVals} {R : Mem 64 → Prop} {m9 : Mem 64}
    (hmx_9 : h9.max_vars.toNat < 2 * dimacsBound)
    (hac_9 : h9.arena_cap.toNat < 2 * dimacsBound)
    (hwc_9 : h9.wcap.toNat < 2 * dimacsBound)
    (hext_cap9 : h9.extend_cap.toNat < dimacsBound)
    (hdel_cap9 : h9.delayed_cap.toNat < dimacsBound)
    (hncv_max9 : h9.cur_vars.toNat ≤ h9.max_vars.toNat)
    (hal_le9 : h9.arena_len.toNat ≤ h9.arena_cap.toNat)
    (hwl_le9 : h9.wlen.toNat ≤ h9.wcap.toNat)
    (hte9_le : h9.trail_end.toNat ≤ h9.cur_vars.toNat)
    (hpr9_le : h9.propagated.toNat ≤ h9.trail_end.toNat)
    (hinc9 : h9.inconsistent = 0#64) (hdm9 : h9.dense_mode = 0#64)
    (h9_cv : h9.cur_vars = ncv) (h9_al : h9.arena_len = al6) (h9_wl : h9.wlen = wl6)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hncv_h : ncv.toNat ≤ h.cur_vars.toNat)
    (hcl9_le : h9.cur_level.toNat ≤ h.cur_level.toNat)
    (hfu9 : h9.fuel.toNat ≤ h.fuel.toNat)
    (hel9 : h9.extend_len.toNat ≤ h9.extend_cap.toNat)
    (hw2a_1 : M6ExtW2aRel ext ext1) (hm6_1 : M6Geom hp ext1)
    (hfr9 : CompactHdrFrame h h9) (hlen9 : ArrLensOk h9 compactArrs vs9)
    (hext_sound : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hunsat2 : ast = 2#64 → F0.Unsat)
    (hret_cases : ast = 0#64 ∨ ast = 2#64 ∨ ast = 3#64)
    (hbin9 : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur old_cv.toNat h9.wlen.toNat
      vs9.watch_vec vs9.watch_stk)
    (har9 : CompactArenaOk ncv.toNat vs2.work_stk2 F_cur h9.arena_len.toNat vs9.arena)
    (hast0_9 : ast = 0#64 → CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h9 vs9)
    (hll9 : LastLearnedWf h9.arena_len.toNat vs9.arena vs9.last_learned)
    (hfro9 : FirstReducibleOk h9.arena_len.toNat h9.first_reducible vs9.arena)
    (hfd9 : FrameDecOk h9 vs9.frame_dec)
    (hgu9 : (vs9.glue_used[23]?.getD 0#32).toNat ≤ h9.max_vars.toNat + 1)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0#8 ∨ vs9.values[l]?.getD 0#8 = 1#8 ∨
      vs9.values[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0xFF#8 ↔ vs9.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hlvl_le9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat ≤ h9.cur_level.toNat)
    (hrsn0_9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
      vs9.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit vs2.work_stk2 l]))
    (hft9_0 : (vs9.frame_trail[0]?.getD 0#32).toNat = 0)
    (h9_cl0 : h9.cur_level = 0#64 → h9.trail_end = 0#64 ∧ h9.propagated = 0#64)
    (hm9' : (Eq (h9.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ ArrSet h9 compactArrs vs9 ⋆
      swpSchedRegion h9 ⋆ F hp h9 ⋆ R) m9)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' →
      CompactHdrFrame h h' → CompactHdrBounds h' → ArrLensOk h' compactArrs vs' →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      FrameDecOk h' vs'.frame_dec → h'.dense_mode = 0#64 →
      h'.cur_level.toNat ≤ h.cur_level.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      h'.cur_vars.toNat ≤ h.cur_vars.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
        (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆
        swpSchedRegion h' ⋆ F hp h' ⋆ R) m' →
      Q (r, ()) m') :
    wp Γ Q X (compactPostHeapExpr hp ast ncv) m9 := by
  have hncv_60 : ncv.toNat < 2 ^ 60 := by
    have := h9_cv ▸ hncv_max9
    unfold dimacsBound at hmx_9
    omega
  unfold compactPostHeapExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hast_nz : ast ≠ 0#64 := hc
        have hroot_cases : ast = 2#64 ∨ ast = 3#64 := by
          rcases hret_cases with rfl | rfl | rfl
          · exact absurd rfl hast_nz
          · exact Or.inl rfl
          · exact Or.inr rfl
        refine wp_join0 (compactRootPost F hp ncv al6 wl6 F_cur ext1 h9 vs2 vs9 R) ?_ ?_
        · rintro _ m10 ⟨h10, vs10, h10_cfg, h10_tl, h10_mc, h10_dl, h10_dc, h10_dv,
            h10_cv, h10_al, h10_wl, h10_te, h10_pr, h10_cl, h10_inc, h10_dm,
            h10_fu, h10_el, h10_fr, hlen10, hwv10, hws10, har10, hll10, hfd10, hft10, hgu10,
            hdom10, hneg10, hroot10, hm10⟩
          rw [Blocks.get_here]
          have hcmp910 : CompactCfgCompat h9 h10 := CompactCfgCompat.of_cfgEq h10_cfg.symm
          have hfr10 : CompactHdrFrame h h10 :=
            hfr9.trans ⟨hcmp910, h10_tl, h10_mc, h10_dl, h10_dc, h10_dv⟩
          have htw10 : CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h10 vs10 :=
            compactTrailWitness_of_root h10_te h10_cl
              (by rw [hft10]; exact hft9_0)
              (fun l hl h1v => (hroot10 l hl h1v).1)
              (fun l hl h1v => (hroot10 l hl h1v).2.1)
          have hmx_10 : h10.max_vars.toNat < 2 * dimacsBound := hcmp910.max_vars_eq ▸ hmx_9
          have hac_10 : h10.arena_cap.toNat < 2 * dimacsBound := hcmp910.arena_cap_eq ▸ hac_9
          have hwc_10 : h10.wcap.toNat < 2 * dimacsBound := hcmp910.wcap_eq ▸ hwc_9
          have hext_10 : h10.extend_cap.toNat < dimacsBound := hcmp910.extend_cap_eq ▸ hext_cap9
          have hdel_10 : h10.delayed_cap.toNat < dimacsBound := hcmp910.delayed_cap_eq ▸ hdel_cap9
          have hcv_m10 : h10.cur_vars.toNat ≤ h10.max_vars.toNat := by
            rw [h10_cv, hcmp910.max_vars_eq, ← h9_cv]; exact hncv_max9
          have hal_c10 : h10.arena_len.toNat ≤ h10.arena_cap.toNat := by
            rw [h10_al, hcmp910.arena_cap_eq, ← h9_al]; exact hal_le9
          have hwl_c10 : h10.wlen.toNat ≤ h10.wcap.toNat := by
            rw [h10_wl, hcmp910.wcap_eq, ← h9_wl]; exact hwl_le9
          have hte_le10 : h10.trail_end.toNat ≤ h10.cur_vars.toNat := by
            rw [h10_te]; exact Nat.zero_le _
          have hpr_le10 : h10.propagated.toNat ≤ h10.trail_end.toNat := by
            rw [h10_te, h10_pr]; exact Nat.le_refl _
          have hcl_le10 : h10.cur_level.toNat ≤ h.cur_level.toNat := by
            rw [h10_cl]; exact Nat.zero_le _
          have hfu_10 : h10.fuel.toNat ≤ h.fuel.toNat := by rw [h10_fu]; exact hfu9
          have hel_10 : h10.extend_len.toNat ≤ h10.extend_cap.toNat := by
            rw [h10_el, hcmp910.extend_cap_eq]; exact hel9
          have hbin10 : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur
              old_cv.toNat h10.wlen.toNat vs10.watch_vec vs10.watch_stk := by
            rw [hwv10, hws10, h10_wl, ← h9_wl]; exact hbin9
          have har10' : CompactArenaOk ncv.toNat vs2.work_stk2 F_cur
              h10.arena_len.toNat vs10.arena := by
            rw [har10, h10_al, ← h9_al]; exact har9
          have hll10' : LastLearnedWf h10.arena_len.toNat vs10.arena vs10.last_learned := by
            rw [har10, hll10, h10_al, ← h9_al]; exact hll9
          have hfro10' : FirstReducibleOk h10.arena_len.toNat h10.first_reducible vs10.arena := by
            rw [har10, h10_fr, h10_al, ← h9_al]; exact hfro9
          have hfd10' : FrameDecOk h10 vs10.frame_dec := fun L h1L hL => by
            have hz : (0#64 : BitVec 64).toNat = 0 := rfl
            rw [h10_cl, hz] at hL; omega
          have hgu10' : (vs10.glue_used[23]?.getD 0#32).toNat ≤ h10.max_vars.toNat + 1 := by
            rw [hgu10, hcmp910.max_vars_eq]; exact hgu9
          exact compact_post_root_finish hcal.frame (h := h) (h9 := h10)
            (vs := vs) (vs2 := vs2) (vs9 := vs10)
            hmx_10 hac_10 hwc_10 hext_10 hdel_10 hcv_m10 hal_c10 hwl_c10
            hte_le10 hpr_le10 h10_inc h10_dm h10_cv hncv_le hncv_h hcl_le10
            hfu_10 hel_10 hw2a_1 hm6_1 hfr10 hlen10 hext_sound
            hunsat2 hbin10 har10' htw10 hll10' hfro10' hfd10' hgu10'
            hdom10 hneg10 (fun l hl h1v _ => (hroot10 l hl h1v).2.2) hm10 hQ
        · intro Js_root hJs_root
          exact compact_post_heap_clear_wp hcal.frame_clr hmx_9 hncv_max9 hinc9 hdm9
            h9_cv h9_al h9_wl hlen9 hdom9 hneg9 hlvl_le9 hrsn0_9 hsound9 h9_cl0 hm9' hJs_root
    · ftactic =>
        have hast0 : ast = 0#64 := hc
        exact compact_post_rewatch hcal.frame hcal.rewatch
          (h := h) (h9 := h9) (vs := vs) (vs2 := vs2) (vs9 := vs9)
          hmx_9 hac_9 hwc_9 hext_cap9 hdel_cap9 hncv_max9 hal_le9 hwl_le9
          hte9_le hpr9_le hinc9 hdm9
          h9_cv hncv_le hncv_h hcl9_le hfu9 hel9 hw2a_1 hm6_1 hfr9 hlen9
          hext_sound hbin9 har9 (hast0_9 hast0) hll9 hfro9 hfd9 hgu9 hdom9 hneg9 hsound9
          hm9' hQ

private noncomputable def compactPostQueueExpr (hp ast ncv : Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := []) "kissat_compact_queue"
    (Arg.var hp, Arg.var ncv, ()) fun _p_16 =>
  Expr.call (as := [i64, i64]) (bs := []) "kissat_compact_heap"
    (Arg.var hp, Arg.var ncv, ()) fun _p_17 =>
  compactPostHeapExpr hp ast ncv

private noncomputable def compactPostVarsExpr (hp old_cv ast ncv : Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_compact_variables"
    (Arg.var hp, Arg.var old_cv, Arg.var ncv, ()) fun _p_15 =>
  compactPostQueueExpr hp ast ncv

private theorem compact_post_queue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp ast ncv old_cv al6 wl6 : BitVec 64} {h h7 : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs2 vs7 : ArrVals} {R : Mem 64 → Prop} {m7 : Mem 64}
    (hmx_7 : h7.max_vars.toNat < 2 * dimacsBound)
    (hac_7 : h7.arena_cap.toNat < 2 * dimacsBound)
    (hwc_7 : h7.wcap.toNat < 2 * dimacsBound)
    (hext_cap7 : h7.extend_cap.toNat < dimacsBound)
    (hdel_cap7 : h7.delayed_cap.toNat < dimacsBound)
    (hncv_max7 : ncv.toNat ≤ h7.max_vars.toNat)
    (hal_le7 : al6.toNat ≤ h7.arena_cap.toNat)
    (hwl_le7 : wl6.toNat ≤ h7.wcap.toNat)
    (hte7_le : h7.trail_end.toNat ≤ h7.cur_vars.toNat)
    (hpr7_le : h7.propagated.toNat ≤ h7.trail_end.toNat)
    (hinc7 : h7.inconsistent = 0#64) (hdm7 : h7.dense_mode = 0#64)
    (h7_cv : h7.cur_vars = ncv) (h7_al : h7.arena_len = al6) (h7_wl : h7.wlen = wl6)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hncv_h : ncv.toNat ≤ h.cur_vars.toNat)
    (hcl7_le : h7.cur_level.toNat ≤ h.cur_level.toNat)
    (hfu7 : h7.fuel.toNat ≤ h.fuel.toNat)
    (hel7 : h7.extend_len.toNat ≤ h7.extend_cap.toNat)
    (hw2a_1 : M6ExtW2aRel ext ext1) (hm6_1 : M6Geom hp ext1)
    (hfr7 : CompactHdrFrame h h7) (hlen7 : ArrLensOk h7 compactArrs vs7)
    (hext_sound : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hunsat2 : ast = 2#64 → F0.Unsat)
    (hret_cases : ast = 0#64 ∨ ast = 2#64 ∨ ast = 3#64)
    (hbin7 : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur old_cv.toNat wl6.toNat
      vs7.watch_vec vs7.watch_stk)
    (har7 : CompactArenaOk ncv.toNat vs2.work_stk2 F_cur al6.toNat vs7.arena)
    (hast0_7 : ast = 0#64 → CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h7 vs7)
    (hll7 : LastLearnedWf al6.toNat vs7.arena vs7.last_learned)
    (hfro7 : FirstReducibleOk al6.toNat h7.first_reducible vs7.arena)
    (hfd7_new : FrameDecOk h7 vs7.frame_dec)
    (hgu7 : (vs7.glue_used[23]?.getD 0#32).toNat ≤ h7.max_vars.toNat + 1)
    (hdom7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 0#8 ∨ vs7.values[l]?.getD 0#8 = 1#8 ∨
      vs7.values[l]?.getD 0#8 = 0xFF#8)
    (hneg7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 0xFF#8 ↔ vs7.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hlvl_le7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat ≤ h7.cur_level.toNat)
    (hrsn0_7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat = 0 →
      vs7.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit vs2.work_stk2 l]))
    (hft7_0 : (vs7.frame_trail[0]?.getD 0#32).toNat = 0)
    (h7_cl0 : h7.cur_level = 0#64 → h7.trail_end = 0#64 ∧ h7.propagated = 0#64)
    (hm7' : (Eq (h7.At hp) ⋆ ArrSet h7 compactArrs vs7 ⋆ F hp h7 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R)) m7)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' →
      CompactHdrFrame h h' → CompactHdrBounds h' → ArrLensOk h' compactArrs vs' →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      FrameDecOk h' vs'.frame_dec → h'.dense_mode = 0#64 →
      h'.cur_level.toNat ≤ h.cur_level.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      h'.cur_vars.toNat ≤ h.cur_vars.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
        (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆
        swpSchedRegion h' ⋆ F hp h' ⋆ R) m' →
      Q (r, ()) m') :
    wp Γ Q X (compactPostQueueExpr hp ast ncv) m7 := by
  unfold compactPostQueueExpr
  have hq_ok7 : CompactQueueOk ncv vs7.q_stamp vs7.q_prev vs7.q_next vs7.wsort vs7.flags := by
    have hqs7 : vs7.q_stamp.length = h7.max_vars.toNat := hlen7 .q_stamp (by decide)
    have hqp7 : vs7.q_prev.length = h7.max_vars.toNat := hlen7 .q_prev (by decide)
    have hqn7 : vs7.q_next.length = h7.max_vars.toNat := hlen7 .q_next (by decide)
    have hws7' : vs7.wsort.length = 2 * h7.max_vars.toNat := hlen7 .wsort (by decide)
    have hfl7 : vs7.flags.length = h7.max_vars.toNat := hlen7 .flags (by decide)
    have hd7 := hmx_7; unfold dimacsBound at hd7
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hncv_le_q : ncv.toNat ≤ h7.cur_vars.toNat := by rw [h7_cv]; exact Nat.le_refl _
  refine wp_call_of_spec _ _ (hcal.queue _ _ _ X ?_)
  refine ⟨h7, vs7, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R,
    hncv_le_q, hq_ok7, hlen7, hm7',
    fun qf8 ql8 qsi8 qss8 qcs8 qs8 qp8 qn8 ws8 m8 hqs8 hqp8 hqn8 hws8 hm8 => ?_⟩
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
      dsimp only [h8, compactQueueUpdHdr]; rw [h7_cv]; exact hncv_max7
    have hsc8 : vs8.score.length = h8.max_vars.toNat := hlen8 .score (by decide)
    have hhp8 : vs8.heap.length = h8.max_vars.toNat := hlen8 .heap (by decide)
    have hps8 : vs8.pos.length = h8.max_vars.toNat := hlen8 .pos (by decide)
    have hfl8 : vs8.flags.length = h8.max_vars.toNat := hlen8 .flags (by decide)
    have hws1_8 : vs8.work_stk1.length = 2 * h8.max_vars.toNat := hlen8 .work_stk1 (by decide)
    exact ⟨hmx_7, hcv_le_m8, hncv_max7, hsc8, hhp8, hps8, hfl8, hws1_8⟩
  refine wp_call_of_spec _ _ (hcal.heap _ _ _ X ?_)
  refine ⟨h8, vs8, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R,
    hncv_le_q, hhp_ok8, hlen8, hm8,
    fun hlen9 hparr9 ps9 m9 hhp9 hps9 hm9 => ?_⟩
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
    rw [hswp9]; exact csep_from_callee hm9
  have hfr9 : CompactHdrFrame h h9 :=
    hfr7.trans (CompactHdrFrame.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have h9_cv : h9.cur_vars = ncv := by
    dsimp only [h9, h8]; unfold compactQueueUpdHdr; exact h7_cv
  have h9_al : h9.arena_len = al6 := by
    dsimp only [h9, h8]; unfold compactQueueUpdHdr; exact h7_al
  have h9_wl : h9.wlen = wl6 := by
    dsimp only [h9, h8]; unfold compactQueueUpdHdr; exact h7_wl
  have h9_fr : h9.first_reducible = h7.first_reducible := by
    dsimp only [h9, h8]; unfold compactQueueUpdHdr; rfl
  have hcmp79 : CompactCfgCompat h7 h9 := by
    dsimp only [h9, h8]; unfold compactQueueUpdHdr; exact CompactCfgCompat.of_cfgEq rfl
  have hmx_9 : h9.max_vars.toNat < 2 * dimacsBound := hcmp79.max_vars_eq ▸ hmx_7
  have hac_9 : h9.arena_cap.toNat < 2 * dimacsBound := hcmp79.arena_cap_eq ▸ hac_7
  have hwc_9 : h9.wcap.toNat < 2 * dimacsBound := hcmp79.wcap_eq ▸ hwc_7
  have hext_cap9 : h9.extend_cap.toNat < dimacsBound := hcmp79.extend_cap_eq ▸ hext_cap7
  have hdel_cap9 : h9.delayed_cap.toNat < dimacsBound := hcmp79.delayed_cap_eq ▸ hdel_cap7
  have hncv_max9 : h9.cur_vars.toNat ≤ h9.max_vars.toNat := by
    rw [h9_cv, hcmp79.max_vars_eq]; exact hncv_max7
  have hal_le9 : h9.arena_len.toNat ≤ h9.arena_cap.toNat := by
    rw [h9_al, hcmp79.arena_cap_eq]; exact hal_le7
  have hwl_le9 : h9.wlen.toNat ≤ h9.wcap.toNat := by
    rw [h9_wl, hcmp79.wcap_eq]; exact hwl_le7
  have hast0_9 : ast = 0#64 →
      CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h9 vs9 := fun hast0 => by
    have htw7 := hast0_7 hast0
    exact { htw7 with }
  exact compact_post_heap hcal
    hmx_9 hac_9 hwc_9 hext_cap9 hdel_cap9 hncv_max9 hal_le9 hwl_le9
    (by rw [h9_cv, ← h7_cv]; exact hte7_le) hpr7_le hinc7 hdm7
    h9_cv h9_al h9_wl hncv_le hncv_h hcl7_le hfu7 hel7
    hw2a_1 hm6_1 hfr9 hlen9 hext_sound hunsat2 hret_cases
    (by simpa only [h9_wl] using hbin7)
    (by simpa only [h9_al] using har7)
    hast0_9
    (by simpa only [h9_al] using hll7)
    (by simpa only [h9_al, h9_fr] using hfro7)
    hfd7_new
    (by simpa only [hcmp79.max_vars_eq] using hgu7)
    hdom7 hneg7 hlvl_le7 hrsn0_7 hsound7 hft7_0 h7_cl0 hm9' hQ

private theorem compact_vars_hdr7_props
    {ncv al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6 tgt7 bst7 n_unass7 qsi7 : BitVec 64}
    {h h1 h3 h5 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs1 vs2 : ArrVals}
    (hfr3 : CompactHdrFrame h h3) (hb1_c : CompactHdrBounds h1)
    (hw1c : CoreWitnessInv F0 F_cur h1 vs1)
    (hbij2 : CompactBijOk h1.cur_vars.toNat ncv.toNat vs1.values vs2.work_stk1 vs2.work_stk2)
    (hguard : 0 < h1.cur_level.toNat → PosLevelGuardOk h1 ncv vs2)
    (hvs2_def : vs2 = { vs1 with work_stk1 := vs2.work_stk1, work_stk2 := vs2.work_stk2 })
    (hinc_eq0 : h1.inconsistent = 0#64) (hdm1 : h1.dense_mode = 0#64)
    (hcl1 : h1.cur_level.toNat ≤ h.cur_level.toNat) (hfu1 : h1.fuel.toNat ≤ h.fuel.toNat)
    (hf35 : CompactHdrFrame h3 h5) (h5_mv : h5.max_vars = h1.max_vars)
    (h5_el : h5.extend_len = h3.extend_len) (hel3 : h3.extend_len.toNat ≤ h3.extend_cap.toNat)
    (h5_cl : h5.cur_level = h1.cur_level) (h5_te : h5.trail_end = h1.trail_end)
    (h5_pr : h5.propagated = h1.propagated) (h5_inc : h5.inconsistent = h1.inconsistent)
    (h5_dm : h5.dense_mode = h1.dense_mode) (h5_fu : h5.fuel = h1.fuel)
    (h5_exeq : h5.extend_cap = h3.extend_cap) (hncv_le : ncv.toNat ≤ h1.cur_vars.toNat) :
    let h6 := compactArenaUpdHdr h5 al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6
    let h7 := compactVarsUpdHdr h6 ncv tgt7 bst7 n_unass7 qsi7
    CompactCfgCompat h6 h7 ∧
    CompactHdrFrame h h7 ∧
    h7.cur_vars = ncv ∧ h7.arena_len = al6 ∧ h7.wlen = wl6 ∧
    h7.first_reducible = fred6 ∧
    h7.trail_end.toNat ≤ h7.cur_vars.toNat ∧
    h7.propagated.toNat ≤ h7.trail_end.toNat ∧
    h7.cur_level.toNat ≤ h.cur_level.toNat ∧
    h7.inconsistent = 0#64 ∧ h7.dense_mode = 0#64 ∧
    h7.fuel.toNat ≤ h.fuel.toNat ∧
    h7.extend_len.toNat ≤ h7.extend_cap.toNat ∧
    h7.cur_level = h1.cur_level ∧
    (h7.cur_level = 0#64 → h7.trail_end = 0#64 ∧ h7.propagated = 0#64) := by
  intro h6 h7
  have hcv1_le := hb1_c.dense.cur_vars_le
  have h2_vals : vs2.values = vs1.values := hvs2_def ▸ rfl
  have hncv_max : ncv.toNat ≤ h6.max_vars.toNat := h5_mv ▸ Nat.le_trans hncv_le hcv1_le
  have hcmp67 : CompactCfgCompat h6 h7 := compactVarsUpdHdr_compat hncv_max
  have hf36 : CompactHdrFrame h3 h6 :=
    hf35.trans
      ⟨by dsimp only [h6]; unfold compactArenaUpdHdr; exact CompactCfgCompat.of_cfgEq rfl,
       by dsimp only [h6]; unfold compactArenaUpdHdr; rfl,
       by dsimp only [h6]; unfold compactArenaUpdHdr; rfl,
       by dsimp only [h6]; unfold compactArenaUpdHdr; rfl,
       by dsimp only [h6]; unfold compactArenaUpdHdr; rfl,
       by dsimp only [h6]; unfold compactArenaUpdHdr; rfl⟩
  have hfr67 : CompactHdrFrame h6 h7 :=
    ⟨hcmp67,
     by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl,
     by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl,
     by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl,
     by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl,
     by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl⟩
  have h7_cv : h7.cur_vars = ncv := by
    dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl
  have h7_cl_eq : h7.cur_level = h1.cur_level := by
    dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> exact h5_cl
  have h7_cl0 : h7.cur_level = 0#64 → h7.trail_end = 0#64 ∧ h7.propagated = 0#64 := fun hcl0_7 => by
    have hcl0_6 : h6.cur_level = 0#64 := h5_cl.trans (h7_cl_eq.symm.trans hcl0_7)
    refine ⟨?_, ?_⟩
    · dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only
      rw [ite_eq_left_iff.mpr (fun hn => absurd hcl0_6 hn)]; split <;> rfl
    · dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only
      rw [ite_eq_left_iff.mpr (fun hn => absurd hcl0_6 hn)]; split <;> rfl
  refine ⟨hcmp67, (hfr3.trans hf36).trans hfr67, h7_cv,
    by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl,
    by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl,
    by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl,
    ?_, ?_, h7_cl_eq ▸ hcl1,
    by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> exact h5_inc.trans hinc_eq0,
    by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> exact h5_dm.trans hdm1,
    by dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> exact h5_fu ▸ hfu1,
    ?_, h7_cl_eq, h7_cl0⟩
  · rw [h7_cv]
    by_cases hcl0_6 : h6.cur_level = 0#64
    · rw [(h7_cl0 (h7_cl_eq.trans (h5_cl.symm.trans hcl0_6))).1]; exact Nat.zero_le _
    · have hcl_pos : 0 < h1.cur_level.toNat :=
        Nat.zero_lt_of_ne_zero fun h0 =>
          hcl0_6 (BitVec.eq_of_toNat_eq (by rw [← h5_cl] at h0; exact h0))
      have hte_eq : h7.trail_end = h1.trail_end := by
        dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcl0_6)]; split <;> exact h5_te
      rw [hte_eq]
      exact compactTrailEnd_le_ncv (hvs2_def ▸ coreWitnessInv_of_work_ext hw1c)
        (h2_vals ▸ hbij2) (hguard hcl_pos)
  · by_cases hcl0_6 : h6.cur_level = 0#64
    · obtain ⟨hte0, hpr0⟩ := h7_cl0 (h7_cl_eq.trans (h5_cl.symm.trans hcl0_6))
      rw [hte0, hpr0]; exact Nat.le_refl _
    · have hte_eq : h7.trail_end = h1.trail_end := by
        dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcl0_6)]; split <;> exact h5_te
      have hpr_eq : h7.propagated = h1.propagated := by
        dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcl0_6)]; split <;> exact h5_pr
      rw [hte_eq, hpr_eq]; exact hb1_c.dense.propagated_le
  · have hel_eq : h7.extend_len = h6.extend_len := by
      dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl
    rw [hel_eq, hcmp67.extend_cap_eq]
    have h6_ec : h6.extend_cap = h3.extend_cap := h5_exeq
    have h6_el : h6.extend_len = h3.extend_len := h5_el
    rw [h6_ec, h6_el]; exact hel3

private noncomputable def compactBinsDefragArenaExpr
    (hp old_cv ncv : Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_compact_binaries"
    (Arg.var hp, Arg.var old_cv, Arg.var ncv, ()) fun _p_12 =>
  Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (Arg.var hp, ()) fun _p_13 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_compact_arena"
    (Arg.var hp, Arg.var old_cv, ()) fun p_14 =>
  compactPostVarsExpr hp old_cv p_14.fst ncv

private noncomputable def compactMarkReasonsJoinExpr
    (hp : Val i64) (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p_11 => cont) Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 160, ())⟩ fun p_11 =>
  Expr.load i64 (Arg.var p_11.fst) fun ld =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, (Arg.var ld, Arg.imm 0, ())⟩ fun p_12 =>
  Expr.jnz (Arg.var p_12.fst)
    (Expr.call (as := [i64, .bool]) (bs := []) "kissat_mark_reason_clauses_impl"
      (Arg.var hp, Arg.imm true, ()) fun _p => Expr.jump Js.fst ())
    (Expr.jump Js.fst ())

private noncomputable def compactMidExpr (hp old_cv ncv : Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64]) (bs := [.bool]) "kissat_compact_record_extend"
    (Arg.var hp, Arg.var old_cv, Arg.var ncv, ()) fun p_10 =>
  Expr.jnz (Arg.var p_10.fst)
    (compactMarkReasonsJoinExpr hp (compactBinsDefragArenaExpr hp old_cv ncv))
    (Expr.ret (Arg.imm 1, ()))

private theorem compact_after_arena_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp ast ncv : BitVec 64} {h h1 h3 h5 : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs1 vs2 vs3 vs5 : ArrVals}
    {ar3m : List (BitVec 32)} {R : Mem 64 → Prop}
    {al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6 : BitVec 64}
    {ar6 rsns6 wvec6 wstk6 ll6 ws6 : List (BitVec 32)} {m6 : Mem 64}
    (hm6_1 : M6Geom hp ext1) (hw2a_1 : M6ExtW2aRel ext ext1)
    (hfr3 : CompactHdrFrame h h3) (hb1_c : CompactHdrBounds h1)
    (hw1c : CoreWitnessInv F0 F_cur h1 vs1)
    (hw3m : CoreWitnessInv F0 F_cur h3 { vs3 with arena := ar3m })
    (hbij2 : CompactBijOk h1.cur_vars.toNat ncv.toNat vs1.values vs2.work_stk1 vs2.work_stk2)
    (hguard : 0 < h1.cur_level.toNat → PosLevelGuardOk h1 ncv vs2)
    (hinc_eq0 : h1.inconsistent = 0#64) (hdm1 : h1.dense_mode = 0#64)
    (hcl1 : h1.cur_level.toNat ≤ h.cur_level.toNat)
    (hcv1_eq : h1.cur_vars = h.cur_vars) (hfu1 : h1.fuel.toNat ≤ h.fuel.toNat)
    (hfold_cv : h5.cur_vars = h1.cur_vars)
    (hf35 : CompactHdrFrame h3 h5)
    (h5_mv : h5.max_vars = h1.max_vars)
    (h5_ac : h5.arena_cap = h1.arena_cap)
    (h5_wc : h5.wcap = h1.wcap)
    (h5_ec : h5.extend_cap = h1.extend_cap)
    (h5_dc : h5.delayed_cap = h1.delayed_cap)
    (h5_el : h5.extend_len = h3.extend_len)
    (h3_te : h3.trail_end = h1.trail_end)
    (hel3 : h3.extend_len.toNat ≤ h3.extend_cap.toNat)
    (h5_cl : h5.cur_level = h1.cur_level)
    (h5_te : h5.trail_end = h1.trail_end)
    (h5_pr : h5.propagated = h1.propagated)
    (h5_inc : h5.inconsistent = h1.inconsistent)
    (h5_dm : h5.dense_mode = h1.dense_mode)
    (h5_fu : h5.fuel = h1.fuel)
    (hvs5_eq : vs5.values = vs1.values ∧ vs5.level = vs1.level ∧
      vs5.trail = vs1.trail ∧ vs5.work_stk1 = vs2.work_stk1 ∧
      vs5.work_stk2 = vs2.work_stk2 ∧ vs5.frame_trail = vs1.frame_trail ∧
      vs5.frame_dec = vs2.frame_dec ∧ vs5.arena = ar3m ∧ vs5.reason = vs1.reason)
    (hvs3_eq : vs3.trail = vs1.trail ∧ vs3.level = vs1.level ∧ vs3.reason = vs1.reason)
    (hvs2_def : vs2 = { vs1 with work_stk1 := vs2.work_stk1, work_stk2 := vs2.work_stk2 })
    (hsw5 : swpSchedRegion h5 = swpSchedRegion h1)
    (h5_exeq : h5.extend_cap = h3.extend_cap)
    (hlen5 : ArrLensOk h5 compactArrs vs5)
    (hncv_le : ncv.toNat ≤ h1.cur_vars.toNat)
    (hpost6 : CompactArenaPost F0 F_cur ncv.toNat vs2.work_stk2 h5 h1.cur_vars
      ast al6 fred6 wl6 oom6 vs5.arena ar6 vs5.values vs5.level vs5.reason rsns6 vs5.work_stk1
      vs5.watch_vec wvec6 vs5.watch_stk wstk6 ll6 vs5.wsort ws6)
    (hm6 : (Eq ((compactArenaUpdHdr h5 al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6).toBytes.At hp) ⋆
      ArrSet (compactArenaUpdHdr h5 al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6) compactArrs
        { vs5 with
          arena := ar6, reason := rsns6, watch_vec := wvec6,
          watch_stk := wstk6, last_learned := ll6, wsort := ws6 } ⋆
      F hp (compactArenaUpdHdr h5 al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6) ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) m6)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' →
      CompactHdrFrame h h' → CompactHdrBounds h' → ArrLensOk h' compactArrs vs' →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      FrameDecOk h' vs'.frame_dec → h'.dense_mode = 0#64 →
      h'.cur_level.toNat ≤ h.cur_level.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      h'.cur_vars.toNat ≤ h.cur_vars.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
        (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆
        swpSchedRegion h' ⋆ F hp h' ⋆ R) m' →
      Q (r, ()) m') :
    wp Γ Q X (compactPostVarsExpr hp h1.cur_vars ast ncv) m6 := by
  have hmx_1 := hb1_c.dense.max_vars_lt
  have hac_1 := hb1_c.dense.arena_cap_lt
  have hwc_1 := hb1_c.dense.wcap_lt
  have hcv1_le := hb1_c.dense.cur_vars_le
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
    change nv ≤ (vs5.work_stk2[nv]?.getD 0#32).toNat ∧
      (vs5.work_stk2[nv]?.getD 0#32).toNat < h1.cur_vars.toNat
    rw [hvs5_eq.2.2.2.2.1, hinv_ov, Option.getD_some,
      bv32_ofNat_toNat (by unfold dimacsBound at hmx_1; omega)]
    exact ⟨hnv_le, hov⟩
  have hm6' : (Eq (h6.At hp) ⋆ ArrSet h6 compactArrs vs6 ⋆ swpSchedRegion h6 ⋆
      F hp h6 ⋆ (array64 (hp - 2304#64) ext1 ⋆ R)) m6 := by
    have hsw : swpSchedRegion h6 = swpSchedRegion h1 := hsw5
    rw [hsw]; exact csep_to_vars hm6
  have h2_trl : vs2.trail = vs1.trail := hvs2_def ▸ rfl
  have h2_lvl : vs2.level = vs1.level := hvs2_def ▸ rfl
  have h2_rsn : vs2.reason = vs1.reason := hvs2_def ▸ rfl
  have h2_vals : vs2.values = vs1.values := hvs2_def ▸ rfl
  have h5_vals : vs5.values = vs1.values := hvs5_eq.1
  have h5_lvl : vs5.level = vs1.level := hvs5_eq.2.1
  have h5_ws1 : vs5.work_stk1 = vs2.work_stk1 := hvs5_eq.2.2.2.1
  have h6_vals : vs6.values = vs1.values := h5_vals
  have h6_lvl : vs6.level = vs1.level := h5_lvl
  have h6_trl : vs6.trail = vs1.trail := hvs5_eq.2.2.1
  have h6_ws1 : vs6.work_stk1 = vs2.work_stk1 := h5_ws1
  have h6_ws2 : vs6.work_stk2 = vs2.work_stk2 := hvs5_eq.2.2.2.2.1
  have h6_ftrl : vs6.frame_trail = vs1.frame_trail := hvs5_eq.2.2.2.2.2.1
  have h6_fd : vs6.frame_dec = vs2.frame_dec := hvs5_eq.2.2.2.2.2.2.1
  have hvs5_ar : vs5.arena = ar3m := hvs5_eq.2.2.2.2.2.2.2.1
  have hvs5_rsn : vs5.reason = vs1.reason := hvs5_eq.2.2.2.2.2.2.2.2
  have h6_ar : vs6.get ArrayFieldTag.arena = ar6 := rfl
  have h6_rsn : vs6.reason = rsns6 := rfl
  have h6_mx : h6.max_vars.toNat < 2 * dimacsBound := h5_mv ▸ hmx_1
  have h6_cv : h6.cur_vars = h1.cur_vars := by
    dsimp only [h6]; unfold compactArenaUpdHdr; exact hfold_cv
  have h6_cl : h6.cur_level = h1.cur_level := by
    dsimp only [h6]; unfold compactArenaUpdHdr; exact h5_cl
  have h6_te : h6.trail_end = h1.trail_end := by
    dsimp only [h6]; unfold compactArenaUpdHdr; exact h5_te
  have h6_cv_le : h1.cur_vars.toNat ≤ h6.max_vars.toNat := h5_mv ▸ hcv1_le
  have h6_te_le : h6.trail_end.toNat ≤ h6.max_vars.toNat :=
    h5_mv ▸ h6_te ▸ Nat.le_trans hb1_c.dense.trail_end_le hcv1_le
  have h6_cl_le : h6.cur_level.toNat ≤ h6.max_vars.toNat :=
    h5_mv ▸ h6_cl ▸
      Nat.le_trans hw1c.cur_level_le (Nat.le_trans hb1_c.dense.trail_end_le hcv1_le)
  unfold compactPostVarsExpr
  refine wp_call_of_spec _ _ (hcal.vars _ _ _ X ?_)
  refine ⟨h6, vs6, array64 (hp - 2304#64) ext1 ⋆ R,
    h6_mx, h6_cv, h6_cv_le, hncv_le, h6_te_le, h6_cl_le,
    hlen6, hinv_b,
    fun hpos =>
      ⟨fun i hi => by
         have hpos' : 0 < h1.cur_level.toNat := by simpa [h6_cl] using hpos
         have hte' : i < h1.trail_end.toNat := by simpa [h6_te] using hi
         have htr := (hguard hpos').trail_ok i hte'
         change i < h1.trail_end.toNat at hte'
         simpa [h2_trl, h6_trl, h6_ws1] using And.intro htr.1 htr.2.2.1,
       fun L h1L hL => by
         have hpos' : 0 < h1.cur_level.toNat := by simpa [h6_cl] using hpos
         have hL' : L ≤ h1.cur_level.toNat := by simpa [h6_cl] using hL
         have hf := (hguard hpos').fdec_ok L h1L hL'
         simpa [h6_fd, h6_ws1] using hf⟩,
    hm6', fun tgt7 bst7 n_unass7 qsi7 vs7 m7 hlen7 hpres7 hft7 _ hfd7_new
      hlvl7 hrsn7 htrl7 _ _ hgu7 hm7 => ?_⟩
  dsimp only [Arg.val] at hm7 hgu7
  let h7 := compactVarsUpdHdr h6 ncv tgt7 bst7 n_unass7 qsi7
  have hncv_max : ncv.toNat ≤ h6.max_vars.toNat :=
    h5_mv ▸ Nat.le_trans hncv_le hcv1_le
  obtain ⟨hcmp67, hfr7, h7_cv, h7_al, h7_wl, h7_fr, hte7_le, hpr7_le, hcl7_le,
    hinc7, hdm7, hfu7, hel7, h7_cl_eq, h7_cl0⟩ :=
    compact_vars_hdr7_props (al6 := al6) (fred6 := fred6) (ni6 := ni6) (nr6 := nr6)
      (wl6 := wl6) (wu6 := wu6) (nb6 := nb6) (oom6 := oom6) (tgt7 := tgt7) (bst7 := bst7)
      (n_unass7 := n_unass7) (qsi7 := qsi7) hfr3 hb1_c hw1c hbij2 hguard hvs2_def
      hinc_eq0 hdm1 hcl1 hfu1 hf35 h5_mv h5_el hel3 h5_cl h5_te h5_pr h5_inc h5_dm
      h5_fu h5_exeq hncv_le
  have hft_len : 0 < vs6.frame_trail.length := by
    have h0 : vs6.frame_trail.length = h6.max_vars.toNat + 1 :=
      hlen6 .frame_trail (by decide)
    omega
  have hm7' : (Eq (h7.At hp) ⋆ ArrSet h7 compactArrs vs7 ⋆ F hp h7 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R)) m7 := by
    have hsw7 : swpSchedRegion h7 = swpSchedRegion h6 := by
      dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only; split <;> rfl
    have hm7_0 : (Eq (h7.At hp) ⋆ ArrSet h7 compactArrs vs7 ⋆ swpSchedRegion h7 ⋆
        F hp h7 ⋆ (array64 (hp - 2304#64) ext1 ⋆ R)) m7 := hm7
    rw [hsw7] at hm7_0 ⊢
    exact csep_from_vars hm7_0
  obtain ⟨hdom7, hneg7, hlvl_le7, hrsn0_7, hsound7⟩ :=
    compactVars_witness_vals hw1c (vs5 := vs6)
      rfl h6_vals h6_lvl
      (fun nv hnv => (hinv_b nv hnv).2)
      (fun nv hnv => by simpa [h6_ws2] using hlvl7 nv hnv)
      (fun nv hnv hc => by
        have hc' := hc; rw [h6_ws2] at hc'
        simpa [h6_ws2, hc'] using hrsn7 nv hnv)
  have hast0_7 : ast = 0#64 →
      CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h7 vs7 := by
    intro hast0
    by_cases hcl0_6 : h6.cur_level = 0#64
    · have hcl0_7 : h7.cur_level = 0#64 := h7_cl_eq.trans (h5_cl.symm.trans hcl0_6)
      have hlvl0_7 : ∀ l < 2 * ncv.toNat,
          vs7.values[l]?.getD 0#8 = 1#8 →
          (vs7.level[l / 2]?.getD 0#32).toNat = 0 := fun l hl h1v => by
        have := hlvl_le7 l hl h1v
        rw [show h1.cur_level = h6.cur_level from h5_cl.symm, hcl0_6] at this
        have hz : (0#64 : BitVec 64).toNat = 0 := rfl
        omega
      refine compactTrailWitness_of_root (h7_cl0 hcl0_7).1 hcl0_7
        (by rw [hft7, List.getElem?_set_self hft_len, Option.getD_some]; rfl)
        hlvl0_7 (fun l hl h1v => hrsn0_7 l hl h1v (hlvl0_7 l hl h1v))
    · have hcl_pos : 0 < h1.cur_level.toNat :=
        Nat.zero_lt_of_ne_zero fun h0 =>
          hcl0_6 (BitVec.eq_of_toNat_eq (by rw [h6_cl]; exact h0))
      have hte_eq : h7.trail_end = h1.trail_end := by
        dsimp only [h7]; unfold compactVarsUpdHdr; dsimp only
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcl0_6)]
        split <;> exact h5_te
      exact compactTrailWitness_of_ast0 (vs6 := vs6) (vs7 := vs7)
        hw1c hw3m (h2_vals ▸ hbij2) (hguard hcl_pos)
        (by
          simpa only [hfold_cv, h5_vals, h5_lvl, h5_ws1, h6_ar, h6_rsn, hvs5_rsn, hvs5_ar]
            using hpost6.reasons_post hast0)
        hmx_1 hcv1_le
        h3_te h2_trl h2_lvl h2_rsn hvs3_eq.1 hvs3_eq.2.1 hvs3_eq.2.2
        hte_eq h7_cl_eq h7_al
        h6_lvl h6_vals rfl h6_trl h6_ws1 h6_ws2
        h6_ftrl (hpres7 .arena (by decide) (by decide))
        hft7
        (fun nv hnv => by simpa [h6_ws2] using hlvl7 nv hnv)
        (fun nv hnv => by simpa [h6_ws2, h6_ws1] using hrsn7 nv hnv)
        (fun i hi => by
          have hpos6 : 0 < h6.cur_level.toNat := by simpa [h6_cl] using hcl_pos
          have hi6 : i < h6.trail_end.toNat := by simpa [h6_te] using hi
          simpa [h6_te, h6_trl, h6_ws1] using (htrl7 hpos6).1 i hi6)
        hlvl_le7 hrsn0_7
  have hwv7 : vs7.watch_vec = vs6.watch_vec := hpres7 .watch_vec (by decide) (by decide)
  have hws7 : vs7.watch_stk = vs6.watch_stk := hpres7 .watch_stk (by decide) (by decide)
  have har7 : vs7.arena = vs6.arena := hpres7 .arena (by decide) (by decide)
  have hll7 : vs7.last_learned = vs6.last_learned :=
    hpres7 .last_learned (by decide) (by decide)
  exact compact_post_queue_wp hcal
    (hcmp67.max_vars_eq ▸ h5_mv ▸ hmx_1)
    (hcmp67.arena_cap_eq ▸ h5_ac ▸ hac_1)
    (hcmp67.wcap_eq ▸ h5_wc ▸ hwc_1)
    (hcmp67.extend_cap_eq ▸ h5_ec ▸ hb1_c.extend_cap_lt)
    (hcmp67.delayed_cap_eq ▸ h5_dc ▸ hb1_c.delayed_cap_lt)
    (hcmp67.max_vars_eq ▸ hncv_max)
    (hcmp67.arena_cap_eq ▸ hpost6.al_le)
    (hcmp67.wcap_eq ▸ hpost6.wl_le)
    hte7_le hpr7_le hinc7 hdm7 h7_cv h7_al h7_wl
    hncv_le (hcv1_eq ▸ hncv_le) hcl7_le hfu7 hel7
    hw2a_1 hm6_1 hfr7 hlen7 hw1c.ext_sound
    hpost6.unsat_of_2 hpost6.ret_cases
    (by rw [hwv7, hws7]; simpa [hfold_cv] using hpost6.bins_ok)
    (by rw [har7]; exact hpost6.arena_ok)
    hast0_7
    (by rw [har7, hll7]; exact hpost6.last_learned_wf)
    (by rw [har7, h7_fr]; exact hpost6.first_red_ok)
    hfd7_new hgu7 hdom7 hneg7
    (fun l hl h1v => h7_cl_eq ▸ hlvl_le7 l hl h1v)
    hrsn0_7
    (fun l hl h1v hl0 => by simpa [h6_ws2] using hsound7 l hl h1v hl0)
    (by rw [hft7, List.getElem?_set_self hft_len, Option.getD_some]; rfl)
    h7_cl0 hm7' hQ

private theorem compact_mark_reasons_join_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp : BitVec 64} {h1 h3 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext1 : List (BitVec 64)} {vs1 vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {cont : Expr Val Cont [i64]}
    (hb1_c : CompactHdrBounds h1) (hw1c : CoreWitnessInv F0 F_cur h1 vs1)
    (hw3 : CoreWitnessInv F0 F_cur h3 vs3) (hlen3 : ArrLensOk h3 compactArrs vs3)
    (h3_eq : h3.max_vars = h1.max_vars ∧ h3.arena_cap = h1.arena_cap ∧
      h3.cur_vars = h1.cur_vars ∧ h3.arena_len = h1.arena_len ∧
      h3.trail_end = h1.trail_end ∧ h3.cur_level = h1.cur_level)
    (hm3 : (Eq (h3.At hp) ⋆ ArrSet h3 compactArrs vs3 ⋆ F hp h3 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) m3)
    (hcont : ∀ mJ,
      (Eq (h3.At hp) ⋆
        ArrSet h3 compactArrs
          { vs3 with
            arena := Spec.Collect.markReasonsEff true h3 vs3.trail vs3.level vs3.reason
              vs3.frame_trail vs3.arena } ⋆
        F hp h3 ⋆ (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) mJ →
      wp Γ Q X cont mJ) :
    wp Γ Q X (compactMarkReasonsJoinExpr hp cont) m3 := by
  have hmx_1 := hb1_c.dense.max_vars_lt
  have hac_1 := hb1_c.dense.arena_cap_lt
  have hcv1_le := hb1_c.dense.cur_vars_le
  have hal1_le := hb1_c.dense.arena_len_le
  rcases h3_eq with ⟨h3_mv, h3_ac, h3_cv, h3_al, h3_te, h3_cl⟩
  let ar3m := Spec.Collect.markReasonsEff true h3 vs3.trail vs3.level vs3.reason
    vs3.frame_trail vs3.arena
  let vs3m := { vs3 with arena := ar3m }
  unfold compactMarkReasonsJoinExpr
  refine wp_join0
    (fun mJ => (Eq (h3.At hp) ⋆ ArrSet h3 compactArrs vs3m ⋆ F hp h3 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) mJ)
    (fun _ mJ hmJ => by rw [Blocks.get_here]; exact hcont mJ hmJ)
    fun J hJ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_call_of_spec _ _ (hcal.markReasons _ _ _ X ?_)
            have h0c : 0 < h3.cur_level.toNat := hc
            have hmr_pre : Spec.Collect.MarkReasonsPre h3 vs3.trail vs3.level
                vs3.reason vs3.frame_trail vs3.arena := fun _ => by
              have hft_l : vs3.frame_trail.length = h1.max_vars.toNat + 1 :=
                h3_mv ▸ hlen3 .frame_trail (by decide)
              have htr_l : vs3.trail.length = h1.max_vars.toNat :=
                h3_mv ▸ hlen3 .trail (by decide)
              have hlv_l : vs3.level.length = h1.max_vars.toNat :=
                h3_mv ▸ hlen3 .level (by decide)
              have hrs_l : vs3.reason.length = h1.max_vars.toNat :=
                h3_mv ▸ hlen3 .reason (by decide)
              have har_l : vs3.arena.length = h1.arena_cap.toNat :=
                h3_ac ▸ hlen3 .arena (by decide)
              have hcl_pos1 : 1 ≤ h1.cur_level.toNat := by rw [← h3_cl]; omega
              have hcl_le : h1.cur_level.toNat ≤ h1.trail_end.toNat := hw1c.cur_level_le
              have hte_le : h1.trail_end.toNat ≤ h1.cur_vars.toNat := hb1_c.dense.trail_end_le
              have hft1 : (vs3.frame_trail[1]?.getD 0#32).toNat ≤ h3.trail_end.toNat :=
                hw3.frame_trail_lt 1 (by omega)
              rw [h3_te, h3_cv, h3_al]
              unfold dimacsBound at hmx_1 hac_1 ⊢
              exact ⟨by omega, by omega, by rw [← h3_te]; exact hft1,
                by omega, by omega, by omega, by omega, by omega, by omega,
                by omega, by omega⟩
            exact ⟨h3, vs3, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
              hmr_pre, hlen3, hm3, fun m3' hm3' => hJ m3' hm3'⟩
        · ftactic =>
            have hcl0_3 : h3.cur_level = 0#64 := by
              apply BitVec.eq_of_toNat_eq
              exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hc)
            have har_eq : ar3m = vs3.arena := by
              dsimp only [ar3m]; unfold Spec.Collect.markReasonsEff
              rw [beq_iff_eq.mpr hcl0_3]; rfl
            have hvs_eq : vs3m = vs3 := by dsimp only [vs3m]; rw [har_eq]
            rw [hvs_eq]; exact hm3

private theorem compact_bins_defrag_arena_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp ncv elen3 : BitVec 64} {h h1 : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs1 : ArrVals}
    {ws1_2 ws2_2 extStk3 ar3m : List (BitVec 32)} {R : Mem 64 → Prop} {mJ : Mem 64}
    (hm6_1 : M6Geom hp ext1) (hw2a_1 : M6ExtW2aRel ext ext1)
    (hfr3 : CompactHdrFrame h (h1.set_extend_len elen3))
    (hb1_c : CompactHdrBounds h1) (hel3 : elen3.toNat ≤ h1.extend_cap.toNat)
    (hw1c : CoreWitnessInv F0 F_cur h1 vs1)
    (hw3m : CoreWitnessInv F0 F_cur (h1.set_extend_len elen3)
      { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2, extend_stk := extStk3, arena := ar3m })
    (hnd3m : ArenaVarsNodup h1.arena_len.toNat ar3m)
    (hrpre5 : CompactReasonPre h1.cur_vars.toNat h1.arena_len.toNat
      ar3m vs1.values vs1.level vs1.reason ws1_2)
    (hinc_eq0 : h1.inconsistent = 0#64) (hdm1 : h1.dense_mode = 0#64)
    (hcl1 : h1.cur_level.toNat ≤ h.cur_level.toNat)
    (hcv1_eq : h1.cur_vars = h.cur_vars) (hfu1 : h1.fuel.toNat ≤ h.fuel.toNat)
    (hbij2 : CompactBijOk h1.cur_vars.toNat ncv.toNat vs1.values ws1_2 ws2_2)
    (hlen3m : ArrLensOk (h1.set_extend_len elen3) compactArrs
      { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2, extend_stk := extStk3, arena := ar3m })
    (hwat3m_w : WatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat
      h1.wlen.toNat ar3m vs1.watch_vec vs1.watch_stk)
    (hguard : 0 < h1.cur_level.toNat →
      PosLevelGuardOk h1 ncv { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 })
    (hmJ : (Eq ((h1.set_extend_len elen3).At hp) ⋆
      ArrSet (h1.set_extend_len elen3) compactArrs
        { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2, extend_stk := extStk3, arena := ar3m } ⋆
      F hp (h1.set_extend_len elen3) ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) mJ)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' →
      CompactHdrFrame h h' → CompactHdrBounds h' → ArrLensOk h' compactArrs vs' →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      FrameDecOk h' vs'.frame_dec → h'.dense_mode = 0#64 →
      h'.cur_level.toNat ≤ h.cur_level.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      h'.cur_vars.toNat ≤ h.cur_vars.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
        (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆
        swpSchedRegion h' ⋆ F hp h' ⋆ R) m' →
      Q (r, ()) m') :
    wp Γ Q X (compactBinsDefragArenaExpr hp h1.cur_vars ncv) mJ := by
  let vs2 : ArrVals := { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 }
  let h3 := h1.set_extend_len elen3
  let vs3 : ArrVals := { vs2 with extend_stk := extStk3 }
  let vs3m : ArrVals := { vs3 with arena := ar3m }
  have hmx_1 := hb1_c.dense.max_vars_lt
  have hac_1 := hb1_c.dense.arena_cap_lt
  have hwc_1 := hb1_c.dense.wcap_lt
  have hcv1_le := hb1_c.dense.cur_vars_le
  have hal1_le := hb1_c.dense.arena_len_le
  have hwl1_le := hb1_c.dense.wlen_le
  have hncv_le : ncv.toNat ≤ h1.cur_vars.toNat := hbij2.ncv_le
  unfold compactBinsDefragArenaExpr
  refine wp_call_of_spec _ _ (hcal.bins _ _ _ X ?_)
  have hbn_ok : CompactBinsOk h3 h1.cur_vars ncv vs3m.values vs3m.level
      vs3m.work_stk1 vs3m.watch_vec vs3m.watch_stk :=
    ⟨hmx_1, hwc_1, rfl, hcv1_le, hncv_le, hwl1_le,
     hlen3m .values (by decide), hlen3m .level (by decide),
     hlen3m .work_stk1 (by decide), hlen3m .watch_vec (by decide),
     hlen3m .watch_stk (by decide)⟩
  refine ⟨h3, F_cur, vs2.work_stk2, vs3m,
    array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
    hbn_ok, hbij2, hwat3m_w, hlen3m, hmJ,
    fun wu4 nb4 wvec4 wstk4 m4 hwv4 hws4 hbin4 hm4 => ?_⟩
  dsimp only [Arg.val] at hbin4 hm4
  let h4 := (h3.set_wusable wu4).set_num_binary nb4
  let vs4 := { vs3m with watch_vec := wvec4, watch_stk := wstk4 }
  have hlen4 : ArrLensOk h4 compactArrs vs4 := by
    intro a ha
    have hcmp : CompactCfgCompat h3 h4 := CompactCfgCompat.of_cfgEq rfl
    rw [hcmp.expectedArrLen_eq a]
    cases a <;> first
      | exact hlen3m _ ha
      | exact hwv4.trans (hlen3m .watch_vec (by decide))
      | exact hws4.trans (hlen3m .watch_stk (by decide))
  refine wp_call_of_spec _ _ (hcal.defrag _ _ _ X ?_)
  have hws_ok4 : Learn.WatchSortLengthsOk h4 vs4 :=
    ⟨hmx_1, hwc_1, hcv1_le, hwl1_le,
     hlen4 .watch_vec (by decide), hlen4 .watch_stk (by decide),
     hlen4 .wsort (by decide)⟩
  have hlay4 : Learn.WatchStackLayout h4 vs4.watch_vec vs4.watch_stk :=
    ⟨fun l hl => hbin4.layout.bounds l hl,
     fun l hl hp0 => hbin4.layout.pos_off l hl hp0,
     fun l1 l2 h1' h2' hn p1 p2 => hbin4.layout.disjoint l1 l2 h1' h2' hn p1 p2,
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
      fun l1 l2 h1' h2' hn p1 p2 => hlay5.disjoint l1 l2 h1' h2' hn p1 p2,
      fun l hl idx hi => hlay5.no_sentinel l hl idx hi⟩,
     fun l hl1 hl2 => (hpres5 l hl2).1.trans (hbin4.empty_hi l hl1 hl2),
     fun l hl => by
       have hlt4 : l < 2 * h4.cur_vars.toNat := by
         change l < 2 * h1.cur_vars.toNat; omega
       rw [(hpres5 l hlt4).1]
       exact compactUnmapBinSliceOk_relocate (hpres5 l hlt4).2 (hbin4.slices l hl)⟩
  have har5_pre : CompactArenaPre F0 F_cur ncv.toNat vs2.work_stk2 h5
      h1.cur_vars vs5.arena vs5.values vs5.level vs5.reason vs5.work_stk1
      vs5.watch_vec vs5.watch_stk vs5.last_learned vs5.wsort :=
    ⟨hmx_1, hac_1, hwc_1, rfl, hcv1_le, hal1_le, hws_ok5.wlen_le,
     hlen5 .arena (by decide), hlen5 .values (by decide),
     hlen5 .level (by decide), hlen5 .reason (by decide),
     hlen5 .work_stk1 (by decide), hlen5 .watch_vec (by decide),
     hlen5 .watch_stk (by decide), hlen5 .last_learned (by decide),
     hlen5 .wsort (by decide), hw3m.ext_sound, hw3m.arena, hnd3m, hdm1,
     hncv_le, hbij2, hw3m.vals_domain,
     fun l hl hl0 hf => coreWitnessInv_vals_false_entails hw3m hl hf hl0,
     hbin5, hrpre5⟩
  refine wp_call_of_spec _ _ (hcal.arena _ _ _ X ?_)
  refine ⟨h5, F0, F_cur, ncv.toNat, vs2.work_stk2, vs5,
    array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
    har5_pre, hlen5, hm5,
    fun ast al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6 ar6 rsns6 wvec6 wstk6 ll6
      ws6 m6 hpost6 hm6 => ?_⟩
  dsimp only [Arg.val] at hm6
  exact compact_after_arena_wp (h3 := h3) (h5 := h5) (vs2 := vs2) (vs3 := vs3)
    (vs5 := vs5) hcal hm6_1 hw2a_1 hfr3 hb1_c hw1c hw3m hbij2 hguard
    hinc_eq0 hdm1 hcl1 hcv1_eq hfu1 rfl
    ⟨CompactCfgCompat.of_cfgEq rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl rfl rfl hel3 rfl rfl rfl rfl
    rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩ rfl
    rfl rfl hlen5 hncv_le hpost6 hm6 hQ

private theorem compact_after_guard_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp ncv : BitVec 64} {h h1 : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs1 : ArrVals}
    {ws1_2 ws2_2 : List (BitVec 32)} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hm6_1 : M6Geom hp ext1) (hw2a_1 : M6ExtW2aRel ext ext1)
    (hfr_c1 : CompactHdrFrame h h1) (hb1_c : CompactHdrBounds h1)
    (hw1c : CoreWitnessInv F0 F_cur h1 vs1)
    (hwat1 : DenseWatchLargeOk h1 vs1)
    (hnd1 : ArenaVarsNodup h1.arena_len.toNat vs1.arena)
    (hll1 : LastLearnedWf h1.arena_len.toNat vs1.arena vs1.last_learned)
    (hfro1 : FirstReducibleOk h1.arena_len.toNat h1.first_reducible vs1.arena)
    (hfd1 : FrameDecOk h1 vs1.frame_dec)
    (hinc_eq0 : h1.inconsistent = 0#64) (hdm1 : h1.dense_mode = 0#64)
    (hcl1 : h1.cur_level.toNat ≤ h.cur_level.toNat)
    (hcv1_eq : h1.cur_vars = h.cur_vars) (hfu1 : h1.fuel.toNat ≤ h.fuel.toNat)
    (hgu_1 : (vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      (vs1.glue_used[23]?.getD 0#32).toNat ≤ h1.max_vars.toNat + 1)
    (_hws1_2 : ws1_2.length = vs1.work_stk1.length)
    (_hws2_2 : ws2_2.length = vs1.work_stk2.length)
    (hbij2 : CompactBijOk h1.cur_vars.toNat ncv.toNat vs1.values ws1_2 ws2_2)
    (hlen2 : ArrLensOk h1 compactArrs { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 })
    (hguard : 0 < h1.cur_level.toNat →
      PosLevelGuardOk h1 ncv { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 })
    (hm2 :
      (Eq (h1.At hp) ⋆ ArrSet h1 compactArrs { vs1 with
          work_stk1 := ws1_2, work_stk2 := ws2_2 } ⋆ F hp h1 ⋆
        (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) m2)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' →
      CompactHdrFrame h h' → CompactHdrBounds h' → ArrLensOk h' compactArrs vs' →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      FrameDecOk h' vs'.frame_dec → h'.dense_mode = 0#64 →
      h'.cur_level.toNat ≤ h.cur_level.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      h'.cur_vars.toNat ≤ h.cur_vars.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
        (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆
        swpSchedRegion h' ⋆ F hp h' ⋆ R) m' →
      Q (r, ()) m') :
    wp Γ Q X (compactMidExpr hp h1.cur_vars ncv) m2 := by
  let vs2 : ArrVals := { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 }
  have hmx_1 := hb1_c.dense.max_vars_lt
  have hac_1 := hb1_c.dense.arena_cap_lt
  have hwc_1 := hb1_c.dense.wcap_lt
  have hcv1_le := hb1_c.dense.cur_vars_le
  have hal1_le := hb1_c.dense.arena_len_le
  have hwl1_le := hb1_c.dense.wlen_le
  have hncv_le : ncv.toNat ≤ h1.cur_vars.toNat := hbij2.ncv_le
  unfold compactMidExpr
  refine wp_call_of_spec _ _ (hcal.ext _ _ _ X ?_)
  have hre_ok : CompactRecordExtOk h1 h1.cur_vars ncv vs2.values vs2.level
      vs2.work_stk2 vs2.extend_stk := by
    have hvl2 : vs2.values.length = 2 * h1.max_vars.toNat := hlen2 .values (by decide)
    have hlv2 : vs2.level.length = h1.max_vars.toNat := hlen2 .level (by decide)
    have hw2_2 : vs2.work_stk2.length = 2 * h1.max_vars.toNat := hlen2 .work_stk2 (by decide)
    have hes2 : vs2.extend_stk.length = h1.extend_cap.toNat := hlen2 .extend_stk (by decide)
    have hec := hb1_c.extend_cap_lt
    unfold dimacsBound at hmx_1 hec
    exact ⟨Nat.lt_of_le_of_lt hcv1_le hb1_c.dense.max_vars_lt, hb1_c.extend_cap_lt, rfl,
      hncv_le, hb1_c.extend_len_le,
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
  let ar3m := Spec.Collect.markReasonsEff true h3 vs3.trail vs3.level vs3.reason
    vs3.frame_trail vs3.arena
  let vs3m := { vs3 with arena := ar3m }
  have hw3 : CoreWitnessInv F0 F_cur h3 vs3 := coreWitnessInv_of_work_ext hw1c
  obtain ⟨har3m_len, hperm3m, hw3m, hnd3m, hll3m, hmk3m⟩ :=
    markReasonsEff_preserves_compact hw3 hdm1 (hlen3 .arena (by decide) ▸ hal1_le) hnd1 hll1
  have hlen3m : ArrLensOk h3 compactArrs vs3m := by
    intro a ha
    cases a with
    | arena => exact har3m_len.trans (hlen3 .arena (by decide))
    | _ => exact hlen3 _ ha
  have hwat3m_w : WatchesInv F_cur h3.cur_vars.toNat h3.arena_len.toNat
      h3.wlen.toNat vs3m.arena vs3m.watch_vec vs3m.watch_stk := by
    have hdm3 : h3.dense_mode = 0#64 := hdm1
    have hw0 := hw3m.watches; simp only [ModeWatchesInv, hdm3, ↓reduceIte] at hw0; exact hw0
  sym =>
    fstep
    · ftactic =>
        refine compact_mark_reasons_join_wp hcal hb1_c hw1c hw3 hlen3
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hm3 fun mJ hmJ => ?_
        have hrpre5 : CompactReasonPre h1.cur_vars.toNat h1.arena_len.toNat
            ar3m vs1.values vs1.level vs1.reason ws1_2 :=
          compactReasonPre_of_guard hw3 hw3m hbij2 hmx_1 hcv1_le
            (hlen3 .arena (by decide) ▸ hal1_le) hperm3m hmk3m
            (fun hpos => ⟨(hguard hpos).1, (hguard hpos).2⟩)
        exact compact_bins_defrag_arena_wp hcal hm6_1 hw2a_1 hfr3 hb1_c hel3 hw1c hw3m
          hnd3m hrpre5 hinc_eq0 hdm1 hcl1 hcv1_eq hfu1 hbij2 hlen3m hwat3m_w
          hguard hmJ hQ
    · ftactic =>
        rw [wp_ret]
        have hm3' : (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h3 compactArrs vs3 ⋆ swpSchedRegion h3 ⋆ F hp h3 ⋆ R) m3 := by
          have hsw : swpSchedRegion h3 = swpSchedRegion h1 := rfl
          rw [hsw]; exact csep_from_callee hm3
        exact hQ 1#64 h3 ext1 vs3 m3 hm6_1 hw2a_1 hfr3 hb3 hlen3
          ⟨F_cur, coreWitnessInv_of_work_ext hw1c⟩
          (Proofs.Dense.denseWatchLargeOk_congr hwat1 rfl rfl rfl rfl rfl rfl rfl)
          hnd1 hll1 hfro1 hfd1 hdm1 hcl1 (Or.inr (Or.inl rfl))
          (hcv1_eq ▸ Nat.le_refl _) hfu1 (fun h20 => by cases h20) hgu_1 hm3'

/-! ## 2. Framed & Unframed Top-Level WP Theorems -/

private c0_subexpr_slice! compactPreFlushSub from kissat_compact_body at []
  cut [cont at [to_jnz, jnzF]]

private theorem compact_pre_flush_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R_dm : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont [i64]}
    (hdm : h.dense_mode = 0#64)
    (hm : (Eq (h.At hp) ⋆ R_dm) m)
    (hcont : wp Γ Q X cont m) :
    wp Γ Q X (compactPreFlushSub hp cont) m := by
  unfold compactPreFlushSub
  have hdm_nz : h.dense_mode = 0#64 := hdm
  sym =>
    fsteps_nogrp
    ftactic => exact hcont

/-- Framed canonical FrameCalc WP proof for `kissat_compact` (`compactSpecWith F`). -/
private theorem kissat_compact_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hcal : CompactCallees Γ F) :
    ∀ a m Q X, compactSpecWith F a m Q X → Func.wp Γ kissat_compact_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd, hll, hfro, hfd, hdm, hm, hQ⟩
  unfold Func.wp
  rw [compactPreFlushSub_eq]
  refine compact_pre_flush_wp hdm (by simpa only [sep_assoc] using hm) ?_
  have hm_fl : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h compactArrs vs ⋆ F hp h ⋆ (swpSchedRegion h ⋆ R)) m :=
    csep_to_flush hm
  refine wp_call_of_spec _ _ (hcal.flush _ _ _ X ?_)
  refine ⟨h, F0, ext, vs, swpSchedRegion h ⋆ R, hm6, hb.dense, hb.delayed_cap_lt, hlen, hw,
    hwat, hnd, hll, hfro, hdm, hm_fl, ?_⟩
  intro r1 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_1 hb1 hlen1 hpres1 hw1 hwat1 hnd1 hll1 hfro1 hdm1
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
    rw [hcmp_h1.swpSchedRegion_eq]; exact csep_from_flush hm1
  clear hm1
  sym =>
    fsteps_nogrp
    · ftactic =>
        rcases hr1 with rfl | rfl | rfl
        · exact hQ 0#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1 hll1
            hfro1 hfd1 hdm1 hcl1 (Or.inl rfl) (hcv1_eq ▸ Nat.le_refl _) hfu1
            (fun h20 => by cases h20) hgu_1 hm1'
        · exact absurd rfl (by assumption)
        · exact hQ 20#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1 hll1
            hfro1 hfd1 hdm1 hcl1 (Or.inr (Or.inr rfl)) (hcv1_eq ▸ Nat.le_refl _) hfu1 h20_1
            hgu_1 hm1'
    · ftactic =>
        exact hQ 1#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1 hll1
          hfro1 hfd1 hdm1 hcl1 (Or.inr (Or.inl rfl)) (hcv1_eq ▸ Nat.le_refl _) hfu1
          (fun h20 => by cases h20) hgu_1 hm1'
    · ftactic =>
        have hr1_eq1 : r1 = 1#64 := by assumption
        obtain ⟨hunfl_eq0, hprop_eq, hinc_eq0, hcl0_te⟩ := h1_1 hr1_eq1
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
          csep_to_callee hm1'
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
                csep_from_callee hm2
              exact hQ 1#64 h1 ext1 vs2 m2 hm6_1 hw2a_1 hfr_c1 hb1_c hlen2
                ⟨F_cur, coreWitnessInv_of_work_ext hw1c⟩
                (Proofs.Dense.denseWatchLargeOk_congr hwat1 rfl rfl rfl rfl rfl rfl rfl)
                hnd1 hll1 hfro1 hfd1 hdm1 hcl1 (Or.inr (Or.inl rfl))
                (hcv1_eq ▸ Nat.le_refl _) hfu1 (fun h20 => by cases h20) hgu_1 hm2'
          · ftactic =>
              refine wp_join0 (fun m2' => m2' = m2 ∧
                  (0 < h1.cur_level.toNat → PosLevelGuardOk h1 ncv vs2)) ?_ ?_
              · rintro _ m2' ⟨rfl, hguard⟩
                rw [Blocks.get_here]
                exact compact_after_guard_wp hcal hm6_1 hw2a_1 hfr_c1 hb1_c
                  hw1c hwat1 hnd1 hll1 hfro1 hfd1 hinc_eq0 hdm1 hcl1 hcv1_eq hfu1 hgu_1
                  hws1_2 hws2_2 hbij2 hlen2 hguard hm2 hQ
              · intro Js hJs
                refine compact_pos_guard_wp hb1_c hlen2 hw1c.cur_level_le hncv_le hm2 hJs ?_
                have hm2' : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                    ArrSet h1 compactArrs vs2 ⋆ swpSchedRegion h1 ⋆ F hp h1 ⋆ R) m2 :=
                  csep_from_callee hm2
                exact hQ 1#64 h1 ext1 vs2 m2 hm6_1 hw2a_1 hfr_c1 hb1_c hlen2
                  ⟨F_cur, coreWitnessInv_of_work_ext hw1c⟩
                  (Proofs.Dense.denseWatchLargeOk_congr hwat1 rfl rfl rfl rfl rfl rfl rfl)
                  hnd1 hll1 hfro1 hfd1 hdm1 hcl1 (Or.inr (Or.inl rfl))
                  (hcv1_eq ▸ Nat.le_refl _) hfu1 (fun h20 => by cases h20) hgu_1 hm2'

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
    ⟨h, F0, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd, hll, hfro, hfd, hdm, hm, hQ⟩
  refine kissat_compact_wp_framed Γ compactEmpFrame
    (compactCallees_emp hfl hmp hre hmr hbn hdf har hvr hqu hhp hrw)
    (hp, ()) m Q X
    ⟨h, F0, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd, hll, hfro, hfd, hdm, ?_, ?_⟩
  · simpa only [compactEmpFrame, sep_emp, Std.ExtHashMap.sep_assoc] using hm
  · intro r h' ext' vs' m' hm6' hw2a hfr hb' hlen' hw' hwat' hnd' hll' hfro' hfd' hdm' hcl hr hcv
      hfu h20 hgu hm'
    refine hQ r h' ext' vs' m' hm6' hw2a hfr hb' hlen' hw' hwat' hnd' hll' hfro' hfd' hdm' hcl hr
      hcv hfu h20 hgu ?_
    simpa only [compactEmpFrame, sep_emp, Std.ExtHashMap.sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Compact
