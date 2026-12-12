/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.FailedLitPost
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc Conflict-Seeding Helpers for `kissat_analyze_failed_literal` (`FailedLitSeed.lean`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 3. Conflict-Seeding Phase (`flSeedBinExpr`/`flSeedLargeExpr`) -/

public theorem fl_bv32_zext64_mul4 (v : BitVec 32) :
    BitVec.setWidth 64 v * 4#64 = BitVec.ofNat 64 (4 * v.toNat) := by
  bv_omega

@[expose] public noncomputable def flSeedBinExpr (hp pMark pLevel pWs1 cv : BitVec 64) (nf
    : BitVec 32)
    (Jseed : Cont [i64, .bool]) : Expr Val Cont [i64] :=
  let op64 (co : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk co (a, b, ())
  .let_ (op64 (.add i64) (.var hp) (.imm 536)) fun p1 =>
  .load i64 (.var p1.fst) fun ld0 =>
  .let_ (Op.mk (.trunc 64 32) (.var ld0, ())) fun c0 =>
  .let_ (op64 (.add i64) (.var hp) (.imm 544)) fun p2 =>
  .load i64 (.var p2.fst) fun ld1 =>
  .let_ (Op.mk (.trunc 64 32) (.var ld1, ())) fun c1 =>
  .group (sig := [[i64, .bool]]) (fun _ => .cons (fun p =>
      .jump Jseed (.var p.fst, .var p.snd.fst, ())) .nil) fun J60 =>
    .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var c0.fst, .var nf, ())) fun q0 =>
    .jnz (.var q0.fst) (.jump J60.fst (.imm 0, .imm true, ()))
      (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var c1.fst, .var nf, ())) fun q1 =>
       .jnz (.var q1.fst) (.jump J60.fst (.imm 0, .imm true, ()))
         (.let_ (Op.mk (.lshr i32) (.var c0.fst, .imm 1, ())) fun v0 =>
          .let_ (Op.mk (.lshr i32) (.var c1.fst, .imm 1, ())) fun v1 =>
          .let_ (Op.mk (.zext 32 64) (.var v0.fst, ())) fun z0 =>
          .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var z0.fst, .var cv, ())) fun b0 =>
          .jnz (.var b0.fst) (.ret (.imm 0, ()))
            (.let_ (Op.mk (.zext 32 64) (.var v1.fst, ())) fun z1 =>
             .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var z1.fst, .var cv, ())) fun b1 =>
             .jnz (.var b1.fst) (.ret (.imm 0, ()))
               (.group (sig := [[i64]]) (fun _ => .cons (fun u1 =>
                  .group (sig := [[i64]]) (fun _ => .cons (fun u2 =>
                      .jump J60.fst (.var u2.fst, .imm false, ())) .nil) fun J71 =>
                    .let_ (Op.mk (.zext 32 64) (.var v1.fst, ())) fun x1 =>
                    .let_ (op64 (.mul i64) (.var x1.fst) (.imm 4)) fun x2 =>
                    .let_ (op64 (.add i64) (.var pLevel) (.var x2.fst)) fun x3 =>
                    .load i32 (.var x3.fst) fun lv1 =>
                    .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var lv1, .imm 0, ())) fun x4 =>
                    .jnz (.var x4.fst)
                      (.let_ (Op.mk (.zext 32 64) (.var v1.fst, ())) fun y1 =>
                       .let_ (op64 (.add i64) (.var pMark) (.var y1.fst)) fun y2 =>
                       .load i8 (.var y2.fst) fun m1 =>
                       .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
                       .let_ (Op.mk (.zext 8 32) (.var m1, ())) fun zm =>
                       .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
                       .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var zm.fst, .var zt.fst, ()))
                         fun eqm =>
                       .jnz (.var eqm.fst)
                         (.let_ (Op.mk (.zext 32 64) (.var v1.fst, ())) fun a1 =>
                          .let_ (op64 (.add i64) (.var pMark) (.var a1.fst)) fun a2 =>
                          .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
                          .store (t := i8) (.var t1.fst) (.var a2.fst)
                            (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl1 =>
                             .load i64 (.var mcl1.fst) fun lm1 =>
                             .let_ (op64 (.mul i64) (.var lm1) (.imm 4)) fun w1 =>
                             .let_ (op64 (.add i64) (.var pWs1) (.var w1.fst)) fun w2 =>
                             .store (t := i32) (.var v1.fst) (.var w2.fst)
                               (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl2 =>
                                .load i64 (.var mcl2.fst) fun lm2 =>
                                .let_ (op64 (.add i64) (.var lm2) (.imm 1)) fun lm3 =>
                                .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl3 =>
                                .store (t := i64) (.var lm3.fst) (.var mcl3.fst)
                                  (.let_ (op64 (.add i64) (.var u1.fst) (.imm 1)) fun u1' =>
                                   .jump J71.fst (.var u1'.fst, ())))))
                         (.jump J71.fst (.var u1.fst, ())))
                      (.jump J71.fst (.var u1.fst, ()))) .nil) fun J69 =>
                .let_ (Op.mk (.zext 32 64) (.var v0.fst, ())) fun x1 =>
                .let_ (op64 (.mul i64) (.var x1.fst) (.imm 4)) fun x2 =>
                .let_ (op64 (.add i64) (.var pLevel) (.var x2.fst)) fun x3 =>
                .load i32 (.var x3.fst) fun lv0 =>
                .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var lv0, .imm 0, ())) fun x4 =>
                .jnz (.var x4.fst)
                  (.let_ (Op.mk (.zext 32 64) (.var v0.fst, ())) fun y1 =>
                   .let_ (op64 (.add i64) (.var pMark) (.var y1.fst)) fun y2 =>
                   .load i8 (.var y2.fst) fun m0 =>
                   .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
                   .let_ (Op.mk (.zext 8 32) (.var m0, ())) fun zm =>
                   .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
                   .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var zm.fst, .var zt.fst, ())) fun eqm =>
                   .jnz (.var eqm.fst)
                     (.let_ (Op.mk (.zext 32 64) (.var v0.fst, ())) fun a1 =>
                      .let_ (op64 (.add i64) (.var pMark) (.var a1.fst)) fun a2 =>
                      .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
                      .store (t := i8) (.var t1.fst) (.var a2.fst)
                        (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl1 =>
                         .load i64 (.var mcl1.fst) fun lm1 =>
                         .let_ (op64 (.mul i64) (.var lm1) (.imm 4)) fun w1 =>
                         .let_ (op64 (.add i64) (.var pWs1) (.var w1.fst)) fun w2 =>
                         .store (t := i32) (.var v0.fst) (.var w2.fst)
                           (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl2 =>
                            .load i64 (.var mcl2.fst) fun lm2 =>
                            .let_ (op64 (.add i64) (.var lm2) (.imm 1)) fun lm3 =>
                            .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl3 =>
                            .store (t := i64) (.var lm3.fst) (.var mcl3.fst)
                              (.let_ (op64 (.add i64) (.imm 0) (.imm 1)) fun u1' =>
                               .jump J69.fst (.var u1'.fst, ())))))
                     (.jump J69.fst (.imm 0, ())))
                  (.jump J69.fst (.imm 0, ()))))))

private theorem fl_trail_of_pos {F0 : CNF Nat} {F_cur : List (List Nat)} {cut l : Nat}
    {h : FullHdr} {vs : ArrVals} (hw : FailedLitCutCoreInvW F0 F_cur cut h vs)
    (hl_lt : l < 2 * h.cur_vars.toNat) (hfals : vs.values[l]?.getD 0#8 = 255#8)
    (hpos : 0 < (vs.level[l / 2]?.getD 0#32).toNat) :
    ∃ m < h.trail_end.toNat, (vs.trail[m]?.getD 0#32).toNat = l ^^^ 1 :=
  hw.vals_pos_on_trail (l ^^^ 1) (litNeg_lt_two_mul hl_lt) ((hw.vals_neg_iff l hl_lt).mp hfals)
    (by rw [fl_xor1_div2]; exact hpos)

private theorem fl_seed_lit_skip {F0 : CNF Nat} {F_cur : List (List Nat)} {cut t q : Nat}
    {h : FullHdr} {vs : ArrVals} {mrk : List (BitVec 8)}
    (hw : FailedLitCutCoreInvW F0 F_cur cut h vs) (_ht_le : t ≤ h.trail_end.toNat)
    (hq_lt : q < 2 * h.cur_vars.toNat) (hfals : vs.values[q]?.getD 0#8 = 255#8)
    (hpos : 0 < (vs.level[q / 2]?.getD 0#32).toNat →
      mrk[q / 2]?.getD 0#8 ≠ 0#8 ∧ ∃ m < t, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨ q ∈ flLits mrk vs.trail t := by
  by_cases hlv0 : (vs.level[q / 2]?.getD 0#32).toNat = 0
  · exact Or.inl (hw.vals_level0_sound (q ^^^ 1) (litNeg_lt_two_mul hq_lt)
      ((hw.vals_neg_iff q hq_lt).mp hfals) (by rw [fl_xor1_div2]; exact hlv0))
  · obtain ⟨hmrk, m, hm_t, hm_eq⟩ := hpos (Nat.pos_of_ne_zero hlv0)
    have hmem : m ∈ flIdxs mrk vs.trail t :=
      flIdxs_mem_iff.mpr ⟨hm_t, by rw [hm_eq, fl_xor1_div2]; exact hmrk⟩
    exact Or.inr (List.mem_map.mpr ⟨m, hmem, by rw [hm_eq, fl_xor1_xor1]⟩)

/-- Shared post-seeding predicate passed to `Jseed` by both `fl_seed_bin_wp` and
`fl_seed_large_wp`. -/
@[expose] public def FlSeedPost (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop)
    (un : BitVec 64) (dn : Bool) (m1 : Mem 64) : Prop :=
  ∃ h1 vs1, un.toNat ≤ h.cur_vars.toNat ∧ FailedStateOk h h1 vs vs1 cut ∧
    (!dn → un.toNat = (flIdxs vs1.mark vs.trail h.trail_end.toNat).length ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause (flLits vs1.mark vs.trail h.trail_end.toNat))) ∧
    (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m1

private def FlSeedBox (hp : BitVec 64) (h h1 : FullHdr) (ext : List (BitVec 64))
    (vs1 : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m

private def FlPushTail (hp : BitVec 64) (h h1 : FullHdr) (ext : List (BitVec 64))
    (vs1 : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ array (t := i8) h.values vs1.values ⋆
    array (t := i32) h.reason vs1.reason ⋆ array (t := i32) h.trail vs1.trail ⋆
    array (t := i32) h.tmp_lits vs1.tmp_lits ⋆ array (t := i32) h.frame_dec vs1.frame_dec ⋆
    ArrSet h failedLitRestTags vs1 ⋆ F hp h1 ⋆ R

private def FlScanTail (hp : BitVec 64) (h h1 : FullHdr) (ext : List (BitVec 64))
    (vs1 : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ array (t := i32) h.work_stk1 vs1.work_stk1 ⋆
    FlPushTail hp h h1 ext vs1 F R

private theorem flSeedBox_to_push {hp : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)}
    {vs1 : ArrVals} {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FlSeedBox hp h h1 ext vs1 F R m) :
    (Eq (h1.At hp) ⋆ array (t := i8) h.mark vs1.mark ⋆ array (t := i32) h.level vs1.level ⋆
      array (t := i32) h.work_stk1 vs1.work_stk1 ⋆
      (array (t := i32) h.arena vs1.arena ⋆ FlPushTail hp h h1 ext vs1 F R)) m := by
  unfold FlSeedBox FlFocusMem at hm; unfold FlPushTail; exact by framecalc using hm

private theorem flSeedBox_to_aml {hp : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)}
    {vs1 : ArrVals} {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FlSeedBox hp h h1 ext vs1 F R m) :
    (array (t := i32) h.arena vs1.arena ⋆ array (t := i32) h.level vs1.level ⋆
      array (t := i8) h.mark vs1.mark ⋆ FlScanTail hp h h1 ext vs1 F R) m := by
  unfold FlSeedBox FlFocusMem at hm; unfold FlScanTail FlPushTail; exact by framecalc using hm

private theorem fl_seed_lit_step {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)} {vs vs1 : ArrVals}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {q : BitVec 32} {m : Mem 64}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    (hw : FailedLitCutCoreInvW F0 F_cur cut h vs) (hcl1 : h.cur_level.toNat = 1)
    (hok : FailedStateOk h h1 vs vs1 cut) (hq_lt : q.toNat < 2 * h.cur_vars.toNat)
    (hmrk0 : vs1.mark[q.toNat / 2]?.getD 0#8 = 0#8)
    (hlvl_pos : 0 < (vs.level[q.toNat / 2]?.getD 0#32).toNat)
    (hq_t : ∃ mt < h.trail_end.toNat, (vs.trail[mt]?.getD 0#32).toNat = q.toNat ^^^ 1)
    (hq_c : ∃ mc < cut, (vs.trail[mc]?.getD 0#32).toNat = q.toNat ^^^ 1)
    (hm : (Eq ((h1.set_min_clr_len (h1.min_clr_len + 1)).At hp) ⋆
      array (t := i8) h.mark (vs1.mark.set (q.toNat / 2) 1#8) ⋆
      array (t := i32) h.level vs1.level ⋆
      array (t := i32) h.work_stk1 (vs1.work_stk1.set h1.min_clr_len.toNat (q >>> 1)) ⋆
      (array (t := i32) h.arena vs1.arena ⋆ FlPushTail hp h h1 ext vs1 F R)) m) :
    let h2 := h1.set_min_clr_len (h1.min_clr_len + 1#64)
    let vs2 : ArrVals :=
      { vs1 with mark := vs1.mark.set (q.toNat / 2) 1#8,
                 work_stk1 := vs1.work_stk1.set h1.min_clr_len.toNat (q >>> 1) }
    FailedStateOk h h2 vs vs2 cut ∧
    (flIdxs vs2.mark vs.trail h.trail_end.toNat).length =
      (flIdxs vs1.mark vs.trail h.trail_end.toNat).length + 1 ∧
    (∀ l ∈ flLits vs1.mark vs.trail h.trail_end.toNat,
      l ∈ flLits vs2.mark vs.trail h.trail_end.toNat) ∧
    ((cnfOfClauses F_cur).EntailsClause (cnfClause [q.toNat ^^^ 1]) ∨
      q.toNat ∈ flLits vs2.mark vs.trail h.trail_end.toNat) ∧
    FlSeedBox hp h h2 ext vs2 F R m := by
  intro h2 vs2
  obtain ⟨_, hok2, hlen2, hpres2, hin2⟩ :=
    fl_push_step hw hcl1 hok (Nat.le_refl _) hq_lt hmrk0 hlvl_pos hq_t hq_c
  have hF12 : F hp h1 = F hp h2 := hF hp h1 h2 rfl rfl rfl
  refine ⟨hok2, hlen2, hpres2, hin2, ?_⟩
  unfold FlPushTail at hm
  rw [hF12] at hm
  unfold FlSeedBox FlFocusMem
  dsimp only [vs2, h2]
  rw [flRest_set_mark_ws1]
  exact by framecalc using hm

public theorem fl_seed_bin_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h h0 : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {nf : BitVec 32} {m : Mem 64} {Jseed : Cont [i64, .bool]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hcl1 : h.cur_level.toNat = 1)
    (hct1 : h.confl_type = 1#64) (hh0 : h0 = h.set_min_clr_len 0#64)
    (hok0 : FailedStateOk h h0 vs vs cut)
    (hm0 : (FlFocusMem hp h h0 ext vs ⋆ F hp h0 ⋆ R) m)
    (hJseed : ∀ un dn m1, FlSeedPost F_cur cut hp h ext vs F R un dn m1 → Jseed (un, dn, ()) m1) :
    wp Γ Q X (flSeedBinExpr hp h.mark h.level h.work_stk1 h.cur_vars nf Jseed) m := by
  have hmv_lt := hpre.lengths.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hpre.lengths.cur_vars_le; have hte_le := hpre.lengths.trail_end_le
  have hw0 := hpre.core
  rcases hpre.conflict_ok.1 with ⟨_, hc0_lt, hc1_lt, hf0, hf1, hent_bin⟩ | ⟨hne, _⟩
  · have hconfl2 := hpre.conflict_ok.2; rw [ite_eq_left hct1] at hconfl2
    let c0 := h.confl_lit0.setWidth 32; let c1 := h.confl_lit1.setWidth 32
    have hc0_to : c0.toNat = h.confl_lit0.toNat := by
      dsimp only [c0]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hc1_to : c1.toNat = h.confl_lit1.toNat := by
      dsimp only [c1]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hm_t0 := fl_trail_of_pos hw0 hc0_lt hf0
    have hm_t1 := fl_trail_of_pos hw0 hc1_lt hf1
    have hfl0_nil : flIdxs vs.mark vs.trail h.trail_end.toNat = [] :=
      flIdxs_eq_nil_of_zero fun j hj => hpre.mrk_zero ((vs.trail[j]?.getD 0#32).toNat / 2)
        (Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (hw0.trail_lits_lt j hj)) hcv_le)
    have hct_eq0 : h0.confl_lit0 = h.confl_lit0 := by rw [hh0]; rfl
    have hct_eq1 : h0.confl_lit1 = h.confl_lit1 := by rw [hh0]; rfl
    have hm0_b : FlSeedBox hp h h0 ext vs F R m := hm0
    clear hm0
    have hm0_p := flSeedBox_to_push hm0_b
    dsimp only [flSeedBinExpr]
    sym =>
      fsteps_nogrp
      ftactic =>
        clear hm0_p
        refine wp_join_group (ts := [i64, .bool])
          (fun (un, dn, ()) m1 => FlSeedPost F_cur cut hp h ext vs F R un dn m1)
          (fun _ (un, dn, ()) m1 hst => by
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic => exact hst)
          (fun _ _ => by
            sym =>
              fsteps_nogrp
              · ftactic => exact ⟨h0, vs, Nat.zero_le _, hok0, fun h => by simp at h, hm0_b⟩
              · ftactic => exact ⟨h0, vs, Nat.zero_le _, hok0, fun h => by simp at h, hm0_b⟩
              · ftactic =>
                  have : h.cur_vars.toNat ≤ (h0.confl_lit0.setWidth 32 >>> 1).toNat % 2 ^ 64 := by
                    assumption
                  rw [hct_eq0] at this; change h.cur_vars.toNat ≤ (c0 >>> 1).toNat % 2 ^ 64 at this
                  rw [fl_bv32_lshr1] at this; omega
              · ftactic =>
                  have : h.cur_vars.toNat ≤ (h0.confl_lit1.setWidth 32 >>> 1).toNat % 2 ^ 64 := by
                    assumption
                  rw [hct_eq1] at this; change h.cur_vars.toNat ≤ (c1 >>> 1).toNat % 2 ^ 64 at this
                  rw [fl_bv32_lshr1] at this; omega
              · ftactic =>
                  refine wp_join_group (ts := [i64])
                    (fun (u1, ()) m1 => ∃ ha vsa, u1.toNat ≤ h.cur_vars.toNat ∧
                      FailedStateOk h ha vs vsa cut ∧
                      u1.toNat = (flIdxs vsa.mark vs.trail h.trail_end.toNat).length ∧
                      ((cnfOfClauses F_cur).EntailsClause (cnfClause [c0.toNat ^^^ 1]) ∨
                        c0.toNat ∈ flLits vsa.mark vs.trail h.trail_end.toNat) ∧
                      FlSeedBox hp h ha ext vsa F R m1)
                    (fun _ (u1, ()) m1 ⟨ha, vsa, hu1_le, hoka, hu1_eq, hc0_in, hm1⟩ => by
                      clear hm0_b
                      rw [Blocks.get_here]
                      refine wp_join_group (ts := [i64])
                        (fun (u2, ()) m2 => ∃ hb vsb, u2.toNat ≤ h.cur_vars.toNat ∧
                          FailedStateOk h hb vs vsb cut ∧
                          u2.toNat = (flIdxs vsb.mark vs.trail h.trail_end.toNat).length ∧
                          ((cnfOfClauses F_cur).EntailsClause (cnfClause [c0.toNat ^^^ 1]) ∨
                            c0.toNat ∈ flLits vsb.mark vs.trail h.trail_end.toNat) ∧
                          ((cnfOfClauses F_cur).EntailsClause (cnfClause [c1.toNat ^^^ 1]) ∨
                            c1.toNat ∈ flLits vsb.mark vs.trail h.trail_end.toNat) ∧
                          FlSeedBox hp h hb ext vsb F R m2)
                        (fun _ (u2, ()) m2 ⟨hb, vsb, hu2_le, hokb, hu2_eq, hc0_b, hc1_b, hm2⟩ => by
                          clear hm1
                          rw [Blocks.get_here]
                          have hent_sb : (cnfOfClauses F_cur).EntailsClause
                              (cnfClause (flLits vsb.mark vs.trail h.trail_end.toNat)) := by
                            refine fl_entails_of_clause (by simpa [hc0_to, hc1_to] using hent_bin)
                              fun q hq => ?_
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                            rcases hq with rfl | rfl
                            · simpa only [hc0_to] using hc0_b
                            · simpa only [hc1_to] using hc1_b
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact ⟨hb, vsb, hu2_le, hokb, fun _ => ⟨hu2_eq, hent_sb⟩, hm2⟩)
                        (fun _ _ => by
                          have hv1_lt : c1.toNat / 2 < h.cur_vars.toNat := by omega
                          have hmv_a : ha.max_vars = h.max_vars := by rw [hoka.hdr]; rfl
                          have hlvl_eqa : vsa.level = vs.level := by rw [hoka.vals]
                          have hll_a : vsa.level.length = h.max_vars.toNat :=
                            hmv_a ▸ hoka.len.level_len
                          have hml_a : vsa.mark.length = h.max_vars.toNat :=
                            hmv_a ▸ hoka.len.mark_len
                          have hwl_a : vsa.work_stk1.length = 2 * h.max_vars.toNat :=
                            hmv_a ▸ hoka.len.work_stk1_len
                          have hv1_lvl : c1.toNat / 2 < vsa.level.length := by omega
                          have hv1_mrk : c1.toNat / 2 < vsa.mark.length := by omega
                          have hv1_to : (h0.confl_lit1.setWidth 32 >>> (1 : BitVec 32)).toNat =
                              c1.toNat / 2 := by
                            rw [hct_eq1]; exact fl_bv32_lshr1 c1
                          have hv1_addr :=
                            fl_bv32_zext64_mul4 (h0.confl_lit1.setWidth 32 >>> (1 : BitVec 32))
                          have hm1_p := flSeedBox_to_push hm1
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                clear hm1
                                rename_i pk_m hpm _ _
                                have hlvl_pos : 0 < (vs.level[c1.toNat / 2]?.getD 0#32).toNat := by
                                  have h1 : 0 < (vsa.level[(h0.confl_lit1.setWidth 32 >>>
                                      (1 : BitVec 32)).toNat]'(by
                                      rw [hv1_to]; exact hv1_lvl)).toNat := by assumption
                                  rw [← hlvl_eqa, List.getElem?_eq_getElem hv1_lvl,
                                    Option.getD_some]
                                  simpa only [hv1_to] using h1
                                have hmrk0 : vsa.mark[c1.toNat / 2]?.getD 0#8 = 0#8 := by
                                  have h1 : BitVec.setWidth 32 (vsa.mark[(h0.confl_lit1.setWidth
                                      32 >>> (1 : BitVec 32)).toNat]'(by
                                      rw [hv1_to]; exact hv1_mrk)) = 0#32 := by assumption
                                  rw [List.getElem?_eq_getElem hv1_mrk, Option.getD_some]
                                  exact (bv8_zext32_eq0_iff _).mp (by simpa only [hv1_to] using h1)
                                have hlv1_cl :
                                    (vs.level[c1.toNat / 2]?.getD 0#32).toNat =
                                      h.cur_level.toNat := by
                                  obtain ⟨m1', hm1_te, hm1_eq⟩ :=
                                    hm_t1 (by simpa only [hc1_to] using hlvl_pos)
                                  have hle := hw0.vals_lvl_le _ (hw0.trail_lits_lt m1' hm1_te)
                                    (hw0.trail_vals_true m1' hm1_te)
                                  rw [hm1_eq, fl_xor1_div2, ← hc1_to] at hle; omega
                                have hmcl_lt : ha.min_clr_len.toNat < h.cur_vars.toNat :=
                                  (fl_push_step hw0 hcl1 hoka (Nat.le_refl _) (by omega) hmrk0
                                    hlvl_pos
                                    (hc1_to ▸ hm_t1 (by simpa only [hc1_to] using hlvl_pos))
                                    (hc1_to ▸ hconfl2.2 (hc1_to ▸ hlv1_cl))).1
                                have hmcl_ws : ha.min_clr_len.toNat < vsa.work_stk1.length := by
                                  omega
                                have hmcl_mod4 : (ha.min_clr_len * 4#64).toNat % 4 = 0 :=
                                  fl_bv64_mul4_mod4 (by omega)
                                have hmcl_idx : (ha.min_clr_len * 4#64).toNat / 4 =
                                    ha.min_clr_len.toNat := bv64_mul4_div4_mul (by omega)
                                dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i pk_w hpw _ _ m2 hm2
                                    have hpm1 : pk_m = vsa.mark.set (c1.toNat / 2) 1#8 := by
                                      rw [hpm]; congr 1
                                    have hpw1 : pk_w = vsa.work_stk1.set ha.min_clr_len.toNat
                                        (c1 >>> 1) := by
                                      rw [hpw, hmcl_idx, hct_eq1]
                                    rw [hpm1, hpw1] at hm2
                                    obtain ⟨hokb, hlen_b, hpres_b, hc1_in, hm2'⟩ :=
                                      fl_seed_lit_step (hp := hp) (ext := ext) (R := R) (m := m2)
                                        hF hw0 hcl1 hoka (by omega) hmrk0 hlvl_pos
                                        (hc1_to ▸ hm_t1 (by simpa only [hc1_to] using hlvl_pos))
                                        (hc1_to ▸ hconfl2.2 (hc1_to ▸ hlv1_cl))
                                        (by framecalc)
                                    have hu2_eq : (u1 + 1).toNat =
                                        (flIdxs (vsa.mark.set (c1.toNat / 2) 1#8) vs.trail
                                          h.trail_end.toNat).length := by
                                      rw [hlen_b, ← hu1_eq]
                                      have : u1.toNat ≤ h.cur_vars.toNat := hu1_le
                                      have : (1 : BitVec 64).toNat = 1 := rfl; bv_omega
                                    have hu2_le : (u1 + 1).toNat ≤ h.cur_vars.toNat := by
                                      rw [hu2_eq]
                                      exact Nat.le_trans (flIdxs_length_le _ _ _) hte_le
                                    exact ⟨_, _, hu2_le, hokb, hu2_eq,
                                      hc0_in.elim Or.inl fun hm => Or.inr (hpres_b _ hm),
                                      hc1_in, hm2'⟩
                            · ftactic =>
                                have hmrk_nz : vsa.mark[c1.toNat / 2]?.getD 0#8 ≠ 0#8 := by
                                  have h1 : BitVec.setWidth 32 (vsa.mark[(h0.confl_lit1.setWidth
                                      32 >>> (1 : BitVec 32)).toNat]'(by
                                      rw [hv1_to]; exact hv1_mrk)) ≠ 0#32 := by assumption
                                  rw [List.getElem?_eq_getElem hv1_mrk, Option.getD_some]
                                  intro hz; exact h1 (by simp only [hv1_to, hz]; rfl)
                                have hc1_in := fl_seed_lit_skip (mrk := vsa.mark) (q := c1.toNat)
                                  hw0 (Nat.le_refl _) (by simpa only [hc1_to] using hc1_lt)
                                  (by simpa only [hc1_to] using hf1)
                                  (fun hp => ⟨hmrk_nz,
                                    hc1_to ▸ hm_t1 (by simpa only [hc1_to] using hp)⟩)
                                exact ⟨ha, vsa, hu1_le, hoka, hu1_eq, hc0_in, hc1_in, hm1⟩
                            · ftactic =>
                                have hlvl0 : (vs.level[c1.toNat / 2]?.getD 0#32).toNat = 0 := by
                                  have h1 : ¬ 0 < (vsa.level[(h0.confl_lit1.setWidth 32 >>>
                                      (1 : BitVec 32)).toNat]'(by
                                      rw [hv1_to]; exact hv1_lvl)).toNat := by assumption
                                  rw [← hlvl_eqa, List.getElem?_eq_getElem hv1_lvl,
                                    Option.getD_some]
                                  simp only [hv1_to] at h1; omega
                                have hc1_in := fl_seed_lit_skip (mrk := vsa.mark) (q := c1.toNat)
                                  hw0 (Nat.le_refl _) (by simpa only [hc1_to] using hc1_lt)
                                  (by simpa only [hc1_to] using hf1)
                                  (fun hp => by omega)
                                exact ⟨ha, vsa, hu1_le, hoka, hu1_eq, hc0_in, hc1_in, hm1⟩))
                    (fun _ _ => by
                      have hv0_lt : c0.toNat / 2 < h.cur_vars.toNat := by omega
                      have hll_0 := hpre.lengths.level_len
                      have hml_0 := hpre.lengths.mark_len
                      have hwl_0 := hpre.lengths.work_stk1_len
                      have hv0_lvl : c0.toNat / 2 < vs.level.length := by omega
                      have hv0_mrk : c0.toNat / 2 < vs.mark.length := by omega
                      have hv0_to : (h0.confl_lit0.setWidth 32 >>> (1 : BitVec 32)).toNat =
                          c0.toNat / 2 := by
                        rw [hct_eq0]; exact fl_bv32_lshr1 c0
                      have hv0_addr :=
                        fl_bv32_zext64_mul4 (h0.confl_lit0.setWidth 32 >>> (1 : BitVec 32))
                      have hm0_p2 := flSeedBox_to_push hm0_b
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            clear hm0_b
                            rename_i pk_m hpm _ _
                            have hlvl_pos : 0 < (vs.level[c0.toNat / 2]?.getD 0#32).toNat := by
                              have h1 : 0 < (vs.level[(h0.confl_lit0.setWidth 32 >>>
                                  (1 : BitVec 32)).toNat]'(by
                                  rw [hv0_to]; exact hv0_lvl)).toNat := by assumption
                              rw [List.getElem?_eq_getElem hv0_lvl, Option.getD_some]
                              simpa only [hv0_to] using h1
                            have hmrk0 : vs.mark[c0.toNat / 2]?.getD 0#8 = 0#8 :=
                              hpre.mrk_zero (c0.toNat / 2) (by omega)
                            have hlv0_cl :
                                (vs.level[c0.toNat / 2]?.getD 0#32).toNat =
                                  h.cur_level.toNat := by
                              obtain ⟨m0', hm0_te, hm0_eq⟩ :=
                                hm_t0 (by simpa only [hc0_to] using hlvl_pos)
                              have hle := hw0.vals_lvl_le _ (hw0.trail_lits_lt m0' hm0_te)
                                (hw0.trail_vals_true m0' hm0_te)
                              rw [hm0_eq, fl_xor1_div2, ← hc0_to] at hle; omega
                            have hmcl_lt : h0.min_clr_len.toNat < h.cur_vars.toNat := by
                              rw [hh0]; change 0 < h.cur_vars.toNat; omega
                            have hmcl_ws : h0.min_clr_len.toNat < vs.work_stk1.length := by omega
                            have hmcl_mod4 : (h0.min_clr_len * 4#64).toNat % 4 = 0 :=
                              fl_bv64_mul4_mod4 (by omega)
                            have hmcl_idx : (h0.min_clr_len * 4#64).toNat / 4 =
                                h0.min_clr_len.toNat := bv64_mul4_div4_mul (by omega)
                            dsimp only
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i pk_w hpw _ _ m1 hm1
                                have hpm1 : pk_m = vs.mark.set (c0.toNat / 2) 1#8 := by
                                  rw [hpm]; congr 1
                                have hpw1 : pk_w = vs.work_stk1.set h0.min_clr_len.toNat
                                    (c0 >>> 1) := by
                                  rw [hpw, hmcl_idx, hct_eq0]
                                rw [hpm1, hpw1] at hm1
                                obtain ⟨hoka, hlen_a, _, hc0_in, hm1'⟩ :=
                                  fl_seed_lit_step (hp := hp) (ext := ext) (R := R) (m := m1)
                                    hF hw0 hcl1 hok0 (by omega) hmrk0 hlvl_pos
                                    (hc0_to ▸ hm_t0 (by simpa only [hc0_to] using hlvl_pos))
                                    (hc0_to ▸ hconfl2.1 (hc0_to ▸ hlv0_cl))
                                    (by framecalc)
                                exact ⟨_, _, by change (0#64 + 1#64).toNat ≤ _; change 1 ≤ _; omega,
                                  hoka, by rw [hlen_a, hfl0_nil]; rfl, hc0_in, hm1'⟩
                        · ftactic =>
                            have hmrk0 : vs.mark[c0.toNat / 2]?.getD 0#8 = 0#8 :=
                              hpre.mrk_zero (c0.toNat / 2) (by omega)
                            have h1 : BitVec.setWidth 32 (vs.mark[(h0.confl_lit0.setWidth 32 >>>
                                (1 : BitVec 32)).toNat]'(by
                                rw [hv0_to]; exact hv0_mrk)) ≠ 0#32 := by assumption
                            rw [List.getElem?_eq_getElem hv0_mrk, Option.getD_some] at hmrk0
                            exact absurd (by simp only [hv0_to, hmrk0]; rfl) h1
                        · ftactic =>
                            have hlvl0 : (vs.level[c0.toNat / 2]?.getD 0#32).toNat = 0 := by
                              have h1 : ¬ 0 < (vs.level[(h0.confl_lit0.setWidth 32 >>>
                                  (1 : BitVec 32)).toNat]'(by
                                  rw [hv0_to]; exact hv0_lvl)).toNat := by assumption
                              rw [List.getElem?_eq_getElem hv0_lvl, Option.getD_some]
                              simp only [hv0_to] at h1; omega
                            have hc0_in := fl_seed_lit_skip (mrk := vs.mark) (q := c0.toNat)
                              hw0 (Nat.le_refl _) (by simpa only [hc0_to] using hc0_lt)
                              (by simpa only [hc0_to] using hf0)
                              (fun hp => by omega)
                            exact ⟨h0, vs, Nat.zero_le _, hok0, by rw [hfl0_nil]; rfl, hc0_in,
                              hm0_b⟩))
  · exact absurd (hct1.symm.trans hne) (by decide)

@[expose] public noncomputable def flSeedLargeExpr (hp pMark pLevel pArena pWs1 cv : BitVec 64)
    (nf : BitVec 32)
    (Jseed : Cont [i64, .bool]) : Expr Val Cont [i64] :=
  let op64 (co : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk co (a, b, ())
  .let_ (op64 (.add i64) (.var hp) (.imm 176)) fun p1 =>
  .load i64 (.var p1.fst) fun ld =>
  .let_ (Op.mk (.trunc 64 32) (.var ld, ())) fun cr =>
  .let_ (Op.mk (.zext 32 64) (.var cr.fst, ())) fun zcr =>
  .let_ (op64 (.add i64) (.var zcr.fst) (.imm 3)) fun cr3 =>
  .let_ (op64 (.add i64) (.var hp) (.imm 48)) fun pal =>
  .load i64 (.var pal.fst) fun al =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var cr3.fst, .var al, ())) fun b0 =>
  .jnz (.var b0.fst) (.ret (.imm 0, ()))
    (.let_ (Op.mk (.zext 32 64) (.var cr.fst, ())) fun zcr2 =>
     .let_ (op64 (.add i64) (.var zcr2.fst) (.imm 2)) fun cr2 =>
     .let_ (op64 (.mul i64) (.var cr2.fst) (.imm 4)) fun off2 =>
     .let_ (op64 (.add i64) (.var pArena) (.var off2.fst)) fun pa2 =>
     .load i32 (.var pa2.fst) fun csz =>
     .let_ (Op.mk (.zext 32 64) (.var cr.fst, ())) fun zcr3 =>
     .let_ (op64 (.add i64) (.var zcr3.fst) (.imm 3)) fun cr3' =>
     .let_ (Op.mk (.zext 32 64) (.var csz, ())) fun zcsz =>
     .let_ (op64 (.add i64) (.var cr3'.fst) (.var zcsz.fst)) fun crsz =>
     .let_ (op64 (.add i64) (.var hp) (.imm 48)) fun pal2 =>
     .load i64 (.var pal2.fst) fun al2 =>
     .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var crsz.fst, .var al2, ())) fun b1 =>
     .jnz (.var b1.fst) (.ret (.imm 0, ()))
       (.group (sig := [[i64, .bool, i32]]) (fun _ => .cons (fun p =>
           .jump Jseed (.var p.fst, .var p.snd.fst, ())) .nil) fun J74 =>
         .group (sig := [[i64, i32]]) (fun J75 => .cons (fun p =>
           .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.snd.fst, .var csz, ())) fun cmp =>
           .jnz (.var cmp.fst)
             (.let_ (Op.mk (.zext 32 64) (.var cr.fst, ())) fun a1 =>
              .let_ (op64 (.add i64) (.var a1.fst) (.imm 3)) fun a2 =>
              .let_ (Op.mk (.zext 32 64) (.var p.snd.fst, ())) fun a3 =>
              .let_ (op64 (.add i64) (.var a2.fst) (.var a3.fst)) fun a4 =>
              .let_ (op64 (.mul i64) (.var a4.fst) (.imm 4)) fun a5 =>
              .let_ (op64 (.add i64) (.var pArena) (.var a5.fst)) fun a6 =>
              .load i32 (.var a6.fst) fun lit =>
              .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var lit, .var nf, ())) fun eqnf =>
              .jnz (.var eqnf.fst) (.jump J74.fst (.var p.fst, .imm true, .var p.snd.fst, ()))
                (.let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun lv =>
                 .let_ (Op.mk (.zext 32 64) (.var lv.fst, ())) fun zlv =>
                 .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var zlv.fst, .var cv, ())) fun oob =>
                 .jnz (.var oob.fst)
                   (.call (as := [i64]) (bs := []) "kissat_reset_analyzed" (.var hp, ()) fun _ =>
                     .ret (.imm 0, ()))
                   (.group (sig := [[i64]]) (fun _ => .cons (fun un =>
                       .let_ (Op.mk (.add i32) (.var p.snd.fst, .imm 1, ())) fun i1 =>
                       .jump J75.fst (.var un.fst, .var i1.fst, ())) .nil) fun J90 =>
                     .let_ (Op.mk (.zext 32 64) (.var lv.fst, ())) fun x1 =>
                     .let_ (op64 (.mul i64) (.var x1.fst) (.imm 4)) fun x2 =>
                     .let_ (op64 (.add i64) (.var pLevel) (.var x2.fst)) fun x3 =>
                     .load i32 (.var x3.fst) fun llv =>
                     .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var llv, .imm 0, ())) fun x4 =>
                     .jnz (.var x4.fst)
                       (.let_ (Op.mk (.zext 32 64) (.var lv.fst, ())) fun y1 =>
                        .let_ (op64 (.add i64) (.var pMark) (.var y1.fst)) fun y2 =>
                        .load i8 (.var y2.fst) fun mk =>
                        .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
                        .let_ (Op.mk (.zext 8 32) (.var mk, ())) fun zm =>
                        .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
                        .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var zm.fst, .var zt.fst, ()))
                          fun eqm =>
                        .jnz (.var eqm.fst)
                          (.let_ (Op.mk (.zext 32 64) (.var lv.fst, ())) fun d1 =>
                           .let_ (op64 (.add i64) (.var pMark) (.var d1.fst)) fun d2 =>
                           .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
                           .store (t := i8) (.var t1.fst) (.var d2.fst)
                             (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                                 .let_ (op64 (.add i64) (.var p.fst) (.imm 1)) fun u1 =>
                                 .jump J90.fst (.var u1.fst, ())) .nil) fun J106 =>
                               .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m1 =>
                               .load i64 (.var m1.fst) fun lm1 =>
                               .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var lm1, .var cv, ()))
                                 fun b2 =>
                               .jnz (.var b2.fst)
                                 (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m2 =>
                                  .load i64 (.var m2.fst) fun lm2 =>
                                  .let_ (op64 (.mul i64) (.var lm2) (.imm 4)) fun w1 =>
                                  .let_ (op64 (.add i64) (.var pWs1) (.var w1.fst)) fun w2 =>
                                  .store (t := i32) (.var lv.fst) (.var w2.fst)
                                    (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m3 =>
                                     .load i64 (.var m3.fst) fun lm3 =>
                                     .let_ (op64 (.add i64) (.var lm3) (.imm 1)) fun lm4 =>
                                     .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m4 =>
                                     .store (t := i64) (.var lm4.fst) (.var m4.fst)
                                       (.jump J106.fst ())))
                                 (.jump J106.fst ())))
                          (.jump J90.fst (.var p.fst, ())))
                       (.jump J90.fst (.var p.fst, ())))))
             (.jump J74.fst (.var p.fst, .imm false, .var p.snd.fst, ()))) .nil)
         fun J75 => .jump J75.fst (.imm 0, .imm 0, ())))

public theorem fl_seed_large_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h h0 : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {nf : BitVec 32} {m : Mem 64} {Jseed : Cont [i64, .bool]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hcl1 : h.cur_level.toNat = 1)
    (hct_ne : h.confl_type ≠ 1#64) (hh0 : h0 = h.set_min_clr_len 0#64)
    (hok0 : FailedStateOk h h0 vs vs cut)
    (hm0 : (FlFocusMem hp h h0 ext vs ⋆ F hp h0 ⋆ R) m)
    (hJseed : ∀ un dn m1, FlSeedPost F_cur cut hp h ext vs F R un dn m1 → Jseed (un, dn, ()) m1) :
    wp Γ Q X (flSeedLargeExpr hp h.mark h.level h.arena h.work_stk1 h.cur_vars nf Jseed) m := by
  have hmv_lt := hpre.lengths.max_vars_lt; have hac_lt := hpre.lengths.arena_cap_lt
  unfold dimacsBound at hmv_lt hac_lt
  have hcv_le := hpre.lengths.cur_vars_le; have hte_le := hpre.lengths.trail_end_le
  have hal_le := hpre.lengths.arena_len_le
  have hw0 := hpre.core
  rcases hpre.conflict_ok.1 with ⟨h1, _⟩ | ⟨_, href, hng, hfals⟩
  · exact absurd h1 hct_ne
  · have hconfl2 := hpre.conflict_ok.2; rw [ite_eq_right hct_ne] at hconfl2
    have hwf := hw0.arena.refs_wf _ href
    let cr32 := h.confl_ref.setWidth 32
    have hcr_to : cr32.toNat = h.confl_ref.toNat := by
      dsimp only [cr32]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hcr0_eq : h0.confl_ref = h.confl_ref := by rw [hh0]; rfl
    have hal0_eq : h0.arena_len = h.arena_len := by rw [hh0]; rfl
    obtain ⟨hcr2_lt, hcsz_eq, hcsz_bd, hcsz_lits_len⟩ :=
      fl_arena_clause_sz hpre.lengths hok0.len rfl hal0_eq hcr_to
        ⟨hwf.1, hwf.2.1, Nat.le_trans hwf.2.2.1 hwf.2.2.2.1⟩
    have hcr2_to : (cr32.setWidth 64 + 2#64).toNat = h.confl_ref.toNat + 2 := by
      have h1 : (cr32.setWidth 64).toNat = h.confl_ref.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := cr32.isLt; omega), hcr_to]
      rw [BitVec.toNat_add, h1, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hcr2_mod4 : ((cr32.setWidth 64 + 2#64) * 4#64).toNat % 4 = 0 :=
      fl_bv64_mul4_mod4 (by rw [hcr2_to]; omega)
    have hcr2_div4 : ((cr32.setWidth 64 + 2#64) * 4#64).toNat / 4 =
        (cr32.setWidth 64 + 2#64).toNat := bv64_mul4_div4_mul (by omega)
    let csz := vs.arena[(cr32.setWidth 64 + 2#64).toNat]'hcr2_lt
    have hcsz_le : h.confl_ref.toNat + 3 + csz.toNat ≤ h.arena_len.toNat := by
      dsimp only [csz]; rw [hcsz_eq]; have := hwf.2.2.1; have := hwf.2.2.2.1; omega
    have hfl0_nil : flIdxs vs.mark vs.trail h.trail_end.toNat = [] :=
      flIdxs_eq_nil_of_zero fun j hj => hpre.mrk_zero ((vs.trail[j]?.getD 0#32).toNat / 2)
        (Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (hw0.trail_lits_lt j hj)) hcv_le)
    have hcr3_to : (cr32.setWidth 64 + 3#64).toNat = h.confl_ref.toNat + 3 := by
      have h1 : (cr32.setWidth 64).toNat = h.confl_ref.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := cr32.isLt; omega), hcr_to]
      rw [BitVec.toNat_add, h1, show (3#64 : BitVec 64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hcr2_idx : (h.confl_ref.toNat % 2 ^ 32 + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
        (cr32.setWidth 64 + 2#64).toNat := by
      rw [Nat.mod_eq_of_lt (by omega : h.confl_ref.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : h.confl_ref.toNat + 2 < 2 ^ 64),
        idx_mul4_div4 (by omega), hcr2_to]
    have hm0_b : FlSeedBox hp h h0 ext vs F R m := hm0
    clear hm0
    have hm0_p := flSeedBox_to_push hm0_b
    dsimp only [flSeedLargeExpr]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 : h0.arena_len.toNat <
              (h0.confl_ref.toNat % 2 ^ 32 + BitVec.toNat (3#64) +
                (vs.arena[(h0.confl_ref.toNat % 2 ^ 32 + 2) % 2 ^ 64 * (4 % 2 ^ 64) %
                  2 ^ 64 / 4]'(by rw [hcr0_eq, hcr2_idx]; exact hcr2_lt)).toNat) % 2 ^ 64 := by
            assumption
          simp only [hcr0_eq, hal0_eq, hcr2_idx] at h1
          change h.arena_len.toNat <
            (h.confl_ref.toNat % 2 ^ 32 + 3 + csz.toNat) % 2 ^ 64 at h1
          rw [Nat.mod_eq_of_lt (by omega : h.confl_ref.toNat < 2 ^ 32),
            Nat.mod_eq_of_lt (by have := csz.isLt; omega)] at h1
          omega
      · ftactic =>
          clear hm0_p
          refine wp_join_group (ts := [i64, .bool, i32])
            (fun (un, dn, _, ()) m1 => FlSeedPost F_cur cut hp h ext vs F R un dn m1)
            (fun _ (un, dn, _, ()) m1 hst => by
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic => exact hst)
            (fun _ _ => by
              refine wp_loop_inv (ts := [i64, i32])
                (fun (ui, i, ()) m1 => ∃ hi vsi, i.toNat ≤ csz.toNat ∧
                  FailedStateOk h hi vs vsi cut ∧
                  ui.toNat = (flIdxs vsi.mark vs.trail h.trail_end.toNat).length ∧
                  (∀ q ∈ (arenaClauseLits vs.arena h.confl_ref.toNat).take i.toNat,
                    (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
                    q ∈ flLits vsi.mark vs.trail h.trail_end.toNat) ∧
                  FlSeedBox hp h hi ext vsi F R m1)
                (fun (_, i, ()) _ => csz.toNat - i.toNat)
                (by
                  intro _ _
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨h0, vs, Nat.zero_le _, hok0, by rw [hfl0_nil]; rfl,
                        fun _ hq => by simp at hq, hm0_b⟩)
                (by
                  rintro _ ⟨ui, i, ⟨⟩⟩ m1 ⟨hi, vsi, hi_le, hoki, hui_eq, hcovi, hm1⟩ _
                  clear hm0_b
                  rw [Blocks.get_here]
                  have har_i : vsi.arena = vs.arena := by rw [hoki.vals]
                  have hmv_i : hi.max_vars = h.max_vars := by rw [hoki.hdr]; rfl
                  have hlvl_i : vsi.level = vs.level := by rw [hoki.vals]
                  have hll_i : vsi.level.length = h.max_vars.toNat := hmv_i ▸ hoki.len.level_len
                  have hml_i : vsi.mark.length = h.max_vars.toNat := hmv_i ▸ hoki.len.mark_len
                  have hwl_i : vsi.work_stk1.length = 2 * h.max_vars.toNat :=
                    hmv_i ▸ hoki.len.work_stk1_len
                  have hui_bd : ui.toNat ≤ h.cur_vars.toNat :=
                    Nat.le_trans (hui_eq ▸ flIdxs_length_le _ _ _) hte_le
                  have hm1_aml := flSeedBox_to_aml hm1
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        clear hm1_aml
                        exact ⟨hi, vsi, hui_bd, hoki, fun h => by simp at h, hm1⟩
                    · ftactic =>
                        have hi_lt : i.toNat < csz.toNat := by
                          have h1 : i.toNat < (vs.arena[(h0.confl_ref.toNat % 2 ^ 32 + 2) %
                              2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              rw [hcr0_eq, hcr2_idx]; exact hcr2_lt)).toNat := by assumption
                          simpa only [hcr0_eq, hcr2_idx] using h1
                        have hi_csz : i.toNat < arenaClauseSize vs.arena h.confl_ref.toNat :=
                          hcsz_eq ▸ hi_lt
                        obtain ⟨hlit_ar, _, _, hlit_mem⟩ :=
                          fl_arena_clause_lit hpre.lengths hoki.len har_i hcr_to hcsz_bd hi_csz
                        have ha_idx : (h0.confl_ref.toNat % 2 ^ 32 + 3 + i.toNat) % 2 ^ 64 *
                            (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                            (cr32.setWidth 64 + 3#64 + i.setWidth 64).toNat := by
                          have hi64 : (i.setWidth 64).toNat = i.toNat := by
                            rw [BitVec.toNat_setWidth,
                              Nat.mod_eq_of_lt (by have := i.isLt; omega)]
                          rw [hcr0_eq, BitVec.toNat_add, hcr3_to, hi64,
                            Nat.mod_eq_of_lt (by omega : h.confl_ref.toNat < 2 ^ 32),
                            Nat.mod_eq_of_lt (by omega : h.confl_ref.toNat + 3 + i.toNat < 2 ^ 64),
                            idx_mul4_div4 (by omega)]
                        have hlit_lt := hw0.arena.lits_lt _ href hng _ hlit_mem
                        have hge : h.cur_vars.toNat ≤ (vsi.arena[(h0.confl_ref.toNat % 2 ^ 32 +
                            3 + i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                            rw [ha_idx]; exact hlit_ar) >>> 1).toNat % 2 ^ 64 := by assumption
                        simp only [ha_idx, fl_bv32_lshr1] at hge
                        rw [Nat.mod_eq_of_lt (by omega)] at hge; omega
                    · ftactic =>
                        have hi_lt : i.toNat < csz.toNat := by
                          have h1 : i.toNat < (vs.arena[(h0.confl_ref.toNat % 2 ^ 32 + 2) %
                              2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              rw [hcr0_eq, hcr2_idx]; exact hcr2_lt)).toNat := by assumption
                          simpa only [hcr0_eq, hcr2_idx] using h1
                        have hi_csz : i.toNat < arenaClauseSize vs.arena h.confl_ref.toNat :=
                          hcsz_eq ▸ hi_lt
                        obtain ⟨hlit_ar, hlit_ll, hlit_get, hlit_mem⟩ :=
                          fl_arena_clause_lit hpre.lengths hoki.len har_i hcr_to hcsz_bd hi_csz
                        have ha_idx : (h0.confl_ref.toNat % 2 ^ 32 + 3 + i.toNat) % 2 ^ 64 *
                            (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                            (cr32.setWidth 64 + 3#64 + i.setWidth 64).toNat := by
                          have hi64 : (i.setWidth 64).toNat = i.toNat := by
                            rw [BitVec.toNat_setWidth,
                              Nat.mod_eq_of_lt (by have := i.isLt; omega)]
                          rw [hcr0_eq, BitVec.toNat_add, hcr3_to, hi64,
                            Nat.mod_eq_of_lt (by omega : h.confl_ref.toNat < 2 ^ 32),
                            Nat.mod_eq_of_lt (by omega : h.confl_ref.toNat + 3 + i.toNat < 2 ^ 64),
                            idx_mul4_div4 (by omega)]
                        let lit := vsi.arena[(cr32.setWidth 64 + 3#64 +
                          i.setWidth 64).toNat]'hlit_ar
                        have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat :=
                          hw0.arena.lits_lt _ href hng _ hlit_mem
                        have hlv_lt : lit.toNat / 2 < h.cur_vars.toNat :=
                          Nat.div_lt_of_lt_mul hlit_lt
                        have hi1_to : (i + 1).toNat = i.toNat + 1 :=
                          bv32_add1_toNat hi_lt csz.isLt
                        have hlit_trail := fl_trail_of_pos hw0 hlit_lt (hfals _ hlit_mem)
                        have hlv_lvl : lit.toNat / 2 < vsi.level.length := by omega
                        have hlv_mrk : lit.toNat / 2 < vsi.mark.length := by omega
                        have ha_div4 : ((BitVec.setWidth 64 (BitVec.setWidth 32 h0.confl_ref) +
                            3#64 + BitVec.setWidth 64 i) * 4#64).toNat / 4 =
                            (cr32.setWidth 64 + 3#64 + i.setWidth 64).toNat := by
                          have h1 : (BitVec.setWidth 64 (BitVec.setWidth 32 h0.confl_ref) +
                              3#64 + BitVec.setWidth 64 i).toNat =
                              (cr32.setWidth 64 + 3#64 + i.setWidth 64).toNat := by
                            rw [hcr0_eq]
                          rw [bv64_mul4_div4_mul (by rw [h1]; omega), h1]
                        have hlv_to : (vsi.arena[((BitVec.setWidth 64 (BitVec.setWidth 32
                            h0.confl_ref) + 3#64 + BitVec.setWidth 64 i) * 4#64).toNat / 4]'(by
                            rw [ha_div4]; exact hlit_ar) >>> (1 : BitVec 32)).toNat =
                            lit.toNat / 2 := by
                          simp only [ha_div4, lit]; exact fl_bv32_lshr1 _
                        have hlv_idx : (vsi.arena[(h0.confl_ref.toNat % 2 ^ 32 + 3 + i.toNat) %
                            2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                            rw [ha_idx]; exact hlit_ar) >>> (1 : BitVec 32)).toNat =
                            lit.toNat / 2 := by
                          simp only [ha_idx, lit]; exact fl_bv32_lshr1 _
                        have hlv_addr := fl_bv32_zext64_mul4 (vsi.arena[((BitVec.setWidth 64
                            (BitVec.setWidth 32 h0.confl_ref) + 3#64 + BitVec.setWidth 64 i) *
                            4#64).toNat / 4]'(by rw [ha_div4]; exact hlit_ar) >>> (1 : BitVec 32))
                        refine wp_join_group (ts := [i64])
                          (fun (ui', ()) m2 => ∃ hi' vsi', FailedStateOk h hi' vs vsi' cut ∧
                            ui'.toNat = (flIdxs vsi'.mark vs.trail h.trail_end.toNat).length ∧
                            (∀ q ∈ (arenaClauseLits vs.arena h.confl_ref.toNat).take (i.toNat + 1),
                              (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
                              q ∈ flLits vsi'.mark vs.trail h.trail_end.toNat) ∧
                            FlSeedBox hp h hi' ext vsi' F R m2)
                          (fun _ (ui', ()) m2 ⟨hi', vsi', hok', hui', hcov', hm2⟩ => by
                            clear hm1 hm1_aml
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic => omega
                              ftactic =>
                                exact ⟨hi', vsi', by omega, hok', hui',
                                  by simpa only [hi1_to] using hcov', hm2⟩)
                          (fun _ _ => by
                            clear hm1_aml
                            have hm1_p := flSeedBox_to_push hm1
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  clear hm1
                                  rename_i pk_m hpm _ _
                                  have hlvl_pos :
                                      0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat := by
                                    have h1 : 0 < (vsi.level[(vsi.arena[(h0.confl_ref.toNat %
                                        2 ^ 32 + 3 + i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                                        4]'(by rw [ha_idx]; exact hlit_ar) >>>
                                        (1 : BitVec 32)).toNat]'(by
                                        rw [hlv_idx]; exact hlv_lvl)).toNat := by assumption
                                    rw [← hlvl_i, List.getElem?_eq_getElem hlv_lvl,
                                      Option.getD_some]
                                    simpa only [hlv_idx] using h1
                                  have hmrk0 : vsi.mark[lit.toNat / 2]?.getD 0#8 = 0#8 := by
                                    have h1 : BitVec.setWidth 32 (vsi.mark[(vsi.arena[
                                        (h0.confl_ref.toNat % 2 ^ 32 + 3 + i.toNat) % 2 ^ 64 *
                                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                        rw [ha_idx]; exact hlit_ar) >>> (1 : BitVec 32)).toNat]'(by
                                        rw [hlv_idx]; exact hlv_mrk)) = 0#32 := by assumption
                                    rw [List.getElem?_eq_getElem hlv_mrk, Option.getD_some]
                                    exact (bv8_zext32_eq0_iff _).mp
                                      (by simpa only [hlv_idx] using h1)
                                  have hlv_cl : (vs.level[lit.toNat / 2]?.getD 0#32).toNat =
                                      h.cur_level.toNat := by
                                    obtain ⟨ml, hml_te, hml_eq⟩ := hlit_trail hlvl_pos
                                    have hle := hw0.vals_lvl_le _ (hw0.trail_lits_lt ml hml_te)
                                      (hw0.trail_vals_true ml hml_te)
                                    rw [hml_eq, fl_xor1_div2] at hle; omega
                                  have hmcl_lt : hi.min_clr_len.toNat < h.cur_vars.toNat :=
                                    (fl_push_step hw0 hcl1 hoki (Nat.le_refl _) hlit_lt hmrk0
                                      hlvl_pos (hlit_trail hlvl_pos)
                                      (hconfl2 _ hlit_mem hlv_cl)).1
                                  have hmcl_ws : hi.min_clr_len.toNat < vsi.work_stk1.length := by
                                    omega
                                  have hmcl_mod4 : (hi.min_clr_len * 4#64).toNat % 4 = 0 :=
                                    fl_bv64_mul4_mod4 (by omega)
                                  have hmcl_idx : (hi.min_clr_len * 4#64).toNat / 4 =
                                      hi.min_clr_len.toNat := bv64_mul4_div4_mul (by omega)
                                  refine wp_join_group (ts := [])
                                    (fun () m2 => ∃ hi' vsi', FailedStateOk h hi' vs vsi' cut ∧
                                      (ui + 1).toNat =
                                        (flIdxs vsi'.mark vs.trail h.trail_end.toNat).length ∧
                                      (∀ q ∈ (arenaClauseLits vs.arena h.confl_ref.toNat).take
                                          (i.toNat + 1),
                                        (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
                                        q ∈ flLits vsi'.mark vs.trail h.trail_end.toNat) ∧
                                      FlSeedBox hp h hi' ext vsi' F R m2)
                                    (fun _ ⟨⟩ m2 ⟨hi', vsi', hok', hui', hcov', hm2⟩ => by
                                      rw [Blocks.get_here]
                                      sym =>
                                        fsteps_nogrp
                                        ftactic => exact ⟨hi', vsi', hok', hui', hcov', hm2⟩)
                                    (fun _ _ => by
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i pk_w hpw _ _ m2 hm2
                                          have hpm1 : pk_m = vsi.mark.set (lit.toNat / 2) 1#8 := by
                                            rw [hpm]; congr 1
                                          have hpw1 : pk_w = vsi.work_stk1.set hi.min_clr_len.toNat
                                              (lit >>> 1) := by
                                            rw [hpw, hmcl_idx]; simp only [ha_div4, lit]
                                          rw [hpm1, hpw1] at hm2
                                          obtain ⟨hok2, hlen2, hpres2, hlit_in, hm2'⟩ :=
                                            fl_seed_lit_step (hp := hp) (ext := ext) (R := R)
                                              (m := m2) hF hw0 hcl1 hoki hlit_lt hmrk0
                                              hlvl_pos (hlit_trail hlvl_pos)
                                              (hconfl2 _ hlit_mem hlv_cl)
                                              (by framecalc)
                                          have hcovi2 := fun q hq =>
                                            (hcovi q hq).elim Or.inl fun hm => Or.inr (hpres2 q hm)
                                          have hcov2 := fl_take_succ_list _ hlit_ll _ hcovi2
                                            (hlit_get ▸ hlit_in)
                                          have hui1 : (ui + 1).toNat = ui.toNat + 1 := by
                                            have : (1 : BitVec 64).toNat = 1 := rfl; bv_omega
                                          exact ⟨_, _, hok2, by rw [hui1, hlen2, hui_eq],
                                            hcov2, hm2'⟩)
                              · ftactic =>
                                  have hmrk_nz : vsi.mark[lit.toNat / 2]?.getD 0#8 ≠ 0#8 := by
                                    have h1 : BitVec.setWidth 32 (vsi.mark[(vsi.arena[
                                        (h0.confl_ref.toNat % 2 ^ 32 + 3 + i.toNat) % 2 ^ 64 *
                                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                        rw [ha_idx]; exact hlit_ar) >>> (1 : BitVec 32)).toNat]'(by
                                        rw [hlv_idx]; exact hlv_mrk)) ≠ 0#32 := by assumption
                                    rw [List.getElem?_eq_getElem hlv_mrk, Option.getD_some]
                                    intro hz; exact h1 (by simp only [hlv_idx, hz]; rfl)
                                  have hlit_in := fl_seed_lit_skip (mrk := vsi.mark)
                                    (q := lit.toNat) hw0 (Nat.le_refl _) hlit_lt (hfals _ hlit_mem)
                                    (fun hp => ⟨hmrk_nz, hlit_trail hp⟩)
                                  have hcov2 := fl_take_succ_list _ hlit_ll _ hcovi
                                    (hlit_get ▸ hlit_in)
                                  exact ⟨hi, vsi, hoki, hui_eq, hcov2, hm1⟩
                              · ftactic =>
                                  have hlvl0 : (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 := by
                                    have h1 : ¬ 0 < (vsi.level[(vsi.arena[(h0.confl_ref.toNat %
                                        2 ^ 32 + 3 + i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                                        4]'(by rw [ha_idx]; exact hlit_ar) >>>
                                        (1 : BitVec 32)).toNat]'(by
                                        rw [hlv_idx]; exact hlv_lvl)).toNat := by assumption
                                    rw [← hlvl_i, List.getElem?_eq_getElem hlv_lvl,
                                      Option.getD_some]
                                    simp only [hlv_idx] at h1; omega
                                  have hlit_in := fl_seed_lit_skip (mrk := vsi.mark)
                                    (q := lit.toNat) hw0 (Nat.le_refl _) hlit_lt (hfals _ hlit_mem)
                                    (fun hp => by omega)
                                  have hcov2 := fl_take_succ_list _ hlit_ll _ hcovi
                                    (hlit_get ▸ hlit_in)
                                  exact ⟨hi, vsi, hoki, hui_eq, hcov2, hm1⟩)
                    · ftactic =>
                        have hi_nge : ¬ i.toNat < csz.toNat := by
                          have h1 : ¬ i.toNat < (vs.arena[(h0.confl_ref.toNat % 2 ^ 32 + 2) %
                              2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              rw [hcr0_eq, hcr2_idx]; exact hcr2_lt)).toNat := by assumption
                          simpa only [hcr0_eq, hcr2_idx] using h1
                        have hi_eq : i.toNat = csz.toNat := by omega
                        have htake_all :
                            (arenaClauseLits vs.arena h.confl_ref.toNat).take i.toNat =
                              arenaClauseLits vs.arena h.confl_ref.toNat := by
                          rw [hi_eq, hcsz_eq, ← hcsz_lits_len]; exact List.take_length
                        rw [htake_all] at hcovi
                        have hent_sd := fl_entails_of_clause (hw0.arena.entails _ href hng) hcovi
                        exact ⟨hi, vsi, hui_bd, hoki, fun _ => ⟨hui_eq, hent_sd⟩, hm1⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
