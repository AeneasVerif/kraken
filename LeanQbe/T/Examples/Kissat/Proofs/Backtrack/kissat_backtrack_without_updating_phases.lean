/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack_without_updating_phases
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_backtrack_without_updating_phases`

(`Proofs/Backtrack/kissat_backtrack_without_updating_phases.lean`,
`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Src.Backtrack
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv64_mul4_div4

private structure BtLoopSt (h0 : FullHdr) (vals0 : List (BitVec 8))
    (lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 : List (BitVec 32))
    (q_start : Nat) (target_lvl : BitVec 64) where
  hcur : FullHdr
  p : BitVec 64
  q : BitVec 64
  unass_add : BitVec 64
  q_idx : BitVec 64
  q_stamp : BitVec 64
  vals : List (BitVec 8)
  lvl : List (BitVec 32)
  rsns : List (BitVec 32)
  trl : List (BitVec 32)
  tpos : List (BitVec 32)
  hp : List (BitVec 32)
  ps : List (BitVec 32)
  inv : BtRawLoopInv h0 vals0 lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 q_start target_lvl
    hcur p q q_idx q_stamp vals lvl rsns trl tpos hp ps

private theorem bv64_mul4_div4 {a : BitVec 64} (ha : a.toNat < 2 ^ 31) :
    (a * 4#64).toNat / 4 = a.toNat := by grind

private theorem btRaw_hdr_post_comm_eq (h : FullHdr)
    (hl unass' qsi' qss' te' prop' cl' : BitVec 64) :
    ((((((h.set_heap_len hl).set_q_search_idx qsi').set_q_search_stamp qss').set_unassigned
      unass').set_trail_end te').set_propagated prop').set_cur_level cl' =
      backtrackRawHdrSet h hl unass' qsi' qss' te' prop' cl' := by
  cases h; rfl

private theorem hl_set_hl (h : FullHdr) (x : BitVec 64) : (h.set_heap_len x).heap_len = x := by
  cases h; rfl

private theorem hdr_bt_hl_qsi_self (h : FullHdr) (hl : BitVec 64) :
    ((h.set_heap_len hl).set_q_search_idx h.q_search_idx).set_q_search_stamp h.q_search_stamp =
      h.set_heap_len hl := by
  cases h; rfl

private theorem hdr_set_hl_self (h : FullHdr) : h.set_heap_len h.heap_len = h := by
  cases h; rfl

private theorem cfg_bt_pre (h : FullHdr) (hl qsi' qss' : BitVec 64) :
    (((h.set_heap_len hl).set_q_search_idx qsi').set_q_search_stamp qss').cfg = h.cfg := by
  cases h; rfl

private def btRawPostExpr (p0 q0 q target_lvl uadd : BitVec 64) : Expr Val Cont [] :=
  .let_ { sig := [i64, i64], code := .add i64, args := (.var p0, .imm 792, ()) } fun p_11 =>
  .load i64 (.var p_11.1) fun ld =>
  .let_ { sig := [i64, i64], code := .add i64, args := (.var ld, .var uadd, ()) } fun p_12 =>
  .let_ { sig := [i64, i64], code := .add i64, args := (.var p0, .imm 792, ()) } fun p_13 =>
  .store (t := i64) (.var p_12.1) (.var p_13.1)
    (.let_ { sig := [i64, i64], code := .add i64, args := (.var p0, .imm 144, ()) } fun p_14 =>
    .store (t := i64) (.var q) (.var p_14.1)
      (.group
        (fun _Js =>
          Blocks.cons
            (fun (_ : Tup Val []) =>
              .group
                (fun _Js =>
                  Blocks.cons
                    (fun (_ : Tup Val []) =>
                      .let_ { sig := [i64, i64], code := .add i64,
                               args := (.var p0, .imm 160, ()) } fun p =>
                      .store (t := i64) (.var target_lvl) (.var p.1) (.ret ()))
                    Blocks.nil)
                fun Js =>
                .let_ { sig := [i64, i64], code := .add i64,
                         args := (.var p0, .imm 152, ()) } fun p =>
                .load i64 (.var p.1) fun ld =>
                .let_ { sig := [i64, i64], code := .cmp .ugt i64 Ty.bool rfl,
                         args := (.var ld, .var q, ()) } fun p =>
                .jnz (.var p.1)
                  (.let_ { sig := [i64, i64], code := .add i64,
                           args := (.var p0, .imm 152, ()) } fun p =>
                  .store (t := i64) (.var q) (.var p.1) (.jump Js.1 ()))
                  (.jump Js.1 ()))
            Blocks.nil)
        fun Js =>
        .let_ { sig := [i64, i64], code := .add i64,
                 args := (.var p0, .imm 152, ()) } fun p =>
        .load i64 (.var p.1) fun ld =>
        .let_ { sig := [i64, i64], code := .cmp .ugt i64 Ty.bool rfl,
                 args := (.var ld, .var q0, ()) } fun p =>
        .jnz (.var p.1)
          (.let_ { sig := [i64, i64], code := .add i64,
                   args := (.var p0, .imm 152, ()) } fun p =>
          .store (t := i64) (.var q0) (.var p.1) (.jump Js.1 ()))
          (.jump Js.1 ())))

private theorem btRaw_post_wp (Γ : Env) (Q : Post []) (X : XPost)
    (p0 q0 q target_lvl uadd : BitVec 64) (h : FullHdr)
    (hl qsi' qss' : BitVec 64) (R_all : Mem 64 → Prop) (m0 : Mem 64)
    (hq0_le : q0.toNat ≤ q.toNat)
    (hm0 : (Eq ((((h.set_heap_len hl).set_q_search_idx qsi').set_q_search_stamp qss').toBytes.At p0)
      ⋆ R_all) m0)
    (hPost : ∀ (prop' : BitVec 64) (m' : Mem 64),
      prop'.toNat ≤ q.toNat →
      (Eq (((backtrackRawHdrSet h hl (h.unassigned + uadd) qsi' qss' q prop'
        target_lvl).toBytes).At p0) ⋆ R_all) m' → Q () m') :
    wp Γ Q X (btRawPostExpr p0 q0 q target_lvl uadd) m0 := by
  let h_s := (((h.set_heap_len hl).set_q_search_idx qsi').set_q_search_stamp qss').set_unassigned
    (h.unassigned + uadd)
  unfold btRawPostExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i _ hm_te
        change (Eq ((h_s.set_trail_end q).toBytes.At p0) ⋆ R_all) _ at hm_te
        refine wp_join_group (ts := []) (fun _ m_p1 =>
          ∃ prop1 : BitVec 64,
            prop1.toNat ≤ q.toNat ∧
            (Eq (((h_s.set_trail_end q).set_propagated prop1).toBytes.At p0) ⋆ R_all) m_p1)
          ?_ ?_
        · rintro _ ⟨⟩ m_p1 ⟨prop1, hprop1, hm_p1⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_group (ts := []) (fun _ m_p2 =>
                  ∃ prop2 : BitVec 64,
                    prop2.toNat ≤ q.toNat ∧
                    (Eq (((h_s.set_trail_end q).set_propagated prop2).toBytes.At p0) ⋆ R_all)
                      m_p2) ?_ ?_
                · rintro _ ⟨⟩ m_p2 ⟨prop2, hprop2, hm_p2⟩
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i _ hm_fin
                        have hhdr_fin :
                            ((h_s.set_trail_end q).set_propagated prop2).set_cur_level target_lvl =
                              backtrackRawHdrSet h hl (h.unassigned + uadd) qsi' qss' q prop2
                                target_lvl :=
                          btRaw_hdr_post_comm_eq h hl (h.unassigned + uadd) qsi' qss' q prop2
                            target_lvl
                        rw [hhdr_fin] at hm_fin
                        exact hPost prop2 _ hprop2 hm_fin
                · intro Jp2 hJp2
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨prop1, hprop1, hm_p1⟩
        · intro Jp1 hJp1
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i _ hm_p1
                exact ⟨q0, hq0_le, hm_p1⟩
            · ftactic =>
                have hprop_te : (h_s.set_trail_end q).propagated = h_s.propagated := by
                  cases h_s; rfl
                have hle : (h_s.set_trail_end q).propagated.toNat ≤ q.toNat := by
                  have hc' : ¬q0.toNat < h_s.propagated.toNat := hc
                  rw [hprop_te]; exact Nat.le_trans (Nat.le_of_not_lt hc') hq0_le
                have hself : (h_s.set_trail_end q).set_propagated
                    (h_s.set_trail_end q).propagated = h_s.set_trail_end q := by
                  cases h_s; rfl
                refine ⟨(h_s.set_trail_end q).propagated, hle, ?_⟩
                rw [hself]
                exact hm_te

private theorem btRawMem_split {p0 : BitVec 64} {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    {vals : List (BitVec 8)} {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BacktrackRawMem p0 h1 vals fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) m) :
    (Eq (h1.toBytes.At p0) ⋆ (array (t := i8) h2.values vals ⋆ (array (t := i32) h2.flags fl ⋆
      (array (t := i32) h2.level lvl ⋆ (array (t := i32) h2.reason rsns ⋆
      (array (t := i32) h2.trail trl ⋆ (array (t := i32) h2.trail_pos tpos ⋆
      (array (t := i32) h2.q_stamp qs ⋆ (array (t := i32) h2.frame_trail ftrl ⋆
      (array (t := i32) h2.heap hp ⋆ (array (t := i32) h2.pos ps ⋆
      (array64 h2.score sc ⋆ R)))))))))))) m := by
  have hv := congrArg FullHdrCfg.values hcfg
  have hfl := congrArg FullHdrCfg.flags hcfg
  have hlv := congrArg FullHdrCfg.level hcfg
  have hrs := congrArg FullHdrCfg.reason hcfg
  have htr := congrArg FullHdrCfg.trail hcfg
  have htp := congrArg FullHdrCfg.trail_pos hcfg
  have hqs := congrArg FullHdrCfg.q_stamp hcfg
  have hft := congrArg FullHdrCfg.frame_trail hcfg
  have hhp := congrArg FullHdrCfg.heap hcfg
  have hps := congrArg FullHdrCfg.pos hcfg
  have hsc := congrArg FullHdrCfg.score hcfg
  dsimp only [FullHdr.cfg] at hv hfl hlv hrs htr htp hqs hft hhp hps hsc
  unfold BacktrackRawMem at hm
  dsimp only [FullHdr.At] at hm
  rw [hv, hfl, hlv, hrs, htr, htp, hqs, hft, hhp, hps, hsc] at hm
  exact sep_ac hm

private theorem btRawMem_repack {p0 : BitVec 64} {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    {vals : List (BitVec 8)} {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h1.toBytes.At p0) ⋆ (array (t := i8) h2.values vals ⋆
      (array (t := i32) h2.flags fl ⋆ (array (t := i32) h2.level lvl ⋆
      (array (t := i32) h2.reason rsns ⋆ (array (t := i32) h2.trail trl ⋆
      (array (t := i32) h2.trail_pos tpos ⋆ (array (t := i32) h2.q_stamp qs ⋆
      (array (t := i32) h2.frame_trail ftrl ⋆ (array (t := i32) h2.heap hp ⋆
      (array (t := i32) h2.pos ps ⋆ (array64 h2.score sc ⋆ R)))))))))))) m) :
    (BacktrackRawMem p0 h1 vals fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) m := by
  have hv := congrArg FullHdrCfg.values hcfg
  have hfl := congrArg FullHdrCfg.flags hcfg
  have hlv := congrArg FullHdrCfg.level hcfg
  have hrs := congrArg FullHdrCfg.reason hcfg
  have htr := congrArg FullHdrCfg.trail hcfg
  have htp := congrArg FullHdrCfg.trail_pos hcfg
  have hqs := congrArg FullHdrCfg.q_stamp hcfg
  have hft := congrArg FullHdrCfg.frame_trail hcfg
  have hhp := congrArg FullHdrCfg.heap hcfg
  have hps := congrArg FullHdrCfg.pos hcfg
  have hsc := congrArg FullHdrCfg.score hcfg
  dsimp only [FullHdr.cfg] at hv hfl hlv hrs htr htp hqs hft hhp hps hsc
  unfold BacktrackRawMem
  dsimp only [FullHdr.At]
  rw [hv, hfl, hlv, hrs, htr, htp, hqs, hft, hhp, hps, hsc]
  exact sep_ac hm

private def btRawStableLoopExpr
    (p0 target_lvl tend q0 pVals pLvl pRsns pTrl pTpos pFl cv : BitVec 64)
    (Jout : Cont [i64, i64, i64]) : Expr Val Cont [] :=
  .group
    (fun Js_1 =>
      Blocks.cons
        (fun (p_19 : Tup Val [i64, i64, i64]) =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 Ty.bool rfl,
                   args := (.var p_19.2.1, .var tend, ()) } fun p_20 =>
          .jnz (.var p_20.1)
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p_19.2.1, .imm 4, ()) } fun p_21 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var pTrl, .var p_21.1, ()) } fun p_22 =>
             .load i32 (.var p_22.1) fun lit =>
             .let_ { sig := [i32, i32], code := .lshr i32,
                     args := (.var lit, .imm 1, ()) } fun v =>
             .group
               (fun _Js =>
                 Blocks.cons
                   (fun (p : Tup Val [i64, i64]) =>
                     .let_ { sig := [i64, i64], code := .add i64,
                             args := (.var p_19.2.1, .imm 1, ()) } fun p_24 =>
                     .jump Js_1.1 (.var p.1, .var p_24.1, .var p.2.1, ()))
                   Blocks.nil)
               fun Js =>
               .group
                 (fun _Js_2 =>
                   Blocks.cons
                     (fun (_ : Tup Val []) =>
                       .group
                         (fun _Js_3 =>
                           Blocks.cons
                             (fun (p : Tup Val [i64]) =>
                               .jump Js.1 (.var p_19.1, .var p.1, ()))
                             Blocks.nil)
                         fun Js_ua =>
                         .let_ { sig := [i32], code := .zext 32 64, args := (.var v.1, ()) }
                           fun p_25 =>
                         .let_ { sig := [i64, i64], code := .cmp .ult i64 Ty.bool rfl,
                                 args := (.var p_25.1, .var cv, ()) } fun p_26 =>
                         .jnz (.var p_26.1)
                           (.let_ { sig := [i32], code := .zext 32 64, args := (.var lit, ()) }
                              fun p_27 =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var pVals, .var p_27.1, ()) } fun p_28 =>
                            .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0, ()) }
                              fun p_29 =>
                            .store (.var p_29.1) (.var p_28.1)
                              (.let_ { sig := [i32, i32], code := .xor i32,
                                       args := (.var lit, .imm 1, ()) } fun p_30 =>
                               .let_ { sig := [i32], code := .zext 32 64,
                                       args := (.var p_30.1, ()) }
                                 fun p_31 =>
                               .let_ { sig := [i64, i64], code := .add i64,
                                       args := (.var pVals, .var p_31.1, ()) } fun p_32 =>
                               .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0, ()) }
                                 fun p_33 =>
                               .store (.var p_33.1) (.var p_32.1)
                                 (.let_ { sig := [i32], code := .zext 32 64,
                                          args := (.var v.1, ()) } fun p_34 =>
                                  .let_ { sig := [i64, i64], code := .mul i64,
                                          args := (.var p_34.1, .imm 4, ()) } fun p_35 =>
                                  .let_ { sig := [i64, i64], code := .add i64,
                                          args := (.var pLvl, .var p_35.1, ()) } fun p_36 =>
                                  .store (t := i32) (.imm 0) (.var p_36.1)
                                    (.let_ { sig := [i32], code := .zext 32 64,
                                             args := (.var v.1, ()) } fun p_37 =>
                                     .let_ { sig := [i64, i64], code := .mul i64,
                                             args := (.var p_37.1, .imm 4, ()) } fun p_38 =>
                                     .let_ { sig := [i64, i64], code := .add i64,
                                             args := (.var pRsns, .var p_38.1, ()) } fun p_39 =>
                                     .store (t := i32) (.imm 4294967295) (.var p_39.1)
                                       (.group
                                         (fun _Js_3 =>
                                           Blocks.cons
                                             (fun (p_40 : Tup Val [i64]) =>
                                               .call (as := [i64, i32]) (bs := [])
                                                 "kissat_push_heap" (.var p0, .var v.1, ())
                                                 fun (_ : Tup Val []) =>
                                                 .jump Js_ua.1 (.var p_40.1, ()))
                                             Blocks.nil)
                                         fun Js_fl =>
                                         .let_ { sig := [i32], code := .zext 32 64,
                                                 args := (.var v.1, ()) } fun p =>
                                         .let_ { sig := [i64, i64], code := .mul i64,
                                                 args := (.var p.1, .imm 4, ()) } fun p =>
                                         .let_ { sig := [i64, i64], code := .add i64,
                                                 args := (.var pFl, .var p.1, ()) } fun p =>
                                         .load i32 (.var p.1) fun ld =>
                                         .let_ { sig := [i32, i32], code := .and i32,
                                                 args := (.var ld, .imm 1, ()) } fun p =>
                                         .let_ { sig := [i32, i32],
                                                 code := .cmp .ne i32 Ty.bool rfl,
                                                 args := (.var p.1, .imm 0, ()) } fun p =>
                                         .jnz (.var p.1)
                                           (.let_ { sig := [i64, i64], code := .add i64,
                                                    args := (.var p_19.2.2.1, .imm 1, ()) }
                                              fun p =>
                                            .jump Js_fl.1 (.var p.1, ()))
                                           (.jump Js_fl.1 (.var p_19.2.2.1, ())))))))
                           (.jump Js_ua.1 (.var p_19.2.2.1, ())))
                     Blocks.nil)
                 fun Js_2 =>
                 .let_ { sig := [i32], code := .zext 32 64, args := (.var v.1, ()) } fun p_24 =>
                 .let_ { sig := [i64, i64], code := .cmp .ult i64 Ty.bool rfl,
                         args := (.var p_24.1, .var cv, ()) } fun p_25 =>
                 .jnz (.var p_25.1)
                   (.let_ { sig := [i32], code := .zext 32 64, args := (.var v.1, ()) } fun p_26 =>
                    .let_ { sig := [i64, i64], code := .mul i64,
                            args := (.var p_26.1, .imm 4, ()) } fun p_27 =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var pLvl, .var p_27.1, ()) } fun p_28 =>
                    .load i32 (.var p_28.1) fun ld =>
                    .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p_29 =>
                    .let_ { sig := [i64, i64], code := .cmp .ule i64 Ty.bool rfl,
                            args := (.var p_29.1, .var target_lvl, ()) } fun p =>
                    .jnz (.var p.1)
                      (.let_ { sig := [i64, i64], code := .mul i64,
                               args := (.var p_19.1, .imm 4, ()) } fun p =>
                       .let_ { sig := [i64, i64], code := .add i64,
                               args := (.var pTrl, .var p.1, ()) } fun p =>
                       .store (.var lit) (.var p.1)
                         (.let_ { sig := [i32], code := .zext 32 64, args := (.var v.1, ()) }
                            fun p =>
                          .let_ { sig := [i64, i64], code := .mul i64,
                                  args := (.var p.1, .imm 4, ()) } fun p =>
                          .let_ { sig := [i64, i64], code := .add i64,
                                  args := (.var pTpos, .var p.1, ()) } fun p =>
                          .let_ { sig := [i64], code := .trunc 64 32, args := (.var p_19.1, ()) }
                            fun p_30 =>
                          .store (.var p_30.1) (.var p.1)
                            (.let_ { sig := [i64, i64], code := .add i64,
                                     args := (.var p_19.1, .imm 1, ()) } fun p =>
                             .jump Js.1 (.var p.1, .var p_19.2.2.1, ()))))
                      (.jump Js_2.1 ()))
                   (.jump Js_2.1 ()))
            (.jump Jout (.var p_19.1, .var p_19.2.1, .var p_19.2.2.1, ())))
        Blocks.nil)
    fun Js => .jump Js.1 (.var q0, .var q0, .imm 0, ())

private theorem btRaw_stable_loop_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec)
    (p0 target_lvl q0 : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) (R : Mem 64 → Prop) (m_q : Mem 64)
    (Jout : Cont [i64, i64, i64])
    (hok : BacktrackRawOk h vals fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl)
    (hstab_ne : h.stable ≠ 0#64)
    (hinv0 : BtRawLoopInv h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl
      h q0 q0 h.q_search_idx h.q_search_stamp vals lvl rsns trl tpos hp ps)
    (hm_q : (BacktrackRawMem p0 h vals fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) m_q)
    (hJout : ∀ (st1 : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl) m_out,
      st1.p.toNat = h.trail_end.toNat →
      let qsi_fin := if h.stable = 0#64 then st1.q_idx else h.q_search_idx
      let qss_fin := if h.stable = 0#64 then st1.q_stamp else h.q_search_stamp
      (BacktrackRawMem p0
        (((h.set_heap_len st1.hcur.heap_len).set_q_search_idx qsi_fin).set_q_search_stamp qss_fin)
        st1.vals fl st1.lvl st1.rsns st1.trl st1.tpos qs ftrl st1.hp st1.ps sc ⋆ R) m_out →
      Jout (st1.q, st1.p, st1.unass_add, ()) m_out) :
    wp Γ Q X (btRawStableLoopExpr p0 target_lvl h.trail_end q0 h.values h.level h.reason h.trail
      h.trail_pos h.flags h.cur_vars Jout) m_q := by
  have hcv_le := hok.cur_vars_le; have hmax_lt := hok.max_vars_lt; have hte_le := hok.trail_end_le
  have hvals_len := hok.vals_len; have hfl_len := hok.fl_len; have hlvl_len := hok.lvl_len
  have hrsns_len := hok.rsns_len; have htrl_len := hok.trl_len; have htpos_len := hok.tpos_len
  have hhp_len := hok.hp_len; have hps_len := hok.ps_len; have hsc_len := hok.sc_len
  have hJoutw : Unit → _ := fun () => hJout; clear hJout
  unfold btRawStableLoopExpr
  refine wp_while_state
    (fun st : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl =>
      (st.q, st.p, st.unass_add, ()))
    (fun st => h.trail_end.toNat - st.p.toNat)
    (fun st mw =>
      (BacktrackRawMem p0 st.hcur st.vals fl st.lvl st.rsns st.trl st.tpos
        qs ftrl st.hp st.ps sc ⋆ R) mw)
    ?_ ?_
  · intro Jw hJw
    dsimp only [wp]
    exact hJw ⟨h, q0, q0, 0#64, h.q_search_idx, h.q_search_stamp,
      vals, lvl, rsns, trl, tpos, hp, ps, hinv0⟩ m_q hm_q
  · rintro Jw st1 mw1 hmw1 hstep
    rw [Blocks.get_here]; dsimp only
    have hcfg_s : st1.hcur.cfg = h.cfg := by
      obtain ⟨hl, hhl⟩ := st1.inv.hcur_eq; rw [hhl]; exact FullHdr.cfg_set_heap_len h hl
    have hmw1' := btRawMem_split hcfg_s hmw1
    clear hmw1
    have hst_vals : 2 * h.cur_vars.toNat ≤ st1.vals.length := by
      rw [st1.inv.vals_len]; exact hvals_len
    have hst_lvl : h.cur_vars.toNat ≤ st1.lvl.length := by
      rw [st1.inv.lvl_len]; exact hlvl_len
    have hst_rsns : h.cur_vars.toNat ≤ st1.rsns.length := by
      rw [st1.inv.rsns_len]; exact hrsns_len
    have hst_trl : h.cur_vars.toNat ≤ st1.trl.length := by
      rw [st1.inv.trl_len]; exact htrl_len
    have hst_tpos : h.cur_vars.toNat ≤ st1.tpos.length := by
      rw [st1.inv.tpos_len]; exact htpos_len
    have hst_hp : h.cur_vars.toNat ≤ st1.hp.length := by
      rw [st1.inv.hp_len]; exact hhp_len
    have hst_ps : h.cur_vars.toNat ≤ st1.ps.length := by
      rw [st1.inv.ps_len]; exact hps_len
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : st1.p.toNat < h.trail_end.toNat := hc
          have hp_trl : st1.p.toNat < st1.trl.length := by omega
          have hp4 : (st1.p * 4#64).toNat / 4 = st1.p.toNat := bv64_mul4_div4 (by omega)
          have hdec : h.trail_end.toNat - (st1.p + 1#64).toNat <
              h.trail_end.toNat - st1.p.toNat := by
            rw [bv64_add1_toNat (by omega)]; omega
          refine wp_join_group (ts := [i64, i64]) (fun res m_lp =>
            ∃ st2 : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl,
              st2.p = st1.p + 1#64 ∧ res = (st2.q, st2.unass_add, ()) ∧
              (BacktrackRawMem p0 st2.hcur st2.vals fl st2.lvl st2.rsns st2.trl
                st2.tpos qs ftrl st2.hp st2.ps sc ⋆ R) m_lp) ?_ ?_
          · rintro _ ⟨q2, ua2, ⟨⟩⟩ m_lp ⟨st2, hp2, hres, hm_lp⟩
            simp only [Prod.mk.injEq, and_true] at hres
            rcases hres with ⟨rfl, rfl⟩
            rw [Blocks.get_here]
            have hcfg_2 : st2.hcur.cfg = h.cfg := by
              obtain ⟨hl2, hhl2⟩ := st2.inv.hcur_eq
              rw [hhl2]; exact FullHdr.cfg_set_heap_len h hl2
            have hm_lp' := btRawMem_split hcfg_2 hm_lp
            clear hm_lp
            sym =>
              fsteps_nogrp
              · ftactic =>
                  change Jw (st2.q, st1.p + 1#64, st2.unass_add, ()) m_lp
                  rw [← hp2]
                  exact hstep st2 _ (by rw [hp2]; exact hdec) (btRawMem_repack hcfg_2 hm_lp')
          · intro Js hJs
            have hq_trl : st1.q.toNat < st1.trl.length := by have := st1.inv.qp; omega
            refine wp_join_group (ts := []) (fun _ m_el =>
              (st1.trl[st1.p.toNat].toNat / 2 < h.cur_vars.toNat →
                target_lvl.toNat <
                  (st1.lvl[st1.trl[st1.p.toNat].toNat / 2]?.getD 0#32).toNat) ∧
              (BacktrackRawMem p0 st1.hcur st1.vals fl st1.lvl st1.rsns
                st1.trl st1.tpos qs ftrl st1.hp st1.ps sc ⋆ R) m_el) ?_ ?_
            · rintro _ ⟨⟩ m_el ⟨hnotkeep, hm_el⟩
              rw [Blocks.get_here]; dsimp only
              have hm_el' := btRawMem_split hcfg_s hm_el
              clear hm_el
              refine wp_join_group (ts := [i64]) (fun res m_u =>
                ∃ st2 : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl,
                  st2.p = st1.p + 1#64 ∧ st2.q = st1.q ∧ res = (st2.unass_add, ()) ∧
                  (BacktrackRawMem p0 st2.hcur st2.vals fl st2.lvl st2.rsns st2.trl
                    st2.tpos qs ftrl st2.hp st2.ps sc ⋆ R) m_u) ?_ ?_
              · rintro _ ⟨ua2, ⟨⟩⟩ m_u ⟨st2, hp2, hq2, hres, hm_u⟩
                simp only [Prod.mk.injEq, and_true] at hres
                subst hres
                rw [Blocks.get_here]
                exact hJs (st1.q, st2.unass_add, ()) m_u ⟨st2, hp2, by rw [hq2], hm_u⟩
              · intro Js_ua hJs_ua
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hv_lt_nat : st1.trl[st1.p.toNat].toNat / 2 <
                          h.cur_vars.toNat := by grind
                      have hgt_lvl := hnotkeep hv_lt_nat
                      let lit0 := st1.trl[st1.p.toNat]
                      let v32 : BitVec 32 := lit0 >>> (1 : BitVec 32)
                      have hdiv_nat : v32.toNat = lit0.toNat / 2 := bv32_lshr1_toNat lit0
                      have hxor_nat : (lit0 ^^^ 1#32).toNat = lit0.toNat ^^^ 1 :=
                        bv32_xor1_toNat lit0
                      have hlit_lt : lit0.toNat < 2 * h.cur_vars.toNat := by
                        dsimp only [lit0]; omega
                      have hxor_lt : (lit0 ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
                        rw [hxor_nat]; exact nat_xor1_lt hlit_lt
                      have htrl_idx : st1.trl[(st1.p * 4#64).toNat / 4] = lit0 := by
                        dsimp only [lit0]; congr 1
                      have hv4_lt : (v32.setWidth 64 * 4#64).toNat / 4 <
                          h.cur_vars.toNat := by
                        rw [bv64_mul4_div4 (by grind), Common.bv32_setWidth64_toNat, hdiv_nat]
                        exact hv_lt_nat
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i _ pk_v1 pk_hv1 _ _ _ pk_v2 pk_hv2
                              _ _ _ pk_l pk_hl _ _ _ pk_r pk_hr _ hm_un
                            let vals' := (st1.vals.set lit0.toNat 0#8).set (lit0.toNat ^^^ 1) 0#8
                            let lvl' := st1.lvl.set (lit0.toNat / 2) 0#32
                            let rsns' := st1.rsns.set (lit0.toNat / 2) 0xFFFFFFFF#32
                            rw [pk_hv2, pk_hv1, pk_hl, pk_hr, htrl_idx] at hm_un
                            change (Eq (st1.hcur.toBytes.At p0) ⋆ (array (t := i8) h.values
                              ((st1.vals.set lit0.toNat 0#8).set (lit0 ^^^ 1#32).toNat 0#8) ⋆
                              (array (t := i32) h.flags fl ⋆ (array (t := i32) h.level
                              (st1.lvl.set v32.toNat 0#32) ⋆ (array (t := i32) h.reason
                              (st1.rsns.set v32.toNat 0xFFFFFFFF#32) ⋆ _))))) _ at hm_un
                            rw [hdiv_nat, hxor_nat] at hm_un
                            rw [htrl_idx]
                            refine wp_join_group (ts := [i64]) (fun res m_fl =>
                              ∃ uadd' : BitVec 64, res = (uadd', ()) ∧
                                (BacktrackRawMem p0 st1.hcur vals' fl lvl' rsns' st1.trl st1.tpos qs
                                  ftrl st1.hp st1.ps sc ⋆ R) m_fl) ?_ ?_
                            · rintro _ ⟨uadd', ⟨⟩⟩ m_fl ⟨ua', hres_fl, hm_fl⟩
                              simp only [Prod.mk.injEq, and_true] at hres_fl
                              subst hres_fl
                              rw [Blocks.get_here]; dsimp only
                              have hcv_eq : st1.hcur.cur_vars = h.cur_vars := by
                                obtain ⟨hl, hhl⟩ := st1.inv.hcur_eq; rw [hhl]; cases h; rfl
                              refine LeanQbe.T.wp_call_of_spec _ _
                                (hPush (p0, v32, ()) _ _ _
                                  ⟨st1.hcur, st1.hp, st1.ps, sc,
                                   (btRawFixedHeap st1.hcur vals' fl lvl' rsns' st1.trl st1.tpos qs
                                     ftrl ⋆ R),
                                   ⟨by rw [hcv_eq]
                                       exact Nat.lt_of_le_of_lt hcv_le
                                         (Nat.lt_trans hmax_lt (by decide)),
                                    by rw [hcv_eq]; exact hst_hp,
                                    by rw [hcv_eq]; exact hst_ps,
                                    by rw [hcv_eq]; exact hsc_len⟩,
                                   by rw [← btRawMem_eq_heap]; exact hm_fl,
                                   fun hl' hp1 ps1 m' lhp1 lps1 hm' => ?_⟩)
                              have hcur1_eq :
                                  ∃ hl1, st1.hcur.set_heap_len hl' = h.set_heap_len hl1 := by
                                obtain ⟨hl, hhl⟩ := st1.inv.hcur_eq
                                exact ⟨hl', by rw [hhl, FullHdr.set_heap_len_idem]⟩
                              have hm'' : (BacktrackRawMem p0 (st1.hcur.set_heap_len hl') vals'
                                  fl lvl' rsns' st1.trl st1.tpos qs ftrl hp1 ps1 sc ⋆ R) m' := by
                                rw [btRawMem_eq_heap,
                                  btRawFixedHeap_congr (FullHdr.cfg_set_heap_len st1.hcur hl')]
                                exact hm'
                              have hinv_u := btRaw_inv_unassign hok st1.inv hp_lt
                                (by rwa [list_getD_eq_getElem hp_trl])
                                (by rw [list_getD_eq_getElem hp_trl]; exact hgt_lvl)
                                hcur1_eq (fun _ => st1.inv.stable_unch hstab_ne)
                                (fun hb => absurd hb hstab_ne) lhp1 lps1
                              rw [list_getD_eq_getElem hp_trl] at hinv_u
                              exact hJs_ua (uadd', ()) m'
                                ⟨⟨st1.hcur.set_heap_len hl', st1.p + 1#64, st1.q, uadd',
                                  st1.q_idx, st1.q_stamp, vals', lvl', rsns', st1.trl, st1.tpos,
                                  hp1, ps1, hinv_u⟩, rfl, rfl, rfl, hm''⟩
                            · intro Js_fl hJs_fl
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact ⟨st1.unass_add + 1#64, rfl,
                                      btRawMem_repack hcfg_s hm_un⟩
                                · ftactic =>
                                    exact ⟨st1.unass_add, rfl,
                                      btRawMem_repack hcfg_s hm_un⟩
                  · ftactic =>
                      have hoob : h.cur_vars.toNat ≤
                          (st1.trl[st1.p.toNat]?.getD 0#32).toNat / 2 := by grind
                      have hinv_o := btRaw_inv_oob hok st1.inv hp_lt hoob
                      exact ⟨⟨st1.hcur, st1.p + 1#64, st1.q, st1.unass_add,
                        st1.q_idx, st1.q_stamp, st1.vals, st1.lvl, st1.rsns,
                        st1.trl, st1.tpos, st1.hp, st1.ps, hinv_o⟩,
                        rfl, rfl, rfl, btRawMem_repack hcfg_s hm_el'⟩
            · intro Js_1 hJs_1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hv_cmp _ pk_trl pk_htrl _ _ _ pk_tp pk_htp _ hm_kp
                    have hv_lt : (st1.trl[st1.p.toNat]?.getD 0#32).toNat / 2 <
                        h.cur_vars.toNat := by grind
                    have hle_lvl :
                        (st1.lvl[(st1.trl[st1.p.toNat]?.getD 0#32).toNat / 2]?.getD
                          0#32).toNat ≤ target_lvl.toNat := by grind
                    have hinv_k := btRaw_inv_keep hok st1.inv hp_lt hv_lt hle_lvl
                    have htrl_idx : st1.trl[(st1.p * 4#64).toNat / 4] =
                        st1.trl[st1.p.toNat] := by congr 1
                    rw [pk_htp, pk_htrl, htrl_idx,
                      show (st1.trl[st1.p.toNat] >>> (1 : Nat)).toNat =
                        st1.trl[st1.p.toNat].toNat / 2 by
                        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow],
                      bv32_trunc64_eq_ofNat,
                      bv64_mul4_div4 (by have := st1.inv.qp; omega)] at hm_kp
                    rw [list_getD_eq_getElem hp_trl] at hinv_k
                    exact ⟨⟨st1.hcur, st1.p + 1#64, st1.q + 1#64, st1.unass_add,
                      st1.q_idx, st1.q_stamp, st1.vals, st1.lvl, st1.rsns, _, _,
                      st1.hp, st1.ps, hinv_k⟩, rfl, rfl, btRawMem_repack hcfg_s hm_kp⟩
                · ftactic =>
                    have hgt_lvl : st1.trl[st1.p.toNat].toNat / 2 < h.cur_vars.toNat →
                        target_lvl.toNat <
                          (st1.lvl[st1.trl[st1.p.toNat].toNat / 2]?.getD 0#32).toNat := by
                      grind
                    exact ⟨hgt_lvl, btRawMem_repack hcfg_s hmw1'⟩
                · ftactic =>
                    have hnoob : st1.trl[st1.p.toNat].toNat / 2 < h.cur_vars.toNat →
                        target_lvl.toNat <
                          (st1.lvl[st1.trl[st1.p.toNat].toNat / 2]?.getD 0#32).toNat := by
                      grind
                    exact ⟨hnoob, btRawMem_repack hcfg_s hmw1'⟩
      · ftactic =>
          have hp_eq : st1.p.toNat = h.trail_end.toNat := by have := st1.inv.p_le; omega
          obtain ⟨hl, hhl⟩ := st1.inv.hcur_eq
          have hhdr_eq :
              (((h.set_heap_len st1.hcur.heap_len).set_q_search_idx
                (if h.stable = 0#64 then st1.q_idx else h.q_search_idx)).set_q_search_stamp
                (if h.stable = 0#64 then st1.q_stamp else h.q_search_stamp)) = st1.hcur := by
            simp only [hstab_ne, ↓reduceIte, hdr_bt_hl_qsi_self, hhl, hl_set_hl]
          refine hJoutw () st1 mw1 hp_eq ?_
          rw [hhdr_eq]
          exact btRawMem_repack hcfg_s hmw1'

private def btRawFocusedLoopExpr
    (p0 target_lvl tend q0 pVals pLvl pRsns pTrl pTpos pQs pFl cv qs0 qi0 : BitVec 64)
    (Jout : Cont [i64, i64, i64]) : Expr Val Cont [] :=
  .group
    (fun Js_1 =>
      Blocks.cons
        (fun (p_22 : Tup Val [i64, i64, i64, i64, i64]) =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 Ty.bool rfl,
                   args := (.var p_22.2.1, .var tend, ()) } fun p_23 =>
          .jnz (.var p_23.1)
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p_22.2.1, .imm 4, ()) } fun p_24 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var pTrl, .var p_24.1, ()) } fun p_25 =>
             .load i32 (.var p_25.1) fun lit =>
             .let_ { sig := [i32, i32], code := .lshr i32,
                     args := (.var lit, .imm 1, ()) } fun v =>
             .group
               (fun _Js =>
                 Blocks.cons
                   (fun (p : Tup Val [i64, i64, i64, i64]) =>
                     .let_ { sig := [i64, i64], code := .add i64,
                             args := (.var p_22.2.1, .imm 1, ()) } fun p_27 =>
                     .jump Js_1.1 (.var p.1, .var p_27.1, .var p.2.1, .var p.2.2.1,
                       .var p.2.2.2.1, ()))
                   Blocks.nil)
               fun Js =>
               .group
                 (fun _Js_2 =>
                   Blocks.cons
                     (fun (_ : Tup Val []) =>
                       .group
                         (fun _Js_3 =>
                           Blocks.cons
                             (fun (p : Tup Val [i64, i64, i64]) =>
                               .jump Js.1 (.var p_22.1, .var p.1, .var p.2.1, .var p.2.2.1, ()))
                             Blocks.nil)
                         fun Js_ua =>
                         .let_ { sig := [i32], code := .zext 32 64, args := (.var v.1, ()) }
                           fun p =>
                         .let_ { sig := [i64, i64], code := .cmp .ult i64 Ty.bool rfl,
                                 args := (.var p.1, .var cv, ()) } fun p =>
                         .jnz (.var p.1)
                           (.let_ { sig := [i32], code := .zext 32 64, args := (.var lit, ()) }
                              fun p =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var pVals, .var p.1, ()) } fun p =>
                            .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0, ()) }
                              fun p_27 =>
                            .store (.var p_27.1) (.var p.1)
                              (.let_ { sig := [i32, i32], code := .xor i32,
                                       args := (.var lit, .imm 1, ()) } fun p =>
                               .let_ { sig := [i32], code := .zext 32 64, args := (.var p.1, ()) }
                                 fun p =>
                               .let_ { sig := [i64, i64], code := .add i64,
                                       args := (.var pVals, .var p.1, ()) } fun p =>
                               .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0, ()) }
                                 fun p_28 =>
                               .store (.var p_28.1) (.var p.1)
                                 (.let_ { sig := [i32], code := .zext 32 64,
                                          args := (.var v.1, ()) } fun p =>
                                  .let_ { sig := [i64, i64], code := .mul i64,
                                          args := (.var p.1, .imm 4, ()) } fun p =>
                                  .let_ { sig := [i64, i64], code := .add i64,
                                          args := (.var pLvl, .var p.1, ()) } fun p =>
                                  .store (t := i32) (.imm 0) (.var p.1)
                                    (.let_ { sig := [i32], code := .zext 32 64,
                                             args := (.var v.1, ()) } fun p =>
                                     .let_ { sig := [i64, i64], code := .mul i64,
                                             args := (.var p.1, .imm 4, ()) } fun p =>
                                     .let_ { sig := [i64, i64], code := .add i64,
                                             args := (.var pRsns, .var p.1, ()) } fun p =>
                                     .store (t := i32) (.imm 4294967295) (.var p.1)
                                       (.group
                                         (fun _Js_3 =>
                                           Blocks.cons
                                             (fun (p : Tup Val [i64]) =>
                                               .let_ { sig := [i32], code := .zext 32 64,
                                                       args := (.var v.1, ()) } fun p_29 =>
                                               .let_ { sig := [i64, i64], code := .mul i64,
                                                       args := (.var p_29.1, .imm 4, ()) }
                                                 fun p_30 =>
                                               .let_ { sig := [i64, i64], code := .add i64,
                                                       args := (.var pQs, .var p_30.1, ()) }
                                                 fun p_31 =>
                                               .load i32 (.var p_31.1) fun ld =>
                                               .let_ { sig := [i32], code := .zext 32 64,
                                                       args := (.var ld, ()) } fun p_32 =>
                                               .group
                                                 (fun _Js_4 =>
                                                   Blocks.cons
                                                     (fun (p_33 : Tup Val [i64, i64]) =>
                                                       .jump Js_ua.1
                                                         (.var p.1, .var p_33.1, .var p_33.2.1, ()))
                                                     Blocks.nil)
                                                 fun Js_qs =>
                                                 .let_ { sig := [i64, i64],
                                                         code := .cmp .ugt i64 Ty.bool rfl,
                                                         args := (.var p_32.1,
                                                           .var p_22.2.2.2.1, ()) } fun p =>
                                                 .jnz (.var p.1)
                                                   (.let_ { sig := [i32], code := .zext 32 64,
                                                            args := (.var v.1, ()) } fun p =>
                                                    .jump Js_qs.1 (.var p_32.1, .var p.1, ()))
                                                   (.jump Js_qs.1
                                                     (.var p_22.2.2.2.1, .var p_22.2.2.2.2.1, ())))
                                             Blocks.nil)
                                         fun Js_fl =>
                                         .let_ { sig := [i32], code := .zext 32 64,
                                                 args := (.var v.1, ()) } fun p =>
                                         .let_ { sig := [i64, i64], code := .mul i64,
                                                 args := (.var p.1, .imm 4, ()) } fun p =>
                                         .let_ { sig := [i64, i64], code := .add i64,
                                                 args := (.var pFl, .var p.1, ()) } fun p =>
                                         .load i32 (.var p.1) fun ld =>
                                         .let_ { sig := [i32, i32], code := .and i32,
                                                 args := (.var ld, .imm 1, ()) } fun p =>
                                         .let_ { sig := [i32, i32],
                                                 code := .cmp .ne i32 Ty.bool rfl,
                                                 args := (.var p.1, .imm 0, ()) } fun p =>
                                         .jnz (.var p.1)
                                           (.let_ { sig := [i64, i64], code := .add i64,
                                                    args := (.var p_22.2.2.1, .imm 1, ()) }
                                              fun p =>
                                            .jump Js_fl.1 (.var p.1, ()))
                                           (.jump Js_fl.1 (.var p_22.2.2.1, ())))))))
                           (.jump Js_ua.1
                             (.var p_22.2.2.1, .var p_22.2.2.2.1, .var p_22.2.2.2.2.1, ())))
                     Blocks.nil)
                 fun Js_2 =>
                 .let_ { sig := [i32], code := .zext 32 64, args := (.var v.1, ()) } fun p_27 =>
                 .let_ { sig := [i64, i64], code := .cmp .ult i64 Ty.bool rfl,
                         args := (.var p_27.1, .var cv, ()) } fun p_28 =>
                 .jnz (.var p_28.1)
                   (.let_ { sig := [i32], code := .zext 32 64, args := (.var v.1, ()) } fun p_29 =>
                    .let_ { sig := [i64, i64], code := .mul i64,
                            args := (.var p_29.1, .imm 4, ()) } fun p_30 =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var pLvl, .var p_30.1, ()) } fun p_31 =>
                    .load i32 (.var p_31.1) fun ld =>
                    .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p_32 =>
                    .let_ { sig := [i64, i64], code := .cmp .ule i64 Ty.bool rfl,
                            args := (.var p_32.1, .var target_lvl, ()) } fun p =>
                    .jnz (.var p.1)
                      (.let_ { sig := [i64, i64], code := .mul i64,
                               args := (.var p_22.1, .imm 4, ()) } fun p =>
                       .let_ { sig := [i64, i64], code := .add i64,
                               args := (.var pTrl, .var p.1, ()) } fun p =>
                       .store (.var lit) (.var p.1)
                         (.let_ { sig := [i32], code := .zext 32 64, args := (.var v.1, ()) }
                            fun p =>
                          .let_ { sig := [i64, i64], code := .mul i64,
                                  args := (.var p.1, .imm 4, ()) } fun p =>
                          .let_ { sig := [i64, i64], code := .add i64,
                                  args := (.var pTpos, .var p.1, ()) } fun p =>
                          .let_ { sig := [i64], code := .trunc 64 32, args := (.var p_22.1, ()) }
                            fun p_33 =>
                          .store (.var p_33.1) (.var p.1)
                            (.let_ { sig := [i64, i64], code := .add i64,
                                     args := (.var p_22.1, .imm 1, ()) } fun p =>
                             .jump Js.1 (.var p.1, .var p_22.2.2.1, .var p_22.2.2.2.1,
                               .var p_22.2.2.2.2.1, ()))))
                      (.jump Js_2.1 ()))
                   (.jump Js_2.1 ()))
            (.let_ { sig := [i64, i64], code := .add i64,
                     args := (.var p0, .imm 624, ()) } fun p_24 =>
             .store (.var p_22.2.2.2.2.1) (.var p_24.1)
               (.let_ { sig := [i64, i64], code := .add i64,
                        args := (.var p0, .imm 632, ()) } fun p =>
                .store (.var p_22.2.2.2.1) (.var p.1)
                  (.jump Jout (.var p_22.1, .var p_22.2.1, .var p_22.2.2.1, ())))))
        Blocks.nil)
    fun Js => .jump Js.1 (.var q0, .var q0, .imm 0, .var qs0, .var qi0, ())

private theorem btRaw_focused_loop_wp (Γ : Env) (Q : Post []) (X : XPost)
    (p0 target_lvl q0 : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) (R : Mem 64 → Prop) (m_q : Mem 64)
    (Jout : Cont [i64, i64, i64])
    (hok : BacktrackRawOk h vals fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl)
    (hstab0 : h.stable = 0#64)
    (hinv0 : BtRawLoopInv h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl
      h q0 q0 h.q_search_idx h.q_search_stamp vals lvl rsns trl tpos hp ps)
    (hm_q : (BacktrackRawMem p0 h vals fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) m_q)
    (hJout : ∀ (st1 : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl) m_out,
      st1.p.toNat = h.trail_end.toNat →
      let qsi_fin := if h.stable = 0#64 then st1.q_idx else h.q_search_idx
      let qss_fin := if h.stable = 0#64 then st1.q_stamp else h.q_search_stamp
      (BacktrackRawMem p0
        (((h.set_heap_len st1.hcur.heap_len).set_q_search_idx qsi_fin).set_q_search_stamp qss_fin)
        st1.vals fl st1.lvl st1.rsns st1.trl st1.tpos qs ftrl st1.hp st1.ps sc ⋆ R) m_out →
      Jout (st1.q, st1.p, st1.unass_add, ()) m_out) :
    wp Γ Q X (btRawFocusedLoopExpr p0 target_lvl h.trail_end q0 h.values h.level h.reason h.trail
      h.trail_pos h.q_stamp h.flags h.cur_vars h.q_search_stamp h.q_search_idx Jout) m_q := by
  have hcv_le := hok.cur_vars_le; have hmax_lt := hok.max_vars_lt; have hte_le := hok.trail_end_le
  have hvals_len := hok.vals_len; have hfl_len := hok.fl_len; have hlvl_len := hok.lvl_len
  have hrsns_len := hok.rsns_len; have htrl_len := hok.trl_len; have htpos_len := hok.tpos_len
  have hqs_len := hok.qs_len
  have hJoutw : Unit → _ := fun () => hJout; clear hJout
  unfold btRawFocusedLoopExpr
  refine wp_while_state
    (fun st : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl =>
      (st.q, st.p, st.unass_add, st.q_stamp, st.q_idx, ()))
    (fun st => h.trail_end.toNat - st.p.toNat)
    (fun st mw =>
      st.hcur = h ∧
      (BacktrackRawMem p0 h st.vals fl st.lvl st.rsns st.trl st.tpos
        qs ftrl st.hp st.ps sc ⋆ R) mw)
    ?_ ?_
  · intro Jw hJw
    dsimp only [wp]
    exact hJw ⟨h, q0, q0, 0#64, h.q_search_idx, h.q_search_stamp,
      vals, lvl, rsns, trl, tpos, hp, ps, hinv0⟩ m_q ⟨rfl, hm_q⟩
  · rintro Jw st1 mw1 ⟨hhcur1, hmw1⟩ hstep
    rw [Blocks.get_here]; dsimp only
    have hmw1' := btRawMem_split rfl hmw1
    clear hmw1
    have hst_vals : 2 * h.cur_vars.toNat ≤ st1.vals.length := by
      rw [st1.inv.vals_len]; exact hvals_len
    have hst_lvl : h.cur_vars.toNat ≤ st1.lvl.length := by
      rw [st1.inv.lvl_len]; exact hlvl_len
    have hst_rsns : h.cur_vars.toNat ≤ st1.rsns.length := by
      rw [st1.inv.rsns_len]; exact hrsns_len
    have hst_trl : h.cur_vars.toNat ≤ st1.trl.length := by
      rw [st1.inv.trl_len]; exact htrl_len
    have hst_tpos : h.cur_vars.toNat ≤ st1.tpos.length := by
      rw [st1.inv.tpos_len]; exact htpos_len
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : st1.p.toNat < h.trail_end.toNat := hc
          have hp_trl : st1.p.toNat < st1.trl.length := by omega
          have hp4 : (st1.p * 4#64).toNat / 4 = st1.p.toNat := bv64_mul4_div4 (by omega)
          have hdec : h.trail_end.toNat - (st1.p + 1#64).toNat <
              h.trail_end.toNat - st1.p.toNat := by
            rw [bv64_add1_toNat (by omega)]; omega
          refine wp_join_group (ts := [i64, i64, i64, i64]) (fun res m_lp =>
            ∃ st2 : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl,
              st2.p = st1.p + 1#64 ∧ st2.hcur = h ∧
              res = (st2.q, st2.unass_add, st2.q_stamp, st2.q_idx, ()) ∧
              (BacktrackRawMem p0 h st2.vals fl st2.lvl st2.rsns st2.trl
                st2.tpos qs ftrl st2.hp st2.ps sc ⋆ R) m_lp) ?_ ?_
          · rintro _ ⟨q2, ua2, qs2, qi2, ⟨⟩⟩ m_lp ⟨st2, hp2, hhc2, hres, hm_lp⟩
            simp only [Prod.mk.injEq, and_true] at hres
            rcases hres with ⟨rfl, rfl, rfl, rfl⟩
            rw [Blocks.get_here]
            have hm_lp' := btRawMem_split rfl hm_lp
            clear hm_lp
            sym =>
              fsteps_nogrp
              · ftactic =>
                  change Jw (st2.q, st1.p + 1#64, st2.unass_add, st2.q_stamp, st2.q_idx, ()) m_lp
                  rw [← hp2]
                  exact hstep st2 _ (by rw [hp2]; exact hdec) ⟨hhc2, btRawMem_repack rfl hm_lp'⟩
          · intro Js hJs
            have hq_trl : st1.q.toNat < st1.trl.length := by have := st1.inv.qp; omega
            refine wp_join_group (ts := []) (fun _ m_el =>
              (st1.trl[st1.p.toNat].toNat / 2 < h.cur_vars.toNat →
                target_lvl.toNat <
                  (st1.lvl[st1.trl[st1.p.toNat].toNat / 2]?.getD 0#32).toNat) ∧
              (BacktrackRawMem p0 h st1.vals fl st1.lvl st1.rsns
                st1.trl st1.tpos qs ftrl st1.hp st1.ps sc ⋆ R) m_el) ?_ ?_
            · rintro _ ⟨⟩ m_el ⟨hnotkeep, hm_el⟩
              rw [Blocks.get_here]; dsimp only
              have hm_el' := btRawMem_split rfl hm_el
              clear hm_el
              refine wp_join_group (ts := [i64, i64, i64]) (fun res m_u =>
                ∃ st2 : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl,
                  st2.p = st1.p + 1#64 ∧ st2.q = st1.q ∧ st2.hcur = h ∧
                  res = (st2.unass_add, st2.q_stamp, st2.q_idx, ()) ∧
                  (BacktrackRawMem p0 h st2.vals fl st2.lvl st2.rsns st2.trl
                    st2.tpos qs ftrl st2.hp st2.ps sc ⋆ R) m_u) ?_ ?_
              · rintro _ ⟨ua2, qs2, qi2, ⟨⟩⟩ m_u ⟨st2, hp2, hq2, hhc2, hres, hm_u⟩
                simp only [Prod.mk.injEq, and_true] at hres
                rcases hres with ⟨rfl, rfl, rfl⟩
                rw [Blocks.get_here]
                exact hJs (st1.q, st2.unass_add, st2.q_stamp, st2.q_idx, ()) m_u
                  ⟨st2, hp2, hhc2, by rw [hq2], hm_u⟩
              · intro Js_ua hJs_ua
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hv_lt_nat : st1.trl[st1.p.toNat].toNat / 2 <
                          h.cur_vars.toNat := by grind
                      have hgt_lvl := hnotkeep hv_lt_nat
                      let lit0 := st1.trl[st1.p.toNat]
                      let v32 : BitVec 32 := lit0 >>> (1 : BitVec 32)
                      have hdiv_nat : v32.toNat = lit0.toNat / 2 := bv32_lshr1_toNat lit0
                      have hxor_nat : (lit0 ^^^ 1#32).toNat = lit0.toNat ^^^ 1 :=
                        bv32_xor1_toNat lit0
                      have hlit_lt : lit0.toNat < 2 * h.cur_vars.toNat := by
                        dsimp only [lit0]; omega
                      have hxor_lt : (lit0 ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
                        rw [hxor_nat]; exact nat_xor1_lt hlit_lt
                      have htrl_idx : st1.trl[(st1.p * 4#64).toNat / 4] = lit0 := by
                        dsimp only [lit0]; congr 1
                      have hv4_lt : (v32.setWidth 64 * 4#64).toNat / 4 <
                          h.cur_vars.toNat := by
                        rw [bv64_mul4_div4 (by grind), Common.bv32_setWidth64_toNat, hdiv_nat]
                        exact hv_lt_nat
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i _ pk_v1 pk_hv1 _ _ _ pk_v2 pk_hv2
                              _ _ _ pk_l pk_hl _ _ _ pk_r pk_hr _ hm_un
                            let vals' := (st1.vals.set lit0.toNat 0#8).set (lit0.toNat ^^^ 1) 0#8
                            let lvl' := st1.lvl.set (lit0.toNat / 2) 0#32
                            let rsns' := st1.rsns.set (lit0.toNat / 2) 0xFFFFFFFF#32
                            rw [pk_hv2, pk_hv1, pk_hl, pk_hr, htrl_idx] at hm_un
                            change (Eq (h.toBytes.At p0) ⋆ (array (t := i8) h.values
                              ((st1.vals.set lit0.toNat 0#8).set (lit0 ^^^ 1#32).toNat 0#8) ⋆
                              (array (t := i32) h.flags fl ⋆ (array (t := i32) h.level
                              (st1.lvl.set v32.toNat 0#32) ⋆ (array (t := i32) h.reason
                              (st1.rsns.set v32.toNat 0xFFFFFFFF#32) ⋆ _))))) _ at hm_un
                            rw [hdiv_nat, hxor_nat] at hm_un
                            rw [htrl_idx]
                            refine wp_join_group (ts := [i64]) (fun res m_fl =>
                              ∃ uadd' : BitVec 64, res = (uadd', ()) ∧
                                (Eq (h.toBytes.At p0) ⋆ (array (t := i8) h.values vals' ⋆
                                  (array (t := i32) h.flags fl ⋆ (array (t := i32) h.level lvl' ⋆
                                  (array (t := i32) h.reason rsns' ⋆
                                  (array (t := i32) h.trail st1.trl ⋆
                                  (array (t := i32) h.trail_pos st1.tpos ⋆
                                  (array (t := i32) h.q_stamp qs ⋆
                                  (array (t := i32) h.frame_trail ftrl ⋆
                                  (array (t := i32) h.heap st1.hp ⋆
                                  (array (t := i32) h.pos st1.ps ⋆
                                  (array64 h.score sc ⋆ R)))))))))))) m_fl) ?_ ?_
                            · rintro _ ⟨uadd', ⟨⟩⟩ m_fl ⟨ua', hres_fl, hm_fl⟩
                              simp only [Prod.mk.injEq, and_true] at hres_fl
                              subst hres_fl
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine wp_join_group (ts := [i64, i64]) (fun res m_qs =>
                                      ∃ qs1 qi1 : BitVec 64, res = (qs1, qi1, ()) ∧
                                        (BacktrackRawMem p0 h vals' fl lvl' rsns' st1.trl st1.tpos
                                          qs ftrl st1.hp st1.ps sc ⋆ R) m_qs) ?_ ?_
                                    · rintro _ ⟨qs1, qi1, ⟨⟩⟩ m_qs ⟨qs1', qi1', hres_qs, hm_qs⟩
                                      simp only [Prod.mk.injEq, and_true] at hres_qs
                                      rcases hres_qs with ⟨rfl, rfl⟩
                                      rw [Blocks.get_here]
                                      have hinv_u : BtRawLoopInv h vals lvl rsns trl tpos ftrl hp
                                          ps q0.toNat target_lvl h (st1.p + 1#64) st1.q qi1 qs1
                                          ((st1.vals.set (st1.trl[st1.p.toNat]?.getD 0#32).toNat
                                            0#8).set ((st1.trl[st1.p.toNat]?.getD 0#32).toNat ^^^
                                            1) 0#8)
                                          (st1.lvl.set ((st1.trl[st1.p.toNat]?.getD 0#32).toNat /
                                            2) 0#32)
                                          (st1.rsns.set ((st1.trl[st1.p.toNat]?.getD 0#32).toNat /
                                            2) 0xFFFFFFFF#32)
                                          st1.trl st1.tpos st1.hp st1.ps :=
                                        btRaw_inv_unassign hok st1.inv hp_lt
                                          (by rwa [list_getD_eq_getElem hp_trl])
                                          (by rw [list_getD_eq_getElem hp_trl]; exact hgt_lvl)
                                          ⟨h.heap_len, (hdr_set_hl_self h).symm⟩
                                          (fun hne => absurd hstab0 hne)
                                          (fun _ => rfl) rfl rfl
                                      rw [list_getD_eq_getElem hp_trl] at hinv_u
                                      exact hJs_ua (uadd', qs1, qi1, ()) _
                                        ⟨⟨h, st1.p + 1#64, st1.q, uadd', qi1, qs1,
                                          vals', lvl', rsns', st1.trl, st1.tpos, st1.hp, st1.ps,
                                          hinv_u⟩, rfl, rfl, rfl, rfl, hm_qs⟩
                                    · intro Js_qs hJs_qs
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            exact ⟨_, _, rfl, btRawMem_repack rfl hm_fl⟩
                                        · ftactic =>
                                            exact ⟨_, _, rfl, btRawMem_repack rfl hm_fl⟩
                            · intro Js_fl hJs_fl
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨st1.unass_add + 1#64, rfl, hm_un⟩
                                · ftactic => exact ⟨st1.unass_add, rfl, hm_un⟩
                  · ftactic =>
                      have hoob : h.cur_vars.toNat ≤
                          (st1.trl[st1.p.toNat]?.getD 0#32).toNat / 2 := by grind
                      have hinv_o := btRaw_inv_oob hok st1.inv hp_lt hoob
                      rw [hhcur1] at hinv_o
                      exact ⟨⟨h, st1.p + 1#64, st1.q, st1.unass_add,
                        st1.q_idx, st1.q_stamp, st1.vals, st1.lvl, st1.rsns,
                        st1.trl, st1.tpos, st1.hp, st1.ps, hinv_o⟩,
                        rfl, rfl, rfl, rfl, btRawMem_repack rfl hm_el'⟩
            · intro Js_1 hJs_1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hv_cmp _ pk_trl pk_htrl _ _ _ pk_tp pk_htp _ hm_kp
                    have hv_lt : (st1.trl[st1.p.toNat]?.getD 0#32).toNat / 2 <
                        h.cur_vars.toNat := by grind
                    have hle_lvl :
                        (st1.lvl[(st1.trl[st1.p.toNat]?.getD 0#32).toNat / 2]?.getD
                          0#32).toNat ≤ target_lvl.toNat := by grind
                    have hinv_k := btRaw_inv_keep hok st1.inv hp_lt hv_lt hle_lvl
                    have htrl_idx : st1.trl[(st1.p * 4#64).toNat / 4] =
                        st1.trl[st1.p.toNat] := by congr 1
                    rw [pk_htp, pk_htrl, htrl_idx,
                      show (st1.trl[st1.p.toNat] >>> (1 : Nat)).toNat =
                        st1.trl[st1.p.toNat].toNat / 2 by
                        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow],
                      bv32_trunc64_eq_ofNat,
                      bv64_mul4_div4 (by have := st1.inv.qp; omega)] at hm_kp
                    rw [list_getD_eq_getElem hp_trl, hhcur1] at hinv_k
                    exact ⟨⟨h, st1.p + 1#64, st1.q + 1#64, st1.unass_add,
                      st1.q_idx, st1.q_stamp, st1.vals, st1.lvl, st1.rsns, _, _,
                      st1.hp, st1.ps, hinv_k⟩,
                      rfl, rfl, rfl, btRawMem_repack rfl hm_kp⟩
                · ftactic =>
                    have hgt_lvl : st1.trl[st1.p.toNat].toNat / 2 < h.cur_vars.toNat →
                        target_lvl.toNat <
                          (st1.lvl[st1.trl[st1.p.toNat].toNat / 2]?.getD 0#32).toNat := by
                      grind
                    exact ⟨hgt_lvl, btRawMem_repack rfl hmw1'⟩
                · ftactic =>
                    have hnoob : st1.trl[st1.p.toNat].toNat / 2 < h.cur_vars.toNat →
                        target_lvl.toNat <
                          (st1.lvl[st1.trl[st1.p.toNat].toNat / 2]?.getD 0#32).toNat := by
                      grind
                    exact ⟨hnoob, btRawMem_repack rfl hmw1'⟩
      · ftactic =>
          rename_i _ hm_ex
          have hp_eq : st1.p.toNat = h.trail_end.toNat := by have := st1.inv.p_le; omega
          have hhdr_eq :
              (((h.set_heap_len st1.hcur.heap_len).set_q_search_idx
                (if h.stable = 0#64 then st1.q_idx else h.q_search_idx)).set_q_search_stamp
                (if h.stable = 0#64 then st1.q_stamp else h.q_search_stamp)) =
              (h.set_q_search_idx st1.q_idx).set_q_search_stamp st1.q_stamp := by
            simp only [hstab0, ↓reduceIte, hhcur1, hdr_set_hl_self]
          refine hJoutw () st1 _ hp_eq ?_
          rw [hhdr_eq]
          exact btRawMem_repack (by cases h; rfl) hm_ex

/-- WP soundness proof for `kissat_backtrack_without_updating_phases`. -/
public theorem kissat_backtrack_without_updating_phases_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec) :
    ∀ a m Q X, backtrackWithoutUpdatingPhasesSpec a m Q X →
      Func.wp Γ kissat_backtrack_without_updating_phases_body a m Q X := by
  rintro ⟨p0, target_lvl, ⟨⟩⟩ m Q X
    ⟨h, vals, fl, lvl, rsns, trl, tpos, qs, ftrl, hp, ps, sc, R, hok, hm, hPost⟩
  unfold kissat_backtrack_without_updating_phases_body
  dsimp only [Func.wp]
  have hmax_lt : h.max_vars.toNat < 2 ^ 31 := hok.max_vars_lt
  have hm0 := btRawMem_split rfl hm
  clear hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        simp only [hc, ↓reduceIte] at hPost
        exact hPost
    · ftactic =>
        have hlt_cl : target_lvl.toNat < h.cur_level.toNat := Nat.lt_of_not_le hc
        have htl_mv : target_lvl.toNat < h.max_vars.toNat := (hok.target_lvl_lt hlt_cl).1
        have hftrl_len : target_lvl.toNat + 1 < ftrl.length := (hok.target_lvl_lt hlt_cl).2
        have hnot_le : ¬h.cur_level.toNat ≤ target_lvl.toNat := by omega
        simp only [hnot_le, ↓reduceIte] at hPost
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_group (ts := [i64]) (fun res m_q =>
                ∃ q0 : BitVec 64,
                  res = (q0, ()) ∧
                  q0.toNat =
                    min (ftrl[target_lvl.toNat + 1]?.getD 0#32).toNat h.trail_end.toNat ∧
                  (BacktrackRawMem p0 h vals fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) m_q)
                ?_ ?_
              · rintro _ ⟨q0, ⟨⟩⟩ m_q ⟨q0', hres, hq0_nat, hm_q⟩
                simp only [Prod.mk.injEq, and_true] at hres
                subst hres
                rw [Blocks.get_here]
                have hinv0 := btRaw_inv_base hok hq0_nat hlt_cl
                refine wp_join_group (ts := [i64, i64, i64]) (fun res m_out =>
                  ∃ st1 : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl,
                    res = (st1.q, st1.p, st1.unass_add, ()) ∧
                    st1.p.toNat = h.trail_end.toNat ∧
                    let qsi_fin := if h.stable = 0#64 then st1.q_idx else h.q_search_idx
                    let qss_fin := if h.stable = 0#64 then st1.q_stamp else h.q_search_stamp
                    (BacktrackRawMem p0
                      (((h.set_heap_len st1.hcur.heap_len).set_q_search_idx
                        qsi_fin).set_q_search_stamp qss_fin)
                      st1.vals fl st1.lvl st1.rsns st1.trl st1.tpos qs ftrl st1.hp st1.ps sc ⋆
                      R) m_out) ?_ ?_
                · rintro _ ⟨q_f, p_f, ua_f, ⟨⟩⟩ m_out ⟨st1, hres_o, hp_eq, hm_out⟩
                  simp only [Prod.mk.injEq, and_true] at hres_o
                  rcases hres_o with ⟨rfl, rfl, rfl⟩
                  rw [Blocks.get_here]
                  let qsi_fin := if h.stable = 0#64 then st1.q_idx else h.q_search_idx
                  let qss_fin := if h.stable = 0#64 then st1.q_stamp else h.q_search_stamp
                  have hm_out' := btRawMem_split
                    (cfg_bt_pre h st1.hcur.heap_len qsi_fin qss_fin) hm_out
                  clear hm_out
                  refine btRaw_post_wp Γ Q X p0 q0 st1.q target_lvl st1.unass_add h
                    st1.hcur.heap_len qsi_fin qss_fin _ _ st1.inv.q_start_le hm_out' ?_
                  intro prop' m' hprop' hm_fin
                  have hpost := btRaw_inv_finish
                    (unass' := h.unassigned + st1.unass_add) hok hlt_cl hq0_nat.symm
                    st1.inv hp_eq hprop'
                  have hpost' : BacktrackRawPost h vals lvl rsns trl tpos ftrl hp ps
                      target_lvl st1.hcur.heap_len (h.unassigned + st1.unass_add)
                      qsi_fin qss_fin st1.q prop' st1.vals st1.lvl st1.rsns st1.trl
                      st1.tpos st1.hp st1.ps := by
                    by_cases hst0 : h.stable = 0#64
                    · simpa [qsi_fin, qss_fin, hst0] using hpost
                    · obtain ⟨hq1, hq2⟩ := st1.inv.stable_unch hst0
                      simpa [qsi_fin, qss_fin, hst0, hq1, hq2] using hpost
                  exact hPost st1.hcur.heap_len (h.unassigned + st1.unass_add)
                    qsi_fin qss_fin st1.q prop' st1.vals st1.lvl st1.rsns st1.trl
                    st1.tpos st1.hp st1.ps m' hpost'
                    (btRawMem_repack (FullHdr.cfg_backtrackRawHdrSet h _ _ _ _ _ _ _) hm_fin)
                · intro Jout hJout
                  have hm_q' := btRawMem_split rfl hm_q
                  clear hm_q
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact btRaw_stable_loop_wp Γ Q X hPush p0 target_lvl q0 h vals fl lvl rsns
                          trl tpos qs ftrl hp ps sc R m_q Jout hok hc hinv0
                          (btRawMem_repack rfl hm_q')
                          fun st1 m_out hp_eq hm_out =>
                            hJout (st1.q, st1.p, st1.unass_add, ()) m_out
                              ⟨st1, rfl, hp_eq, hm_out⟩
                    · ftactic =>
                        exact btRaw_focused_loop_wp Γ Q X p0 target_lvl q0 h vals fl lvl rsns
                          trl tpos qs ftrl hp ps sc R m_q Jout hok hc hinv0
                          (btRawMem_repack rfl hm_q')
                          fun st1 m_out hp_eq hm_out =>
                            hJout (st1.q, st1.p, st1.unass_add, ()) m_out
                              ⟨st1, rfl, hp_eq, hm_out⟩
              · intro Jq hJq
                have hget_f :
                    ftrl[((target_lvl.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64) / 4]'(by grind) =
                      ftrl[target_lvl.toNat + 1]?.getD 0#32 := by grind
                have hget_fbv :
                    ftrl[((target_lvl + 1#64) * 4#64).toNat / 4]'(by grind) =
                      ftrl[target_lvl.toNat + 1]?.getD 0#32 := by grind
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact ⟨h.trail_end, rfl, by grind, btRawMem_repack rfl hm0⟩
                  · ftactic =>
                      refine ⟨(ftrl[target_lvl.toNat + 1]?.getD 0#32).setWidth 64,
                        by rw [hget_fbv], by grind, btRawMem_repack rfl hm0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
