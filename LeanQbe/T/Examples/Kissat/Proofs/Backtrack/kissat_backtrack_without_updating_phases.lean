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

private theorem nat_add1_mul4_div4 {a : Nat} (ha : a < 2 ^ 31) :
    ((a + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64) / 4 = a + 1 := by
  omega

private theorem nat_mul4_div4 {a : Nat} (ha : a < 2 ^ 31) :
    (a * (4 % 2 ^ 64) % 2 ^ 64) / 4 = a := by
  omega

private theorem bv32_lshr1_mod64 (x : BitVec 32) :
    (x >>> (1 : Nat)).toNat % 2 ^ 64 = x.toNat / 2 := by
  have h : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem bv32_lshr1_nat (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  have h := bv32_lshr1_mod64 x; omega

private theorem bv32_toNat_mod64 (x : BitVec 32) : x.toNat % 2 ^ 64 = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem bv64_mul4_div4 {a : BitVec 64} (ha : a.toNat < 2 ^ 31) :
    (a * 4#64).toNat / 4 = a.toNat := by
  have h1 : (a * 4#64).toNat = (a.toNat * 4) % 2 ^ 64 := by simp [BitVec.toNat_mul]
  rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]

private theorem bv64_add1_mul4_div4 {a : BitVec 64} (ha : a.toNat < 2 ^ 31) :
    ((a + 1#64) * 4#64).toNat / 4 = a.toNat + 1 := by
  have h1 : (a + 1#64).toNat = a.toNat + 1 := bv64_add1_toNat (by omega)
  have h3 : (a.toNat + 1) * 4 < 2 ^ 64 := by omega
  have h2 : ((a + 1#64) * 4#64).toNat = ((a.toNat + 1) * 4) % 2 ^ 64 := by
    simp [BitVec.toNat_mul, h1]
  rw [h2, Nat.mod_eq_of_lt h3, Nat.mul_div_left _ (by decide)]

private theorem list_getElem_congr32 {xs : List (BitVec 32)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i = j) : xs[i] = xs[j] := by
  subst hij; rfl

private theorem btRaw_hdr_post_eq (h : FullHdr) (hl unass' qsi' qss' te' prop' cl' : BitVec 64) :
    ((((((h.set_heap_len hl).set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
      qss').set_trail_end te').set_propagated prop').set_cur_level cl' =
      backtrackRawHdrSet h hl unass' qsi' qss' te' prop' cl' := rfl

private theorem hl_set_hl (h : FullHdr) (x : BitVec 64) : (h.set_heap_len x).heap_len = x := by
  cases h; rfl
private theorem stab_set_hl (h : FullHdr) (x : BitVec 64) :
    (h.set_heap_len x).stable = h.stable := by
  cases h; rfl
private theorem qsi_set_hl (h : FullHdr) (x : BitVec 64) :
    (h.set_heap_len x).q_search_idx = h.q_search_idx := by cases h; rfl
private theorem qss_set_hl (h : FullHdr) (x : BitVec 64) :
    (h.set_heap_len x).q_search_stamp = h.q_search_stamp := by cases h; rfl
private theorem prop_set_hl (h : FullHdr) (x : BitVec 64) :
    (h.set_heap_len x).propagated = h.propagated := by cases h; rfl

private theorem hdr_bt_hl_unass_qsi_self (h : FullHdr) (hl unass' : BitVec 64) :
    (((h.set_heap_len hl).set_unassigned unass').set_q_search_idx
      h.q_search_idx).set_q_search_stamp h.q_search_stamp =
      (h.set_heap_len hl).set_unassigned unass' := by
  cases h; rfl

private theorem cfg_set_unass (h : FullHdr) (x : BitVec 64) :
    (h.set_unassigned x).cfg = h.cfg := by cases h; rfl
private theorem cfg_set_qsi (h : FullHdr) (x : BitVec 64) :
    (h.set_q_search_idx x).cfg = h.cfg := by cases h; rfl
private theorem cfg_set_qss (h : FullHdr) (x : BitVec 64) :
    (h.set_q_search_stamp x).cfg = h.cfg := by cases h; rfl
private theorem cfg_set_te (h : FullHdr) (x : BitVec 64) :
    (h.set_trail_end x).cfg = h.cfg := by cases h; rfl
private theorem cfg_set_prop (h : FullHdr) (x : BitVec 64) :
    (h.set_propagated x).cfg = h.cfg := by cases h; rfl
private theorem cfg_set_cl (h : FullHdr) (x : BitVec 64) :
    (h.set_cur_level x).cfg = h.cfg := by cases h; rfl

private def btRawPostExpr (p0 q0 q target_lvl qi qs stab : BitVec 64) :
    Expr Val Cont [] :=
  .group
    (fun _Js =>
      Blocks.cons
        (fun (_ : Tup Val []) =>
          .let_ { sig := [i64, i64], code := .add i64,
                   args := (.var p0, .imm 144#64, ()) } fun p =>
          .store (t := i64) (.var q) (.var p.1)
            (.group
              (fun _Js =>
                Blocks.cons
                  (fun (_ : Tup Val []) =>
                    .group
                      (fun _Js =>
                        Blocks.cons
                          (fun (_ : Tup Val []) =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                     args := (.var p0, .imm 160#64, ()) } fun p =>
                            .store (t := i64) (.var target_lvl) (.var p.1) (.ret ()))
                          Blocks.nil)
                      fun Js =>
                      .let_ { sig := [i64, i64], code := .add i64,
                               args := (.var p0, .imm 152#64, ()) } fun p =>
                      .load i64 (.var p.1) fun ld =>
                      .let_ { sig := [i64, i64], code := .cmp .ugt i64 Ty.bool rfl,
                               args := (.var ld, .var q, ()) } fun p =>
                      .jnz (.var p.1)
                        (.let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var p0, .imm 152#64, ()) } fun p =>
                        .store (t := i64) (.var q) (.var p.1) (.jump Js.1 ()))
                        (.jump Js.1 ()))
                  Blocks.nil)
              fun Js =>
              .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var p0, .imm 152#64, ()) } fun p =>
              .load i64 (.var p.1) fun ld =>
              .let_ { sig := [i64, i64], code := .cmp .ugt i64 Ty.bool rfl,
                       args := (.var ld, .var q0, ()) } fun p =>
              .jnz (.var p.1)
                (.let_ { sig := [i64, i64], code := .add i64,
                         args := (.var p0, .imm 152#64, ()) } fun p =>
                .store (t := i64) (.var q0) (.var p.1) (.jump Js.1 ()))
                (.jump Js.1 ())))
        Blocks.nil)
    fun Js =>
    .let_ { sig := [i64, i64], code := .cmp .eq i64 Ty.bool rfl,
             args := (.var stab, .imm 0#64, ()) } fun p =>
    .jnz (.var p.1)
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var p0, .imm 624#64, ()) } fun p =>
      .store (t := i64) (.var qi) (.var p.1)
        (.let_ { sig := [i64, i64], code := .add i64,
                 args := (.var p0, .imm 632#64, ()) } fun p =>
        .store (t := i64) (.var qs) (.var p.1) (.jump Js.1 ())))
      (.jump Js.1 ())

private theorem btRaw_post_wp (Γ : Env) (Q : Post []) (X : XPost)
    (p0 q0 q target_lvl : BitVec 64) (h hcur : FullHdr)
    (unass' qi qs : BitVec 64) (R_all : Mem 64 → Prop) (m0 : Mem 64)
    (hhcur : ∃ hl, hcur = h.set_heap_len hl)
    (hq0_le : q0.toNat ≤ q.toNat)
    (hm0 : (Eq ((hcur.set_unassigned unass').toBytes.At p0) ⋆ R_all) m0)
    (hPost : ∀ (qsi' qss' prop' : BitVec 64) (m' : Mem 64),
      (h.stable = 0#64 → qsi' = qi ∧ qss' = qs) →
      (h.stable ≠ 0#64 → qsi' = h.q_search_idx ∧ qss' = h.q_search_stamp) →
      prop'.toNat ≤ q.toNat →
      (Eq ((((backtrackRawHdrSet h hcur.heap_len unass' qsi' qss' q prop'
        target_lvl).toBytes).At p0)) ⋆ R_all) m' → Q () m') :
    wp Γ Q X (btRawPostExpr p0 q0 q target_lvl qi qs h.stable) m0 := by
  obtain ⟨hl, rfl⟩ := hhcur
  have hhl : (h.set_heap_len hl).heap_len = hl := hl_set_hl h hl
  have hqsi : (h.set_heap_len hl).q_search_idx = h.q_search_idx := qsi_set_hl h hl
  have hqss : (h.set_heap_len hl).q_search_stamp = h.q_search_stamp := qss_set_hl h hl
  unfold btRawPostExpr
  refine wp_join_group (ts := []) (fun _ m_s =>
    ∃ (h_s : FullHdr) (qsi' qss' : BitVec 64),
      h_s = (((h.set_heap_len hl).set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
        qss' ∧
      (h.stable = 0#64 → qsi' = qi ∧ qss' = qs) ∧
      (h.stable ≠ 0#64 → qsi' = h.q_search_idx ∧ qss' = h.q_search_stamp) ∧
      (Eq (h_s.toBytes.At p0) ⋆ R_all) m_s) ?_ ?_
  · rintro _ ⟨⟩ m_s ⟨h_s, qsi', qss', hh_s, hstab0, hstab_ne, hm_s⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i _ hm_te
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
                              ((h_s.set_trail_end q).set_propagated prop2).set_cur_level
                                target_lvl =
                                backtrackRawHdrSet h (h.set_heap_len hl).heap_len unass' qsi' qss'
                                  q prop2 target_lvl := by
                            rw [hh_s, hhl, btRaw_hdr_post_eq]
                          rw [hhdr_fin] at hm_fin
                          exact hPost qsi' qss' prop2 _ hstab0 hstab_ne hprop2 hm_fin
                  · intro Jp2 hJp2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact ⟨prop1, hprop1, hm_p1⟩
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
  · intro Js_0 hJs_0
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i _ _ _ hm_s
          exact ⟨_, qi, qs, rfl, fun _ => ⟨rfl, rfl⟩, fun hne => absurd hc hne, hm_s⟩
      · ftactic =>
          have hself := hdr_bt_hl_unass_qsi_self h hl unass'
          exact ⟨_, h.q_search_idx, h.q_search_stamp, hself, fun hz => absurd hz hc,
            fun _ => ⟨rfl, rfl⟩, hm0⟩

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

private def btRawUnassignTailExpr (p0 : BitVec 64) (h : FullHdr) (v32 : BitVec 32)
    (unass_add q_idx q_stamp : BitVec 64) (Js_ua : Cont [i64, i64, i64]) :
    Expr Val Cont [] :=
  .group
    (fun (_J : Tup Cont [[i64]]) =>
      Blocks.cons
        (fun (p : Tup Val [i64]) =>
          .group
            (fun (_Js : Tup Cont [[i64, i64]]) =>
              Blocks.cons
                (fun (p_1 : Tup Val [i64, i64]) =>
                  .jump Js_ua (.var p_1.1, .var p_1.2.1, .var p.1, ()))
                Blocks.nil)
            fun Js =>
            .let_ { sig := [i64, i64], code := .cmp .ne i64 Ty.bool rfl,
                     args := (.var h.stable, .imm 0#64, ()) } fun p =>
            .jnz (.var p.1)
              (.call (as := [i64, i32]) (bs := []) "kissat_push_heap"
                (Arg.var p0, Arg.var v32, ()) fun (_ : Tup Val []) =>
                .jump Js.1 (Arg.var q_stamp, Arg.var q_idx, ()))
              (.group
                (fun _Js_1 =>
                  Blocks.cons
                    (fun (p : Tup Val [i64, i64]) =>
                      .jump Js.1 (Arg.var p.1, Arg.var p.2.1, ()))
                    Blocks.nil)
                fun Js =>
                .let_ { sig := [i32], code := .zext 32 64, args := (.var v32, ()) } fun p =>
                .let_ { sig := [i64, i64], code := .mul i64,
                         args := (.var p.1, .imm 4#64, ()) } fun p =>
                .let_ { sig := [i64, i64], code := .add i64,
                         args := (.var h.q_stamp, .var p.1, ()) } fun p =>
                .load i32 (.var p.1) fun ld =>
                .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
                .let_ { sig := [i64, i64], code := .cmp .ugt i64 Ty.bool rfl,
                         args := (.var p.1, .var q_stamp, ()) } fun p =>
                .jnz (.var p.1)
                  (.let_ { sig := [i32], code := .zext 32 64, args := (.var v32, ()) } fun p =>
                   .let_ { sig := [i32], code := .zext 32 64, args := (.var v32, ()) } fun p_1 =>
                   .let_ { sig := [i64, i64], code := .mul i64,
                            args := (.var p_1.1, .imm 4#64, ()) } fun p_2 =>
                   .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var h.q_stamp, .var p_2.1, ()) } fun p_3 =>
                   .load i32 (.var p_3.1) fun ld =>
                   .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p_4 =>
                   .jump Js.1 (.var p_4.1, .var p.1, ()))
                  (.jump Js.1 (.var q_stamp, .var q_idx, ()))))
        Blocks.nil)
    fun J =>
    .let_ { sig := [i32], code := .zext 32 64, args := (.var v32, ()) } fun p =>
    .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 4#64, ()) } fun p =>
    .let_ { sig := [i64, i64], code := .add i64, args := (.var h.flags, .var p.1, ()) } fun p =>
    .load i32 (.var p.1) fun ld =>
    .let_ { sig := [i32, i32], code := .and i32, args := (.var ld, .imm 1#32, ()) } fun p =>
    .let_ { sig := [i32, i32], code := .cmp .ne i32 Ty.bool rfl,
             args := (.var p.1, .imm 0#32, ()) } fun p =>
    .jnz (.var p.1)
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var unass_add, .imm 1#64, ()) } fun p =>
       .jump J.1 (.var p.1, ()))
      (.jump J.1 (.var unass_add, ()))

private theorem btRaw_unassign_tail_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec)
    (p0 : BitVec 64) (h hcur : FullHdr) (v32 : BitVec 32)
    (unass_add q_idx q_stamp : BitVec 64)
    (vals' : List (BitVec 8)) (fl lvl' rsns' trl' tpos' qs ftrl hp' ps' : List (BitVec 32))
    (sc : List (BitVec 64)) (R : Mem 64 → Prop) (m0 : Mem 64) (Js_ua : Cont [i64, i64, i64])
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmax_lt : h.max_vars.toNat < 2 ^ 31)
    (hv_lt : v32.toNat < h.cur_vars.toNat) (hhcur : ∃ hl, hcur = h.set_heap_len hl)
    (hvals_len : 2 * h.cur_vars.toNat ≤ vals'.length)
    (hfl_len : h.cur_vars.toNat ≤ fl.length) (hlvl_len : h.cur_vars.toNat ≤ lvl'.length)
    (hrsns_len : h.cur_vars.toNat ≤ rsns'.length) (htrl_len : h.cur_vars.toNat ≤ trl'.length)
    (htpos_len : h.cur_vars.toNat ≤ tpos'.length) (hqs_len : h.cur_vars.toNat ≤ qs.length)
    (hhp_len : h.cur_vars.toNat ≤ hp'.length) (hps_len : h.cur_vars.toNat ≤ ps'.length)
    (hsc_len : h.cur_vars.toNat ≤ sc.length)
    (hstab_un : h.stable ≠ 0#64 → q_idx = h.q_search_idx ∧ q_stamp = h.q_search_stamp)
    (hnstab_hl : h.stable = 0#64 → hcur.heap_len = h.heap_len)
    (hm0 : (BacktrackRawMem p0 hcur vals' fl lvl' rsns' trl' tpos' qs ftrl hp' ps' sc ⋆ R) m0)
    (hJs_ua : ∀ (hcur1 : FullHdr) (qs1 qi1 uadd' : BitVec 64) (hp1 ps1 : List (BitVec 32))
      (m1 : Mem 64),
      (∃ hl1, hcur1 = h.set_heap_len hl1) →
      (h.stable ≠ 0#64 → qi1 = h.q_search_idx ∧ qs1 = h.q_search_stamp) →
      (h.stable = 0#64 → hcur1.heap_len = h.heap_len) →
      hp1.length = hp'.length → ps1.length = ps'.length →
      (BacktrackRawMem p0 hcur1 vals' fl lvl' rsns' trl' tpos' qs ftrl hp1 ps1 sc ⋆ R) m1 →
      Js_ua (qs1, qi1, uadd', ()) m1) :
    wp Γ Q X (btRawUnassignTailExpr p0 h v32 unass_add q_idx q_stamp Js_ua) m0 := by
  have hcfg_h : hcur.cfg = h.cfg := by
    obtain ⟨hl, rfl⟩ := hhcur; exact FullHdr.cfg_set_heap_len h hl
  have hcv_eq : hcur.cur_vars = h.cur_vars := by
    obtain ⟨hl, rfl⟩ := hhcur; cases h; rfl
  have hv64_lt : (v32.setWidth 64).toNat < h.cur_vars.toNat := by
    rw [bv64_zext32_toNat]; exact hv_lt
  have hv4_lt : (v32.setWidth 64 * 4#64).toNat / 4 < h.cur_vars.toNat := by
    rw [bv64_mul4_div4 (by omega), bv64_zext32_toNat]; exact hv_lt
  have hm0' := btRawMem_split hcfg_h hm0
  clear hm0
  unfold btRawUnassignTailExpr
  refine wp_join_group (ts := [i64]) (fun res m_ua =>
    ∃ uadd' : BitVec 64, res = (uadd', ()) ∧
      (BacktrackRawMem p0 hcur vals' fl lvl' rsns' trl' tpos' qs ftrl hp' ps' sc ⋆ R) m_ua)
    ?_ ?_
  · rintro _ ⟨ua', ⟨⟩⟩ m_ua ⟨uadd', hres_ua, hm_ua⟩
    simp only [Prod.mk.injEq, and_true] at hres_ua
    subst hres_ua
    rw [Blocks.get_here]; dsimp only
    have hm_ua' := btRawMem_split hcfg_h hm_ua
    clear hm_ua
    refine wp_join_group (ts := [i64, i64]) (fun res m_q =>
      ∃ (hcur1 : FullHdr) (qi1 qs1 : BitVec 64) (hp1 ps1 : List (BitVec 32)),
        res = (qs1, qi1, ()) ∧
        (∃ hl1, hcur1 = h.set_heap_len hl1) ∧
        (h.stable ≠ 0#64 → qi1 = h.q_search_idx ∧ qs1 = h.q_search_stamp) ∧
        (h.stable = 0#64 → hcur1.heap_len = h.heap_len) ∧
        hp1.length = hp'.length ∧ ps1.length = ps'.length ∧
        (BacktrackRawMem p0 hcur1 vals' fl lvl' rsns' trl' tpos' qs ftrl hp1 ps1 sc ⋆ R) m_q)
      ?_ ?_
    · rintro _ ⟨qs1, qi1, ⟨⟩⟩ m_q
        ⟨hcur1, qi1', qs1', hp1, ps1, hres_q, hcur1_eq, hstab1, hnstab1, lhp1, lps1, hm_q2⟩
      simp only [Prod.mk.injEq, and_true] at hres_q
      rcases hres_q with ⟨rfl, rfl⟩
      rw [Blocks.get_here]; dsimp only
      exact hJs_ua hcur1 qs1 qi1 ua' hp1 ps1 m_q hcur1_eq hstab1 hnstab1 lhp1 lps1 hm_q2
    · intro Jq3 hJq3
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hstab_ne : h.stable ≠ 0#64 := hc
            refine LeanQbe.T.wp_call_of_spec _ _ (hPush (p0, v32, ()) _ _ _
              ⟨hcur, hp', ps', sc, (btRawFixedHeap hcur vals' fl lvl' rsns' trl' tpos' qs ftrl ⋆ R),
              ⟨by rw [hcv_eq]; exact Nat.lt_of_le_of_lt hcv_le (Nat.lt_trans hmax_lt (by decide)),
               by rw [hcv_eq]; exact hhp_len, by rw [hcv_eq]; exact hps_len,
               by rw [hcv_eq]; exact hsc_len⟩,
              by rw [← btRawMem_eq_heap]; exact btRawMem_repack hcfg_h hm_ua',
              fun hl' hp1 ps1 m' lhp1 lps1 hm' => ?_⟩)
            have hcur1_eq : ∃ hl1, hcur.set_heap_len hl' = h.set_heap_len hl1 := by
              obtain ⟨hl, hhl⟩ := hhcur
              exact ⟨hl', by rw [hhl, FullHdr.set_heap_len_idem]⟩
            have hm'' : (BacktrackRawMem p0 (hcur.set_heap_len hl') vals' fl lvl' rsns' trl'
                tpos' qs ftrl hp1 ps1 sc ⋆ R) m' := by
              rw [btRawMem_eq_heap, btRawFixedHeap_congr (FullHdr.cfg_set_heap_len hcur hl')]
              exact hm'
            exact hJq3 (q_stamp, q_idx, ()) m' ⟨hcur.set_heap_len hl', q_idx, q_stamp, hp1, ps1,
              rfl, hcur1_eq, fun _ => hstab_un hstab_ne, fun hb => absurd hb hstab_ne,
              lhp1, lps1, hm''⟩
        · ftactic =>
            have hstab0 : h.stable = 0#64 := hc
            refine wp_join_group (ts := [i64, i64]) (fun res m_qs =>
              ∃ qi1 qs1 : BitVec 64, res = (qs1, qi1, ()) ∧
                (BacktrackRawMem p0 hcur vals' fl lvl' rsns' trl' tpos' qs ftrl hp' ps' sc ⋆
                  R) m_qs) ?_ ?_
            · rintro _ ⟨qs1, qi1, ⟨⟩⟩ m_qs ⟨qi1', qs1', hres_qs, hm_qs⟩
              simp only [Prod.mk.injEq, and_true] at hres_qs
              rcases hres_qs with ⟨rfl, rfl⟩
              rw [Blocks.get_here]; dsimp only
              exact hJq3 (qs1, qi1, ()) m_qs ⟨hcur, qi1, qs1, hp', ps', rfl, hhcur,
                fun hne => absurd hstab0 hne, fun _ => hnstab_hl hstab0, rfl, rfl, hm_qs⟩
            · intro Jq_qs hJq_qs
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact ⟨v32.setWidth 64, (qs[v32.toNat]).setWidth 64,
                      rfl, btRawMem_repack hcfg_h hm_ua'⟩
                · ftactic =>
                    exact ⟨q_idx, q_stamp, rfl, btRawMem_repack hcfg_h hm_ua'⟩
  · intro Jq2 hJq2
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact ⟨unass_add + 1#64, rfl, btRawMem_repack hcfg_h hm0'⟩
      · ftactic =>
          exact ⟨unass_add, rfl, btRawMem_repack hcfg_h hm0'⟩

/-- WP soundness proof for `kissat_backtrack_without_updating_phases`. -/
public theorem kissat_backtrack_without_updating_phases_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec) :
    ∀ a m Q X, backtrackWithoutUpdatingPhasesSpec a m Q X →
      Func.wp Γ kissat_backtrack_without_updating_phases_body a m Q X := by
  rintro ⟨p0, target_lvl, ⟨⟩⟩ m Q X
    ⟨h, vals, fl, lvl, rsns, trl, tpos, qs, ftrl, hp, ps, sc, R, hok, hm, hPost⟩
  unfold kissat_backtrack_without_updating_phases_body
  dsimp only [Func.wp]
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hmax_lt : h.max_vars.toNat < 2 ^ 31 := hok.max_vars_lt
  have hte_le : h.trail_end.toNat ≤ h.cur_vars.toNat := hok.trail_end_le
  have hvals_len : 2 * h.cur_vars.toNat ≤ vals.length := hok.vals_len
  have hfl_len : h.cur_vars.toNat ≤ fl.length := hok.fl_len
  have hlvl_len : h.cur_vars.toNat ≤ lvl.length := hok.lvl_len
  have hrsns_len : h.cur_vars.toNat ≤ rsns.length := hok.rsns_len
  have htrl_len : h.cur_vars.toNat ≤ trl.length := hok.trl_len
  have htpos_len : h.cur_vars.toNat ≤ tpos.length := hok.tpos_len
  have hqs_len : h.cur_vars.toNat ≤ qs.length := hok.qs_len
  have hhp_len : h.cur_vars.toNat ≤ hp.length := hok.hp_len
  have hps_len : h.cur_vars.toNat ≤ ps.length := hok.ps_len
  have hsc_len : h.cur_vars.toNat ≤ sc.length := hok.sc_len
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
                have hcfg0 : h.cfg = h.cfg := rfl
                have hm_q' := btRawMem_split hcfg0 hm_q
                clear hm_q
                have hinv0 := btRaw_inv_base hok hq0_nat hlt_cl
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_while_state
                        (fun st : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps q0.toNat
                          target_lvl =>
                          (st.q_stamp, st.q_idx, st.unass_add, st.q, st.p, ()))
                        (fun st => h.trail_end.toNat - st.p.toNat)
                        (fun st mw =>
                          (BacktrackRawMem p0 st.hcur st.vals fl st.lvl st.rsns st.trl st.tpos
                            qs ftrl st.hp st.ps sc ⋆ R) mw)
                        ?_ ?_
                      · intro Jw hJw
                        dsimp only [wp]
                        exact hJw ⟨h, q0, q0, 0#64, h.q_search_idx, h.q_search_stamp,
                          vals, lvl, rsns, trl, tpos, hp, ps, hinv0⟩ m_q
                          (btRawMem_repack hcfg0 hm_q')
                      · rintro Jw st1 mw1 hmw1 hstep
                        rw [Blocks.get_here]; dsimp only
                        have hcfg_s : st1.hcur.cfg = h.cfg := by
                          obtain ⟨hl, hhl⟩ := st1.inv.hcur_eq
                          rw [hhl]
                          exact FullHdr.cfg_set_heap_len h hl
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
                              have hp4 : (st1.p * 4#64).toNat / 4 = st1.p.toNat :=
                                bv64_mul4_div4 (by omega)
                              have hdec : h.trail_end.toNat - (st1.p + 1#64).toNat <
                                  h.trail_end.toNat - st1.p.toNat := by
                                rw [bv64_add1_toNat (by omega)]; omega
                              refine wp_join_group (ts := [i64, i64, i64, i64]) (fun res m_lp =>
                                ∃ st2 : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps q0.toNat
                                  target_lvl,
                                  st2.p = st1.p + 1#64 ∧
                                  res = (st2.q_stamp, st2.q_idx, st2.unass_add, st2.q, ()) ∧
                                  (BacktrackRawMem p0 st2.hcur st2.vals fl st2.lvl st2.rsns st2.trl
                                    st2.tpos qs ftrl st2.hp st2.ps sc ⋆ R) m_lp) ?_ ?_
                              · rintro _ ⟨qs2, qi2, ua2, q2, ⟨⟩⟩ m_lp
                                  ⟨st2, hp2, hres, hm_lp⟩
                                simp only [Prod.mk.injEq, and_true] at hres
                                rcases hres with ⟨rfl, rfl, rfl, rfl⟩
                                rw [Blocks.get_here]
                                have hcfg_2 : st2.hcur.cfg = h.cfg := by
                                  obtain ⟨hl2, hhl2⟩ := st2.inv.hcur_eq
                                  rw [hhl2]; exact FullHdr.cfg_set_heap_len h hl2
                                have hm_lp' := btRawMem_split hcfg_2 hm_lp
                                clear hm_lp
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hp2' : st1.p + 1 = st2.p := hp2.symm
                                      rw [hp2']
                                      exact hstep st2 _ (by rw [hp2]; exact hdec)
                                        (btRawMem_repack hcfg_2 hm_lp')
                              · intro Js hJs
                                have hq_trl : st1.q.toNat < st1.trl.length := by
                                  have := st1.inv.qp; omega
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
                                  refine wp_join_group (ts := [i64, i64, i64])
                                    (fun res m_u =>
                                      ∃ st2 : BtLoopSt h vals lvl rsns trl tpos ftrl hp ps
                                        q0.toNat target_lvl,
                                        st2.p = st1.p + 1#64 ∧ st2.q = st1.q ∧
                                        res = (st2.q_stamp, st2.q_idx, st2.unass_add, ()) ∧
                                        (BacktrackRawMem p0 st2.hcur st2.vals fl st2.lvl
                                          st2.rsns st2.trl st2.tpos qs ftrl st2.hp st2.ps sc ⋆
                                          R) m_u) ?_ ?_
                                  · rintro _ ⟨qs2, qi2, ua2, ⟨⟩⟩ m_u ⟨st2, hp2, hq2, hres, hm_u⟩
                                    simp only [Prod.mk.injEq, and_true] at hres
                                    rcases hres with ⟨rfl, rfl, rfl⟩
                                    rw [Blocks.get_here]; dsimp only
                                    have hcfg_2 : st2.hcur.cfg = h.cfg := by
                                      obtain ⟨hl2, hhl2⟩ := st2.inv.hcur_eq
                                      rw [hhl2]; exact FullHdr.cfg_set_heap_len h hl2
                                    have hm_u' := btRawMem_split hcfg_2 hm_u
                                    clear hm_u
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact ⟨st2, hp2, by rw [hq2],
                                            btRawMem_repack hcfg_2 hm_u'⟩
                                  · intro Js_ua hJs_ua
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hv_lt_nat :
                                              st1.trl[st1.p.toNat].toNat / 2 <
                                                h.cur_vars.toNat := by
                                            simp only [
                                              nat_mul4_div4 (by omega : st1.p.toNat < 2 ^ 31),
                                              bv32_lshr1_mod64] at hc
                                            exact hc
                                          have hgt_lvl := hnotkeep hv_lt_nat
                                          have hdiv_nat := bv32_lshr1_nat st1.trl[st1.p.toNat]
                                          have hxor_nat :
                                              (st1.trl[st1.p.toNat] ^^^ 1#32).toNat =
                                                st1.trl[st1.p.toNat].toNat ^^^ 1 :=
                                            bv32_xor1_toNat _
                                          have hlit_lt :
                                              st1.trl[st1.p.toNat].toNat <
                                                2 * h.cur_vars.toNat := by
                                            omega
                                          have hxor_lt :
                                              (st1.trl[st1.p.toNat] ^^^ 1#32).toNat <
                                                2 * h.cur_vars.toNat := by
                                            rw [hxor_nat]; exact nat_xor1_lt hlit_lt
                                          have htrl_idx :
                                              st1.trl[(st1.p * 4#64).toNat / 4] =
                                                st1.trl[st1.p.toNat] :=
                                            list_getElem_congr32 (by rw [hp4]; exact hp_trl)
                                              hp_trl hp4
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                rename_i _ pk_v1 pk_hv1 _ _ _ pk_v2 pk_hv2
                                                  _ _ _ pk_l pk_hl _ _ _ pk_r pk_hr _ hm_un
                                                rw [pk_hv2, pk_hv1, pk_hl, pk_hr, htrl_idx,
                                                  hdiv_nat, hxor_nat] at hm_un
                                                have hv32_lt :
                                                    (st1.trl[st1.p.toNat] >>> (1 : Nat)).toNat <
                                                      h.cur_vars.toNat := by
                                                  rw [hdiv_nat]; exact hv_lt_nat
                                                rw [htrl_idx]
                                                refine btRaw_unassign_tail_wp Γ Q X hPush p0 h
                                                  st1.hcur (st1.trl[st1.p.toNat] >>> (1 : Nat))
                                                  st1.unass_add st1.q_idx st1.q_stamp _ fl _ _
                                                  st1.trl st1.tpos qs ftrl st1.hp st1.ps sc R _
                                                  Js_ua hcv_le hmax_lt hv32_lt st1.inv.hcur_eq
                                                  (by simp only [List.length_set]; exact hst_vals)
                                                  hfl_len
                                                  (by simp only [List.length_set]; exact hst_lvl)
                                                  (by simp only [List.length_set]; exact hst_rsns)
                                                  hst_trl hst_tpos hqs_len hst_hp hst_ps hsc_len
                                                  st1.inv.stable_unch st1.inv.nstable_hl
                                                  (btRawMem_repack hcfg_s hm_un) ?_
                                                intro hcur1 qs1 qi1 uadd' hp1 ps1 m1 hcur1_eq
                                                  hstab1 hnstab1 lhp1 lps1 hm1
                                                have hinv_u := btRaw_inv_unassign hok st1.inv
                                                  hp_lt (by rwa [list_getD_eq_getElem hp_trl])
                                                  (by rw [list_getD_eq_getElem hp_trl]
                                                      exact hgt_lvl)
                                                  hcur1_eq hstab1 hnstab1 lhp1 lps1
                                                rw [list_getD_eq_getElem hp_trl] at hinv_u
                                                exact hJs_ua (qs1, qi1, uadd', ()) m1
                                                  ⟨⟨hcur1, st1.p + 1#64, st1.q, uadd', qi1, qs1,
                                                    _, _, _, st1.trl, st1.tpos, hp1, ps1,
                                                    hinv_u⟩, rfl, rfl, rfl, hm1⟩
                                      · ftactic =>
                                          have hoob : h.cur_vars.toNat ≤
                                              (st1.trl[st1.p.toNat]?.getD 0#32).toNat / 2 := by
                                            simp only [
                                              nat_mul4_div4 (by omega : st1.p.toNat < 2 ^ 31),
                                              bv32_lshr1_mod64] at hc
                                            rw [list_getD_eq_getElem hp_trl]
                                            exact Nat.le_of_not_lt hc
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
                                        simp only [nat_mul4_div4 (by omega : st1.p.toNat < 2 ^ 31),
                                          bv32_lshr1_mod64] at hv_cmp
                                        simp only [nat_mul4_div4 (by omega : st1.p.toNat < 2 ^ 31),
                                          bv32_toNat_mod64] at hc
                                        have hv_lt : (st1.trl[st1.p.toNat]?.getD 0#32).toNat / 2 <
                                            h.cur_vars.toNat := by
                                          rw [list_getD_eq_getElem hp_trl]; exact hv_cmp
                                        have hle_lvl :
                                            (st1.lvl[(st1.trl[st1.p.toNat]?.getD 0#32).toNat /
                                              2]?.getD 0#32).toNat ≤ target_lvl.toNat := by
                                          rw [list_getD_eq_getElem hp_trl,
                                            list_getD_eq_getElem (by omega)]
                                          exact hc
                                        have hinv_k :=
                                          btRaw_inv_keep hok st1.inv hp_lt hv_lt hle_lvl
                                        have htrl_idx : st1.trl[(st1.p * 4#64).toNat / 4] =
                                            st1.trl[st1.p.toNat] :=
                                          list_getElem_congr32 (by rw [hp4]; exact hp_trl)
                                            hp_trl hp4
                                        rw [pk_htp, pk_htrl, htrl_idx, bv32_lshr1_nat,
                                          bv32_trunc64_eq_ofNat,
                                          bv64_mul4_div4 (by have := st1.inv.qp; omega)] at hm_kp
                                        rw [list_getD_eq_getElem hp_trl] at hinv_k
                                        have hq_inc : (st1.q + 1 : BitVec 64) = st1.q + 1#64 := rfl
                                        refine ⟨⟨st1.hcur, st1.p + 1#64, st1.q + 1#64,
                                          st1.unass_add, st1.q_idx, st1.q_stamp, st1.vals, st1.lvl,
                                          st1.rsns, _, _, st1.hp, st1.ps, hinv_k⟩, rfl, ?_,
                                          btRawMem_repack hcfg_s hm_kp⟩
                                        rw [hq_inc]
                                    · ftactic =>
                                        have hgt_lvl :
                                            st1.trl[st1.p.toNat].toNat / 2 < h.cur_vars.toNat →
                                              target_lvl.toNat <
                                                (st1.lvl[st1.trl[st1.p.toNat].toNat / 2]?.getD
                                                  0#32).toNat := by
                                          intro hv_lt
                                          simp only [
                                            nat_mul4_div4 (by omega : st1.p.toNat < 2 ^ 31),
                                            bv32_toNat_mod64] at hc
                                          rw [list_getD_eq_getElem (by omega)]
                                          exact Nat.lt_of_not_le hc
                                        exact ⟨hgt_lvl, btRawMem_repack hcfg_s hmw1'⟩
                                    · ftactic =>
                                        have hnoob :
                                            st1.trl[st1.p.toNat].toNat / 2 < h.cur_vars.toNat →
                                              target_lvl.toNat <
                                                (st1.lvl[st1.trl[st1.p.toNat].toNat / 2]?.getD
                                                  0#32).toNat := by
                                          intro hv_lt
                                          simp only [
                                            nat_mul4_div4 (by omega : st1.p.toNat < 2 ^ 31),
                                            bv32_lshr1_mod64] at hc
                                          exact absurd hv_lt hc
                                        exact ⟨hnoob, btRawMem_repack hcfg_s hmw1'⟩
                          · ftactic =>
                              rename_i hm_ex
                              have hp_eq : st1.p.toNat = h.trail_end.toNat := by
                                have := st1.inv.p_le; omega
                              have hun_eq : st1.hcur.unassigned + st1.unass_add =
                                  h.unassigned + st1.unass_add := by
                                obtain ⟨hl, hhl⟩ := st1.inv.hcur_eq
                                rw [hhl]
                                cases h; rfl
                              rw [hun_eq] at hm_ex
                              refine btRaw_post_wp Γ Q X p0 q0 st1.q target_lvl h st1.hcur
                                (h.unassigned + st1.unass_add) st1.q_idx st1.q_stamp _ _
                                st1.inv.hcur_eq st1.inv.q_start_le hm_ex ?_
                              intro qsi' qss' prop' m' hstab0 hstab_ne hprop' hm_fin
                              let qsi_fin := if h.stable = 0#64 then st1.q_idx else h.q_search_idx
                              let qss_fin :=
                                if h.stable = 0#64 then st1.q_stamp else h.q_search_stamp
                              have hqsi_eq : qsi' = qsi_fin := by
                                by_cases hst0 : h.stable = 0#64
                                · simp [qsi_fin, hst0, (hstab0 hst0).1]
                                · simp [qsi_fin, hst0, (hstab_ne hst0).1]
                              have hqss_eq : qss' = qss_fin := by
                                by_cases hst0 : h.stable = 0#64
                                · simp [qss_fin, hst0, (hstab0 hst0).2]
                                · simp [qss_fin, hst0, (hstab_ne hst0).2]
                              rw [hqsi_eq, hqss_eq] at hm_fin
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
                                (btRawMem_repack (FullHdr.cfg_backtrackRawHdrSet h _ _ _ _ _ _ _)
                                  hm_fin)
              · intro Jq hJq
                have htl_lt31 : target_lvl.toNat < 2 ^ 31 := Nat.lt_trans htl_mv hmax_lt
                have hdiv_nat := nat_add1_mul4_div4 htl_lt31
                have hdiv_bv := bv64_add1_mul4_div4 htl_lt31
                have hget_f :
                    ftrl[((target_lvl.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64) / 4] =
                      ftrl[target_lvl.toNat + 1]?.getD 0#32 := by
                  rw [list_getD_eq_getElem hftrl_len]
                  exact list_getElem_congr32 (by rw [hdiv_nat]; exact hftrl_len) hftrl_len hdiv_nat
                have hget_fbv : ftrl[((target_lvl + 1#64) * 4#64).toNat / 4] =
                    ftrl[target_lvl.toNat + 1]?.getD 0#32 := by
                  rw [list_getD_eq_getElem hftrl_len]
                  exact list_getElem_congr32 (by rw [hdiv_bv]; exact hftrl_len) hftrl_len hdiv_bv
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hmin : h.trail_end.toNat =
                          min (ftrl[target_lvl.toNat + 1]?.getD 0#32).toNat h.trail_end.toNat := by
                        have hc' : h.trail_end.toNat <
                            (ftrl[target_lvl.toNat + 1]?.getD 0#32).toNat := by
                          have hlt64 := Nat.lt_trans
                            (ftrl[((target_lvl.toNat + 1) % 2 ^ 64 *
                              (4 % 2 ^ 64) % 2 ^ 64) / 4]).isLt
                            (by decide : 2 ^ 32 < 2 ^ 64)
                          have hmod := Nat.mod_eq_of_lt hlt64
                          have h1 : h.trail_end.toNat <
                              ftrl[((target_lvl.toNat + 1) % 2 ^ 64 *
                                (4 % 2 ^ 64) % 2 ^ 64) / 4].toNat := by
                            rw [← hmod]; exact hc
                          rwa [hget_f] at h1
                        exact (Nat.min_eq_right (Nat.le_of_lt hc')).symm
                      exact ⟨h.trail_end, rfl, hmin, btRawMem_repack rfl hm0⟩
                  · ftactic =>
                      have hmin : ((ftrl[target_lvl.toNat + 1]?.getD 0#32).setWidth 64).toNat =
                          min (ftrl[target_lvl.toNat + 1]?.getD 0#32).toNat h.trail_end.toNat := by
                        have hc' : ¬h.trail_end.toNat <
                            (ftrl[target_lvl.toNat + 1]?.getD 0#32).toNat := by
                          have hlt64 := Nat.lt_trans
                            (ftrl[((target_lvl.toNat + 1) % 2 ^ 64 *
                              (4 % 2 ^ 64) % 2 ^ 64) / 4]).isLt
                            (by decide : 2 ^ 32 < 2 ^ 64)
                          have hmod := Nat.mod_eq_of_lt hlt64
                          have h1 : ¬h.trail_end.toNat <
                              ftrl[((target_lvl.toNat + 1) % 2 ^ 64 *
                                (4 % 2 ^ 64) % 2 ^ 64) / 4].toNat := by
                            rw [← hmod]; exact hc
                          rwa [hget_f] at h1
                        rw [bv64_zext32_toNat]
                        exact (Nat.min_eq_left (Nat.le_of_not_lt hc')).symm
                      refine ⟨(ftrl[target_lvl.toNat + 1]?.getD 0#32).setWidth 64, ?_, hmin,
                        btRawMem_repack rfl hm0⟩
                      rw [hget_fbv]

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
