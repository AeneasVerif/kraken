/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Top-Level Attach, Flush/Defrag & Tail Proofs (`Proofs.Congruence.CongTopAttach`)

FrameCalc V2 WP proofs for the three extracted sub-trees of `kissat_congruence`:
1. `cg_attach_loop_{expr,wp}`: non-satisfied large clause occurrence attachment.
2. `cg_flush_defrag_{expr,wp}`: non-binary watch flushing and conditional `defrag_vectors`.
3. `cg_tail_{expr,wp}`: `tarjan_mark` clearing, `forward_subsume`, and final exit status.
Zero `FullMem`, zero `public section`, zero `Proof.*`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. `cg_attach_loop_expr` and `cg_attach_loop_wp` -/

@[expose] public def cg_attach_loop_expr {V : Ty → Type} {L : List Ty → Type}
    (h pArena pVals nlits : V i64) (k_after : Expr V L [i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  .group (sig := [[i64, .bool]]) (fun Js => .cons (fun p =>
    .group (sig := [[]]) (fun _ => .cons (fun _ => k_after) .nil) fun Js_1 =>
    .let_ ⟨.add i64, (.var h, (.imm 48, ()))⟩ fun p_1 =>
    .load i64 (.var p_1.1) fun ld =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p.1, (.var ld, ()))⟩ fun p_2 =>
    .jnz (.var p_2.1)
      (.jnz (.var p.2.1)
        (ld32 pArena p.1 fun ld_hdr =>
         .let_ ⟨.add i64, (.var p.1, (.imm 2, ()))⟩ fun p_5 =>
         ld32 pArena p_5.1 fun ld_sz =>
         .let_ ⟨.trunc 64 32, (.var p.1, ())⟩ fun p_8 =>
         .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
           (.var h, (.var p_8.1, ())) fun p_9 =>
         .let_ ⟨.zext 32 64, (.var p_9.1, ())⟩ fun p_10 =>
         .group (sig := [[.bool]]) (fun _ => .cons (fun q =>
            .jump Js.1 (.var p_10.1, (.var q.1, ()))) .nil) fun Jatt2 =>
         .let_ ⟨.and i32, (.var ld_hdr, (.imm 524288, ()))⟩ fun p_11 =>
         .let_ ⟨.cmp .eq i32 .bool rfl, (.var p_11.1, (.imm 0, ()))⟩ fun p_12 =>
         .jnz (.var p_12.1)
           (.let_ ⟨.cmp .uge i32 .bool rfl, (.var ld_sz, (.imm 3, ()))⟩ fun p_13 =>
            .jnz (.var p_13.1)
              (.group (sig := [[.bool, i32]]) (fun _ => .cons (fun q =>
                 .group (sig := [[.bool, i32]]) (fun _ => .cons (fun r =>
                    .jump Jatt2.1 (.var r.1, ())) .nil) fun Jatt3 =>
                 .jnz (.var q.1)
                   (.let_ ⟨.mul i64, (.var p.1, (.imm 4, ()))⟩ fun a1 =>
                    .let_ ⟨.add i64, (.var pArena, (.var a1.1, ()))⟩ fun a2 =>
                    .let_ ⟨.or i32, (.var ld_hdr, (.imm 524288, ()))⟩ fun a3 =>
                    .store (t := i32) (.var a3.1) (.var a2.1)
                      (.let_ ⟨.add i64, (.var h, (.imm 472, ()))⟩ fun g1 =>
                       .load i64 (.var g1.1) fun ld_g =>
                       .let_ ⟨.add i64, (.var ld_g, (.imm 3, ()))⟩ fun g2 =>
                       .let_ ⟨.zext 32 64, (.var ld_sz, ())⟩ fun g3 =>
                       .let_ ⟨.add i64, (.var g2.1, (.var g3.1, ()))⟩ fun g4 =>
                       .let_ ⟨.add i64, (.var h, (.imm 472, ()))⟩ fun g5 =>
                       .store (t := i64) (.var g4.1) (.var g5.1)
                         (.jump Jatt3.1 (.var p.2.1, (.var q.2.1, ())))))
                   (.let_ ⟨.and i32, (.var ld_sz, (.imm 2147483647, ()))⟩ fun w0p =>
                    .group (sig := [[.bool, i32]]) (fun _ => .cons (fun r =>
                       .jump Jatt3.1 (.var r.1, (.var r.2.1, ()))) .nil) fun Jps =>
                    .group (sig := [[i32]]) (fun Jk => .cons (fun pk =>
                       .let_ ⟨.cmp .ult i32 .bool rfl, (.var pk.1, (.var ld_sz, ()))⟩ fun c1 =>
                       .jnz (.var c1.1)
                         (.let_ ⟨.add i64, (.var p.1, (.imm 3, ()))⟩ fun l1 =>
                          .let_ ⟨.zext 32 64, (.var pk.1, ())⟩ fun l2 =>
                          .let_ ⟨.add i64, (.var l1.1, (.var l2.1, ()))⟩ fun l3 =>
                          ld32 pArena l3.1 fun cl =>
                          .let_ ⟨.trunc 64 32, (.var p.1, ())⟩ fun cr32 =>
                          .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                            "kissat_push_watch"
                            (.var h, (.var cl, (.var w0p.1, (.var cr32.1, (.imm 2, ())))))
                            fun ok =>
                          .jnz (.var ok.1)
                            (.let_ ⟨.add i32, (.var pk.1, (.imm 1, ()))⟩ fun pk1 =>
                             .jump Jk.1 (.var pk1.1, ()))
                            (.let_ ⟨.add i64, (.var h, (.imm 760, ()))⟩ fun o1 =>
                             .store (t := i64) (.imm 0) (.var o1.1)
                               (.jump Jps.1 (.imm false, (.var pk.1, ())))))
                         (.jump Jps.1 (.var p.2.1, (.var pk.1, ())))) .nil)
                      fun Jk => .jump Jk.1 (.imm 0, ()))) .nil)
               fun Jsat =>
               .group (sig := [[i32]]) (fun Jk => .cons (fun pk =>
                  .let_ ⟨.cmp .ult i32 .bool rfl, (.var pk.1, (.var ld_sz, ()))⟩ fun c1 =>
                  .jnz (.var c1.1)
                    (.let_ ⟨.add i64, (.var p.1, (.imm 3, ()))⟩ fun l1 =>
                     .let_ ⟨.zext 32 64, (.var pk.1, ())⟩ fun l2 =>
                     .let_ ⟨.add i64, (.var l1.1, (.var l2.1, ()))⟩ fun l3 =>
                     ld32 pArena l3.1 fun cl =>
                     .group (sig := [[]]) (fun _ => .cons (fun _ =>
                        .let_ ⟨.add i32, (.var pk.1, (.imm 1, ()))⟩ fun pk1 =>
                        .jump Jk.1 (.var pk1.1, ())) .nil) fun Jks =>
                     .let_ ⟨.zext 32 64, (.var cl, ())⟩ fun cl64 =>
                     .let_ ⟨.cmp .ult i64 .bool rfl, (.var cl64.1, (.var nlits, ()))⟩ fun cn =>
                     .jnz (.var cn.1)
                       (.let_ ⟨.zext 32 64, (.var cl, ())⟩ fun vc1 =>
                        .let_ ⟨.add i64, (.var pVals, (.var vc1.1, ()))⟩ fun vc2 =>
                        .load i8 (.var vc2.1) fun vld =>
                        .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z0 =>
                        .let_ ⟨.sext 8 32, (.var vld, ())⟩ fun sv1 =>
                        .let_ ⟨.sext 8 32, (.var z0.1, ())⟩ fun sv2 =>
                        .let_ ⟨.cmp .sgt i32 .bool rfl, (.var sv1.1, (.var sv2.1, ()))⟩ fun cs =>
                        .jnz (.var cs.1) (.jump Jsat.1 (.imm true, (.var pk.1, ())))
                          (.jump Jks.1 ()))
                       (.jump Jks.1 ()))
                    (.jump Jsat.1 (.imm false, (.var pk.1, ())))) .nil)
                 fun Jk => .jump Jk.1 (.imm 0, ()))
              (.jump Jatt2.1 (.var p.2.1, ())))
           (.jump Jatt2.1 (.var p.2.1, ())))
        (.jump Js_1.1 ()))
      (.jump Js_1.1 ()))
    .nil) fun Js => .jump Js.1 (.imm 0, (.imm true, ()))

private theorem cg_att_w0p_props {sz : BitVec 32} (h3 : 3 ≤ sz.toNat) (hlt : sz.toNat < 2 ^ 31) :
    let w0p := sz &&& 0x7FFFFFFF#32
    (w0p &&& 0x80000000#32) = 0#32 ∧ w0p ≠ 0xFFFFFFFF#32 ∧ 3 ≤ w0p.toNat := by
  intro w0p
  have hw_eq : w0p = sz := by
    apply BitVec.eq_of_toNat_eq; dsimp only [w0p]; rw [BitVec.toNat_and]
    have h21 : (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 := rfl
    rw [h21, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  rw [hw_eq]
  have hlt32 : sz.toNat < 2 ^ 31 := hlt
  have hm : (sz &&& 0x80000000#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
    simp only [BitVec.toNat_and, Nat.testBit_and,
      show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl,
      Nat.testBit_two_pow, BitVec.toNat_zero, Nat.zero_testBit]
    by_cases h31 : i = 31
    · subst h31; simp [Nat.testBit_lt_two_pow hlt32]
    · simp [Ne.symm h31]
  exact ⟨hm, fun h => by rw [h] at hm; revert hm; decide, h3⟩

private def CgAttPres (vsa vsb : ArrVals) : Prop :=
  vsb.lit_mark = vsa.lit_mark ∧ vsb.scratch_buf = vsa.scratch_buf

private theorem cg_attPres_pushWatch {vsb : ArrVals} {wvec' wstk' wsort' : List (BitVec 32)} :
    CgAttPres vsb
      (cgOverlay watchPushArrs (((vsb.set .watch_vec wvec').set .watch_stk wstk').set .wsort
        wsort') vsb) :=
  ⟨cgOverlay_not_mem (sub := watchPushArrs) (a := .lit_mark) (by decide),
   cgOverlay_not_mem (sub := watchPushArrs) (a := .scratch_buf) (by decide)⟩

private theorem cg_attach_step_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ma : Mem 64}
    {hp : BitVec 64} {ap : BitVec 64} {att_ok : Bool} {nlits : Val i64}
    (hcfg : ha.CfgEq h0)
    (hal : ha.arena_len = h0.arena_len)
    (hnlits : nlits.toNat = 2 * h0.cur_vars.toNat)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (_hap_lt : ap.toNat < ha.arena_len.toNat)
    (hap_ref : ap.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hAtt : Bool → BitVec 64 → Cont [i64, .bool])
    (hCont : ∀ (att' : Bool) (ap' : Val i64) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      hb.CfgEq h0 → hb.arena_len = h0.arena_len → CgAttPres vsa vsb →
      ap.toNat < ap'.toNat → ap'.toNat ≤ h0.arena_len.toNat →
      (ap'.toNat = h0.arena_len.toNat ∨ ap'.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) →
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
      wp Γ Q X (.jump (hAtt att' ap') (.var ap', (.var att', ()))) mb) :
    wp Γ Q X (
      let ld32 (b idx : Val i64) (k : Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
        .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
        .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
      ld32 h0.arena ap fun ld_hdr =>
      .let_ ⟨.add i64, (.var ap, (.imm 2, ()))⟩ fun p_5 =>
      ld32 h0.arena p_5.1 fun ld_sz =>
      .let_ ⟨.trunc 64 32, (.var ap, ())⟩ fun p_8 =>
      .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
        (.var hp, (.var p_8.1, ())) fun p_9 =>
      .let_ ⟨.zext 32 64, (.var p_9.1, ())⟩ fun p_10 =>
      .group (sig := [[.bool]]) (fun _ => .cons (fun q =>
         .jump (hAtt q.1 p_10.1) (.var p_10.1, (.var q.1, ()))) .nil) fun Jatt2 =>
      .let_ ⟨.and i32, (.var ld_hdr, (.imm 524288, ()))⟩ fun p_11 =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (.var p_11.1, (.imm 0, ()))⟩ fun p_12 =>
      .jnz (.var p_12.1)
        (.let_ ⟨.cmp .uge i32 .bool rfl, (.var ld_sz, (.imm 3, ()))⟩ fun p_13 =>
         .jnz (.var p_13.1)
           (.group (sig := [[.bool, i32]]) (fun _ => .cons (fun q =>
              .group (sig := [[.bool, i32]]) (fun _ => .cons (fun r =>
                 .jump Jatt2.1 (.var r.1, ())) .nil) fun Jatt3 =>
              .jnz (.var q.1)
                (.let_ ⟨.mul i64, (.var ap, (.imm 4, ()))⟩ fun a1 =>
                 .let_ ⟨.add i64, (.var h0.arena, (.var a1.1, ()))⟩ fun a2 =>
                 .let_ ⟨.or i32, (.var ld_hdr, (.imm 524288, ()))⟩ fun a3 =>
                 .store (t := i32) (.var a3.1) (.var a2.1)
                   (.let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun g1 =>
                    .load i64 (.var g1.1) fun ld_g =>
                    .let_ ⟨.add i64, (.var ld_g, (.imm 3, ()))⟩ fun g2 =>
                    .let_ ⟨.zext 32 64, (.var ld_sz, ())⟩ fun g3 =>
                    .let_ ⟨.add i64, (.var g2.1, (.var g3.1, ()))⟩ fun g4 =>
                    .let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun g5 =>
                    .store (t := i64) (.var g4.1) (.var g5.1)
                      (.jump Jatt3.1 (.var att_ok, (.var q.2.1, ())))))
                (.let_ ⟨.and i32, (.var ld_sz, (.imm 2147483647, ()))⟩ fun w0p =>
                 .group (sig := [[.bool, i32]]) (fun _ => .cons (fun r =>
                    .jump Jatt3.1 (.var r.1, (.var r.2.1, ()))) .nil) fun Jps =>
                 .group (sig := [[i32]]) (fun Jk => .cons (fun pk =>
                    .let_ ⟨.cmp .ult i32 .bool rfl, (.var pk.1, (.var ld_sz, ()))⟩ fun c1 =>
                    .jnz (.var c1.1)
                      (.let_ ⟨.add i64, (.var ap, (.imm 3, ()))⟩ fun l1 =>
                       .let_ ⟨.zext 32 64, (.var pk.1, ())⟩ fun l2 =>
                       .let_ ⟨.add i64, (.var l1.1, (.var l2.1, ()))⟩ fun l3 =>
                       ld32 h0.arena l3.1 fun cl =>
                       .let_ ⟨.trunc 64 32, (.var ap, ())⟩ fun cr32 =>
                       .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                         "kissat_push_watch"
                         (.var hp, (.var cl, (.var w0p.1, (.var cr32.1, (.imm 2, ())))))
                         fun ok =>
                       .jnz (.var ok.1)
                         (.let_ ⟨.add i32, (.var pk.1, (.imm 1, ()))⟩ fun pk1 =>
                          .jump Jk.1 (.var pk1.1, ()))
                         (.let_ ⟨.add i64, (.var hp, (.imm 760, ()))⟩ fun o1 =>
                          .store (t := i64) (.imm 0) (.var o1.1)
                            (.jump Jps.1 (.imm false, (.var pk.1, ())))))
                      (.jump Jps.1 (.var att_ok, (.var pk.1, ())))) .nil)
                   fun Jk => .jump Jk.1 (.imm 0, ()))) .nil)
            fun Jsat =>
            .group (sig := [[i32]]) (fun Jk => .cons (fun pk =>
               .let_ ⟨.cmp .ult i32 .bool rfl, (.var pk.1, (.var ld_sz, ()))⟩ fun c1 =>
               .jnz (.var c1.1)
                 (.let_ ⟨.add i64, (.var ap, (.imm 3, ()))⟩ fun l1 =>
                  .let_ ⟨.zext 32 64, (.var pk.1, ())⟩ fun l2 =>
                  .let_ ⟨.add i64, (.var l1.1, (.var l2.1, ()))⟩ fun l3 =>
                  ld32 h0.arena l3.1 fun cl =>
                  .group (sig := [[]]) (fun _ => .cons (fun _ =>
                     .let_ ⟨.add i32, (.var pk.1, (.imm 1, ()))⟩ fun pk1 =>
                     .jump Jk.1 (.var pk1.1, ())) .nil) fun Jks =>
                  .let_ ⟨.zext 32 64, (.var cl, ())⟩ fun cl64 =>
                  .let_ ⟨.cmp .ult i64 .bool rfl, (.var cl64.1, (.var nlits, ()))⟩ fun cn =>
                  .jnz (.var cn.1)
                    (.let_ ⟨.zext 32 64, (.var cl, ())⟩ fun vc1 =>
                     .let_ ⟨.add i64, (.var h0.values, (.var vc1.1, ()))⟩ fun vc2 =>
                     .load i8 (.var vc2.1) fun vld =>
                     .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z0 =>
                     .let_ ⟨.sext 8 32, (.var vld, ())⟩ fun sv1 =>
                     .let_ ⟨.sext 8 32, (.var z0.1, ())⟩ fun sv2 =>
                     .let_ ⟨.cmp .sgt i32 .bool rfl, (.var sv1.1, (.var sv2.1, ()))⟩ fun cs =>
                     .jnz (.var cs.1) (.jump Jsat.1 (.imm true, (.var pk.1, ())))
                       (.jump Jks.1 ()))
                    (.jump Jks.1 ()))
                 (.jump Jsat.1 (.imm false, (.var pk.1, ())))) .nil)
              fun Jk => .jump Jk.1 (.imm 0, ()))
           (.jump Jatt2.1 (.var att_ok, ())))
        (.jump Jatt2.1 (.var att_ok, ()))) ma := by
  have hac := hsta.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hmx := hsta.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hap_mem : ap.toNat ∈ arenaClauseRefs vsa.arena ha.arena_len.toNat := by
    rw [hsta.arena_refs]; exact hap_ref
  have hwf := hsta.core.witness.arena.refs_wf ap.toNat hap_mem
  have har_len : vsa.arena.length = ha.arena_cap.toNat := hsta.arr_lens .arena (by decide)
  have hval_len : vsa.values.length = 2 * ha.max_vars.toNat := hsta.arr_lens .values (by decide)
  have har_le := hsta.core.bounds.arena_len_le
  have har_e : h0.arena = ha.arena :=
    show h0.cfg.arena = ha.cfg.arena from congrArg FullHdrCfg.arena hcfg
  have hval_e : h0.values = ha.values :=
    show h0.cfg.values = ha.cfg.values from congrArg FullHdrCfg.values hcfg
  have hcv_e : h0.cur_vars = ha.cur_vars := hsta.hdr.cur_vars.symm
  have hcv_le := hsta.core.bounds.cur_vars_le
  have hap0 : ap.toNat < vsa.arena.length := by omega
  have hap2 : ap.toNat + 2 < vsa.arena.length := by omega
  have hap_w32 : (ap.setWidth 32).toNat = ap.toNat := by
    change ap.toNat % 4294967296 = ap.toNat; exact Nat.mod_eq_of_lt (by omega)
  let ncr := BitVec.ofNat 32 (arenaNextOff vsa.arena ha.arena_len.toNat (ap.setWidth 32).toNat)
  have hnxt_bnd := arenaNextOff_bounds (ar := vsa.arena) (alen := ha.arena_len.toNat)
    (cref := ap.toNat) hwf.1
  have hncr64_nat : (ncr.setWidth 64).toNat =
      arenaNextOff vsa.arena ha.arena_len.toNat ap.toNat := by
    dsimp only [ncr]; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hap_w32,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hncr_ref := cg_arenaClauseRefs_next_or_end hsta.core.witness.arena hap_mem
  have hm_ar : (Eq (ha.At hp) ⋆ array (t := i32) ha.arena vsa.arena ⋆
      ArrSet ha (congAllArrs.filter (· ∉ [.arena])) vsa ⋆ R) ma := by
    rw [cg_carve_arena] at hma; framecalc
  rw [har_e, hval_e]
  sym =>
    fsteps_nogrp
    · ftactic =>
        c0_hcall hNext
        refine ⟨ha, vsa.arena, ArrSet ha (congAllArrs.filter (· ∉ [.arena])) vsa ⋆ R,
          cg_arenaOk_of_dense hsta.core.bounds har_len, ?_, ?_⟩
        · framecalc using hm_ar
        · have hm_back : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma := by
            rw [cg_carve_arena]; framecalc using hm_ar
          clear hma hm_ar
          let hdr := vsa.arena[ap.toNat]'hap0
          have hap2_n : (ap + 2).toNat = ap.toNat + 2 := by bv_omega
          let sz := vsa.arena[(ap + 2).toNat]'(by rw [hap2_n]; exact hap2)
          have hsz_e : sz = vsa.arena[ap.toNat + 2]'hap2 := by dsimp only [sz]; congr 1
          have hJatt2 : ∀ (q : Bool) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
              hb.CfgEq h0 → hb.arena_len = h0.arena_len → CgAttPres vsa vsb →
              CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
              (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
              wp Γ Q X (@Expr.jump Val Cont [i64] [i64, .bool] (hAtt q (ncr.setWidth 64))
                (Arg.var (V := Val) (ncr.setWidth 64), (Arg.var (V := Val) q, ()))) mb := by
            intro q hb vsb mb hcfgb halb hpb hstb hmb
            exact hCont q (ncr.setWidth 64) hb vsb mb hcfgb halb hpb
              (by rw [hncr64_nat]; have := hnxt_bnd.1; omega)
              (by rw [hncr64_nat, ← hal]; exact hnxt_bnd.2)
              (by
                rw [hncr64_nat]
                rcases hncr_ref with heq | hmem
                · exact Or.inl (heq.trans (congrArg BitVec.toNat hal))
                · exact Or.inr (hsta.arena_refs ▸ hmem))
              hstb hmb
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [.bool])
                (fun (q, ()) mj => ∃ hb vsb, hb.CfgEq h0 ∧ hb.arena_len = h0.arena_len ∧
                  CgAttPres vsa vsb ∧ CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
                  (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mj) ?_ ?_
              · intro _ ⟨q, ()⟩ mj ⟨hb, vsb, hcb, halb, hpb, hstb, hmj⟩
                sym =>
                  fsteps_nogrp
                  ftactic => exact hJatt2 q hb vsb mj hcb halb hpb hstb hmj
              · intro Jatt2 hJatt2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hng : arenaClauseGarb vsa.arena ap.toNat = false := by
                        unfold arenaClauseGarb arenaHdr
                        rw [List.getElem?_eq_getElem hap0, Option.getD_some]
                        have hz : (vsa.arena[ap.toNat]'hap0 &&& 524288#32) = 0#32 := by
                          dsimp only [hdr] at *; bv_omega
                        simp [hz]
                      have hsz_eq : arenaClauseSize vsa.arena ap.toNat = sz.toNat := by
                        unfold arenaClauseSize
                        rw [List.getElem?_eq_getElem hap2, Option.getD_some, hsz_e]
                      have hsz_ge3 : 3 ≤ sz.toNat := by bv_omega
                      have hbd_sz : ap.toNat + 3 + sz.toNat ≤ vsa.arena.length := by
                        rw [← hsz_eq]; have := hwf.2.2.1; omega
                      have hsz_lt31 : sz.toNat < 2 ^ 31 := by omega
                      refine wp_join_group (ts := [.bool, i32]) (fun (sat, _k, ()) ms =>
                          (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ms)
                        ?_ ?_
                      · intro _ ⟨sat, _k, ()⟩ ms hms
                        refine wp_join_group (ts := [.bool, i32])
                          (fun (att', _k2, ()) mj =>
                            ∃ hb vsb, hb.CfgEq h0 ∧ hb.arena_len = h0.arena_len ∧
                              CgAttPres vsa vsb ∧ CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
                              (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mj)
                          ?_ ?_
                        · intro _ ⟨att', _k2, ()⟩ mj ⟨hb, vsb, hcb, halb, hpb, hstb, hmj⟩
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨hb, vsb, hcb, halb, hpb, hstb, hmj⟩
                        · intro Jatt3 hJatt3
                          cases sat
                          · sym =>
                              fsteps_nogrp
                              ftactic =>
                                let w0p := sz &&& 2147483647
                                have hw0p := cg_att_w0p_props hsz_ge3 hsz_lt31
                                refine wp_join_group (ts := [.bool, i32])
                                  (fun (att', _k2, ()) mp =>
                                    ∃ hb vsb, hb.CfgEq h0 ∧ hb.arena_len = h0.arena_len ∧
                                      CgAttPres vsa vsb ∧
                                      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
                                      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mp)
                                  ?_ ?_
                                · intro _ ⟨att', k2, ()⟩ mp ⟨hb, vsb, hcb, halb, hpb, hstb, hmp⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => exact ⟨hb, vsb, hcb, halb, hpb, hstb, hmp⟩
                                · intro Jps hJps
                                  refine wp_loop_inv (ts := [i32])
                                    (fun (pk, ()) mp => ∃ hb vsb,
                                      hb.CfgEq ha ∧ hb.arena_len = ha.arena_len ∧
                                      vsb.arena = vsa.arena ∧ CgAttPres vsa vsb ∧
                                      pk.toNat ≤ sz.toNat ∧
                                      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
                                      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mp)
                                    (fun (pk, ()) _ => sz.toNat - pk.toNat) ?_ ?_
                                  · intro Jk hJk
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => exact ⟨ha, vsa, rfl, rfl, rfl, ⟨rfl, rfl⟩,
                                        Nat.zero_le _, hsta, hms⟩
                                  · intro Jk ⟨pk, ()⟩ mp ⟨hb, vsb, hcb, halb, harb, hpb, hpk_le,
                                      hstb, hmp⟩ ihk
                                    have hm_b_ar : (Eq (hb.At hp) ⋆
                                        array (t := i32) hb.arena vsb.arena ⋆
                                        ArrSet hb (congAllArrs.filter (· ∉ [.arena])) vsb ⋆ R)
                                        mp := by
                                      rw [cg_carve_arena] at hmp; framecalc
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          c0_hcall hWatchPush
                                          have hpk_lt : pk.toNat < sz.toNat := by
                                            rw [hsz_e]; bv_omega
                                          have hpk1 : (pk + 1).toNat = pk.toNat + 1 := by
                                            have := sz.isLt; bv_omega
                                          have hlt64 : ap.toNat + 3 + pk.toNat < 2 ^ 64 := by omega
                                          have hpk_n : (ap + 3 + pk.setWidth 64).toNat =
                                              ap.toNat + 3 + pk.toNat := by bv_omega
                                          have hpk_ar : (ap + 3 + pk.setWidth 64).toNat <
                                              vsb.arena.length := by
                                            rw [hpk_n, harb]; omega
                                          have hap32_lt : (ap.setWidth 32).toNat < 0x80000000 := by
                                            rw [hap_w32]; omega
                                          have hap_ref_b : (ap.setWidth 32).toNat ∈
                                              arenaClauseRefs vsb.arena hb.arena_len.toNat := by
                                            rw [hap_w32, halb, harb]; exact hap_mem
                                          have hmp_wp : (Eq (hb.At hp) ⋆
                                              ArrSet hb watchPushArrs vsb ⋆
                                              (ArrSet hb (congAllArrs.filter
                                                (· ∉ watchPushArrs)) vsb ⋆ R)) mp := by
                                            rw [cg_carve_watchPush] at hmp; framecalc using hmp
                                          have hcl_ar : vsb.arena[(ap + 3 +
                                              pk.setWidth 64).toNat]'hpk_ar =
                                              vsb.arena[(ap.toNat + 3 + pk.toNat)]'(by
                                                rw [harb]; omega) := by
                                            congr 1
                                          have hw0_e : ∀ p, vsa.arena[ap.toNat + 2]'p &&&
                                              2147483647 = w0p := fun p => by
                                            simp only [w0p, hsz_e]
                                          refine ⟨hb, vsb, ArrSet hb (congAllArrs.filter
                                              (· ∉ watchPushArrs)) vsb ⋆ R,
                                            cg_watchHdrBounds_of_denseHdr hstb.core.bounds,
                                            (fun _ ha => hstb.arr_lens _
                                              (watchPushArrs_sub_all ha)),
                                            ?_, fun h => absurd h (by decide),
                                            fun _ => ⟨by rw [hw0_e _]; exact hw0p.2.1,
                                              fun h => by rw [h] at hap32_lt; simp at hap32_lt⟩,
                                            ?_, fun ok wvec' wstk' wsort' wlen' wu' mp' hwb'
                                              hlen_wp hlay' hoth hok_t hok_f hmp' => ?_⟩
                                          · have hwt := hstb.core.witness.watches
                                            have hwt' : DenseWatchesInv F_cur hb.cur_vars.toNat
                                                hb.arena_len.toNat hb.wlen.toNat vsb.arena
                                                vsb.watch_vec vsb.watch_stk := by
                                              unfold ModeWatchesInv at hwt
                                              simpa [hstb.core.dense_nonzero] using hwt
                                            exact hwt'.layout
                                          · framecalc using hmp_wp
                                          · let h' := pushWatchHdr hb wlen' wu'
                                            let vs_wp := ((vsb.set .watch_vec wvec').set
                                              .watch_stk wstk').set .wsort wsort'
                                            let vs' := cgOverlay watchPushArrs vs_wp vsb
                                            have hst' := cg_coreState_of_pushWatch hstb hwb'
                                              hlen_wp hlay' hoth
                                              (fun ht => by
                                                obtain ⟨h1, _, h3, h4, h5, h6⟩ := hok_t ht
                                                refine ⟨h1, h3, h4, ?_, h6 rfl⟩
                                                have hsz_and : sz &&& 2147483647#32 =
                                                    vsa.arena[ap.toNat + 2] &&& 2147483647 :=
                                                  congrArg (· &&& 2147483647#32) hsz_e
                                                rw [hsz_and]; exact h5)
                                              (fun hf hl => (hok_f hf).1 hl)
                                              ⟨hw0p.1, hap32_lt, hap_ref_b, hw0p.2.2⟩
                                            clear hmp hm_b_ar hmp_wp
                                            have hmp_all : (Eq (h'.At hp) ⋆
                                                ArrSet h' congAllArrs vs' ⋆ R) mp' := by
                                              dsimp only [h', vs_wp, vs']
                                              rw [cgOverlay_arrSet watchPushArrs_sub_all
                                                congAllArrs_nodup (by decide)]
                                              have hres_eq : ArrSet (pushWatchHdr hb wlen' wu')
                                                    (congAllArrs.filter (· ∉ watchPushArrs)) vsb =
                                                  ArrSet hb (congAllArrs.filter
                                                    (· ∉ watchPushArrs)) vsb :=
                                                ArrSet.congr_hdr
                                                  (rfl : (pushWatchHdr hb wlen' wu').CfgEq hb)
                                              rw [hres_eq]
                                              simpa only [FullHdr.At, Std.ExtHashMap.sep_assoc]
                                                using hmp'
                                            clear hmp'
                                            have hpk1_le : (pk + 1).toNat ≤ sz.toNat := by
                                              rw [hpk1]; exact hpk_lt
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  rw [hpk1]
                                                  exact Nat.sub_lt_sub_left hpk_lt
                                                    (Nat.lt_succ_self _)
                                              · ftactic =>
                                                  have hpr : CgAttPres vsa vs' :=
                                                    ⟨cg_attPres_pushWatch.1.trans hpb.1,
                                                     cg_attPres_pushWatch.2.trans hpb.2⟩
                                                  exact ⟨h', vs', hcb, halb,
                                                    (cgOverlay_not_mem (a := .arena)
                                                      (by decide)).trans harb,
                                                    hpr, hpk1_le, hst', hmp_all⟩
                                              · ftactic =>
                                                  have hpr : CgAttPres vsa vs' :=
                                                    ⟨cg_attPres_pushWatch.1.trans hpb.1,
                                                     cg_attPres_pushWatch.2.trans hpb.2⟩
                                                  have hst_oom := cg_coreState_with_oom0 hst'
                                                  have hcb' : (h'.set_oom 0#64).CfgEq h0 :=
                                                    hcfg.trans (hcb.trans (rfl : h'.CfgEq hb))
                                                  refine ⟨h'.set_oom 0#64, vs', hcb',
                                                    hst_oom.hdr.arena_len, hpr, hst_oom, ?_⟩
                                                  rw [ArrSet.congr_hdr (h := h'.set_oom 0#64)
                                                    (h' := h') rfl]; fold_pk; framecalc
                                      · ftactic =>
                                          exact ⟨hb, vsb, hcfg.trans hcb, halb.trans hal, hpb,
                                            hstb, hmp⟩
                          · have hm_ar1 : (Eq (ha.At hp) ⋆ array (t := i32) ha.arena vsa.arena ⋆
                                ArrSet ha (congAllArrs.filter (· ∉ [.arena])) vsa ⋆ R) ms := by
                              dsimp only at hms
                              rw [cg_carve_arena] at hms; framecalc using hms
                            clear hms
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                have hst_mg := cg_coreState_markGarb hsta hap_mem hap0
                                  (ha.arena_garbage + 3 + sz.setWidth 64)
                                let vs_mg := vsa.set .arena
                                  (vsa.arena.set ap.toNat ((vsa.arena[ap.toNat]'hap0) ||| 524288))
                                refine ⟨ha.set_arena_garbage
                                    (ha.arena_garbage + 3 + sz.setWidth 64),
                                  vs_mg, show (ha.set_arena_garbage _).CfgEq h0 from hcfg,
                                  hal, ⟨rfl, rfl⟩, hst_mg, ?_⟩
                                rw [cg_carve_arena]
                                have hres_mg : ArrSet (ha.set_arena_garbage
                                      (ha.arena_garbage + 3 + sz.setWidth 64))
                                    (congAllArrs.filter (· ∉ [.arena])) vs_mg =
                                    ArrSet ha (congAllArrs.filter (· ∉ [.arena])) vsa := by
                                  rw [ArrSet.congr_hdr (rfl : (ha.set_arena_garbage _).CfgEq ha)]
                                  exact ArrSet.congr_vals fun b hb => by
                                    have hf := (List.mem_filter.mp hb).2
                                    simp only [decide_eq_true_eq] at hf
                                    exact ArrVals.get_set_ne vsa (fun he =>
                                      hf (by subst he; decide)) _
                                rw [hres_mg]; fold_pk
                                have har_g : (ha.set_arena_garbage
                                      (ha.arena_garbage + 3 + sz.setWidth 64)).arena =
                                    ha.arena := rfl
                                rw [har_g]; dsimp only [vs_mg, ArrVals.set]; rw [hsz_e]
                                framecalc
                      · intro Jsat hJsat
                        refine wp_loop_inv (ts := [i32])
                          (fun (pk, ()) mk =>
                            (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) mk ∧
                              pk.toNat ≤ sz.toNat)
                          (fun (pk, ()) _ => sz.toNat - pk.toNat) ?_ ?_
                        · intro Jk hJk
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨hm_back, Nat.zero_le _⟩
                        · intro Jk ⟨pk, ()⟩ mk ⟨hmk, hpk_le⟩ ihk
                          have hm_av : (Eq (ha.At hp) ⋆ array (t := i32) ha.arena vsa.arena ⋆
                              array (t := i8) ha.values vsa.values ⋆
                              ArrSet ha (congAllArrs.filter (· ∉ [.arena, .values])) vsa ⋆ R)
                              mk := by
                            rw [cg_carve_attach] at hmk; framecalc
                          clear hmk
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hpk_lt : pk.toNat < sz.toNat := by rw [hsz_e]; bv_omega
                                have hlt64 : ap.toNat + 3 + pk.toNat < 2 ^ 64 := by omega
                                have hpk_n : (ap + 3 + pk.setWidth 64).toNat =
                                    ap.toNat + 3 + pk.toNat := by bv_omega
                                have hpk_ar : ap.toNat + pk.toNat + 3 < vsa.arena.length := by
                                  omega
                                have hpk1 : (pk + 1).toNat = pk.toNat + 1 := by
                                  have := sz.isLt; bv_omega
                                refine wp_join_group (ts := []) (fun () m =>
                                    (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) m) ?_ ?_
                                · intro _ () mk' hmk'
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rw [hpk1]
                                        exact Nat.sub_lt_sub_left hpk_lt (Nat.lt_succ_self _)
                                    · ftactic =>
                                        exact ⟨hmk', by rw [hpk1]; exact hpk_lt⟩
                                · intro Jks hJks
                                  sym =>
                                    fsteps_nogrp
                                    all_goals
                                      ftactic =>
                                        rw [cg_carve_attach]; framecalc
                            · ftactic =>
                                have hmk_back : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R)
                                    mk := by
                                  rw [cg_carve_attach]; framecalc
                                exact hmk_back
                  · ftactic => exact ⟨ha, vsa, hcfg, hal, ⟨rfl, rfl⟩, hsta, hm_back⟩
                  · ftactic => exact ⟨ha, vsa, hcfg, hal, ⟨rfl, rfl⟩, hsta, hm_back⟩

public theorem cg_attach_loop_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {hp : BitVec 64} {nlits : Val i64} {k_after : Expr Val Cont [i64]}
    (hnlits : nlits.toNat = 2 * h0.cur_vars.toNat)
    (hst0 : CongCoreState F0 F_cur congAllArrs h0 h0 vs0 vs0)
    (hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 congAllArrs vs0 ⋆ R) m0)
    (hk_after : ∀ h_att vs_att m_att,
      CongCoreState F0 F_cur congAllArrs h0 h_att vs0 vs_att →
      vs_att.lit_mark = vs0.lit_mark → vs_att.scratch_buf = vs0.scratch_buf →
      (Eq (h_att.At hp) ⋆ ArrSet h_att congAllArrs vs_att ⋆ R) m_att →
      wp Γ Q X k_after m_att) :
    wp Γ Q X (cg_attach_loop_expr hp h0.arena h0.values nlits k_after) m0 := by
  have har_le := hst0.core.bounds.arena_len_le
  have hac := hst0.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  unfold cg_attach_loop_expr
  refine wp_loop_inv (ts := [i64, .bool])
    (Inv := fun (ap, _att_ok, ()) ma => ∃ ha vsa,
      ha.CfgEq h0 ∧ ha.arena_len = h0.arena_len ∧
      ap.toNat ≤ h0.arena_len.toNat ∧
      (ap.toNat = h0.arena_len.toNat ∨ ap.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) ∧
      CgAttPres vs0 vsa ∧ CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa ∧
      (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (μ := fun (ap, _, ()) _ => h0.arena_len.toNat - ap.toNat)
    (fun Jap hJap => by
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨h0, vs0, rfl, rfl, Nat.zero_le _, ?_, ⟨rfl, rfl⟩, hst0, hm0⟩
          by_cases hz : 0 < h0.arena_len.toNat
          · exact Or.inr (cg_arenaClauseRefs_zero_mem hst0.core.witness.arena hz)
          · exact Or.inl (by change (0#64).toNat = h0.arena_len.toNat; simp; omega))
    fun Jap (ap, att_ok, ()) ma ⟨ha, vsa, hcfg, hal, hap_le, hap_ref, hpa, hsta, hma⟩ ihap => by
      refine wp_join_group
        (fun () m_att => ∃ hb vsb, CgAttPres vs0 vsb ∧
          CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
          (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) m_att)
        (fun _ () m_att ⟨hb, vsb, hpb, hstb, hm_att⟩ => by
          sym =>
            fsteps_nogrp
            ftactic => exact hk_after hb vsb m_att hstb hpb.1 hpb.2 hm_att)
        fun Jatt hJatt => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hap_lt : ap.toNat < ha.arena_len.toNat := by assumption
                have hap_lt0 : ap.toNat < h0.arena_len.toNat := hal ▸ hap_lt
                have hap_mem : ap.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
                  hap_ref.resolve_left (by omega)
                exact cg_attach_step_wp Γ hNext hWatchPush hcfg hal hnlits hsta hap_lt hap_mem hma
                  (fun att' ap' => Jap)
                  (fun att' ap' hb vsb mb hcb halb hpb hgt hle hmem hstb hmb =>
                    ihap (ap', att', ()) mb (by dsimp only; omega)
                      ⟨hb, vsb, hcb, halb, hle, hmem, ⟨hpb.1.trans hpa.1, hpb.2.trans hpa.2⟩,
                        hstb, hmb⟩)
            · ftactic => exact ⟨ha, vsa, hpa, hsta, hma⟩
            · ftactic => exact ⟨ha, vsa, hpa, hsta, hma⟩

/-! ## 2. `cg_flush_defrag_expr` and `cg_flush_defrag_wp` -/

@[expose] public def cg_flush_defrag_expr {V : Ty → Type} {L : List Ty → Type}
    (h nlits pWvec pWstk : V i64) (k_after : Expr V L [i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  .group (sig := [[i64]]) (fun Ji => .cons (fun pi =>
     .let_ ⟨.cmp .ult i64 .bool rfl, (.var pi.1, (.var nlits, ()))⟩ fun pc1 =>
     .jnz (.var pc1.1)
       (.let_ ⟨.shl i64, (.var pi.1, (.imm 1, ()))⟩ fun pw1 =>
        ld32 pWvec pw1.1 fun woff32 => .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
        .let_ ⟨.shl i64, (.var pi.1, (.imm 1, ()))⟩ fun pw2 =>
        .let_ ⟨.add i64, (.var pw2.1, (.imm 1, ()))⟩ fun pw3 =>
        ld32 pWvec pw3.1 fun wsz32 => .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
        .group (sig := [[]]) (fun _ => .cons (fun _ =>
           .let_ ⟨.add i64, (.var pi.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ()))
           .nil) fun Jocc =>
        .let_ ⟨.cmp .ugt i64 .bool rfl, (.var wsz.1, (.imm 0, ()))⟩ fun pc2 =>
        .jnz (.var pc2.1)
          (.let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
           .group (sig := [[i64, i64]]) (fun Jw => .cons (fun pw =>
             .let_ ⟨.cmp .ult i64 .bool rfl, (.var pw.1, (.var wend.1, ()))⟩ fun pwc =>
             .jnz (.var pwc.1)
               (ld32 pWstk pw.1 fun w0 =>
                .group (sig := [[i64, i64]]) (fun _ => .cons (fun pwif =>
                   .jump Jw.1 (.var pwif.1, (.var pwif.2.1, ()))) .nil) fun Jwif =>
                .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pm1 =>
                .let_ ⟨.cmp .ne i32 .bool rfl, (.var pm1.1, (.imm 0, ()))⟩ fun pm2 =>
                .jnz (.var pm2.1)
                  (.let_ ⟨.mul i64, (.var pw.2.1, (.imm 4, ()))⟩ fun pq1 =>
                   .let_ ⟨.add i64, (.var pWstk, (.var pq1.1, ()))⟩ fun pq2 =>
                   .store (t := i32) (.var w0) (.var pq2.1)
                     (.let_ ⟨.add i64, (.var pw.2.1, (.imm 1, ()))⟩ fun wq1 =>
                      .let_ ⟨.add i64, (.var pw.1, (.imm 1, ()))⟩ fun wp1 =>
                      .jump Jwif.1 (.var wp1.1, (.var wq1.1, ()))))
                  (.let_ ⟨.add i64, (.var pw.1, (.imm 2, ()))⟩ fun wp2 =>
                   .jump Jwif.1 (.var wp2.1, (.var pw.2.1, ()))))
               (.let_ ⟨.shl i64, (.var pi.1, (.imm 1, ()))⟩ fun q1 =>
                .let_ ⟨.add i64, (.var q1.1, (.imm 1, ()))⟩ fun q2 =>
                .let_ ⟨.mul i64, (.var q2.1, (.imm 4, ()))⟩ fun q3 =>
                .let_ ⟨.add i64, (.var pWvec, (.var q3.1, ()))⟩ fun q4 =>
                .let_ ⟨.sub i64, (.var pw.2.1, (.var woff.1, ()))⟩ fun q5 =>
                .let_ ⟨.trunc 64 32, (.var q5.1, ())⟩ fun q6 =>
                .store (t := i32) (.var q6.1) (.var q4.1)
                  (.group (sig := [[i64]]) (fun _ => .cons (fun _ => .jump Jocc.1 ()) .nil)
                   fun Jwu =>
                   .let_ ⟨.cmp .ult i64 .bool rfl, (.var pw.2.1, (.var wend.1, ()))⟩ fun qc =>
                   .jnz (.var qc.1)
                     (.let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu1 =>
                      .load i64 (.var pu1.1) fun wus =>
                      .let_ ⟨.sub i64, (.var wend.1, (.var pw.2.1, ()))⟩ fun pu2 =>
                      .let_ ⟨.add i64, (.var wus, (.var pu2.1, ()))⟩ fun pu3 =>
                      .let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu4 =>
                      .store (t := i64) (.var pu3.1) (.var pu4.1)
                        (.group (sig := [[i64]]) (fun Jf => .cons (fun pf =>
                           .let_ ⟨.cmp .ult i64 .bool rfl, (.var pf.1, (.var wend.1, ()))⟩
                           fun pfc => .jnz (.var pfc.1)
                             (.let_ ⟨.mul i64, (.var pf.1, (.imm 4, ()))⟩ fun pf1 =>
                              .let_ ⟨.add i64, (.var pWstk, (.var pf1.1, ()))⟩ fun pf2 =>
                              .store (t := i32) (.imm 4294967295) (.var pf2.1)
                                (.let_ ⟨.add i64, (.var pf.1, (.imm 1, ()))⟩ fun pf3 =>
                                 .jump Jf.1 (.var pf3.1, ())))
                             (.jump Jwu.1 (.var pf.1, ()))) .nil)
                         fun Jf => .jump Jf.1 (.var pw.2.1, ())))
                     (.jump Jwu.1 (.var pw.2.1, ()))))) .nil)
           fun Jw => .jump Jw.1 (.var woff.1, (.var woff.1, ())))
          (.jump Jocc.1 ()))
       (.group (sig := [[]]) (fun _ => .cons (fun _ => k_after) .nil) fun Jdf =>
        .let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun d1 =>
        .load i64 (.var d1.1) fun wu =>
        .let_ ⟨.mul i64, (.var wu, (.imm 2, ()))⟩ fun d2 =>
        .let_ ⟨.add i64, (.var h, (.imm 40, ()))⟩ fun d3 =>
        .load i64 (.var d3.1) fun wc =>
        .let_ ⟨.cmp .ugt i64 .bool rfl, (.var d2.1, (.var wc, ()))⟩ fun dc =>
        .jnz (.var dc.1)
          (.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (.var h, ())
            fun _ => .jump Jdf.1 ())
          (.jump Jdf.1 ())))
     .nil) fun Ji => .jump Ji.1 (.imm 0, ())

private theorem cg_flush_arrset_eq (hf : FullHdr) (vsf : ArrVals)
    (wus : BitVec 64) (idx : Nat) (v : BitVec 32) (wstk' : List (BitVec 32)) :
    ArrSet (hf.set_wusable wus) (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk]))
      ((vsf.set .watch_vec (vsf.watch_vec.set idx v)).set .watch_stk wstk') =
    ArrSet hf (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk])) vsf := by
  rw [ArrSet.congr_hdr (rfl : (hf.set_wusable wus).CfgEq hf)]
  exact ArrSet.congr_vals fun b hb => by
    have hf_b := (List.mem_filter.mp hb).2
    simp only [decide_eq_true_eq] at hf_b
    have h1 : b ≠ .watch_stk := fun e => hf_b (by subst e; decide)
    have h2 : b ≠ .watch_vec := fun e => hf_b (by subst e; decide)
    exact (ArrVals.get_set_ne _ h1 _).trans (ArrVals.get_set_ne _ h2 _)

public theorem cg_flush_defrag_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h5 : FullHdr} {vs0 vs5 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m5 : Mem 64}
    {hp : BitVec 64} {nlits : Val i64} {k_after : Expr Val Cont [i64]}
    (hnlits : nlits.toNat = 2 * h5.cur_vars.toNat)
    (hst5 : CongCoreState F0 F_cur congAllArrs h0 h5 vs0 vs5)
    (hm5 : (Eq (h5.At hp) ⋆ ArrSet h5 congAllArrs vs5 ⋆ R) m5)
    (hk_after : ∀ hd vsd md,
      CongCoreState F0 F_cur congAllArrs h0 hd vs0 vsd → vsd.lit_mark = vs5.lit_mark →
      (Eq (hd.At hp) ⋆ ArrSet hd congAllArrs vsd ⋆ R) md →
      wp Γ Q X k_after md) :
    wp Γ Q X (cg_flush_defrag_expr hp nlits h5.watch_vec h5.watch_stk k_after) m5 := by
  have hmx := hst5.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hwc := hst5.core.bounds.wcap_lt; unfold dimacsBound at hwc
  have hcv_le := hst5.core.bounds.cur_vars_le
  unfold cg_flush_defrag_expr
  refine wp_loop_inv (ts := [i64])
    (Inv := fun (li, ()) mf => ∃ hf vsf,
      hf.CfgEq h5 ∧ li.toNat ≤ 2 * h5.cur_vars.toNat ∧
      vsf.lit_mark = vs5.lit_mark ∧ CongCoreState F0 F_cur congAllArrs h0 hf vs0 vsf ∧
      (Eq (hf.At hp) ⋆ ArrSet hf congAllArrs vsf ⋆ R) mf)
    (μ := fun (li, ()) _ => 2 * h5.cur_vars.toNat - li.toNat)
    (fun Jfl hJfl => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨h5, vs5, rfl, Nat.zero_le _, rfl, hst5, hm5⟩)
    fun Jfl (li, ()) mf ⟨hf, vsf, hcfgf, hli_le, hlm_f, hstf, hmf⟩ ihfl => by
      have hm_fl : (Eq (hf.At hp) ⋆ array (t := i32) hf.watch_vec vsf.watch_vec ⋆
          array (t := i32) hf.watch_stk vsf.watch_stk ⋆
          ArrSet hf (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk])) vsf ⋆ R) mf := by
        rw [cg_carve_flush] at hmf; framecalc
      have hwv_e : h5.watch_vec = hf.watch_vec :=
        show h5.cfg.watch_vec = hf.cfg.watch_vec from congrArg FullHdrCfg.watch_vec hcfgf
      have hws_e : h5.watch_stk = hf.watch_stk :=
        show h5.cfg.watch_stk = hf.cfg.watch_stk from congrArg FullHdrCfg.watch_stk hcfgf
      have hcv_f : hf.cur_vars = h5.cur_vars := hstf.hdr.cur_vars.trans hst5.hdr.cur_vars.symm
      have hwc_f : hf.wcap = h5.wcap :=
        show hf.cfg.wcap = h5.cfg.wcap from (congrArg FullHdrCfg.wcap hcfgf).symm
      have hmv_f : hf.max_vars = h5.max_vars :=
        show hf.cfg.max_vars = h5.cfg.max_vars from (congrArg FullHdrCfg.max_vars hcfgf).symm
      dsimp only
      rw [hwv_e, hws_e]
      by_cases hli_lt : li.toNat < 2 * hf.cur_vars.toNat
      · have hli_lt5 : li.toNat < 2 * h5.cur_vars.toNat := hcv_f ▸ hli_lt
        have hli_nl : li.toNat < nlits.toNat := by omega
        have hli1 : (li + 1).toNat = li.toNat + 1 := by
          have := hstf.core.bounds.max_vars_lt; unfold dimacsBound at this; bv_omega
        have hwv_len : vsf.watch_vec.length = 4 * hf.max_vars.toNat :=
          hstf.arr_lens .watch_vec (by decide)
        have hws_len : vsf.watch_stk.length = hf.wcap.toNat :=
          hstf.arr_lens .watch_stk (by decide)
        have hli_wv0 : (li <<< 1).toNat = 2 * li.toNat := by
          have := hstf.core.bounds.max_vars_lt; unfold dimacsBound at this; bv_omega
        have hli_wv1 : (li <<< 1 + 1).toNat = 2 * li.toNat + 1 := by
          have := hstf.core.bounds.max_vars_lt; unfold dimacsBound at this; bv_omega
        have hli_2_len : 2 * li.toNat < vsf.watch_vec.length := by
          have := hstf.core.bounds.cur_vars_le; rw [hwv_len]; omega
        have hli_21_len : 2 * li.toNat + 1 < vsf.watch_vec.length := by
          have := hstf.core.bounds.cur_vars_le; rw [hwv_len]; omega
        have hdw_f : DenseWatchesInv F_cur hf.cur_vars.toNat hf.arena_len.toNat
            hf.wlen.toNat vsf.arena vsf.watch_vec vsf.watch_stk := by
          have hw := hstf.core.witness.watches
          unfold ModeWatchesInv at hw; simpa [hstf.core.dense_nonzero] using hw
        have hbd_f := hdw_f.layout.bounds li.toNat hli_lt
        have hwle_f := hstf.core.bounds.wlen_le
        let woff := (vsf.watch_vec[2 * li.toNat]'(by rw [hwv_len]; omega)).setWidth 64
        let wsz := (vsf.watch_vec[2 * li.toNat + 1]'(by rw [hwv_len]; omega)).setWidth 64
        have hwoff_n : woff.toNat = watchOff vsf.watch_vec li.toNat := by
          dsimp only [woff, watchOff]
          rw [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (by have := BitVec.isLt (vsf.watch_vec[2 * li.toNat]'(by
              rw [hwv_len]; omega)); omega),
            List.getElem?_eq_getElem (by rw [hwv_len]; omega), Option.getD_some]
        have hwsz_n : wsz.toNat = watchSize vsf.watch_vec li.toNat := by
          dsimp only [wsz, watchSize]
          rw [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (by have := BitVec.isLt (vsf.watch_vec[2 * li.toNat + 1]'(by
              rw [hwv_len]; omega)); omega),
            List.getElem?_eq_getElem (by rw [hwv_len]; omega), Option.getD_some]
        let wend := woff + wsz
        have hwend_n : wend.toNat = woff.toNat + wsz.toNat := by
          dsimp only [wend]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
            rw [hwoff_n, hwsz_n]; have := hbd_f; omega)]
        have hwend_le : wend.toNat ≤ vsf.watch_stk.length := by
          rw [hwend_n, hwoff_n, hwsz_n, hws_len]; have := hbd_f; omega
        have hwend_eq : (woff.setWidth 64 + wsz.setWidth 64) = wend := by rfl
        have hwoff_v : woff.toNat = vsf.watch_vec[2 * li.toNat].toNat := by
          dsimp only [woff]
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        have hwsz_v : wsz.toNat = vsf.watch_vec[2 * li.toNat + 1].toNat := by
          dsimp only [wsz]
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        have hwend_v : wend.toNat =
            vsf.watch_vec[2 * li.toNat].toNat + vsf.watch_vec[2 * li.toNat + 1].toNat := by
          rw [hwend_n, hwoff_v, hwsz_v]
        have hdec : 2 * h5.cur_vars.toNat - (li + 1).toNat <
            2 * h5.cur_vars.toNat - li.toNat := by
          rw [hli1]; exact Nat.sub_lt_sub_left hli_lt5 (Nat.lt_succ_self _)
        clear hmf
        sym =>
          fsteps_nogrp
          · ftactic =>
              sym =>
                fstep
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := [])
                    (fun () mf' => ∃ hf' vsf', hf'.CfgEq h5 ∧
                      (li + 1).toNat ≤ 2 * h5.cur_vars.toNat ∧
                      vsf'.lit_mark = vs5.lit_mark ∧
                      CongCoreState F0 F_cur congAllArrs h0 hf' vs0 vsf' ∧
                      (Eq (hf'.At hp) ⋆ ArrSet hf' congAllArrs vsf' ⋆ R) mf') ?_ ?_
                  · intro _ () mf' ⟨hf', vsf', hcfg', hli', hlm', hst', hmf'⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hdec
                      · ftactic => exact ⟨hf', vsf', hcfg', hli', hlm', hst', hmf'⟩
                  · intro Jocc hJocc
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          let FlushInv (wp wq : Val i64) (mw : Mem 64) : Prop :=
                            ∃ wstk1 : List (BitVec 32), woff.toNat ≤ wq.toNat ∧
                              wq.toNat ≤ wp.toNat ∧ wp.toNat ≤ wend.toNat ∧
                              wstk1.length = hf.wcap.toNat ∧
                              (∀ idx, idx < woff.toNat ∨ wp.toNat ≤ idx →
                                wstk1[idx]? = vsf.watch_stk[idx]?) ∧
                              DenseWatchSliceOk F_cur hf.cur_vars.toNat hf.arena_len.toNat
                                vsf.arena vsf.watch_stk li.toNat wp.toNat (wend.toNat - wp.toNat) ∧
                              DenseWatchSliceOk F_cur hf.cur_vars.toNat hf.arena_len.toNat
                                vsf.arena wstk1 li.toNat woff.toNat (wq.toNat - woff.toNat) ∧
                              (Eq (hf.At hp) ⋆ array (t := i32) hf.watch_vec vsf.watch_vec ⋆
                                array (t := i32) hf.watch_stk wstk1 ⋆
                                ArrSet hf (congAllArrs.filter (· ∉ [.watch_vec, .watch_stk]))
                                  vsf ⋆ R) mw
                          refine wp_loop_inv (ts := [i64, i64])
                            (Inv := fun (wp, wq, ()) mw => FlushInv wp wq mw)
                            (μ := fun (wp, _, ()) _ => wend.toNat - wp.toNat) ?_ ?_
                          · intro Jw hJw
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine ⟨vsf.watch_stk, Nat.le_refl _,
                                  Nat.le_refl _, by rw [hwend_n]; exact Nat.le_add_right _ _,
                                  hws_len, fun _ _ => rfl,
                                  by rw [hwend_n, Nat.add_sub_cancel_left, hwoff_n, hwsz_n]
                                     exact hdw_f.slices li.toNat hli_lt,
                                  by rw [Nat.sub_self]; exact .empty, hm_fl⟩
                          · intro Jw ⟨wp, wq, ⟨⟩⟩ mw ⟨wstk1, hwq_lo, hwq_wp, hwp_end, hwl1, hkeep1,
                              hsl_rem, hsl_pre, hmw⟩ ihw
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hwp_lt : wp.toNat < wend.toNat := by rw [hwend_v]; omega
                                  have hwp_arr : wp.toNat < wstk1.length := by omega
                                  have hwp1 : (wp + 1).toNat = wp.toNat + 1 := by
                                    have := hstf.core.bounds.wcap_lt; unfold dimacsBound at this
                                    bv_omega
                                  refine wp_join_group (ts := [i64, i64])
                                    (fun (wp', wq', ()) mw' => wp.toNat < wp'.toNat ∧
                                      FlushInv wp' wq' mw') ?_ ?_
                                  · intro _ ⟨wp', wq', ⟨⟩⟩ mw' ⟨hlt_m, hfl⟩
                                    rcases hfl with ⟨wstk', hq', hqp', hwp'_end, hwl', hkeep',
                                      hsl_r', hsl_p', hmw'⟩
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => omega
                                      · ftactic =>
                                          exact ⟨wstk', hq', hqp', hwp'_end, hwl', hkeep', hsl_r',
                                            hsl_p', hmw'⟩
                                  · intro Jwif hJwif
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hwq1 : (wq + 1).toNat = wq.toNat + 1 := by
                                            have := hstf.core.bounds.wcap_lt
                                            unfold dimacsBound at this; bv_omega
                                          have hwq_arr : wq.toNat < wstk1.length := by omega
                                          have hw0_nz : (wstk1[wp.toNat]'hwp_arr) &&&
                                              2147483648 ≠ 0 := by bv_omega
                                          have hstep := fs_flush_bin_step hwl1
                                            (by rw [← hwoff_n]; exact hwq_lo) hwq_wp hwp_lt
                                            (by omega) (by simpa only [hwoff_n] using hkeep1)
                                            hsl_rem (by simpa only [hwoff_n] using hsl_pre)
                                            (List.getElem?_eq_getElem hwp_arr) hw0_nz
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine ⟨by rw [hwp1]; omega, _,
                                                by rw [hwq1]; omega,
                                                by rw [hwq1, hwp1]; omega,
                                                by rw [hwp1]; omega, hstep.1,
                                                by rw [hwp1]; simpa only [hwoff_n] using hstep.2.1,
                                                by rw [hwp1]; exact hstep.2.2.1,
                                                (by
                                                  rw [hwq1]
                                                  simpa only [hwoff_n] using hstep.2.2.2),
                                                ?_⟩
                                              framecalc
                                      · ftactic =>
                                          have hw0_z : (wstk1[wp.toNat]'hwp_arr) &&&
                                              2147483648 = 0 := by bv_omega
                                          have hw0_s : vsf.watch_stk[wp.toNat]? =
                                              some (wstk1[wp.toNat]'hwp_arr) := by
                                            rw [← List.getElem?_eq_getElem hwp_arr]
                                            exact (hkeep1 wp.toNat (Or.inr (Nat.le_refl _))).symm
                                          have hpop := cg_slice_pop_step (dm := hf.dense_mode)
                                            (by simpa [hstf.core.dense_nonzero] using hsl_rem)
                                            (by omega)
                                          obtain ⟨w0', hw0', hpop_c⟩ := hpop
                                          rw [hw0_s] at hw0'; cases hw0'
                                          rcases hpop_c with ⟨hmsb, _⟩ | ⟨_, _, _, _, _, hrest⟩
                                          · exact absurd hw0_z hmsb
                                          · have hwp2 : (wp + 2).toNat = wp.toNat + 2 := by
                                              have := hstf.core.bounds.wcap_lt
                                              unfold dimacsBound at this; bv_omega
                                            have hrest' : DenseWatchSliceOk F_cur hf.cur_vars.toNat
                                                hf.arena_len.toNat vsf.arena vsf.watch_stk li.toNat
                                                (wp + 2).toNat (wend.toNat - (wp + 2).toNat) := by
                                              rw [hwp2]
                                              simpa [hstf.core.dense_nonzero,
                                                show wend.toNat - wp.toNat - 2 =
                                                  wend.toNat - (wp.toNat + 2) by omega] using hrest
                                            exact ⟨by rw [hwp2]; omega, wstk1, hwq_lo,
                                              by rw [hwp2]; omega, by rw [hwp2]; omega, hwl1,
                                              fun idx hidx =>
                                                hkeep1 idx (by rw [hwp2] at hidx; omega),
                                              hrest', hsl_pre, hmw⟩
                              · ftactic =>
                                  have hwp_eq : wp.toNat = wend.toNat := by rw [hwend_v]; omega
                                  let new_sz : Nat := wq.toNat - woff.toNat
                                  have hnsz_le : new_sz ≤ watchSize vsf.watch_vec li.toNat := by
                                    rw [← hwsz_n]; dsimp only [new_sz]; omega
                                  have hq5_eq : (wq - woff).setWidth 32 =
                                      BitVec.ofNat 32 new_sz := by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le
                                      (BitVec.le_def.mpr hwq_lo), BitVec.toNat_ofNat]
                                  have hwv1_idx : ((li <<< 1 + 1) : BitVec 64).toNat =
                                      2 * li.toNat + 1 := hli_wv1
                                  refine wp_join_group
                                    (fun (_ : Tup Val [i64]) mf' => ∃ hf' vsf', hf'.CfgEq h5 ∧
                                      (li + 1).toNat ≤ 2 * h5.cur_vars.toNat ∧
                                      CongCoreState F0 F_cur congAllArrs h0 hf' vs0 vsf' ∧
                                      vsf'.lit_mark = vs5.lit_mark ∧
                                      (Eq (hf'.At hp) ⋆ ArrSet hf' congAllArrs vsf' ⋆ R) mf')
                                    (fun _ _ mf' ⟨hf', vsf', hcfg', hli', hst', hlm', hmf'⟩ => by
                                      sym =>
                                        fsteps_nogrp
                                        ftactic => exact ⟨hf', vsf', hcfg', hli', hlm', hst', hmf'⟩)
                                    fun Jwu hJwu => by
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine wp_loop_inv (ts := [i64])
                                              (fun (wq2, ()) mw2 => ∃ wstk2 : List (BitVec 32),
                                                wq.toNat ≤ wq2.toNat ∧ wq2.toNat ≤ wend.toNat ∧
                                                wstk2.length = hf.wcap.toNat ∧
                                                (∀ idx, idx < wq.toNat ∨ wend.toNat ≤ idx →
                                                  wstk2[idx]? = wstk1[idx]?) ∧
                                                (Eq ((hf.set_wusable (hf.wusable +
                                                    (wend - wq))).At hp) ⋆
                                                  array (t := i32) hf.watch_vec
                                                    (vsf.watch_vec.set (2 * li.toNat + 1)
                                                      (BitVec.ofNat 32 new_sz)) ⋆
                                                  array (t := i32) hf.watch_stk wstk2 ⋆
                                                  ArrSet hf (congAllArrs.filter
                                                    (· ∉ [.watch_vec, .watch_stk])) vsf ⋆ R) mw2)
                                              (fun (wq2, ()) _ => wend.toNat - wq2.toNat)
                                              (fun Jf hJf => by
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine ⟨wstk1, Nat.le_refl _, by bv_omega, hwl1,
                                                      fun _ _ => rfl, ?_⟩
                                                    rw [← hq5_eq, ← hwv1_idx]; framecalc)
                                              fun Jf (wq2, ()) mw2 ⟨wstk2, hq2_lo, hq2_end, hwl2,
                                                hkeep2, hmw2⟩ ihf => by
                                                by_cases hq2_lt : wq2.toNat < wend.toNat
                                                · have hq2_arr : wq2.toNat < wstk2.length :=
                                                    by omega
                                                  have hq21 : (wq2 + 1).toNat = wq2.toNat + 1 := by
                                                    have := hstf.core.bounds.wcap_lt
                                                    unfold dimacsBound at this; bv_omega
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic => rw [hq21]; omega
                                                    · ftactic =>
                                                        refine ⟨wstk2.set wq2.toNat 4294967295#32,
                                                          by rw [hq21]; omega,
                                                          by rw [hq21]; omega,
                                                          by rw [List.length_set, hwl2],
                                                          fun idx hidx => by
                                                            rw [List.getElem?_set_ne (by omega)]
                                                            exact hkeep2 idx (by omega),
                                                          ?_⟩
                                                        framecalc
                                                · sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      have hsl2 : DenseWatchSliceOk F_cur
                                                          hf.cur_vars.toNat hf.arena_len.toNat
                                                          vsf.arena wstk2 li.toNat woff.toNat
                                                          new_sz :=
                                                        Dense.denseWatchSliceOk_relocate
                                                          (fun idx hidx => by
                                                            have hi : woff.toNat + idx < wq.toNat :=
                                                              by omega
                                                            exact hkeep2 (woff.toNat + idx)
                                                              (Or.inl hi))
                                                          hsl_pre
                                                      have hst' := cg_coreState_shrink_slice hstf
                                                        hli_lt hnsz_le hwl2
                                                        (hf.wusable + (wend - wq))
                                                        (fun idx hidx => by
                                                          rw [← hwoff_n, ← hwsz_n,
                                                            ← hwend_n] at hidx
                                                          rw [hkeep2 idx (by omega),
                                                            hkeep1 idx (by rw [hwp_eq]; omega)])
                                                        (by simpa only [hwoff_n] using hsl2)
                                                      refine ⟨hf.set_wusable (hf.wusable +
                                                          (wend - wq)), _, hcfgf,
                                                        hli1 ▸ Nat.succ_le_of_lt (hcv_f ▸ hli_lt),
                                                        hst', hlm_f, ?_⟩
                                                      rw [cg_carve_flush, cg_flush_arrset_eq]
                                                      dsimp only [ArrVals.set]
                                                      fold_pk; framecalc
                                        · ftactic =>
                                            have hq_ge : wend.toNat ≤ wq.toNat := by
                                              rw [hwend_v]; omega
                                            have hq_eq : wq = wend := BitVec.eq_of_toNat_eq (by
                                              dsimp only [new_sz] at hnsz_le; omega)
                                            have hst' := cg_coreState_shrink_slice hstf hli_lt
                                              hnsz_le hwl1 hf.wusable
                                              (fun idx hidx => by
                                                rw [← hwoff_n, ← hwsz_n, ← hwend_n] at hidx
                                                exact hkeep1 idx (by rw [hwp_eq]; omega))
                                              (by dsimp only [new_sz]; rw [← hwoff_n]
                                                  exact hsl_pre)
                                            refine ⟨_, _, hcfgf,
                                              hli1 ▸ Nat.succ_le_of_lt (hcv_f ▸ hli_lt),
                                              hst', hlm_f, ?_⟩
                                            rw [cg_carve_flush]
                                            have hres_e := cg_flush_arrset_eq hf vsf hf.wusable
                                              (2 * li.toNat + 1) (BitVec.ofNat 32 new_sz) wstk1
                                            have hhdr_id : hf.set_wusable hf.wusable = hf := rfl
                                            rw [hhdr_id] at hres_e
                                            rw [hres_e, ← hq5_eq, ← hwv1_idx]
                                            dsimp only [ArrVals.set]
                                            fold_pk; framecalc
                      · ftactic =>
                          have hmf' : (Eq (hf.At hp) ⋆ ArrSet hf congAllArrs vsf ⋆ R) mf := by
                            rw [cg_carve_flush]; framecalc using hm_fl
                          exact ⟨hf, vsf, hcfgf, hli1 ▸ Nat.succ_le_of_lt (hcv_f ▸ hli_lt), hlm_f,
                            hstf, hmf'⟩
      · have hli_eq_nl : li.toNat = nlits.toNat := by
          have : ¬(li.toNat < 2 * h5.cur_vars.toNat) := hcv_f ▸ hli_lt
          omega
        clear hm_fl
        sym =>
          fsteps_nogrp
          ftactic =>
            have hmf' : (Eq (hf.At hp) ⋆ ArrSet hf congAllArrs vsf ⋆ R) mf := by
              rw [cg_carve_flush]; framecalc using hmf
            refine wp_join_group (ts := [])
              (fun () md => ∃ hd vsd, vsd.lit_mark = vs5.lit_mark ∧
                CongCoreState F0 F_cur congAllArrs h0 hd vs0 vsd ∧
                (Eq (hd.At hp) ⋆ ArrSet hd congAllArrs vsd ⋆ R) md) ?_ ?_
            · intro _ () md ⟨hd, vsd, hlmd, hstd, hmd⟩
              sym =>
                fsteps_nogrp
                ftactic => exact hk_after hd vsd md hstd hlmd hmd
            · intro Jdf hJdf
              sym =>
                fsteps_nogrp
                · ftactic =>
                    c0_hcall hDefrag
                    have hm_df : (Eq (hf.At hp) ⋆ ArrSet hf watchPushArrs vsf ⋆
                        (ArrSet hf (congAllArrs.filter (· ∉ watchPushArrs)) vsf ⋆ R)) mf := by
                      rw [cg_carve_watchPush] at hmf'; framecalc using hmf'
                    refine ⟨hf, vsf, ArrSet hf (congAllArrs.filter (· ∉ watchPushArrs)) vsf ⋆ R,
                      cg_watchHdrBounds_of_denseHdr hstf.core.bounds,
                      (fun _ ha => hstf.arr_lens _ (watchPushArrs_sub_all ha)),
                      ?_, hm_df, fun wvec' wstk' wsort' wlen' md hwb' hlen_df hlay' _ hall
                        hmd => ?_⟩
                    · have hw := hstf.core.witness.watches
                      have hw' : DenseWatchesInv F_cur hf.cur_vars.toNat hf.arena_len.toNat
                          hf.wlen.toNat vsf.arena vsf.watch_vec vsf.watch_stk := by
                        unfold ModeWatchesInv at hw; simpa [hstf.core.dense_nonzero] using hw
                      exact hw'.layout
                    · let h' := defragHdr hf wlen'
                      let vs_df := ((vsf.set .watch_vec wvec').set .watch_stk wstk').set
                        .wsort wsort'
                      let vs' := cgOverlay watchPushArrs vs_df vsf
                      have hst' := cg_coreState_of_defrag hstf hwb' hlen_df hlay' hall
                      have hlm_d : vs'.lit_mark = vs5.lit_mark :=
                        (cgOverlay_not_mem (sub := watchPushArrs) (a := .lit_mark)
                          (by decide)).trans hlm_f
                      have hmd_all : (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) md := by
                        rw [cgOverlay_arrSet watchPushArrs_sub_all congAllArrs_nodup (by decide)]
                        have hres_e : ArrSet h' (congAllArrs.filter (· ∉ watchPushArrs)) vsf =
                            ArrSet hf (congAllArrs.filter (· ∉ watchPushArrs)) vsf :=
                          ArrSet.congr_hdr (rfl : h'.CfgEq hf)
                        rw [hres_e]; fold_pk; framecalc
                      sym =>
                        fsteps_nogrp
                        ftactic => exact ⟨h', vs', hlm_d, hst', hmd_all⟩
                · ftactic => exact ⟨hf, vsf, hlm_f, hstf, hmf'⟩

/-! ## 3. `cg_tail_expr` and `cg_tail_wp` -/

@[expose] public def cg_tail_expr {V : Ty → Type} {L : List Ty → Type}
    (h tick_lim cv pTmk : V i64) (e3 : V .bool) : Expr V L [i64] :=
  let clr_tmk (k : Expr V L [i64]) : Expr V L [i64] :=
    .group (sig := [[i64]]) (fun Ji => .cons (fun pi =>
       .let_ ⟨.cmp .ult i64 .bool rfl, (.var pi.1, (.var cv, ()))⟩ fun pc =>
       .jnz (.var pc.1)
         (.let_ ⟨.mul i64, (.var pi.1, (.imm 4, ()))⟩ fun a1 =>
          .let_ ⟨.add i64, (.var pTmk, (.var a1.1, ()))⟩ fun a2 =>
          .store (t := i32) (.imm 0) (.var a2.1)
            (.let_ ⟨.add i64, (.var pi.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ())))
         (.let_ ⟨.add i64, (.var h, (.imm 1144, ()))⟩ fun s1 =>
          .store (t := i64) (.imm 0) (.var s1.1)
            (.let_ ⟨.add i64, (.var h, (.imm 1136, ()))⟩ fun s2 =>
             .store (t := i64) (.imm 0) (.var s2.1) k))) .nil)
      fun Ji => .jump Ji.1 (.imm 0, ())
  .jnz (.var e3)
    (clr_tmk (.ret (.imm 20, ())))
    (.call (as := [i64, i64]) (bs := [i64]) "kissat_congruence_forward_subsume"
       (.var h, (.var tick_lim, ())) fun r =>
     .let_ ⟨.cmp .eq i64 .bool rfl, (.var r.1, (.imm 20, ()))⟩ fun cr =>
     .jnz (.var cr.1)
       (clr_tmk (.ret (.imm 20, ())))
       (clr_tmk
         (.group (sig := [[i64]]) (fun _ => .cons (fun q => .ret (.var q.1, ())) .nil) fun J =>
          .let_ ⟨.add i64, (.var h, (.imm 1024, ()))⟩ fun i1 =>
          .load i64 (.var i1.1) fun ldi =>
          .let_ ⟨.cmp .ne i64 .bool rfl, (.var ldi, (.imm 0, ()))⟩ fun ci =>
          .jnz (.var ci.1) (.jump J.1 (.imm 20, ())) (.jump J.1 (.imm 1, ())))))

public theorem cg_tail_wp (Γ : Env)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hd : FullHdr} {vs0 vsd : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {md : Mem 64}
    {hp tick_lim cv : Val i64} {e3 : Bool}
    (hcv_val : cv = h0.cur_vars)
    (hstd : CongCoreState F0 F_cur congAllArrs h0 hd vs0 vsd)
    (hlmd : CongLitMarksClear hd.max_vars.toNat vsd.lit_mark)
    (huns_e3 : e3 = true → F0.Unsat)
    (hmd : (Eq (hd.At hp) ⋆ ArrSet hd congAllArrs vsd ⋆ R) md)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congAllArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congAllArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (cg_tail_expr hp tick_lim cv h0.tarjan_mark e3) md := by
  have hcv_d : h0.cur_vars = hd.cur_vars := hstd.hdr.cur_vars.symm
  have htmk_e : h0.tarjan_mark = hd.tarjan_mark :=
    (congrArg FullHdrCfg.tarjan_mark hstd.hdr.cfg).symm
  have htmk_wp : ∀ (hs : FullHdr) (vss : ArrVals) (ms : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 hs vs0 vss →
      CongLitMarksClear hs.max_vars.toNat vss.lit_mark →
      (Eq (hs.At hp) ⋆ ArrSet hs congAllArrs vss ⋆ R) ms →
      ∀ (k : Expr Val Cont [i64]),
      (∀ (hk_h : FullHdr) (vsk : ArrVals) (mk : Mem 64),
        CongCoreState F0 F_cur congAllArrs h0 hk_h vs0 vsk →
        CongLitMarksClear hk_h.max_vars.toNat vsk.lit_mark →
        (Eq (((hk_h.set_ant_sz 0#64).set_res_sz 0#64).At hp) ⋆
          ArrSet ((hk_h.set_ant_sz 0#64).set_res_sz 0#64) congAllArrs vsk ⋆ R) mk →
        wp Γ Q X k mk) →
      wp Γ Q X (.group (sig := [[i64]]) (fun Ji => .cons (fun pi =>
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var pi.1, (.var cv, ()))⟩ fun pc =>
        .jnz (.var pc.1)
          (.let_ ⟨.mul i64, (.var pi.1, (.imm 4, ()))⟩ fun a1 =>
           .let_ ⟨.add i64, (.var h0.tarjan_mark, (.var a1.1, ()))⟩ fun a2 =>
           .store (t := i32) (.imm 0) (.var a2.1)
             (.let_ ⟨.add i64, (.var pi.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ())))
          (.let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun s1 =>
           .store (t := i64) (.imm 0) (.var s1.1)
             (.let_ ⟨.add i64, (.var hp, (.imm 1136, ()))⟩ fun s2 =>
              .store (t := i64) (.imm 0) (.var s2.1) k))) .nil)
        fun Ji => .jump Ji.1 (.imm 0, ())) ms := by
    intro hs vss ms hsts hlms hms k hk
    have hcv_s : cv = hs.cur_vars := hcv_val.trans hsts.hdr.cur_vars.symm
    have htmk_s : h0.tarjan_mark = hs.tarjan_mark :=
      show h0.cfg.tarjan_mark = hs.cfg.tarjan_mark from
        (congrArg FullHdrCfg.tarjan_mark hsts.hdr.cfg).symm
    have hcv_le_s := hsts.core.bounds.cur_vars_le
    have hmx_s := hsts.core.bounds.max_vars_lt; unfold dimacsBound at hmx_s
    have hm_s : (Eq (hs.At hp) ⋆ array (t := i32) hs.tarjan_mark vss.tarjan_mark ⋆
        ArrSet hs (congAllArrs.filter (· ∉ [.tarjan_mark])) vss ⋆ R) ms := by
      rw [cg_carve_tmk] at hms; framecalc
    rw [hcv_s, htmk_s]
    refine wp_loop_inv (ts := [i64])
      (Inv := fun (i, ()) mi => ∃ vsi, i.toNat ≤ hs.cur_vars.toNat ∧
        CongCoreState F0 F_cur congAllArrs h0 hs vs0 vsi ∧
        CongLitMarksClear hs.max_vars.toNat vsi.lit_mark ∧
        (Eq (hs.At hp) ⋆ array (t := i32) hs.tarjan_mark vsi.tarjan_mark ⋆
          ArrSet hs (congAllArrs.filter (· ∉ [.tarjan_mark])) vsi ⋆ R) mi)
      (μ := fun (i, ()) _ => hs.cur_vars.toNat - i.toNat)
      (fun Ji hJi => by
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨vss, Nat.zero_le _, hsts, hlms, hm_s⟩)
      fun Ji (i, ()) mi ⟨vsi, hi_le, hsti, hlmi, hmi⟩ ihi => by
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < hs.cur_vars.toNat := by assumption
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              have htm_len : vsi.tarjan_mark.length = 2 * hs.max_vars.toNat :=
                hsti.arr_lens .tarjan_mark (by decide)
              let vsi' := vsi.set .tarjan_mark (vsi.tarjan_mark.set i.toNat 0#32)
              have hsti' := cg_coreState_set_arr hsti (a := .tarjan_mark)
                (xs := vsi.tarjan_mark.set i.toNat 0#32) (by decide)
                (by unfold expectedArrLen; exact List.length_set.trans htm_len)
              have hres_e : ArrSet hs (congAllArrs.filter (· ∉ [.tarjan_mark])) vsi' =
                  ArrSet hs (congAllArrs.filter (· ∉ [.tarjan_mark])) vsi :=
                ArrSet.congr_vals fun b hb => by
                  have hf := (List.mem_filter.mp hb).2
                  simp only [decide_eq_true_eq] at hf
                  exact ArrVals.get_set_ne vsi (fun he => hf (by subst he; decide)) _
              sym =>
                fsteps_nogrp
                · ftactic => rw [hi1]; omega
                · ftactic =>
                    refine ⟨vsi', by rw [hi1]; omega, hsti', hlmi, ?_⟩
                    have hvsi_e : vsi'.tarjan_mark = vsi.tarjan_mark.set i.toNat 0#32 := rfl
                    rw [hres_e, hvsi_e]; fold_pk; framecalc
          · ftactic =>
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine hk hs vsi _ hsti hlmi ?_
                  have hcfg_sr : ((hs.set_ant_sz 0#64).set_res_sz 0#64).CfgEq hs := rfl
                  rw [ArrSet.congr_hdr hcfg_sr, cg_carve_tmk]; fold_pk; framecalc
  unfold cg_tail_expr
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine htmk_wp hd vsd md hstd hlmd hmd _ fun hk_h vsk mk hstk hlmk hmk => by
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hQ 20#64 _ vsk mk (cg_coreState_with_ant_res hstk 0#64 0#64) hlmk
                (Or.inr rfl) (fun _ => huns_e3 (by assumption)) hmk
    · ftactic =>
        have hm_fwd : (Eq (hd.At hp) ⋆ ArrSet hd congFwdSubsumeArrs vsd ⋆
            (ArrSet hd (congAllArrs.filter (· ∉ congFwdSubsumeArrs)) vsd ⋆ R)) md := by
          rw [cg_carve_fwdSubsume] at hmd; framecalc
        sym =>
          fsteps_nogrp
          · ftactic =>
              c0_hcall hFwd
              refine ⟨F0, F_cur, hd, vsd,
                ArrSet hd (congAllArrs.filter (· ∉ congFwdSubsumeArrs)) vsd ⋆ R,
                (fun _ ha => hstd.arr_lens _ (congFwdSubsumeArrs_sub_all ha)),
                hstd.core, hlmd, hstd.repr_inv, (by simpa only [FullHdr.At] using hm_fwd),
                fun r6 h6 vs6 m6 hcfg6 hlen6 hcore6 hlm6 hcv6 hfl6 hal6 htmp6 hmc6 hext6 hdel6 hd6
                  hrefs6 hrepr6 hr6 huns6 hm6 => ?_⟩
              let vs_m := cgOverlay congFwdSubsumeArrs vs6 vsd
              have hst6 := cg_coreState_of_sub_cong hstd
                ⟨hcfg6, hcv6, hfl6, hal6, htmp6, hmc6, hext6, hdel6, hd6⟩
                hlen6 hcore6 hrefs6 hrepr6 (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              have hlm6_m : CongLitMarksClear h6.max_vars.toNat vs_m.lit_mark := by
                change CongLitMarksClear h6.max_vars.toNat (vs_m.get .lit_mark)
                rw [cgOverlay_mem (a := .lit_mark) (by decide)]; exact hlm6
              have hm6_all : (Eq (h6.At hp) ⋆ ArrSet h6 congAllArrs vs_m ⋆ R) m6 := by
                rw [cgOverlay_arrSet congFwdSubsumeArrs_sub_all congAllArrs_nodup (by decide)]
                have hres_e : ArrSet h6 (congAllArrs.filter (· ∉ congFwdSubsumeArrs)) vsd =
                    ArrSet hd (congAllArrs.filter (· ∉ congFwdSubsumeArrs)) vsd :=
                  (ArrSet.congr_hdr hcfg6).symm
                rw [hres_e]; fold_pk; framecalc
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine htmk_wp h6 vs_m m6 hst6 hlm6_m hm6_all _
                        fun hk_h vsk mk hstk hlmk hmk => by
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hQ 20#64 _ vsk mk (cg_coreState_with_ant_res hstk 0#64 0#64) hlmk
                            (Or.inr rfl) (fun _ => huns6 (by assumption)) hmk
                · ftactic =>
                    refine htmk_wp h6 vs_m m6 hst6 hlm6_m hm6_all _
                        fun hk_h vsk mk hstk hlmk hmk => by
                      let h_end := (hk_h.set_ant_sz 0#64).set_res_sz 0#64
                      have hst_end := cg_coreState_with_ant_res hstk 0#64 0#64
                      refine wp_join_group
                        (fun (r_fin, ()) m' =>
                          (r_fin = 1#64 ∨ r_fin = 20#64) ∧ (r_fin = 20#64 → F0.Unsat) ∧
                            (Eq (h_end.At hp) ⋆ ArrSet h_end congAllArrs vsk ⋆ R) m')
                        (fun J49 (r_fin, ()) m49 ⟨hr_or, huns_f, hm49⟩ => by
                          sym =>
                            fsteps_nogrp
                            ftactic => exact hQ r_fin h_end vsk m49 hst_end hlmk hr_or huns_f hm49)
                        fun J49 hJ49 => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hinc : h_end.inconsistent ≠ 0#64 := by assumption
                                have huns_f : F0.Unsat :=
                                  cg_unsat_of_inconsistent hst_end.core.witness hinc
                                exact ⟨Or.inr rfl, fun _ => huns_f, by assumption⟩
                            · ftactic =>
                                exact ⟨Or.inl rfl, fun h => absurd h (by decide), by assumption⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
