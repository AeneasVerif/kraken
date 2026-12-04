/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_flush_binary_watches_impl`
(`Proofs.Collect.kissat_flush_binary_watches_impl`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

fc_unfold FlushMem

private theorem bv64_shl1_toNat {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : BitVec 64)).toNat = 2 * x.toNat := by
  grind (instances := 0)

private theorem bv64_ofNat_shl1_toNat {l : Nat} (hl : 2 * l < 2 ^ 64) :
    (BitVec.ofNat 64 l <<< 1).toNat = 2 * l := by
  bv_omega

private theorem bv64_ofNat_shr1_nat_toNat {l : Nat} (hl : l < 2 ^ 64) :
    (BitVec.ofNat 64 l >>> (1 : Nat)).toNat = l / 2 := by
  grind (instances := 0)

private theorem bv64_setWidth32_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem bv32_shr1_setWidth_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> 1#32)).toNat = x.toNat / 2 := by
  rw [bv64_setWidth32_toNat]; grind (instances := 0)

private theorem bv64_shl1_add1_toNat {l : Nat} (hl : 2 * l + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 l <<< 1 + 1).toNat = 2 * l + 1 := by
  bv_omega

private theorem bv32_ofNat_sub_setWidth {q off : Nat} {x : BitVec 32}
    (hx : x.toNat = off) (hq : q < 2 ^ 64) (hoq : off ≤ q) (hs : q - off < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 q - BitVec.setWidth 64 x) =
      BitVec.ofNat 32 (q - off) := by
  apply BitVec.eq_of_toNat_eq
  have hxw : (BitVec.setWidth 64 x).toNat = off := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hx]
  have hsub : (BitVec.ofNat 64 q - BitVec.setWidth 64 x).toNat = q - off := by
    rw [BitVec.toNat_sub, hxw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
    have : (2 ^ 64 - off + q) % 2 ^ 64 = q - off := by omega
    exact this
  rw [BitVec.toNat_setWidth, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]

private theorem bv64_add_sub_cancel_q {off sz q : Nat} {x y : BitVec 32}
    (hx : x.toNat = off) (hy : y.toNat = sz) (_hoq : off ≤ q) (hqp : q ≤ off + sz)
    (_hs : off + sz < 2 ^ 64) :
    BitVec.setWidth 64 x + BitVec.setWidth 64 y - BitVec.ofNat 64 q =
      BitVec.ofNat 64 (off + sz - q) := by
  apply BitVec.eq_of_toNat_eq; bv_omega

private theorem modeWatchSliceOk_relocate {dense : Bool} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (h : ModeWatchSliceOk dense F_cur cv al ar wstk lit p rem)
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) :
    ModeWatchSliceOk dense F_cur cv al ar wstk' lit p' rem := by
  cases dense <;> simp only [ModeWatchSliceOk, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact fb_watchSliceOk_relocate hw h
  · exact fb_denseWatchSliceOk_relocate hw h

private theorem flush_impl_s0_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m0 : Mem 64}
    {nlitsv : BitVec 64} {cont : Expr Val Cont []}
    (_hnl : nlitsv.toNat = 2 * h.cur_vars.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (_hmx : h.max_vars.toNat < 2 * 2 ^ 28)
    (hws : vs.wsort.length = 2 * h.max_vars.toNat)
    (hm0 : FlushMem hp h h.wusable h.num_binary vs.values vs.level vs.watch_vec vs.watch_stk
      vs.wsort R m0)
    (hcont : ∀ wsort0 m0', wsort0.length = 2 * h.max_vars.toNat →
      FlushMem hp h h.wusable h.num_binary vs.values vs.level vs.watch_vec vs.watch_stk
        wsort0 R m0' →
      wp Γ Q X cont m0') :
    wp Γ Q X
      (Expr.group
        (fun (Js : Tup Cont [[i64]]) =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var nlitsv, PUnit.unit) }
                fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var h.wsort, Arg.var p_2.fst, PUnit.unit) }
                      fun p_3 =>
                      Expr.store (t := i32) (Arg.imm 0xFFFFFFFF) (Arg.var p_3.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                          fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                  cont)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit))
      m0 := by
  refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
    (fun st => BitVec.ofNat 64 st.1) (fun st => 2 * h.cur_vars.toNat - st.1)
    (fun (s0, wsort0) m0' =>
      s0 ≤ 2 * h.cur_vars.toNat ∧ wsort0.length = 2 * h.max_vars.toNat ∧
      FlushMem hp h h.wusable h.num_binary vs.values vs.level vs.watch_vec vs.watch_stk
        wsort0 R m0') ?_ ?_
  · intro J0 hJ0
    sym =>
      fsteps
      ftactic => exact hJ0 (0, vs.wsort) m0 ⟨Nat.zero_le _, hws, hm0⟩
  · intro J0 ⟨s0, wsort0⟩ m0' ⟨hs0_le, hws0, hm0'⟩ ih0
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hs0_lt : s0 < 2 * h.cur_vars.toNat := by grind (instances := 0)
          have hs0_w : s0 < wsort0.length := by omega
          sym =>
            fsteps
            ftactic =>
              rw [show BitVec.ofNat 64 s0 + 1 = BitVec.ofNat 64 (s0 + 1) from
                (BitVec.ofNat_add _ _).symm]
              refine ih0 (s0 + 1, wsort0.set s0 0xFFFFFFFF#32) _ (by omega)
                ⟨by omega, by simp [hws0], ?_⟩
              framecalc
      · ftactic => exact hcont wsort0 m0' hws0 hm0'

private theorem flush_impl_bin_body_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl wvec wstk wstk1 wsort1 : List (BitVec 32)} {wu nb1 : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64} {l off sz p q : Nat} {w0 : BitVec 32}
    {nlitsv : BitVec 64} {ltagv : BitVec 32} {drop : Bool}
    {JB : Cont [i64, i64]}
    (_hmx : h.max_vars.toNat < 2 * 2 ^ 28) (_hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (_hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (_hl_lt : l < 2 * h.cur_vars.toNat)
    (_hnl : nlitsv.toNat = 2 * h.cur_vars.toNat)
    (_hltag : ltagv = BitVec.truncate 32 (BitVec.ofNat 64 l))
    (hoq : off ≤ q) (hqp : q ≤ p) (hp_lt : p < off + sz)
    (hlen1 : wstk1.length = h.wcap.toNat) (hws1 : wsort1.length = 2 * h.max_vars.toNat)
    (hp_w : p < wstk1.length) (hq_w : q < wstk1.length)
    (hw0_eq : wstk1[p]'hp_w = w0)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt_o : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent_o : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hrem' : ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l (p + 1) (off + sz - p - 1))
    (hout1 : ∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hpre1 : BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk1 l off (q - off))
    (hm1 : FlushMem hp h wu nb1 vals lvl wvec wstk1 wsort1 R m1)
    (hJB : ∀ st : Nat × Nat × List (BitVec 32) × BitVec 64 × List (BitVec 32), ∀ mB,
      (p < st.1 ∧ st.1 ≤ off + sz ∧ off ≤ st.2.1 ∧ st.2.1 ≤ st.1 ∧
        st.2.2.1.length = h.wcap.toNat ∧ st.2.2.2.2.length = 2 * h.max_vars.toNat ∧
        (∀ idx, idx < off ∨ st.1 ≤ idx → st.2.2.1[idx]? = wstk[idx]?) ∧
        ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
          st.2.2.1 l st.1 (off + sz - st.1) ∧
        BinOnlyWatchSliceOk F_cur h.cur_vars.toNat st.2.2.1 l off (st.2.1 - off) ∧
        FlushMem hp h wu st.2.2.2.1 vals lvl wvec st.2.2.1 st.2.2.2.2 R mB) →
      JB (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, PUnit.unit) mB) :
    let otv := w0 &&& 0x7FFFFFFF#32
    wp Γ Q X
      (Expr.group
        (fun (_ : Tup Cont [[i64]]) =>
          Blocks.cons
            (fun p_2 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 1, PUnit.unit) }
                fun p =>
                Expr.jump JB (Arg.var p.fst, Arg.var p_2.fst, PUnit.unit))
            Blocks.nil)
        fun Js =>
        Expr.jnz (Arg.var drop)
          (Expr.group
            (fun (_ : Tup Cont [[]]) =>
              Blocks.cons
                (fun _ => Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 q), PUnit.unit))
                Blocks.nil)
            fun Js =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var otv, PUnit.unit) }
              fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                  args := (Arg.var (BitVec.ofNat 64 l), Arg.var p.fst, PUnit.unit) }
                fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hp, Arg.imm 504, PUnit.unit) }
                    fun p =>
                    Expr.load i64 (Arg.var p.fst) fun ld =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                          args := (Arg.var ld, Arg.imm 0, PUnit.unit) }
                        fun p =>
                        Expr.jnz (Arg.var p.fst)
                          (Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var hp, Arg.imm 504, PUnit.unit) }
                            fun p =>
                            Expr.load i64 (Arg.var p.fst) fun ld =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.sub i64,
                                  args := (Arg.var ld, Arg.imm 1, PUnit.unit) }
                                fun p =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var hp, Arg.imm 504, PUnit.unit) }
                                  fun p_3 =>
                                  Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_3.fst)
                                    (Expr.jump Js.fst PUnit.unit))
                          (Expr.jump Js.fst PUnit.unit))
                  (Expr.jump Js.fst PUnit.unit))
          (Expr.group
            (fun (_ : Tup Cont [[]]) =>
              Blocks.cons
                (fun _ =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var (BitVec.ofNat 64 q), Arg.imm 4, PUnit.unit) }
                    fun p_4 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var h.watch_stk, Arg.var p_4.fst, PUnit.unit) }
                      fun p_5 =>
                      Expr.store (t := i32) (Arg.var (wstk1[p]'hp_w)) (Arg.var p_5.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (BitVec.ofNat 64 q), Arg.imm 1, PUnit.unit) }
                          fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                Blocks.nil)
            fun Js =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var otv, PUnit.unit) }
              fun p_3 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                  args := (Arg.var p_3.fst, Arg.var nlitsv, PUnit.unit) }
                fun p_4 =>
                Expr.jnz (Arg.var p_4.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var otv, PUnit.unit) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                      fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var h.wsort, Arg.var p.fst, PUnit.unit) }
                        fun p =>
                        Expr.store (t := i32) (Arg.var ltagv) (Arg.var p.fst)
                          (Expr.jump Js.fst PUnit.unit))
                  (Expr.jump Js.fst PUnit.unit)))
      m1 := by
  intro otv
  have hot_ws : (BitVec.setWidth 64 otv).toNat < wsort1.length := by
    rw [bv64_setWidth32_toNat]; dsimp only [otv] at hlt_o ⊢; omega
  refine wp_join_state (ts := [i64])
    (α := Nat × List (BitVec 32) × BitVec 64 × List (BitVec 32))
    (fun st => (BitVec.ofNat 64 st.1, PUnit.unit))
    (fun (q', wstk', nb', wsort') mQ =>
      off ≤ q' ∧ q' ≤ p + 1 ∧ wstk'.length = h.wcap.toNat ∧
      wsort'.length = 2 * h.max_vars.toNat ∧
      (∀ idx, idx < off ∨ p + 1 ≤ idx → wstk'[idx]? = wstk[idx]?) ∧
      BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk' l off (q' - off) ∧
      FlushMem hp h wu nb' vals lvl wvec wstk' wsort' R mQ) ?_ ?_
  · intro _ ⟨q', wstk', nb', wsort'⟩ mQ ⟨hoq', hqp', hlen', hws', hout', hpre', hmQ⟩
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps
      ftactic =>
        rw [show BitVec.ofNat 64 p + 1 = BitVec.ofNat 64 (p + 1) from (BitVec.ofNat_add _ _).symm]
        refine hJB (p + 1, q', wstk', nb', wsort') mQ
          ⟨by omega, by omega, hoq', hqp', hlen', hws', hout', ?_, hpre', hmQ⟩
        refine modeWatchSliceOk_relocate
          (by simpa [show off + sz - p - 1 = off + sz - (p + 1) by omega] using hrem')
          (fun k hk => by rw [hout' _ (by omega), ← hout1 _ (by omega)])
  · intro Jq hJq
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join0 (fun mD => ∃ nb',
              FlushMem hp h wu nb' vals lvl wvec wstk1 wsort1 R mD) ?_ ?_
          · intro _ mD ⟨nb', hmD⟩
            rw [Blocks.get_here]
            sym =>
              fsteps
              ftactic =>
                exact hJq (q, wstk1, nb', wsort1) mD
                  ⟨hoq, by omega, hlen1, hws1, fun i hi => hout1 i (by omega), hpre1, hmD⟩
          · intro Jd hJd
            sym =>
              fsteps_nogrp
              · ftactic => refine ⟨nb1 - 1#64, ?_⟩; framecalc
              · ftactic => exact ⟨nb1, hm1⟩
              · ftactic => exact ⟨nb1, hm1⟩
      · ftactic =>
          refine wp_join0 (fun mW => ∃ wsort',
              wsort'.length = 2 * h.max_vars.toNat ∧
              FlushMem hp h wu nb1 vals lvl wvec wstk1 wsort' R mW) ?_ ?_
          · intro _ mW ⟨wsort', hws', hmW⟩
            rw [Blocks.get_here]
            sym =>
              fsteps
              ftactic =>
                have hpre' : BinOnlyWatchSliceOk F_cur h.cur_vars.toNat (wstk1.set q w0) l off
                    (q + 1 - off) := by
                  rw [show q + 1 - off = (q - off) + 1 by omega]
                  refine fb_binOnlyWatchSliceOk_append_bin
                    (fb_binOnlyWatchSliceOk_relocate
                      (fun k hk => List.getElem?_set_ne (by omega)) hpre1)
                    ?_ hbin hne hlt_o hent_o
                  rw [show off + (q - off) = q by omega]
                  exact List.getElem?_set_self hq_w
                rw [show BitVec.ofNat 64 q + 1 = BitVec.ofNat 64 (q + 1) from
                  (BitVec.ofNat_add _ _).symm]
                refine hJq (q + 1, wstk1.set q w0, nb1, wsort') _
                  ⟨by omega, by omega, by simp [hlen1], hws', fun idx hidx => by
                    rw [List.getElem?_set_ne (by omega)]; exact hout1 idx (by omega),
                    hpre', ?_⟩
                rw [← hw0_eq]; framecalc
          · intro Js hJs
            sym =>
              fsteps_nogrp
              · ftactic => refine ⟨wsort1.set otv.toNat ltagv, by simp [hws1], ?_⟩; framecalc
              · ftactic => exact ⟨wsort1, hws1, hm1⟩

private theorem flush_impl_bin_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl wvec wstk wstk1 wsort1 : List (BitVec 32)} {wu nb1 : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64} {l off sz p q : Nat} {w0 : BitVec 32}
    {nlitsv : BitVec 64} {ltagv lnegv : BitVec 32} {lfix : Bool}
    {JB : Cont [i64, i64]}
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hl_lt : l < 2 * h.cur_vars.toNat)
    (hnl : nlitsv.toNat = 2 * h.cur_vars.toNat)
    (hltag : ltagv = BitVec.truncate 32 (BitVec.ofNat 64 l))
    (hoq : off ≤ q) (hqp : q ≤ p) (hp_lt : p < off + sz)
    (hlen1 : wstk1.length = h.wcap.toNat) (hws1 : wsort1.length = 2 * h.max_vars.toNat)
    (hp_w : p < wstk1.length) (hq_w : q < wstk1.length)
    (hw0_eq : wstk1[p]'hp_w = w0)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt_o : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent_o : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hrem' : ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l (p + 1) (off + sz - p - 1))
    (hout1 : ∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hpre1 : BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk1 l off (q - off))
    (hv_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat)
    (hm1 : FlushMem hp h wu nb1 vals lvl wvec wstk1 wsort1 R m1)
    (hJB : ∀ st : Nat × Nat × List (BitVec 32) × BitVec 64 × List (BitVec 32), ∀ mB,
      (p < st.1 ∧ st.1 ≤ off + sz ∧ off ≤ st.2.1 ∧ st.2.1 ≤ st.1 ∧
        st.2.2.1.length = h.wcap.toNat ∧ st.2.2.2.2.length = 2 * h.max_vars.toNat ∧
        (∀ idx, idx < off ∨ st.1 ≤ idx → st.2.2.1[idx]? = wstk[idx]?) ∧
        ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
          st.2.2.1 l st.1 (off + sz - st.1) ∧
        BinOnlyWatchSliceOk F_cur h.cur_vars.toNat st.2.2.1 l off (st.2.1 - off) ∧
        FlushMem hp h wu st.2.2.2.1 vals lvl wvec st.2.2.1 st.2.2.2.2 R mB) →
      JB (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, PUnit.unit) mB) :
    let otv := w0 &&& 0x7FFFFFFF#32
    wp Γ Q X
      (Expr.group
        (fun (_ : Tup Cont [[.bool]]) =>
          Blocks.cons
            (fun p_10 =>
              Expr.group
                (fun (_ : Tup Cont [[.bool]]) =>
                  Blocks.cons
                    (fun p_11 =>
                      Expr.group
                        (fun (_ : Tup Cont [[.bool]]) =>
                          Blocks.cons
                            (fun p_12 =>
                              Expr.group
                                (fun (_ : Tup Cont [[i64]]) =>
                                  Blocks.cons
                                    (fun p_2 =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 1,
                                            PUnit.unit) }
                                        fun p_13 =>
                                        Expr.jump JB (Arg.var p_13.fst, Arg.var p_2.fst,
                                          PUnit.unit))
                                    Blocks.nil)
                                fun Js =>
                                Expr.jnz (Arg.var p_12.fst)
                                  (Expr.group
                                    (fun (_ : Tup Cont [[]]) =>
                                      Blocks.cons
                                        (fun _ =>
                                          Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 q),
                                            PUnit.unit))
                                        Blocks.nil)
                                    fun Js =>
                                    Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var otv, PUnit.unit) }
                                      fun p_13 =>
                                      Expr.let_
                                        { sig := [i64, i64],
                                          code := OpCode.cmp .ult i64 Ty.bool rfl,
                                          args := (Arg.var (BitVec.ofNat 64 l), Arg.var p_13.fst,
                                            PUnit.unit) }
                                        fun p_13 =>
                                        Expr.jnz (Arg.var p_13.fst)
                                          (Expr.let_
                                            { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var hp, Arg.imm 504, PUnit.unit) }
                                            fun p_13 =>
                                            Expr.load i64 (Arg.var p_13.fst) fun ld =>
                                              Expr.let_
                                                { sig := [i64, i64],
                                                  code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                                  args := (Arg.var ld, Arg.imm 0, PUnit.unit) }
                                                fun p_13 =>
                                                Expr.jnz (Arg.var p_13.fst)
                                                  (Expr.let_
                                                    { sig := [i64, i64], code := OpCode.add i64,
                                                      args := (Arg.var hp, Arg.imm 504,
                                                        PUnit.unit) }
                                                    fun p_13 =>
                                                    Expr.load i64 (Arg.var p_13.fst) fun ld =>
                                                      Expr.let_
                                                        { sig := [i64, i64],
                                                          code := OpCode.sub i64,
                                                          args := (Arg.var ld, Arg.imm 1,
                                                            PUnit.unit) }
                                                        fun p_13 =>
                                                        Expr.let_
                                                          { sig := [i64, i64],
                                                            code := OpCode.add i64,
                                                            args := (Arg.var hp, Arg.imm 504,
                                                              PUnit.unit) }
                                                          fun p_14 =>
                                                          Expr.store (t := i64)
                                                            (Arg.var p_13.fst) (Arg.var p_14.fst)
                                                            (Expr.jump Js.fst PUnit.unit))
                                                  (Expr.jump Js.fst PUnit.unit))
                                          (Expr.jump Js.fst PUnit.unit))
                                  (Expr.group
                                    (fun (_ : Tup Cont [[]]) =>
                                      Blocks.cons
                                        (fun _ =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.mul i64,
                                              args := (Arg.var (BitVec.ofNat 64 q), Arg.imm 4,
                                                PUnit.unit) }
                                            fun p_4 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var h.watch_stk, Arg.var p_4.fst,
                                                  PUnit.unit) }
                                              fun p_5 =>
                                              Expr.store (t := i32) (Arg.var (wstk1[p]'hp_w))
                                                (Arg.var p_5.fst)
                                                (Expr.let_
                                                  { sig := [i64, i64], code := OpCode.add i64,
                                                    args := (Arg.var (BitVec.ofNat 64 q),
                                                      Arg.imm 1, PUnit.unit) }
                                                  fun p_13 =>
                                                  Expr.jump Js.fst (Arg.var p_13.fst, PUnit.unit)))
                                        Blocks.nil)
                                    fun Js =>
                                    Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var otv, PUnit.unit) }
                                      fun p_3 =>
                                      Expr.let_
                                        { sig := [i64, i64],
                                          code := OpCode.cmp .ult i64 Ty.bool rfl,
                                          args := (Arg.var p_3.fst, Arg.var nlitsv, PUnit.unit) }
                                        fun p_4 =>
                                        Expr.jnz (Arg.var p_4.fst)
                                          (Expr.let_
                                            { sig := [i32], code := OpCode.zext 32 64,
                                              args := (Arg.var otv, PUnit.unit) }
                                            fun p_13 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.mul i64,
                                                args := (Arg.var p_13.fst, Arg.imm 4,
                                                  PUnit.unit) }
                                              fun p_13 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var h.wsort, Arg.var p_13.fst,
                                                    PUnit.unit) }
                                                fun p_13 =>
                                                Expr.store (t := i32) (Arg.var ltagv)
                                                  (Arg.var p_13.fst) (Expr.jump Js.fst PUnit.unit))
                                          (Expr.jump Js.fst PUnit.unit)))
                            Blocks.nil)
                        fun Js =>
                        Expr.jnz (Arg.var lfix) (Expr.jump Js.fst (Arg.imm true, PUnit.unit))
                          (Expr.jnz (Arg.var p_11.fst)
                            (Expr.jump Js.fst (Arg.imm true, PUnit.unit))
                            (Expr.let_
                              { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                                args := (Arg.var otv, Arg.var lnegv, PUnit.unit) }
                              fun p_12 =>
                              Expr.jnz (Arg.var p_12.fst)
                                (Expr.jump Js.fst (Arg.imm true, PUnit.unit))
                                (Expr.let_
                                  { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var otv, PUnit.unit) }
                                  fun p_13 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                                      args := (Arg.var p_13.fst, Arg.var nlitsv, PUnit.unit) }
                                    fun p_14 =>
                                    Expr.jnz (Arg.var p_14.fst)
                                      (Expr.let_
                                        { sig := [i32], code := OpCode.zext 32 64,
                                          args := (Arg.var otv, PUnit.unit) }
                                        fun p_15 =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.var p_15.fst, Arg.imm 4, PUnit.unit) }
                                          fun p_15 =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var h.wsort, Arg.var p_15.fst,
                                                PUnit.unit) }
                                            fun p_15 =>
                                            Expr.load i32 (Arg.var p_15.fst) fun ld =>
                                              Expr.let_
                                                { sig := [i32, i32],
                                                  code := OpCode.cmp .eq i32 Ty.bool rfl,
                                                  args := (Arg.var ld, Arg.var ltagv,
                                                    PUnit.unit) }
                                                fun p_15 =>
                                                Expr.jnz (Arg.var p_15.fst)
                                                  (Expr.jump Js.fst (Arg.imm true, PUnit.unit))
                                                  (Expr.jump Js.fst (Arg.imm false, PUnit.unit)))
                                      (Expr.jump Js.fst (Arg.imm false, PUnit.unit))))))
                    Blocks.nil)
                fun Js =>
                Expr.jnz (Arg.var p_10.fst) (Expr.jump Js.fst (Arg.imm true, PUnit.unit))
                  (Expr.jnz (Arg.var (h.trail_end.ule h.propagated))
                    (Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var otv, PUnit.unit) }
                      fun p_13 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                          args := (Arg.var p_13.fst, Arg.var nlitsv, PUnit.unit) }
                        fun p_13 =>
                        Expr.jnz (Arg.var p_13.fst)
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.lshr i32,
                              args := (Arg.var otv, Arg.imm 1, PUnit.unit) }
                            fun p_13 =>
                            Expr.let_
                              { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var p_13.fst, PUnit.unit) }
                              fun p_13 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p_13.fst, Arg.imm 4, PUnit.unit) }
                                fun p_13 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var h.level, Arg.var p_13.fst, PUnit.unit) }
                                  fun p_13 =>
                                  Expr.load i32 (Arg.var p_13.fst) fun ld =>
                                    Expr.let_
                                      { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                                        args := (Arg.var ld, Arg.imm 0, PUnit.unit) }
                                      fun p_13 =>
                                      Expr.jnz (Arg.var p_13.fst)
                                        (Expr.let_
                                          { sig := [i32], code := OpCode.zext 32 64,
                                            args := (Arg.var otv, PUnit.unit) }
                                          fun p_13 =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var h.values, Arg.var p_13.fst,
                                                PUnit.unit) }
                                            fun p_13 =>
                                            Expr.load i8 (Arg.var p_13.fst) fun ld =>
                                              Expr.let_
                                                { sig := [i32], code := OpCode.trunc 32 8,
                                                  args := (Arg.imm 0, PUnit.unit) }
                                                fun p_13 =>
                                                Expr.let_
                                                  { sig := [i8], code := OpCode.sext 8 32,
                                                    args := (Arg.var ld, PUnit.unit) }
                                                  fun p_14 =>
                                                  Expr.let_
                                                    { sig := [i8], code := OpCode.sext 8 32,
                                                      args := (Arg.var p_13.fst, PUnit.unit) }
                                                    fun p_13 =>
                                                    Expr.let_
                                                      { sig := [i32, i32],
                                                        code := OpCode.cmp .slt i32 Ty.bool rfl,
                                                        args := (Arg.var p_14.fst,
                                                          Arg.var p_13.fst, PUnit.unit) }
                                                      fun p_13 =>
                                                      Expr.jnz (Arg.var p_13.fst)
                                                        (Expr.jump Js.fst (Arg.imm true,
                                                          PUnit.unit))
                                                        (Expr.jump Js.fst (Arg.imm false,
                                                          PUnit.unit)))
                                        (Expr.jump Js.fst (Arg.imm false, PUnit.unit)))
                          (Expr.jump Js.fst (Arg.imm false, PUnit.unit)))
                    (Expr.jump Js.fst (Arg.imm false, PUnit.unit))))
            Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var otv, PUnit.unit) }
          fun p_13 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
              args := (Arg.var p_13.fst, Arg.var nlitsv, PUnit.unit) }
            fun p_13 =>
            Expr.jnz (Arg.var p_13.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.lshr i32,
                  args := (Arg.var otv, Arg.imm 1, PUnit.unit) }
                fun p_13 =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p_13.fst, PUnit.unit) }
                  fun p_13 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_13.fst, Arg.imm 4, PUnit.unit) }
                    fun p_13 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var h.level, Arg.var p_13.fst, PUnit.unit) }
                      fun p_13 =>
                      Expr.load i32 (Arg.var p_13.fst) fun ld =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                            args := (Arg.var ld, Arg.imm 0, PUnit.unit) }
                          fun p_13 =>
                          Expr.jnz (Arg.var p_13.fst)
                            (Expr.let_
                              { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var otv, PUnit.unit) }
                              fun p_13 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var h.values, Arg.var p_13.fst, PUnit.unit) }
                                fun p_13 =>
                                Expr.load i8 (Arg.var p_13.fst) fun ld =>
                                  Expr.let_
                                    { sig := [i32], code := OpCode.trunc 32 8,
                                      args := (Arg.imm 0, PUnit.unit) }
                                    fun p_13 =>
                                    Expr.let_
                                      { sig := [i8], code := OpCode.sext 8 32,
                                        args := (Arg.var ld, PUnit.unit) }
                                      fun p_14 =>
                                      Expr.let_
                                        { sig := [i8], code := OpCode.sext 8 32,
                                          args := (Arg.var p_13.fst, PUnit.unit) }
                                        fun p_13 =>
                                        Expr.let_
                                          { sig := [i32, i32],
                                            code := OpCode.cmp .sgt i32 Ty.bool rfl,
                                            args := (Arg.var p_14.fst, Arg.var p_13.fst,
                                              PUnit.unit) }
                                          fun p_13 =>
                                          Expr.jnz (Arg.var p_13.fst)
                                            (Expr.jump Js.fst (Arg.imm true, PUnit.unit))
                                            (Expr.jump Js.fst (Arg.imm false, PUnit.unit)))
                            (Expr.jump Js.fst (Arg.imm false, PUnit.unit)))
              (Expr.jump Js.fst (Arg.imm false, PUnit.unit)))
      m1 := by
  intro otv
  have hot_v : (BitVec.setWidth 64 otv).toNat < vals.length := by
    rw [bv64_setWidth32_toNat]; dsimp only [otv] at hlt_o ⊢; omega
  have hot_lvl : (BitVec.setWidth 64 (otv >>> 1#32)).toNat < lvl.length := by
    rw [bv32_shr1_setWidth_toNat]; dsimp only [otv] at hlt_o ⊢; omega
  have hot_ws : (BitVec.setWidth 64 otv).toNat < wsort1.length := by
    rw [bv64_setWidth32_toNat]; dsimp only [otv] at hlt_o ⊢; omega
  refine wp_join_state_pure (ts := [.bool]) (α := Bool) (fun b => (b, PUnit.unit))
    (fun _ => True) ?_ ?_
  · intro _ osat _
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state_pure (ts := [.bool]) (α := Bool) (fun b => (b, PUnit.unit))
      (fun _ => True) ?_ ?_
    · intro _ ofix _
      rw [Blocks.get_here]; dsimp only
      refine wp_join_state_pure (ts := [.bool]) (α := Bool) (fun b => (b, PUnit.unit))
        (fun _ => True) ?_ ?_
      · intro _ drop _
        rw [Blocks.get_here]; dsimp only
        exact flush_impl_bin_body_wp hmx hwc hcv hl_lt hnl hltag hoq hqp hp_lt hlen1 hws1
          hp_w hq_w hw0_eq hbin hne hlt_o hent_o hrem' hout1 hpre1 hm1 hJB
      · intro _ _
        sym =>
          fsteps_nogrp
          · ftactic => exact True.intro
          · ftactic => exact True.intro
          · ftactic => exact True.intro
          · ftactic => exact True.intro
          · ftactic => exact True.intro
          · ftactic => exact True.intro
    · intro _ _
      sym =>
        fsteps_nogrp
        · ftactic => exact True.intro
        · ftactic => exact True.intro
        · ftactic => exact True.intro
        · ftactic => exact True.intro
        · ftactic => exact True.intro
        · ftactic => exact True.intro
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic => exact True.intro
      · ftactic => exact True.intro
      · ftactic => exact True.intro
      · ftactic => exact True.intro

private theorem flush_impl_k_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl wvec wstk1 wsort1 : List (BitVec 32)} {wu nb1 : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64} {off sz q : Nat} {endv : BitVec 64}
    {cont : Expr Val Cont []}
    (_hwc : h.wcap.toNat < 2 * 2 ^ 28) (hlen1 : wstk1.length = h.wcap.toNat)
    (hbd_le : off + sz ≤ h.wlen.toNat) (hwle : h.wlen.toNat ≤ h.wcap.toNat)
    (hqp : q ≤ off + sz) (hend : endv.toNat = off + sz)
    (hm1 : FlushMem hp h wu nb1 vals lvl wvec wstk1 wsort1 R m1)
    (hcont : ∀ wstk2 m2,
      wstk2.length = h.wcap.toNat →
      (∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk1[idx]?) →
      FlushMem hp h wu nb1 vals lvl wvec wstk2 wsort1 R m2 →
      wp Γ Q X cont m2) :
    wp Γ Q X
      (Expr.group
        (fun (Js : Tup Cont [[i64]]) =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var endv, PUnit.unit) }
                fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var h.watch_stk, Arg.var p_2.fst, PUnit.unit) }
                      fun p_3 =>
                      Expr.store (t := i32) (Arg.imm 0xFFFFFFFF) (Arg.var p_3.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                          fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                  cont)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 q), PUnit.unit))
      m1 := by
  refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
    (fun st => BitVec.ofNat 64 st.1) (fun st => off + sz - st.1)
    (fun (k, wstk2) m2 =>
      q ≤ k ∧ k ≤ off + sz ∧ wstk2.length = h.wcap.toNat ∧
      (∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk1[idx]?) ∧
      FlushMem hp h wu nb1 vals lvl wvec wstk2 wsort1 R m2) ?_ ?_
  · intro J2 hJ2
    sym =>
      fsteps
      ftactic => exact hJ2 (q, wstk1) m1 ⟨Nat.le_refl _, hqp, hlen1, fun _ _ => rfl, hm1⟩
  · intro J2 ⟨k, wstk2⟩ m2 ⟨hqk, hke, hlen2, hout2, hm2⟩ ih2
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k < off + sz := by bv_omega
          have hk_w : k < wstk2.length := by omega
          sym =>
            fsteps
            ftactic =>
              rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from
                (BitVec.ofNat_add _ _).symm]
              refine ih2 (k + 1, wstk2.set k 0xFFFFFFFF#32) _ (by omega)
                ⟨by omega, by omega, by simp [hlen2],
                  fun idx hidx => by rw [List.getElem?_set_ne (by omega)]; exact hout2 idx hidx, ?_⟩
              framecalc
      · ftactic => exact hcont wstk2 m2 hlen2 hout2 hm2

private theorem flush_impl_l_post_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl wvec wstk wstk1 wstk2 wsort1 : List (BitVec 32)} {wu nb1 : BitVec 64}
    {R : Mem 64 → Prop} {m2 : Mem 64} {l off sz q : Nat} {JL : Cont [i64]}
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (_hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (_hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwv_l : wvec.length = 4 * h.max_vars.toNat)
    (hlen2 : wstk2.length = h.wcap.toNat) (_hws1 : wsort1.length = 2 * h.max_vars.toNat)
    (hl_lt : l < 2 * h.cur_vars.toNat) (h2l_lt : 2 * l < wvec.length)
    (h2l1_lt : 2 * l + 1 < wvec.length)
    (hoff_eq : off = wvec[2 * l].toNat) (hsz_eq : sz = wvec[2 * l + 1].toNat)
    (hoq : off ≤ q) (hqp : q ≤ off + sz)
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hbin_l : ∀ j < l,
      BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk j (watchOff wvec j) (watchSize wvec j))
    (hout1 : ∀ idx, idx < off ∨ off + sz ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hout2 : ∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk1[idx]?)
    (hpre1 : BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk1 l off (q - off))
    (hm2 : FlushMem hp h wu nb1 vals lvl wvec wstk2 wsort1 R m2)
    (hJL : ∀ wvec' wstk' wu' m',
      wvec'.length = 4 * h.max_vars.toNat → wstk'.length = h.wcap.toNat →
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstk' →
      (∀ j < l + 1,
        BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk' j (watchOff wvec' j)
          (watchSize wvec' j)) →
      FlushMem hp h wu' nb1 vals lvl wvec' wstk' wsort1 R m' →
      JL (BitVec.ofNat 64 (l + 1), PUnit.unit) m') :
    wp Γ Q X
      (Expr.group
        (fun (_ : Tup Cont [[]]) =>
          Blocks.cons
            (fun _ =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var hp, Arg.imm 464, PUnit.unit) }
                fun p =>
                Expr.load i64 (Arg.var p.fst) fun ld =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.var (BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) +
                          BitVec.setWidth 64 (wvec[2 * l + 1]'h2l1_lt)),
                        Arg.var (BitVec.ofNat 64 q), PUnit.unit) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var ld, Arg.var p.fst, PUnit.unit) }
                      fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hp, Arg.imm 464, PUnit.unit) }
                        fun p_3 =>
                        Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_3.fst)
                          (Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var (BitVec.ofNat 64 l), Arg.imm 1, PUnit.unit) }
                            fun p => Expr.jump JL (Arg.var p.fst, PUnit.unit)))
            Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool rfl,
            args := (Arg.var (BitVec.ofNat 64 q),
              Arg.var (BitVec.setWidth 64 (wvec[2 * l]'h2l_lt)), PUnit.unit) }
          fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, PUnit.unit) }
              fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.shl i64,
                  args := (Arg.var (BitVec.ofNat 64 l), Arg.var p.fst, PUnit.unit) }
                fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                  fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var h.watch_vec, Arg.var p.fst, PUnit.unit) }
                    fun p =>
                    Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, PUnit.unit) }
                        fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.shl i64,
                            args := (Arg.var (BitVec.ofNat 64 l), Arg.var p.fst, PUnit.unit) }
                          fun p =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                            fun p =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                              fun p =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var h.watch_vec, Arg.var p.fst, PUnit.unit) }
                                fun p =>
                                Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
                                  (Expr.jump Js.fst PUnit.unit)))
            (Expr.let_
              { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, PUnit.unit) }
              fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.shl i64,
                  args := (Arg.var (BitVec.ofNat 64 l), Arg.var p.fst, PUnit.unit) }
                fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                  fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var h.watch_vec, Arg.var p.fst, PUnit.unit) }
                      fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var (BitVec.ofNat 64 q),
                            Arg.var (BitVec.setWidth 64 (wvec[2 * l]'h2l_lt)), PUnit.unit) }
                        fun p_1 =>
                        Expr.let_
                          { sig := [i64], code := OpCode.trunc 64 32,
                            args := (Arg.var p_1.fst, PUnit.unit) }
                          fun p_2 =>
                          Expr.store (t := i32) (Arg.var p_2.fst) (Arg.var p.fst)
                            (Expr.jump Js.fst PUnit.unit)))
      m2 := by
  have h2l_idx : (BitVec.ofNat 64 l <<< 1).toNat = 2 * l := bv64_ofNat_shl1_toNat (by omega)
  have h2l1_idx : (BitVec.ofNat 64 l <<< 1 + 1).toNat = 2 * l + 1 :=
    bv64_shl1_add1_toNat (by omega)
  have h2l_lt' : (BitVec.ofNat 64 l <<< 1).toNat < wvec.length := by rw [h2l_idx]; exact h2l_lt
  have h2l1_lt' : (BitVec.ofNat 64 l <<< 1 + 1).toNat < wvec.length := by
    rw [h2l1_idx]; exact h2l1_lt
  have hoff_w : off = watchOff wvec l := by
    unfold watchOff; rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]; exact hoff_eq
  have hsz_w : sz = watchSize wvec l := by
    unfold watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]; exact hsz_eq
  have hsz32 : q - off < 2 ^ 32 := by have := (wvec[2 * l + 1]'h2l1_lt).isLt; omega
  have hwu_bv : wu + (BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) +
      BitVec.setWidth 64 (wvec[2 * l + 1]'h2l1_lt) - BitVec.ofNat 64 q) =
      wu + BitVec.ofNat 64 (off + sz - q) := by
    rw [bv64_add_sub_cancel_q hoff_eq.symm hsz_eq.symm hoq hqp (by omega)]
  refine wp_join0 (fun mW => ∃ wvec',
      wvec'.length = 4 * h.max_vars.toNat ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstk2 ∧
      (∀ j < l + 1,
        BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk2 j (watchOff wvec' j)
          (watchSize wvec' j)) ∧
      FlushMem hp h wu nb1 vals lvl wvec' wstk2 wsort1 R mW) ?_ ?_
  · intro _ mW ⟨wvec', hwv', hwat', hbin', hmW⟩
    rw [Blocks.get_here]
    sym =>
      fsteps
      ftactic =>
        rw [show BitVec.ofNat 64 l + 1 = BitVec.ofNat 64 (l + 1) from (BitVec.ofNat_add _ _).symm]
        refine hJL wvec' wstk2 (wu + BitVec.ofNat 64 (off + sz - q)) _ hwv' hlen2 hwat' hbin' ?_
        rw [← hwu_bv]; framecalc
  · intro Jw hJw
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hq_eq : q = off := by
            have : BitVec.ofNat 64 q = BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) := by assumption
            have h1 := congrArg BitVec.toNat this
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), ← hoff_eq] at h1
            exact h1
          obtain ⟨hm1, hbin1⟩ := fb_impl_step_keep_post hwat_l hbin_l hl_lt h2l1_lt hoff_w hsz_w
            hoq hqp hsz32 hout1 hout2 hpre1
          have hsz0 : watchSize (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) l = 0 := by
            rw [fb_watchSize_set_size_self h2l1_lt, hq_eq, Nat.sub_self]; decide
          obtain ⟨hm2', hbin2⟩ := fb_impl_zero_off_post hm1 (fun j hj => hbin1 j (by omega)) hl_lt
            (by simp [hwv_l]; omega) hsz0
          have hcomm : (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32 =
              (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))).set (2 * l) 0#32 := by
            rw [hq_eq, Nat.sub_self, show BitVec.ofNat 32 0 = 0#32 from rfl]
            exact List.set_comm 0#32 0#32 (by omega)
          have h2l_w' : 2 * l + 1 < (wvec.set (BitVec.ofNat 64 l <<< 1).toNat 0#32).length := by
            rw [List.length_set, hwv_l]; omega
          have hwv_eq : (wvec.set (BitVec.ofNat 64 l <<< 1).toNat 0#32).set
              (BitVec.ofNat 64 l <<< 1 + 1).toNat 0#32 =
              (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32 := by
            rw [h2l_idx, h2l1_idx]
          refine ⟨_, by simp [hwv_l], hcomm ▸ hm2', hcomm ▸ hbin2, ?_⟩
          rw [← hwv_eq]; framecalc
      · ftactic =>
          have hqbv : BitVec.setWidth 32
              (BitVec.ofNat 64 q - BitVec.setWidth 64 (wvec[2 * l]'h2l_lt)) =
              BitVec.ofNat 32 (q - off) :=
            bv32_ofNat_sub_setWidth hoff_eq.symm (by omega) hoq hsz32
          obtain ⟨hwat', hbin'⟩ := fb_impl_step_keep_post hwat_l hbin_l hl_lt h2l1_lt hoff_w
            hsz_w hoq hqp hsz32 hout1 hout2 hpre1
          refine ⟨_, by simp [hwv_l], hwat', hbin', ?_⟩
          have hwv_eq :
              wvec.set (BitVec.ofNat 64 l <<< 1 + 1).toNat
                (BitVec.setWidth 32 (BitVec.ofNat 64 q - BitVec.setWidth 64 (wvec[2 * l]'h2l_lt))) =
                wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off)) := by
            rw [hqbv, h2l1_idx]
          rw [← hwv_eq]; framecalc

private theorem flush_impl_defrag_call {Γ : Env}
    (hDefragF : Γ.Has "kissat_defrag_vectors" defragVectorsFlushSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)}
    {vs : ArrVals} {R : Mem 64 → Prop}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h collectFlushArrs vs)
    {wvec wstk wsort : List (BitVec 32)} {wu nb : BitVec 64} {ml : Mem 64}
    (hwv_l : wvec.length = 4 * h.max_vars.toNat) (hwl_l : wstk.length = h.wcap.toNat)
    (hws_l : wsort.length = 2 * h.max_vars.toNat)
    (hlay_l : WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk)
    (hbin_l : ∀ j < 2 * h.cur_vars.toNat,
      BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk j (watchOff wvec j) (watchSize wvec j))
    (hml : FlushMem hp h wu nb vs.values vs.level wvec wstk wsort R ml)
    {Q : PUnit → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
      let h' := collectFlushHdr h wlen' wu' nb'
      let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      WatchHdrBounds h' → ArrLensOk h' collectFlushArrs vs' →
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (Eq (h'.At hp) ⋆ ArrSet h' collectFlushArrs vs' ⋆ R) m' → Q () m') :
    Γ "kissat_defrag_vectors" [i64] [] (hp, ()) ml (fun () m' => Q () m') X := by
  refine hDefragF (hp, ()) ml _ X ⟨(h.set_wusable wu).set_num_binary nb,
    ((vs.set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort, R,
    { max_vars_lt := hb.max_vars_lt, wcap_lt := hb.wcap_lt,
      cur_vars_le := hb.cur_vars_le, wlen_le := hb.wlen_le },
    flush_arrLensOk_upd hlen hwv_l hwl_l hws_l, hlay_l, flushMem_to_defrag_pre hml, ?_⟩
  intro wvec' wstk' wsort' wlen' m''
  dsimp only
  intro hb' hlen' hlay' _ hpres hm''
  rw [defragHdr_flushHdr_eq] at hb' hlen' hm''
  rw [flush_defrag_vs_eq] at hlen' hm''
  exact hQ wvec' wstk' wsort' wlen' 0#64 nb m'' hb' hlen'
    (fb_impl_defrag_post hlay' hpres hbin_l) hm''

private theorem flush_impl_defrag_wp {Γ : Env}
    (hDefragF : Γ.Has "kissat_defrag_vectors" defragVectorsFlushSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)}
    {vs : ArrVals} {R : Mem 64 → Prop}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h collectFlushArrs vs)
    {wvec wstk wsort : List (BitVec 32)} {wu nb : BitVec 64} {ml : Mem 64}
    (hwv_l : wvec.length = 4 * h.max_vars.toNat) (hwl_l : wstk.length = h.wcap.toNat)
    (hws_l : wsort.length = 2 * h.max_vars.toNat)
    (hlay_l : WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk)
    (hbin_l : ∀ j < 2 * h.cur_vars.toNat,
      BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk j (watchOff wvec j) (watchSize wvec j))
    (hml : FlushMem hp h wu nb vs.values vs.level wvec wstk wsort R ml)
    {Q : PUnit → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
      let h' := collectFlushHdr h wlen' wu' nb'
      let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      WatchHdrBounds h' → ArrLensOk h' collectFlushArrs vs' →
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (Eq (h'.At hp) ⋆ ArrSet h' collectFlushArrs vs' ⋆ R) m' → Q () m') :
    wp Γ Q X
      (Expr.group
        (fun (_ : Tup Cont [[]]) =>
          Blocks.cons (fun _ => (Expr.ret PUnit.unit : Expr Val Cont [])) Blocks.nil)
        fun Js =>
        Expr.group
          (fun (_ : Tup Cont [[]]) =>
            Blocks.cons
              (fun _ =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 464, PUnit.unit) }
                  fun p =>
                  Expr.load i64 (Arg.var p.fst) fun ld =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var ld, Arg.imm 4, PUnit.unit) }
                      fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hp, Arg.imm 56, PUnit.unit) }
                        fun p_3 =>
                        Expr.load i64 (Arg.var p_3.fst) fun ld =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var ld, Arg.imm 3, PUnit.unit) }
                            fun p_4 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool rfl,
                                args := (Arg.var p.fst, Arg.var p_4.fst, PUnit.unit) }
                              fun p =>
                              Expr.jnz (Arg.var p.fst)
                                (Expr.call (as := [i64]) (bs := [])
                                  "kissat_defrag_vectors"
                                  (Arg.var (t := i64) hp, PUnit.unit)
                                  fun (_ : Tup Val []) => Expr.jump Js.fst PUnit.unit)
                                (Expr.jump Js.fst PUnit.unit))
              Blocks.nil)
          fun Js_1 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 56, PUnit.unit) }
            fun p =>
            Expr.load i64 (Arg.var p.fst) fun ld =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                  args := (Arg.var ld, Arg.imm 262144, PUnit.unit) }
                fun p =>
                Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst PUnit.unit)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hp, Arg.imm 56, PUnit.unit) }
                    fun p =>
                    Expr.load i64 (Arg.var p.fst) fun ld =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var ld, Arg.imm 4, PUnit.unit) }
                        fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var hp, Arg.imm 40, PUnit.unit) }
                          fun p_3 =>
                          Expr.load i64 (Arg.var p_3.fst) fun ld =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var ld, Arg.imm 3, PUnit.unit) }
                              fun p_4 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool rfl,
                                  args := (Arg.var p.fst, Arg.var p_4.fst, PUnit.unit) }
                                fun p =>
                                Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst PUnit.unit)
                                  (Expr.jump Js.fst PUnit.unit)))
      ml := by
  have hpost_sL : Q () ml :=
    hQ wvec wstk wsort h.wlen wu nb ml
      (flush_watchHdrBounds_upd hb hb.wlen_le)
      (flush_arrLensOk_upd hlen hwv_l hwl_l hws_l)
      ⟨hlay_l, hbin_l⟩
      (flushMem_to_arrSet_nodefrag hml)
  refine wp_join0 (fun m' => Q () m')
    (fun _ m' hm' => by rw [Blocks.get_here]; sym => fsteps; exact hm') ?_
  intro Jif hJif
  refine wp_join0 (fun m' => m' = ml) (fun _ m' hm' => by
    subst hm'
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine LeanQbe.T.wp_call_of_spec _ _ ?_
          refine flush_impl_defrag_call hDefragF hb hlen hwv_l hwl_l hws_l hlay_l hbin_l hml ?_
          intro wvec' wstk' wsort' wlen' wu' nb' m'' _ _ hb' hlen' hbin' hm''
          exact hJif m'' (hQ wvec' wstk' wsort' wlen' wu' nb' m'' hb' hlen' hbin' hm'')
      · ftactic => sym => fsteps; exact hpost_sL) ?_
  intro Js hJs
  sym =>
    fsteps_nogrp
    · ftactic => rfl
    · ftactic => rfl
    · ftactic => exact hpost_sL

public theorem kissat_flush_binary_watches_impl_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) :
    ∀ xs m Q X, flushBinaryWatchesImplSpec xs m Q X →
      Func.wp Γ kissat_flush_binary_watches_impl_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hwat, hm0, hQ⟩
  change BitVec 64 at hp
  have hmem0 := flushMem_of_arrSet hm0
  clear hm0
  have hmx := hb.max_vars_lt; have hwc := hb.wcap_lt; unfold dimacsBound at hmx hwc
  have hcv := hb.cur_vars_le; have hwle := hb.wlen_le
  have hv := hlen .values (by decide)
  have hlvl := hlen .level (by decide)
  have hwv := hlen .watch_vec (by decide)
  have hwl := hlen .watch_stk (by decide)
  have hws := hlen .wsort (by decide)
  change vs.values.length = 2 * h.max_vars.toNat at hv
  change vs.level.length = h.max_vars.toNat at hlvl
  change vs.watch_vec.length = 4 * h.max_vars.toNat at hwv
  change vs.watch_stk.length = h.wcap.toNat at hwl
  change vs.wsort.length = 2 * h.max_vars.toNat at hws
  have hDefragF := defragVectorsFlushSpec_of_spec hDefrag
  dsimp only [Func.wp, kissat_flush_binary_watches_impl_body]
  have hnlits : (h.cur_vars <<< (1 : BitVec 64)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_toNat (by omega)
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine flush_impl_s0_wp hnlits hcv hmx hws hmem0 ?_
        intro wsort0 m0' hws0 hm0'
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_state1 (t := i64)
              (α := Nat × List (BitVec 32) × List (BitVec 32) × BitVec 64 × BitVec 64 ×
                List (BitVec 32))
              (fun st => BitVec.ofNat 64 st.1) (fun st => 2 * h.cur_vars.toNat - st.1)
              (fun (l, wvec, wstk, wu, nb, wsort) ml =>
                l ≤ 2 * h.cur_vars.toNat ∧ wvec.length = 4 * h.max_vars.toNat ∧
                wstk.length = h.wcap.toNat ∧ wsort.length = 2 * h.max_vars.toNat ∧
                ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
                  wvec wstk ∧
                (∀ j < l, BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk j
                  (watchOff wvec j) (watchSize wvec j)) ∧
                FlushMem hp h wu nb vs.values vs.level wvec wstk wsort R ml) ?_ ?_
            · intro JL hJL
              sym =>
                fsteps
                ftactic =>
                  exact hJL (0, vs.watch_vec, vs.watch_stk, h.wusable, h.num_binary, wsort0) m0'
                    ⟨Nat.zero_le _, hwv, hwl, hws0, hwat, fun _ hj => by omega, hm0'⟩
            · intro JL ⟨l, wvec, wstk, wu, nb, wsort⟩ ml
                  ⟨hl_le, hwv_l, hwl_l, hws_l, hwat_l, hbin_l, hml⟩ ihL
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hl_lt : l < 2 * h.cur_vars.toNat := by
                      have : (BitVec.ofNat 64 l).toNat = l := by bv_omega
                      bv_omega
                    have h2l_lt : 2 * l < wvec.length := by omega
                    have h2l1_lt : 2 * l + 1 < wvec.length := by omega
                    have hsz_eq : watchSize wvec l = wvec[2 * l + 1].toNat := by
                      unfold watchSize
                      rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
                    have hsz0 : watchSize wvec l = 0 := by rw [hsz_eq]; bv_omega
                    have h2l_idx : (BitVec.ofNat 64 l <<< 1).toNat = 2 * l :=
                      bv64_ofNat_shl1_toNat (by omega)
                    have h2l_lt' : (BitVec.ofNat 64 l <<< 1).toNat < wvec.length := by
                      rw [h2l_idx]; exact h2l_lt
                    obtain ⟨hm', hbin'⟩ := fb_impl_zero_off_post hwat_l hbin_l hl_lt h2l_lt hsz0
                    sym =>
                      fsteps
                      ftactic =>
                        rw [show BitVec.ofNat 64 l + 1 = BitVec.ofNat 64 (l + 1) from
                          (BitVec.ofNat_add _ _).symm]
                        refine ihL (l + 1, wvec.set (2 * l) 0#32, wstk, wu, nb, wsort) _
                          (by omega) ⟨by omega, by simp [hwv_l], hwl_l, hws_l, hm', hbin', ?_⟩
                        rw [← h2l_idx]; framecalc
                · ftactic =>
                    have hl_lt : l < 2 * h.cur_vars.toNat := by bv_omega
                    have h2l_lt : 2 * l < wvec.length := by omega
                    have h2l1_lt : 2 * l + 1 < wvec.length := by omega
                    have hlay_l := fb_modeWatchesInv_layout hwat_l
                    have hbd := hlay_l.bounds l hl_lt
                    let off := watchOff wvec l
                    let sz := watchSize wvec l
                    have hoff_eq : off = wvec[2 * l].toNat := by
                      unfold off watchOff
                      rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]
                    have hsz_eq : sz = wvec[2 * l + 1].toNat := by
                      unfold sz watchSize
                      rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
                    have hbd_le : off + sz ≤ h.wlen.toNat := hbd
                    have hsz_pos : 0 < sz := by rw [hsz_eq]; bv_omega
                    have hl_v : l < vs.values.length := by omega
                    have hl_lvl : (BitVec.ofNat 64 l >>> (1 : Nat)).toNat < vs.level.length := by
                      rw [bv64_ofNat_shr1_nat_toNat (by omega)]; omega
                    refine wp_join_state_pure (ts := [.bool]) (α := Bool)
                      (fun b => (b, PUnit.unit)) (fun _ => True) ?_ ?_
                    · intro _ lsat _
                      rw [Blocks.get_here]; dsimp only
                      refine wp_join_state_pure (ts := [.bool]) (α := Bool)
                        (fun b => (b, PUnit.unit)) (fun _ => True) ?_ ?_
                      · intro _ lfix _
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_while_state (ts := [i64, i64])
                              (α := Nat × Nat × List (BitVec 32) × BitVec 64 × List (BitVec 32))
                              (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1,
                                PUnit.unit))
                              (fun st => off + sz - st.1)
                              (fun (p, q, wstk1, nb1, wsort1) m1 =>
                                off ≤ q ∧ q ≤ p ∧ p ≤ off + sz ∧
                                wstk1.length = h.wcap.toNat ∧
                                wsort1.length = 2 * h.max_vars.toNat ∧
                                (∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?) ∧
                                ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur
                                  h.cur_vars.toNat alen ar wstk1 l p (off + sz - p) ∧
                                BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk1 l off (q - off) ∧
                                FlushMem hp h wu nb1 vs.values vs.level wvec wstk1 wsort1
                                  R m1) ?_ ?_
                            · intro J1 hJ1
                              sym =>
                                fsteps
                                ftactic =>
                                  have hoff_bv : BitVec.setWidth 64 wvec[2 * l] =
                                      BitVec.ofNat 64 off := by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [bv64_setWidth32_toNat, BitVec.toNat_ofNat,
                                      Nat.mod_eq_of_lt (by omega), hoff_eq]
                                  rw [hoff_bv]
                                  exact hJ1 (off, off, wstk, nb, wsort) ml
                                    ⟨Nat.le_refl _, Nat.le_refl _, by omega, hwl_l, hws_l,
                                      fun _ _ => rfl,
                                      by rw [Nat.add_sub_cancel_left]
                                         exact fb_modeWatchesInv_slice hwat_l hl_lt,
                                      by rw [Nat.sub_self]; exact .empty, hml⟩
                            · intro J1 ⟨p, q, wstk1, nb1, wsort1⟩ m1
                                  ⟨hoq, hqp, hpe, hlen1, hws1, hout1, hrem1, hpre1, hm1⟩ ih1
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hp_lt : p < off + sz := by
                                      rw [hoff_eq, hsz_eq] at *; bv_omega
                                    have hp_w : p < wstk1.length := by omega
                                    have hq_w : q < wstk1.length := by omega
                                    let w0 := wstk1[p]'hp_w
                                    have hw0_at : wstk1[p]? = some w0 :=
                                      List.getElem?_eq_getElem hp_w
                                    have hstep := fb_modeWatchSliceOk_step hrem1 (by omega) hw0_at
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join_state (ts := [i64, i64])
                                          (α := Nat × Nat × List (BitVec 32) × BitVec 64 ×
                                            List (BitVec 32))
                                          (fun st => (BitVec.ofNat 64 st.1,
                                            BitVec.ofNat 64 st.2.1, PUnit.unit))
                                          (fun (p', q', wstk', nb', wsort') mB =>
                                            p < p' ∧ p' ≤ off + sz ∧ off ≤ q' ∧ q' ≤ p' ∧
                                            wstk'.length = h.wcap.toNat ∧
                                            wsort'.length = 2 * h.max_vars.toNat ∧
                                            (∀ idx, idx < off ∨ p' ≤ idx →
                                              wstk'[idx]? = wstk[idx]?) ∧
                                            ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64))
                                              F_cur h.cur_vars.toNat alen ar wstk' l p'
                                              (off + sz - p') ∧
                                            BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk' l off
                                              (q' - off) ∧
                                            FlushMem hp h wu nb' vs.values vs.level wvec
                                              wstk' wsort' R mB) ?_ ?_
                                        · intro _ ⟨p', q', wstk', nb', wsort'⟩ mB
                                              ⟨hpp', hpe', hoq', hqp', hlen', hws', hout',
                                                hrem', hpre', hmB⟩
                                          rw [Blocks.get_here]; dsimp only
                                          sym =>
                                            fsteps
                                            ftactic =>
                                              exact ih1 (p', q', wstk', nb', wsort') mB
                                                (by omega) ⟨hoq', hqp', hpe', hlen', hws',
                                                  hout', hrem', hpre', hmB⟩
                                        · intro JB hJB
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hbin : (w0 &&& 0x80000000#32) ≠ 0#32 :=
                                                  by assumption
                                                obtain ⟨hne, hlt_o, hent_o, hrem'⟩ := hstep.1 hbin
                                                exact flush_impl_bin_step_wp hmx hwc hcv hl_lt
                                                  hnlits rfl hoq hqp hp_lt hlen1 hws1 hp_w hq_w rfl
                                                  hbin hne hlt_o hent_o hrem' hout1 hpre1 hv hlvl
                                                  hm1 hJB
                                            · ftactic =>
                                                have hlg : (w0 &&& 0x80000000#32) = 0#32 :=
                                                  by assumption
                                                obtain ⟨h2rem, _, _, _, _, _, hrem'⟩ := hstep.2 hlg
                                                sym =>
                                                  fsteps
                                                  ftactic =>
                                                    rw [show BitVec.ofNat 64 p + 2 =
                                                        BitVec.ofNat 64 (p + 2) from
                                                      (BitVec.ofNat_add _ _).symm]
                                                    refine hJB (p + 2, q, wstk1, nb1, wsort1) m1
                                                      ⟨by omega, by omega, hoq, by omega, hlen1,
                                                        hws1, fun i hi => hout1 i (by omega), ?_,
                                                        hpre1, hm1⟩
                                                    rw [show off + sz - (p + 2) =
                                                        off + sz - p - 2 by omega]
                                                    exact hrem'
                                · ftactic =>
                                    have hp_eq : p = off + sz := by
                                      rw [hoff_eq, hsz_eq] at *; bv_omega
                                    subst hp_eq
                                    have hend_eq :
                                        (BitVec.setWidth 64 wvec[2 * l] +
                                          BitVec.setWidth 64 wvec[2 * l + 1]).toNat = off + sz := by
                                      rw [hoff_eq, hsz_eq]; bv_omega
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine flush_impl_k_loop_wp hwc hlen1 hbd_le hwle hqp
                                          hend_eq hm1 ?_
                                        intro wstk2 m2 hlen2 hout2 hm2
                                        exact flush_impl_l_post_wp hmx hwc hcv hwv_l hlen2 hws1
                                          hl_lt h2l_lt h2l1_lt hoff_eq hsz_eq hoq hqp hwat_l hbin_l
                                          hout1 hout2 hpre1 hm2
                                          (fun wvec' wstk' wu' m' hwv' hlen' hwat' hbin' hm' =>
                                            ihL (l + 1, wvec', wstk', wu', nb1, wsort1) m'
                                              (by omega) ⟨by omega, hwv', hlen', hws1, hwat',
                                                hbin', hm'⟩)
                      · intro _ _
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact True.intro
                          · ftactic => exact True.intro
                          · ftactic => exact True.intro
                          · ftactic => exact True.intro
                          · ftactic => exact True.intro
                    · intro _ _
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact True.intro
                        · ftactic => exact True.intro
                        · ftactic => exact True.intro
                · ftactic =>
                    have hl_eq : l = 2 * h.cur_vars.toNat :=
                      Nat.le_antisymm hl_le ‹2 * h.cur_vars.toNat ≤ l›
                    subst hl_eq
                    exact flush_impl_defrag_wp hDefragF hb hlen hwv_l hwl_l hws_l
                      (fb_modeWatchesInv_layout hwat_l) hbin_l hml hQ

end LeanQbe.T.Examples.Kissat.Proofs.Collect
