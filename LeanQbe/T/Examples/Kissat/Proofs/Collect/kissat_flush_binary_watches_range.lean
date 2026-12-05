/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_range
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `kissat_flush_binary_watches_range`
(`Proofs.Collect.kissat_flush_binary_watches_range`)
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

private theorem flush_range_s0_wp {Γ : Env} {Q : Post []} {X : XPost}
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
    rw [Blocks.get_here]
    dsimp only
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

private theorem flush_range_dec_nb_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl wvec wstk1 wsort1 : List (BitVec 32)} {wu nb1 : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64} {l q : Nat} {otv : BitVec 32}
    {Jq : Cont [i64]}
    (hm1 : FlushMem hp h wu nb1 vals lvl wvec wstk1 wsort1 R m1)
    (hJq : ∀ nb' mN,
      FlushMem hp h wu nb' vals lvl wvec wstk1 wsort1 R mN →
      Jq (BitVec.ofNat 64 q, PUnit.unit) mN) :
    wp Γ Q X
      (Expr.group
        (fun (_ : Tup Cont [[]]) =>
          Blocks.cons
            (fun _ => Expr.jump Jq (Arg.var (BitVec.ofNat 64 q), PUnit.unit))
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
      m1 := by
  refine wp_join0 (fun mN => ∃ nb', FlushMem hp h wu nb' vals lvl wvec wstk1 wsort1 R mN) ?_ ?_
  · intro _ mN ⟨nb', hmN⟩
    rw [Blocks.get_here]
    sym =>
      fsteps
      ftactic => exact hJq nb' mN hmN
  · intro JN hJN
    sym =>
      fsteps_nogrp
      · ftactic => refine ⟨nb1 - 1#64, ?_⟩; framecalc
      · ftactic => exact ⟨nb1, hm1⟩
      · ftactic => exact ⟨nb1, hm1⟩

private theorem flush_range_l_keep_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp keep_before : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl wvec wvec0 wstk wstk0 wstk1 wstk2 wsort1 : List (BitVec 32)} {wu nb1 : BitVec 64}
    {R : Mem 64 → Prop} {m2 : Mem 64} {l off sz q : Nat} {JL : Cont [i64]}
    (hdkp : 0 < keep_before.toNat → h.dense_mode = 0#64)
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (_hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (_hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwv_l : wvec.length = 4 * h.max_vars.toNat)
    (hlen2 : wstk2.length = h.wcap.toNat) (_hws1 : wsort1.length = 2 * h.max_vars.toNat)
    (hl_lt : l < 2 * h.cur_vars.toNat) (h2l_lt : 2 * l < wvec.length)
    (h2l1_lt : 2 * l + 1 < wvec.length)
    (hoff_eq : off = wvec[2 * l].toNat) (hsz_eq : sz = wvec[2 * l + 1].toNat)
    (hoq : off ≤ q) (hqp : q ≤ off + sz)
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hlt_l : ∀ j < l,
      WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk j
        (watchOff wvec j) (watchSize wvec j))
    (hsub_l : ∀ j < 2 * h.cur_vars.toNat,
      (Arena.arenaWatchLargePairs wstk (watchOff wvec j) (watchSize wvec j)).Sublist
        (Arena.arenaWatchLargePairs wstk0 (watchOff wvec0 j) (watchSize wvec0 j)))
    (hout1 : ∀ idx, idx < off ∨ off + sz ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hout2 : ∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk1[idx]?)
    (hpre1 : WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk1 l off
      (q - off))
    (hsub1 : (Arena.arenaWatchLargePairs wstk1 off (q - off)).Sublist
      (Arena.arenaWatchLargePairs wstk off sz))
    (hm2 : FlushMem hp h wu nb1 vals lvl wvec wstk2 wsort1 R m2)
    (hJL : ∀ wvec' wstk' wu' m',
      wvec'.length = 4 * h.max_vars.toNat → wstk'.length = h.wcap.toNat →
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstk' →
      (∀ j < l + 1,
        WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk' j
          (watchOff wvec' j) (watchSize wvec' j)) →
      (∀ j < 2 * h.cur_vars.toNat,
        (Arena.arenaWatchLargePairs wstk' (watchOff wvec' j) (watchSize wvec' j)).Sublist
          (Arena.arenaWatchLargePairs wstk0 (watchOff wvec0 j) (watchSize wvec0 j))) →
      FlushMem hp h wu' nb1 vals lvl wvec' wstk' wsort1 R m' →
      JL (BitVec.ofNat 64 (l + 1), PUnit.unit) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, PUnit.unit) }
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
                      (Expr.let_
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
                                    fun p => Expr.jump JL (Arg.var p.fst, PUnit.unit))))
      m2 := by
  have hsz32 : q - off < 2 ^ 32 := by have := (wvec[2 * l + 1]'h2l1_lt).isLt; omega
  have hqbv : BitVec.setWidth 32
      (BitVec.ofNat 64 q - BitVec.setWidth 64 (wvec[2 * l]'h2l_lt)) = BitVec.ofNat 32 (q - off) :=
    bv32_ofNat_sub_setWidth hoff_eq.symm (by omega) hoq hsz32
  have hwu_bv : wu + (BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) +
      BitVec.setWidth 64 (wvec[2 * l + 1]'h2l1_lt) - BitVec.ofNat 64 q) =
      wu + BitVec.ofNat 64 (off + sz - q) := by
    rw [bv64_add_sub_cancel_q hoff_eq.symm hsz_eq.symm hoq hqp (by omega)]
  have h2l1_idx : (BitVec.ofNat 64 l <<< 1 + 1).toNat = 2 * l + 1 :=
    bv64_shl1_add1_toNat (by omega)
  have h2l1_lt' : (BitVec.ofNat 64 l <<< 1 + 1).toNat < wvec.length := by
    rw [h2l1_idx]; exact h2l1_lt
  sym =>
    fsteps
    ftactic =>
      have hoff_w : off = watchOff wvec l := by
        unfold watchOff; rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]; exact hoff_eq
      have hsz_w : sz = watchSize wvec l := by
        unfold watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]; exact hsz_eq
      obtain ⟨hwat', hlt'⟩ := fb_range_step_keep_post hdkp hwat_l hlt_l hl_lt h2l1_lt
        hoff_w hsz_w hoq hqp hsz32 hout1 hout2 hpre1
      have hsub' : ∀ j < 2 * h.cur_vars.toNat,
          (Arena.arenaWatchLargePairs wstk2
            (watchOff (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) j)
            (watchSize (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) j)).Sublist
            (Arena.arenaWatchLargePairs wstk0 (watchOff wvec0 j) (watchSize wvec0 j)) := by
        intro j hj
        by_cases hjl : j = l
        · subst hjl
          rw [fb_watchOff_set_size_self, fb_watchSize_set_size_self h2l1_lt]
          have hto : (BitVec.ofNat 32 (q - off)).toNat = q - off := by grind
          rw [hto, ← hoff_w, fb_wlp_congr fun k hk => hout2 (off + k) (Or.inl (by omega))]
          exact hsub1.trans (by rw [hoff_w, hsz_w]; exact hsub_l j hj)
        · rw [fb_watchOff_set_size_other hjl, fb_watchSize_set_size_other hjl]
          by_cases hj0 : watchSize wvec j = 0
          · rw [hj0]; exact List.nil_sublist _
          · by_cases hsz0 : sz = 0
            · rw [fb_wlp_congr fun k hk =>
                (hout2 _ (by omega)).trans (hout1 _ (by omega))]
              exact hsub_l j hj
            · have hd := (fb_modeWatchesInv_layout hwat_l).disjoint j l hj hl_lt hjl
                (Nat.pos_of_ne_zero hj0) (by rw [← hsz_w]; omega)
              rw [← hoff_w, ← hsz_w] at hd
              rw [fb_wlp_congr fun k hk => by
                have ho1 : watchOff wvec j + k < off ∨ off + sz ≤ watchOff wvec j + k := by
                  rcases hd with h1 | h2
                  · exact Or.inl (by omega)
                  · exact Or.inr (by omega)
                exact (hout2 _ (Or.imp (fun h1 => by omega) id ho1)).trans (hout1 _ ho1)]
              exact hsub_l j hj
      rw [show BitVec.ofNat 64 l + 1 = BitVec.ofNat 64 (l + 1) from
        (BitVec.ofNat_add _ _).symm]
      refine hJL (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) wstk2
        (wu + BitVec.ofNat 64 (off + sz - q)) _ (by simp [hwv_l]) hlen2 hwat' hlt' hsub' ?_
      have hwv_eq :
          wvec.set (BitVec.ofNat 64 l <<< 1 + 1).toNat
            (BitVec.setWidth 32 (BitVec.ofNat 64 q - BitVec.setWidth 64 (wvec[2 * l]'h2l_lt))) =
            wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off)) := by
        rw [hqbv, h2l1_idx]
      rw [← hwv_eq, ← hwu_bv]
      framecalc

private theorem flush_range_defrag_call {Γ : Env}
    (hDefragF : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplFlushSpec)
    {hp keep_before : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h collectFlushArrs vs)
    (hdkp : 0 < keep_before.toNat → h.dense_mode = 0#64)
    (hok0 : 0 < keep_before.toNat → ∀ l < 2 * h.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar h.oom h.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)))
    {wvec wstk wsort : List (BitVec 32)} {wu nb : BitVec 64} {ml : Mem 64}
    (hwv_l : wvec.length = 4 * h.max_vars.toNat) (hwl_l : wstk.length = h.wcap.toNat)
    (hws_l : wsort.length = 2 * h.max_vars.toNat)
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hlt_l : ∀ j < 2 * h.cur_vars.toNat,
      WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk j
        (watchOff wvec j) (watchSize wvec j))
    (hsub_l : ∀ j < 2 * h.cur_vars.toNat,
      (Arena.arenaWatchLargePairs wstk (watchOff wvec j) (watchSize wvec j)).Sublist
        (Arena.arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec j) (watchSize vs.watch_vec j)))
    (hml : FlushMem hp h wu nb vs.values vs.level wvec wstk wsort R ml)
    {Q : PUnit → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
      let h' := collectFlushHdr h wlen' wu' nb'
      let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      WatchHdrBounds h' → ArrLensOk h' collectFlushArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar wvec' wstk' →
      (∀ l < 2 * h.cur_vars.toNat,
        WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk' l
          (watchOff wvec' l) (watchSize wvec' l)) →
      (h'.dense_mode = 0#64 → ∀ l < 2 * h'.cur_vars.toNat,
        Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar h'.oom h'.cur_vars.toNat l
          (Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) →
      (Eq (h'.At hp) ⋆ ArrSet h' collectFlushArrs vs' ⋆ R) m' → Q () m') :
    Γ "kissat_defrag_vectors_impl" [i64] [] (hp, ()) ml (fun () m' => Q () m') X := by
  refine hDefragF (hp, ()) ml _ X ⟨(h.set_wusable wu).set_num_binary nb,
    ((vs.set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort, R,
    { max_vars_lt := hb.max_vars_lt, wcap_lt := hb.wcap_lt,
      cur_vars_le := hb.cur_vars_le, wlen_le := hb.wlen_le },
    flush_arrLensOk_upd hlen hwv_l hwl_l hws_l,
    fb_modeWatchesInv_layout hwat_l, flushMem_to_defrag_pre hml, ?_⟩
  intro wvec' wstk' wsort' wlen' m''
  dsimp only
  intro hb' hlen' hlay' _ hpres hm''
  rw [defragHdr_flushHdr_eq] at hb' hlen' hm''
  rw [flush_defrag_vs_eq] at hlen' hm''
  obtain ⟨hwat', hlt'⟩ := fb_range_defrag_post hdkp hlay' hpres hlt_l
  have hcv_f : (collectFlushHdr h wlen' 0#64 nb).cur_vars = h.cur_vars := by cases h; rfl
  have hoom_f : (collectFlushHdr h wlen' 0#64 nb).oom = h.oom := by cases h; rfl
  have hok' : (collectFlushHdr h wlen' 0#64 nb).dense_mode = 0#64 →
      ∀ l < 2 * (collectFlushHdr h wlen' 0#64 nb).cur_vars.toNat,
        Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar
          (collectFlushHdr h wlen' 0#64 nb).oom (collectFlushHdr h wlen' 0#64 nb).cur_vars.toNat l
          (Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)) := by
    intro _ l hl
    rw [hcv_f] at hl ⊢
    rw [hoom_f]
    by_cases hkz : keep_before.toNat = 0
    · rw [fb_wlp_nil_of_zero (hkz ▸ hlt' l hl)]
      exact ⟨List.nodup_nil, fun _ hm => by cases hm⟩
    · obtain ⟨hsz, hws⟩ := hpres l hl
      have hsub' : (Arena.arenaWatchLargePairs wstk' (watchOff wvec' l)
          (watchSize wvec' l)).Sublist
          (Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
            (watchSize vs.watch_vec l)) := by
        rw [hsz, fb_wlp_congr hws]; exact hsub_l l hl
      exact fb_watchLargePairsOk_sublist hsub' (hok0 (Nat.pos_of_ne_zero hkz) l hl)
  exact hQ wvec' wstk' wsort' wlen' 0#64 nb m'' hb' hlen' hlay' hwat' hlt' hok' hm''

private theorem flush_range_defrag_wp {Γ : Env}
    (hDefragF : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplFlushSpec)
    {hp keep_before : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h collectFlushArrs vs)
    (hdkp : 0 < keep_before.toNat → h.dense_mode = 0#64)
    (hok0 : 0 < keep_before.toNat → ∀ l < 2 * h.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar h.oom h.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)))
    {wvec wstk wsort : List (BitVec 32)} {wu nb : BitVec 64} {ml : Mem 64}
    (hwv_l : wvec.length = 4 * h.max_vars.toNat) (hwl_l : wstk.length = h.wcap.toNat)
    (hws_l : wsort.length = 2 * h.max_vars.toNat)
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hlt_l : ∀ j < 2 * h.cur_vars.toNat,
      WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk j
        (watchOff wvec j) (watchSize wvec j))
    (hsub_l : ∀ j < 2 * h.cur_vars.toNat,
      (Arena.arenaWatchLargePairs wstk (watchOff wvec j) (watchSize wvec j)).Sublist
        (Arena.arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec j) (watchSize vs.watch_vec j)))
    (hml : FlushMem hp h wu nb vs.values vs.level wvec wstk wsort R ml)
    {Q : PUnit → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
      let h' := collectFlushHdr h wlen' wu' nb'
      let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      WatchHdrBounds h' → ArrLensOk h' collectFlushArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar wvec' wstk' →
      (∀ l < 2 * h.cur_vars.toNat,
        WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk' l
          (watchOff wvec' l) (watchSize wvec' l)) →
      (h'.dense_mode = 0#64 → ∀ l < 2 * h'.cur_vars.toNat,
        Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar h'.oom h'.cur_vars.toNat l
          (Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) →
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
                                  "kissat_defrag_vectors_impl"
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
  have hcv_n : (collectFlushHdr h h.wlen wu nb).cur_vars = h.cur_vars := by cases h; rfl
  have hoom_n : (collectFlushHdr h h.wlen wu nb).oom = h.oom := by cases h; rfl
  have hok_nodef : (collectFlushHdr h h.wlen wu nb).dense_mode = 0#64 →
      ∀ l < 2 * (collectFlushHdr h h.wlen wu nb).cur_vars.toNat,
        Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar
          (collectFlushHdr h h.wlen wu nb).oom (collectFlushHdr h h.wlen wu nb).cur_vars.toNat l
          (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
    intro _ l hl
    rw [hcv_n] at hl ⊢
    rw [hoom_n]
    by_cases hkz : keep_before.toNat = 0
    · rw [fb_wlp_nil_of_zero (hkz ▸ hlt_l l hl)]
      exact ⟨List.nodup_nil, fun _ hm => by cases hm⟩
    · exact fb_watchLargePairsOk_sublist (hsub_l l hl) (hok0 (Nat.pos_of_ne_zero hkz) l hl)
  have hpost_sL : Q () ml :=
    hQ wvec wstk wsort h.wlen wu nb ml
      (flush_watchHdrBounds_upd hb hb.wlen_le)
      (flush_arrLensOk_upd hlen hwv_l hwl_l hws_l)
      (fb_modeWatchesInv_layout hwat_l) hwat_l hlt_l hok_nodef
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
          refine flush_range_defrag_call hDefragF hb hlen hdkp hok0 hwv_l hwl_l hws_l
            hwat_l hlt_l hsub_l hml ?_
          intro wvec' wstk' wsort' wlen' wu' nb' m'' _ _ hb' hlen' hlay' hwat' hlt' hok' hm''
          exact hJif m'' (hQ wvec' wstk' wsort' wlen' wu' nb' m'' hb' hlen' hlay' hwat' hlt'
            hok' hm'')
      · ftactic => sym => fsteps; exact hpost_sL) ?_
  intro Js hJs
  sym =>
    fsteps_nogrp
    · ftactic => rfl
    · ftactic => rfl
    · ftactic => exact hpost_sL

private theorem flush_range_bin_body_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp keep_before : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl wvec wstk wstk1 wsort1 : List (BitVec 32)} {wu nb1 : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64} {l off sz p q : Nat} {w0 : BitVec 32}
    {nlitsv : BitVec 64} {lfix ofix : Bool}
    {JB : Cont [i64, i64]}
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (_hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hl_lt : l < 2 * h.cur_vars.toNat)
    (_hnl : nlitsv.toNat = 2 * h.cur_vars.toNat)
    (hoq : off ≤ q) (hqp : q ≤ p) (hp_lt : p < off + sz)
    (hlen1 : wstk1.length = h.wcap.toNat) (hws1 : wsort1.length = 2 * h.max_vars.toNat)
    (hp_w : p < wstk1.length) (hq_w : q < wstk1.length)
    (hw0_eq : wstk1[p]'hp_w = w0) (_hw0_at : wstk1[p]? = some w0)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt_o : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent_o : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hrem' : ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l (p + 1) (off + sz - p - 1))
    (hout1 : ∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hpre1 : WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk1 l off
      (q - off))
    (hsub_in : (Arena.arenaWatchLargePairs wstk1 off (q - off) ++
      Arena.arenaWatchLargePairs wstk p (off + sz - p)).Sublist
      (Arena.arenaWatchLargePairs wstk off sz))
    (hm1 : FlushMem hp h wu nb1 vals lvl wvec wstk1 wsort1 R m1)
    (hJB : ∀ st : Nat × Nat × List (BitVec 32) × BitVec 64 × List (BitVec 32), ∀ mB,
      (p < st.1 ∧ st.1 ≤ off + sz ∧ off ≤ st.2.1 ∧ st.2.1 ≤ st.1 ∧
        st.2.2.1.length = h.wcap.toNat ∧ st.2.2.2.2.length = 2 * h.max_vars.toNat ∧
        (∀ idx, idx < off ∨ st.1 ≤ idx → st.2.2.1[idx]? = wstk[idx]?) ∧
        ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
          st.2.2.1 l st.1 (off + sz - st.1) ∧
        WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar st.2.2.1 l off
          (st.2.1 - off) ∧
        (Arena.arenaWatchLargePairs st.2.2.1 off (st.2.1 - off) ++
          Arena.arenaWatchLargePairs wstk st.1 (off + sz - st.1)).Sublist
          (Arena.arenaWatchLargePairs wstk off sz) ∧
        FlushMem hp h wu st.2.2.2.1 vals lvl wvec st.2.2.1 st.2.2.2.2 R mB) →
      JB (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()) mB) :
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
        Expr.group
          (fun (_ : Tup Cont [[]]) =>
            Blocks.cons
              (fun _ =>
                Expr.group
                  (fun (_ : Tup Cont [[]]) =>
                    Blocks.cons
                      (fun _ =>
                        Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 q), PUnit.unit))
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
              Blocks.nil)
          fun Js_1 =>
          Expr.jnz (Arg.var lfix) (Expr.jump Js_1.fst PUnit.unit)
            (Expr.jnz (Arg.var ofix) (Expr.jump Js_1.fst PUnit.unit)
              (Expr.group
                (fun (_ : Tup Cont [[i64]]) =>
                  Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)) Blocks.nil)
                fun Js =>
                Expr.jnz (Arg.var lfix) (Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 q), PUnit.unit))
                  (Expr.group
                    (fun (_ : Tup Cont [[i64]]) =>
                      Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))
                        Blocks.nil)
                    fun Js =>
                    Expr.group
                      (fun (_ : Tup Cont [[]]) =>
                        Blocks.cons
                          (fun _ =>
                            Expr.group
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
                                              args := (Arg.var (BitVec.ofNat 64 q), Arg.imm 1,
                                                PUnit.unit) }
                                            fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                                  Blocks.nil)
                              fun Js =>
                              Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var otv, PUnit.unit) }
                                fun p_3 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                                    args := (Arg.var p_3.fst, Arg.var nlitsv, PUnit.unit) }
                                  fun p_4 =>
                                  Expr.jnz (Arg.var p_4.fst)
                                    (Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var otv, PUnit.unit) }
                                      fun p =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                                        fun p =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var h.wsort, Arg.var p.fst, PUnit.unit) }
                                          fun p =>
                                          Expr.let_
                                            { sig := [i64], code := OpCode.trunc 64 32,
                                              args := (Arg.var (BitVec.ofNat 64 l), PUnit.unit) }
                                            fun p_5 =>
                                            Expr.store (t := i32) (Arg.var p_5.fst) (Arg.var p.fst)
                                              (Expr.jump Js.fst PUnit.unit))
                                    (Expr.jump Js.fst PUnit.unit))
                          Blocks.nil)
                      fun Js_2 =>
                      Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var otv, PUnit.unit) }
                        fun p_2 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                            args := (Arg.var p_2.fst, Arg.var nlitsv, PUnit.unit) }
                          fun p_3 =>
                          Expr.jnz (Arg.var p_3.fst)
                            (Expr.let_
                              { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var otv, PUnit.unit) }
                              fun p_4 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p_4.fst, Arg.imm 4, PUnit.unit) }
                                fun p_5 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var h.wsort, Arg.var p_5.fst, PUnit.unit) }
                                  fun p_6 =>
                                  Expr.load i32 (Arg.var p_6.fst) fun ld =>
                                    Expr.let_
                                      { sig := [i64], code := OpCode.trunc 64 32,
                                        args := (Arg.var (BitVec.ofNat 64 l), PUnit.unit) }
                                      fun p_7 =>
                                      Expr.let_
                                        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                                          args := (Arg.var ld, Arg.var p_7.fst, PUnit.unit) }
                                        fun p_8 =>
                                        Expr.jnz (Arg.var p_8.fst)
                                          (Expr.group
                                            (fun (_ : Tup Cont [[]]) =>
                                              Blocks.cons
                                                (fun _ =>
                                                  Expr.jump Js.fst
                                                    (Arg.var (BitVec.ofNat 64 q), PUnit.unit))
                                                Blocks.nil)
                                            fun Js =>
                                            Expr.let_
                                              { sig := [i32], code := OpCode.zext 32 64,
                                                args := (Arg.var otv, PUnit.unit) }
                                              fun p =>
                                              Expr.let_
                                                { sig := [i64, i64],
                                                  code := OpCode.cmp .ult i64 Ty.bool rfl,
                                                  args := (Arg.var (BitVec.ofNat 64 l),
                                                    Arg.var p.fst, PUnit.unit) }
                                                fun p =>
                                                Expr.jnz (Arg.var p.fst)
                                                  (Expr.let_
                                                    { sig := [i64, i64], code := OpCode.add i64,
                                                      args := (Arg.var hp, Arg.imm 504,
                                                        PUnit.unit) }
                                                    fun p =>
                                                    Expr.load i64 (Arg.var p.fst) fun ld =>
                                                      Expr.let_
                                                        { sig := [i64, i64],
                                                          code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                                          args := (Arg.var ld, Arg.imm 0,
                                                            PUnit.unit) }
                                                        fun p =>
                                                        Expr.jnz (Arg.var p.fst)
                                                          (Expr.let_
                                                            { sig := [i64, i64],
                                                              code := OpCode.add i64,
                                                              args := (Arg.var hp,
                                                                Arg.imm 504, PUnit.unit) }
                                                            fun p =>
                                                            Expr.load i64 (Arg.var p.fst) fun ld =>
                                                              Expr.let_
                                                                { sig := [i64, i64],
                                                                  code := OpCode.sub i64,
                                                                  args := (Arg.var ld,
                                                                    Arg.imm 1, PUnit.unit) }
                                                                fun p =>
                                                                Expr.let_
                                                                  { sig := [i64, i64],
                                                                    code := OpCode.add i64,
                                                                    args := (Arg.var hp,
                                                                      Arg.imm 504, PUnit.unit) }
                                                                  fun p_9 =>
                                                                  Expr.store (t := i64)
                                                                    (Arg.var p.fst)
                                                                    (Arg.var p_9.fst)
                                                                    (Expr.jump Js.fst PUnit.unit))
                                                          (Expr.jump Js.fst PUnit.unit))
                                                  (Expr.jump Js.fst PUnit.unit))
                                          (Expr.jump Js_2.fst PUnit.unit))
                            (Expr.jump Js_2.fst PUnit.unit)))))
      m1 := by
  intro otv
  have hot_ws : (BitVec.setWidth 64 otv).toNat < wsort1.length := by
    have : (BitVec.setWidth 64 otv).toNat = otv.toNat := by grind (instances := 0)
    dsimp only [otv] at this hlt_o ⊢; omega
  have hw0_orig : wstk[p]? = some w0 :=
    (hout1 p (Or.inr (Nat.le_refl p))).symm.trans (hw0_eq ▸ List.getElem?_eq_getElem hp_w)
  have hwlp_step : Arena.arenaWatchLargePairs wstk p (off + sz - p) =
      Arena.arenaWatchLargePairs wstk (p + 1) (off + sz - (p + 1)) := by
    rw [show off + sz - p = (off + sz - (p + 1)) + 1 by omega, fb_wlp_step, hw0_orig,
      Option.getD_some, ite_eq_right hbin]
  refine wp_join_state (ts := [i64])
    (α := Nat × List (BitVec 32) × BitVec 64 × List (BitVec 32))
    (fun st => (BitVec.ofNat 64 st.1, ()))
    (fun (q', wstk', nb', wsort') mQ =>
      off ≤ q' ∧ q' ≤ p + 1 ∧ wstk'.length = h.wcap.toNat ∧
      wsort'.length = 2 * h.max_vars.toNat ∧
      (∀ idx, idx < off ∨ p + 1 ≤ idx → wstk'[idx]? = wstk[idx]?) ∧
      WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk' l off (q' - off) ∧
      (Arena.arenaWatchLargePairs wstk' off (q' - off) ++
        Arena.arenaWatchLargePairs wstk (p + 1) (off + sz - (p + 1))).Sublist
        (Arena.arenaWatchLargePairs wstk off sz) ∧
      FlushMem hp h wu nb' vals lvl wvec wstk' wsort' R mQ) ?_ ?_
  · intro _ ⟨q', wstk', nb', wsort'⟩ mQ ⟨hoq', hqp', hlen', hws', hout', hpre', hsub', hmQ⟩
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps
      ftactic =>
        rw [show BitVec.ofNat 64 p + 1 = BitVec.ofNat 64 (p + 1) from (BitVec.ofNat_add _ _).symm]
        refine hJB (p + 1, q', wstk', nb', wsort') mQ
          ⟨by omega, by omega, hoq', hqp', hlen', hws', hout', ?_, hpre', hsub', hmQ⟩
        refine modeWatchSliceOk_relocate
          (by simpa [show off + sz - p - 1 = off + sz - (p + 1) by omega] using hrem')
          (fun k hk => by rw [hout' _ (by omega), ← hout1 _ (by omega)])
  · intro Jq hJq
    refine wp_join0 (fun mD => mD = m1) ?_ ?_
    · intro _ mD hmD
      subst hmD; rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine flush_range_dec_nb_wp hm1 ?_
            intro nb' mN hmN
            exact hJq (q, wstk1, nb', wsort1) mN
              ⟨hoq, by omega, hlen1, hws1, fun i hi => hout1 i (by omega), hpre1,
                (by rw [← hwlp_step]; exact hsub_in), hmN⟩
    · intro Jd hJd
      sym =>
        fsteps_nogrp
        · ftactic => rfl
        · ftactic => rfl
        · ftactic =>
            refine wp_join_state (ts := [i64])
              (α := Nat × List (BitVec 32) × BitVec 64 × List (BitVec 32))
              (fun st => (BitVec.ofNat 64 st.1, ()))
              (fun (q', wstk', nb', wsort') mQ =>
                off ≤ q' ∧ q' ≤ p + 1 ∧ wstk'.length = h.wcap.toNat ∧
                wsort'.length = 2 * h.max_vars.toNat ∧
                (∀ idx, idx < off ∨ p + 1 ≤ idx → wstk'[idx]? = wstk[idx]?) ∧
                WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk' l off
                  (q' - off) ∧
                (Arena.arenaWatchLargePairs wstk' off (q' - off) ++
                  Arena.arenaWatchLargePairs wstk (p + 1) (off + sz - (p + 1))).Sublist
                  (Arena.arenaWatchLargePairs wstk off sz) ∧
                FlushMem hp h wu nb' vals lvl wvec wstk' wsort' R mQ) ?_ ?_
            · intro _ ⟨q', wstk', nb', wsort'⟩ mQ hst
              rw [Blocks.get_here]; dsimp only
              sym => fsteps; ftactic => exact hJq (q', wstk', nb', wsort') mQ hst
            · intro Jq' hJq'
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_state (ts := [i64])
                      (α := Nat × List (BitVec 32) × BitVec 64 × List (BitVec 32))
                      (fun st => (BitVec.ofNat 64 st.1, ()))
                      (fun (q', wstk', nb', wsort') mQ =>
                        off ≤ q' ∧ q' ≤ p + 1 ∧ wstk'.length = h.wcap.toNat ∧
                        wsort'.length = 2 * h.max_vars.toNat ∧
                        (∀ idx, idx < off ∨ p + 1 ≤ idx → wstk'[idx]? = wstk[idx]?) ∧
                        WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk' l off
                          (q' - off) ∧
                        (Arena.arenaWatchLargePairs wstk' off (q' - off) ++
                          Arena.arenaWatchLargePairs wstk (p + 1) (off + sz - (p + 1))).Sublist
                          (Arena.arenaWatchLargePairs wstk off sz) ∧
                        FlushMem hp h wu nb' vals lvl wvec wstk' wsort' R mQ) ?_ ?_
                    · intro _ ⟨q', wstk', nb', wsort'⟩ mQ hst
                      rw [Blocks.get_here]; dsimp only
                      sym => fsteps; ftactic => exact hJq' (q', wstk', nb', wsort') mQ hst
                    · intro Jq'' hJq''
                      refine wp_join0 (fun mS => mS = m1) ?_ ?_
                      · intro _ mS hmS
                        subst hmS; rw [Blocks.get_here]
                        refine wp_join0 (fun mW => ∃ wsort',
                            wsort'.length = 2 * h.max_vars.toNat ∧
                            FlushMem hp h wu nb1 vals lvl wvec wstk1 wsort' R mW) ?_ ?_
                        · intro _ mW ⟨wsort', hws', hmW⟩
                          rw [Blocks.get_here]
                          sym =>
                            fsteps
                            ftactic =>
                              have hpre' : WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat
                                  alen ar (wstk1.set q w0) l off (q + 1 - off) := by
                                rw [show q + 1 - off = (q - off) + 1 by omega]
                                refine fb_watchSliceLtOk_append_bin
                                  (fb_watchSliceLtOk_relocate
                                    (fun k hk => List.getElem?_set_ne (by omega)) hpre1)
                                  ?_ hbin hne hlt_o hent_o
                                rw [show off + (q - off) = q by omega]
                                exact List.getElem?_set_self hq_w
                              have hq_sub : Arena.arenaWatchLargePairs (wstk1.set q w0) off
                                  (q + 1 - off) =
                                  Arena.arenaWatchLargePairs wstk1 off (q - off) := by
                                rw [show q + 1 - off = (q - off) + 1 by omega]
                                refine fb_wlp_append_bin
                                  (fun k hk => List.getElem?_set_ne (by omega)) hpre1 ?_ hbin
                                rw [show off + (q - off) = q by omega]
                                exact List.getElem?_set_self hq_w
                              rw [show BitVec.ofNat 64 q + 1 = BitVec.ofNat 64 (q + 1) from
                                (BitVec.ofNat_add _ _).symm]
                              refine hJq'' (q + 1, wstk1.set q w0, nb1, wsort') _
                                ⟨by omega, by omega, by simp [hlen1], hws', fun idx hidx => by
                                  rw [List.getElem?_set_ne (by omega)]
                                  exact hout1 idx (by omega),
                                hpre', (by rw [hq_sub, ← hwlp_step]; exact hsub_in), ?_⟩
                              rw [← hw0_eq]; framecalc
                        · intro Js hJs
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine ⟨wsort1.set otv.toNat (BitVec.ofNat 32 l),
                                  by simp [hws1], ?_⟩
                                framecalc
                            · ftactic => exact ⟨wsort1, hws1, hm1⟩
                      · intro Js2 hJs2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine flush_range_dec_nb_wp hm1 ?_
                              intro nb' mN hmN
                              exact hJq'' (q, wstk1, nb', wsort1) mN
                                ⟨hoq, by omega, hlen1, hws1, fun i hi => hout1 i (by omega),
                                  hpre1, (by rw [← hwlp_step]; exact hsub_in), hmN⟩
                          · ftactic => rfl
                          · ftactic => rfl

private theorem flush_range_large_inner_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp keep_before : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl wvec wstk wstk1 wsort1 : List (BitVec 32)} {wu nb1 : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64} {l off sz p q : Nat} {w0 cr : BitVec 32} {lfix : Bool}
    {Jq : Cont [i64]}
    (hlen1 : wstk1.length = h.wcap.toNat)
    (_hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (hoq : off ≤ q) (hq_w : q < wstk1.length) (hqp : q ≤ p) (hp2_le : p + 2 ≤ off + sz)
    (hp_w : p < wstk1.length) (hp1_w : p + 1 < wstk1.length)
    (hw0_at : wstk1[p]? = some w0) (hcr_eq : wstk1[p + 1]'hp1_w = cr)
    (hlg : (w0 &&& 0x80000000#32) = 0#32)
    (hcr_lt : cr.toNat < 0x80000000) (hcr_ref : cr.toNat ∈ arenaClauseRefs ar alen)
    (hout1 : ∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hpre1 : WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk1 l off
      (q - off))
    (hsub_in : (Arena.arenaWatchLargePairs wstk1 off (q - off) ++
      Arena.arenaWatchLargePairs wstk p (off + sz - p)).Sublist
      (Arena.arenaWatchLargePairs wstk off sz))
    (hm1 : FlushMem hp h wu nb1 vals lvl wvec wstk1 wsort1 R m1)
    (hJq : ∀ st : Nat × List (BitVec 32), ∀ mK,
      (off ≤ st.1 ∧ st.1 ≤ p + 2 ∧ st.2.length = h.wcap.toNat ∧
        (∀ idx, idx < off ∨ p + 2 ≤ idx → st.2[idx]? = wstk[idx]?) ∧
        WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar st.2 l off
          (st.1 - off) ∧
        (Arena.arenaWatchLargePairs st.2 off (st.1 - off) ++
          Arena.arenaWatchLargePairs wstk (p + 2) (off + sz - (p + 2))).Sublist
          (Arena.arenaWatchLargePairs wstk off sz) ∧
        FlushMem hp h wu nb1 vals lvl wvec st.2 wsort1 R mK) →
      Jq (BitVec.ofNat 64 st.1, PUnit.unit) mK) :
    wp Γ Q X
      (Expr.group
        (fun (_ : Tup Cont [[i64]]) =>
          Blocks.cons
            (fun p => Expr.jump Jq (Arg.var p.fst, PUnit.unit))
            Blocks.nil)
        fun Js =>
        Expr.jnz (Arg.var lfix) (Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 q), PUnit.unit))
          (Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
              args := (Arg.var keep_before, Arg.imm 0, PUnit.unit) }
            fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var (wstk1[p + 1]'hp1_w), PUnit.unit) }
                fun p_2 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                    args := (Arg.var p_2.fst, Arg.var keep_before, PUnit.unit) }
                  fun p_3 =>
                  Expr.jnz (Arg.var p_3.fst)
                    (Expr.let_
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
                            fun p_6 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_6.fst, Arg.imm 4, PUnit.unit) }
                              fun p_7 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var h.watch_stk, Arg.var p_7.fst, PUnit.unit) }
                                fun p_8 =>
                                Expr.store (t := i32) (Arg.var (wstk1[p + 1]'hp1_w))
                                  (Arg.var p_8.fst)
                                  (Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var (BitVec.ofNat 64 q), Arg.imm 2, PUnit.unit) }
                                    fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))))
                    (Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 q), PUnit.unit)))
              (Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 q), PUnit.unit))))
      m1 := by
  have hw0_orig : wstk[p]? = some w0 :=
    (hout1 p (Or.inr (Nat.le_refl p))).symm.trans hw0_at
  have hcr_orig : wstk[p + 1]? = some cr :=
    (hout1 (p + 1) (Or.inr (by omega))).symm.trans (hcr_eq ▸ List.getElem?_eq_getElem hp1_w)
  have hwlp_step : Arena.arenaWatchLargePairs wstk p (off + sz - p) =
      (w0, cr) :: Arena.arenaWatchLargePairs wstk (p + 2) (off + sz - (p + 2)) := by
    rw [show off + sz - p = (off + sz - (p + 2) + 1) + 1 by omega, fb_wlp_step]
    simp only [hw0_orig, hcr_orig, Option.getD_some, hlg, ↓reduceIte]
  refine wp_join_state (ts := [i64]) (α := Nat × List (BitVec 32))
    (fun st => (BitVec.ofNat 64 st.1, ()))
    (fun (q', wstk') mK =>
      off ≤ q' ∧ q' ≤ p + 2 ∧ wstk'.length = h.wcap.toNat ∧
      (∀ idx, idx < off ∨ p + 2 ≤ idx → wstk'[idx]? = wstk[idx]?) ∧
      WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk' l off (q' - off) ∧
      (Arena.arenaWatchLargePairs wstk' off (q' - off) ++
        Arena.arenaWatchLargePairs wstk (p + 2) (off + sz - (p + 2))).Sublist
        (Arena.arenaWatchLargePairs wstk off sz) ∧
      FlushMem hp h wu nb1 vals lvl wvec wstk' wsort1 R mK) ?_ ?_
  · intro _ ⟨q', wstk'⟩ mK hst
    rw [Blocks.get_here]; dsimp only
    sym => fsteps; ftactic => exact hJq (q', wstk') mK hst
  · intro Js hJs
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsub_skip : (Arena.arenaWatchLargePairs wstk1 off (q - off) ++
              Arena.arenaWatchLargePairs wstk (p + 2) (off + sz - (p + 2))).Sublist
              (Arena.arenaWatchLargePairs wstk off sz) :=
            ((List.Sublist.refl _).append (.cons (w0, cr) (.refl _))).trans
              (by rw [← hwlp_step]; exact hsub_in)
          exact hJs (q, wstk1) m1
            ⟨hoq, by omega, hlen1, fun i hi => hout1 i (by omega), hpre1, hsub_skip, hm1⟩
      · ftactic =>
          have hkp : cr.toNat < keep_before.toNat := by rw [← hcr_eq]; grind (instances := 0)
          let wstk2 := (wstk1.set q (wstk1[p]'hp_w)).set (q + 1) cr
          have hw0_eq : wstk1[p]'hp_w = w0 := by
            have h1 := List.getElem?_eq_getElem hp_w
            rw [hw0_at] at h1
            exact (Option.some.inj h1).symm
          have hpre' : WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk2
              l off (q + 2 - off) := by
            rw [show q + 2 - off = (q - off) + 2 by omega]
            refine fb_watchSliceLtOk_append_large
              (fb_watchSliceLtOk_relocate (fun k hk => by
                dsimp only [wstk2]
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]) hpre1)
              ?_ ?_ (hw0_eq ▸ hlg) hcr_lt hkp hcr_ref
            · rw [show off + (q - off) = q by omega]
              dsimp only [wstk2]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hq_w]
            · rw [show off + (q - off) + 1 = q + 1 by omega]
              dsimp only [wstk2]
              rw [List.getElem?_set_self (by simp [hlen1]; omega)]
          have hkeep_eq : Arena.arenaWatchLargePairs wstk2 off (q + 2 - off) =
              Arena.arenaWatchLargePairs wstk1 off (q - off) ++ [(w0, cr)] := by
            rw [show q + 2 - off = (q - off) + 2 by omega]
            refine fb_wlp_append_large (fun k hk => by
              dsimp only [wstk2]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
              hpre1 ?_ ?_ hlg
            · rw [show off + (q - off) = q by omega]
              dsimp only [wstk2]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hq_w, hw0_eq]
            · rw [show off + (q - off) + 1 = q + 1 by omega]
              dsimp only [wstk2]
              rw [List.getElem?_set_self (by simp [hlen1]; omega)]
          have hsub' : (Arena.arenaWatchLargePairs wstk2 off (q + 2 - off) ++
              Arena.arenaWatchLargePairs wstk (p + 2) (off + sz - (p + 2))).Sublist
              (Arena.arenaWatchLargePairs wstk off sz) := by
            rw [hkeep_eq, List.append_assoc, List.singleton_append, ← hwlp_step]
            exact hsub_in
          rw [show BitVec.ofNat 64 q + 2 = BitVec.ofNat 64 (q + 2) from
            (BitVec.ofNat_add _ _).symm]
          refine hJs (q + 2, wstk2) _ ⟨by omega, by omega, by simp [wstk2, hlen1],
            fun idx hidx => by
              dsimp only [wstk2]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              exact hout1 idx (by omega),
            hpre', hsub', ?_⟩
          dsimp only [wstk2]; framecalc
      · ftactic =>
          have hsub_skip : (Arena.arenaWatchLargePairs wstk1 off (q - off) ++
              Arena.arenaWatchLargePairs wstk (p + 2) (off + sz - (p + 2))).Sublist
              (Arena.arenaWatchLargePairs wstk off sz) :=
            ((List.Sublist.refl _).append (.cons (w0, cr) (.refl _))).trans
              (by rw [← hwlp_step]; exact hsub_in)
          exact hJs (q, wstk1) m1
            ⟨hoq, by omega, hlen1, fun i hi => hout1 i (by omega), hpre1, hsub_skip, hm1⟩
      · ftactic =>
          have hsub_skip : (Arena.arenaWatchLargePairs wstk1 off (q - off) ++
              Arena.arenaWatchLargePairs wstk (p + 2) (off + sz - (p + 2))).Sublist
              (Arena.arenaWatchLargePairs wstk off sz) :=
            ((List.Sublist.refl _).append (.cons (w0, cr) (.refl _))).trans
              (by rw [← hwlp_step]; exact hsub_in)
          exact hJs (q, wstk1) m1
            ⟨hoq, by omega, hlen1, fun i hi => hout1 i (by omega), hpre1, hsub_skip, hm1⟩

private theorem flush_range_k_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl wvec wstk1 wsort1 : List (BitVec 32)} {wu nb1 : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64} {off sz q : Nat} {endv : BitVec 64}
    {cont : Expr Val Cont []}
    (hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (hlen1 : wstk1.length = h.wcap.toNat)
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

private def FbAllLargeOk (cv alen : Nat) (oom : BitVec 64)
    (ar wvec wstk : List (BitVec 32)) : Prop :=
  ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar oom cv l
    (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))

private def FbOuterSub (n : Nat) (wvec wstk wvec0 wstk0 : List (BitVec 32)) : Prop :=
  ∀ j < n,
    (Arena.arenaWatchLargePairs wstk (watchOff wvec j) (watchSize wvec j)).Sublist
      (Arena.arenaWatchLargePairs wstk0 (watchOff wvec0 j) (watchSize wvec0 j))

private def FbInnerSub (wstk1 wstk : List (BitVec 32)) (off sz q p : Nat) : Prop :=
  (Arena.arenaWatchLargePairs wstk1 off (q - off) ++
    Arena.arenaWatchLargePairs wstk p (off + sz - p)).Sublist
    (Arena.arenaWatchLargePairs wstk off sz)

public theorem kissat_flush_binary_watches_range_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec) :
    ∀ xs m Q X, flushBinaryWatchesRangeSpec xs m Q X →
      Func.wp Γ kissat_flush_binary_watches_range_body xs m Q X := by
  rintro ⟨hp, keep_before, ⟨⟩⟩ m0 Q X
    ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hdkp, hwat, hok0, hm0, hQ⟩
  change BitVec 64 at hp keep_before
  have hok0' : 0 < keep_before.toNat →
      FbAllLargeOk h.cur_vars.toNat alen h.oom ar vs.watch_vec vs.watch_stk := hok0
  clear hok0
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
  have hDefragF := defragVectorsImplFlushSpec_of_spec hDefrag
  dsimp only [Func.wp, kissat_flush_binary_watches_range_body]
  have hnlits : (h.cur_vars <<< (1 : BitVec 64)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_toNat (by omega)
  have hnlits_n : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_toNat (by omega)
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine flush_range_s0_wp hnlits hcv hmx hws hmem0 ?_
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
                (∀ j < l, WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar
                  wstk j (watchOff wvec j) (watchSize wvec j)) ∧
                FbOuterSub (2 * h.cur_vars.toNat) wvec wstk vs.watch_vec vs.watch_stk ∧
                FlushMem hp h wu nb vs.values vs.level wvec wstk wsort R ml) ?_ ?_
            · intro JL hJL
              sym =>
                fsteps
                ftactic =>
                  exact hJL (0, vs.watch_vec, vs.watch_stk, h.wusable, h.num_binary, wsort0) m0'
                    ⟨Nat.zero_le _, hwv, hwl, hws0, hwat, fun _ hj => by omega,
                      fun _ _ => List.Sublist.refl _, hm0'⟩
            · intro JL ⟨l, wvec, wstk, wu, nb, wsort⟩ ml
                  ⟨hl_le, hwv_l, hwl_l, hws_l, hwat_l, hlt_l, hsub_l, hml⟩ ihL
              rw [Blocks.get_here]
              dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hl_lt : l < 2 * h.cur_vars.toNat := by grind (instances := 0)
                    have h2l1_lt : 2 * l + 1 < wvec.length := by omega
                    have hsz_eq : watchSize wvec l = wvec[2 * l + 1].toNat := by
                      unfold watchSize
                      rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
                    have hsz0 : watchSize wvec l = 0 := by rw [hsz_eq]; grind (instances := 0)
                    rw [show BitVec.ofNat 64 l + 1 = BitVec.ofNat 64 (l + 1) from
                      (BitVec.ofNat_add _ _).symm]
                    refine ihL (l + 1, wvec, wstk, wu, nb, wsort) ml (by omega)
                      ⟨by omega, hwv_l, hwl_l, hws_l, hwat_l, fun j hj => ?_, hsub_l, hml⟩
                    by_cases hjl : j = l
                    · subst hjl; rw [hsz0]; exact .empty
                    · exact hlt_l j (by omega)
                · ftactic =>
                    have hl_lt : l < 2 * h.cur_vars.toNat := by grind (instances := 0)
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
                    have hsz_pos : 0 < sz := by rw [hsz_eq]; grind (instances := 0)
                    have hl_v : l < vs.values.length := by omega
                    have hl_lvl : (BitVec.ofNat 64 l >>> 1#64).toNat < vs.level.length := by
                      have : (BitVec.ofNat 64 l >>> 1#64).toNat = l / 2 := by grind (instances := 0)
                      omega
                    have hl_lvl' : (BitVec.ofNat 64 l >>> (1 : Nat)).toNat <
                        vs.level.length := by
                      have : (BitVec.ofNat 64 l >>> (1 : Nat)).toNat = l / 2 := by
                        grind (instances := 0)
                      omega
                    refine wp_join_state_pure (ts := [.bool]) (α := Bool)
                      (fun b => (b, PUnit.unit)) (fun _ => True) ?_ ?_
                    · intro _ lfix _
                      rw [Blocks.get_here]
                      dsimp only
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_while_state (ts := [i64, i64])
                            (α := Nat × Nat × List (BitVec 32) × BitVec 64 × List (BitVec 32))
                            (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, PUnit.unit))
                            (fun st => off + sz - st.1)
                            (fun (p, q, wstk1, nb1, wsort1) m1 =>
                              off ≤ q ∧ q ≤ p ∧ p ≤ off + sz ∧
                              wstk1.length = h.wcap.toNat ∧
                              wsort1.length = 2 * h.max_vars.toNat ∧
                              (∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?) ∧
                              ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur
                                h.cur_vars.toNat alen ar wstk1 l p (off + sz - p) ∧
                              WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen
                                ar wstk1 l off (q - off) ∧
                              FbInnerSub wstk1 wstk off sz q p ∧
                              FlushMem hp h wu nb1 vs.values vs.level wvec wstk1 wsort1
                                R m1) ?_ ?_
                          · intro J1 hJ1
                            sym =>
                              fsteps
                              ftactic =>
                                have hoff_bv : BitVec.setWidth 64 wvec[2 * l] =
                                    BitVec.ofNat 64 off := by
                                  apply BitVec.eq_of_toNat_eq; grind (instances := 0)
                                rw [hoff_bv]
                                exact hJ1 (off, off, wstk, nb, wsort) ml
                                  ⟨Nat.le_refl _, Nat.le_refl _, by omega, hwl_l, hws_l,
                                    fun _ _ => rfl,
                                    by rw [Nat.add_sub_cancel_left]
                                       exact fb_modeWatchesInv_slice hwat_l hl_lt,
                                    by rw [Nat.sub_self]; exact .empty,
                                    by rw [FbInnerSub, Nat.sub_self, Nat.add_sub_cancel_left]
                                       simp [Arena.arenaWatchLargePairs], hml⟩
                          · intro J1 ⟨p, q, wstk1, nb1, wsort1⟩ m1
                                ⟨hoq, hqp, hpe, hlen1, hws1, hout1, hrem1, hpre1, hsub_in, hm1⟩ ih1
                            rw [Blocks.get_here]
                            dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hp_lt : p < off + sz := by
                                    rw [hoff_eq, hsz_eq] at *; grind (instances := 0)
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
                                          WatchSliceLtOk keep_before.toNat F_cur
                                            h.cur_vars.toNat alen ar wstk' l off (q' - off) ∧
                                          FbInnerSub wstk' wstk off sz q' p' ∧
                                          FlushMem hp h wu nb' vs.values vs.level wvec
                                            wstk' wsort' R mB) ?_ ?_
                                      · intro _ ⟨p', q', wstk', nb', wsort'⟩ mB
                                            ⟨hpp', hpe', hoq', hqp', hlen', hws', hout',
                                              hrem', hpre', hsub', hmB⟩
                                        rw [Blocks.get_here]
                                        dsimp only
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            exact ih1 (p', q', wstk', nb', wsort') mB
                                              (by omega) ⟨hoq', hqp', hpe', hlen', hws',
                                                hout', hrem', hpre', hsub', hmB⟩
                                      · intro JB hJB
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hbin : (w0 &&& 0x80000000#32) ≠ 0#32 :=
                                                by assumption
                                              obtain ⟨hne, hlt_o, hent_o, hrem'⟩ := hstep.1 hbin
                                              let ot := w0 &&& 0x7FFFFFFF#32
                                              have hot_lt : ot.toNat < 2 * h.cur_vars.toNat :=
                                                hlt_o
                                              have hot_v : (BitVec.setWidth 64 ot).toNat <
                                                  vs.values.length := by grind (instances := 0)
                                              have hot_lvl :
                                                  (BitVec.setWidth 64 (ot >>> 1#32)).toNat <
                                                    vs.level.length := by grind (instances := 0)
                                              have hot_lvl' :
                                                  (BitVec.setWidth 64 ot >>> 1#64).toNat <
                                                    vs.level.length := by grind (instances := 0)
                                              have hot_ws : (BitVec.setWidth 64 ot).toNat <
                                                  wsort1.length := by grind (instances := 0)
                                              refine wp_join_state_pure (ts := [.bool])
                                                (α := Bool) (fun b => (b, PUnit.unit))
                                                (fun _ => True) ?_ ?_
                                              · intro _ ofix _
                                                rw [Blocks.get_here]
                                                dsimp only
                                                exact flush_range_bin_body_wp hmx hwc hcv hl_lt
                                                  hnlits hoq hqp hp_lt hlen1 hws1 hp_w hq_w rfl
                                                  hw0_at hbin hne hlt_o hent_o hrem' hout1 hpre1
                                                  hsub_in hm1 hJB
                                              · intro Jo hJo
                                                clear hdkp hwat hok0' hwat_l hlt_l hsub_l hrem1
                                                  hpre1 hsub_in hQ
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => exact True.intro
                                                  · ftactic => exact True.intro
                                                  · ftactic => exact True.intro
                                                  · ftactic => exact True.intro
                                                  · ftactic => exact True.intro
                                                  · ftactic => exact True.intro
                                          · ftactic =>
                                              have hlg : (w0 &&& 0x80000000#32) = 0#32 :=
                                                by assumption
                                              obtain ⟨h2rem, cr, hcr_at, _, hcr_lt, hcr_ref,
                                                hrem'⟩ := hstep.2 hlg
                                              have hp2_le : p + 2 ≤ off + sz := by omega
                                              have hp1_lt : p + 1 < off + sz := by omega
                                              have hp1_w : p + 1 < wstk1.length := by omega
                                              have hcr_eq : wstk1[p + 1]'hp1_w = cr := by
                                                have := List.getElem?_eq_getElem hp1_w
                                                rw [this] at hcr_at
                                                exact Option.some.inj hcr_at
                                              refine wp_join_state (ts := [i64])
                                                (α := Nat × List (BitVec 32))
                                                (fun st => (BitVec.ofNat 64 st.1, PUnit.unit))
                                                (fun (q', wstk') mK =>
                                                  off ≤ q' ∧ q' ≤ p + 2 ∧
                                                  wstk'.length = h.wcap.toNat ∧
                                                  (∀ idx, idx < off ∨ p + 2 ≤ idx →
                                                    wstk'[idx]? = wstk[idx]?) ∧
                                                  WatchSliceLtOk keep_before.toNat F_cur
                                                    h.cur_vars.toNat alen ar wstk' l off
                                                    (q' - off) ∧
                                                  FbInnerSub wstk' wstk off sz q' (p + 2) ∧
                                                  FlushMem hp h wu nb1 vs.values vs.level
                                                    wvec wstk' wsort1 R mK) ?_ ?_
                                              · intro _ ⟨q', wstk'⟩ mK
                                                    ⟨hoq', hqp', hlen', hout', hpre', hsub', hmK⟩
                                                rw [Blocks.get_here]
                                                dsimp only
                                                sym =>
                                                  fsteps
                                                  ftactic =>
                                                    rw [show BitVec.ofNat 64 p + 2 =
                                                        BitVec.ofNat 64 (p + 2) from
                                                      (BitVec.ofNat_add _ _).symm]
                                                    refine hJB (p + 2, q', wstk', nb1, wsort1) mK
                                                      ⟨by omega, by omega, hoq', hqp', hlen', hws1,
                                                        hout', ?_, hpre', hsub', hmK⟩
                                                    refine modeWatchSliceOk_relocate
                                                      (by simpa [show off + sz - p - 2 =
                                                          off + sz - (p + 2) by omega]
                                                        using hrem')
                                                      (fun k hk => by
                                                        rw [hout' _ (by omega),
                                                          ← hout1 _ (by omega)])
                                              · intro Jq hJq
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact flush_range_large_inner_wp hlen1 hwc hoq
                                                        hq_w hqp hp2_le hp_w hp1_w hw0_at hcr_eq hlg
                                                        hcr_lt hcr_ref hout1 hpre1 hsub_in hm1 hJq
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
                                      refine flush_range_k_loop_wp hwc hlen1 hbd_le hwle hqp
                                        hend_eq hm1 ?_
                                      intro wstk2 m2 hlen2 hout2 hm2
                                      exact flush_range_l_keep_wp hdkp hmx hwc hcv hwv_l hlen2 hws1
                                        hl_lt h2l_lt h2l1_lt hoff_eq hsz_eq hoq hqp hwat_l hlt_l
                                        hsub_l hout1 hout2 hpre1
                                        (by simpa [FbInnerSub, Nat.sub_self,
                                          Arena.arenaWatchLargePairs] using hsub_in)
                                        hm2
                                        (fun wvec' wstk' wu' m' hwv' hlen' hwat' hlt' hsub' hm' =>
                                          ihL (l + 1, wvec', wstk', wu', nb1, wsort1) m'
                                            (by omega) ⟨by omega, hwv', hlen', hws1, hwat', hlt',
                                              hsub', hm'⟩)
                    · intro Jlfix hJlfix
                      clear hdkp hwat hok0' hwat_l hlt_l hsub_l hQ
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact True.intro
                        · ftactic => exact True.intro
                        · ftactic => exact True.intro
                        · ftactic => exact True.intro
                        · ftactic => exact True.intro
                · ftactic =>
                    have hl_eq : l = 2 * h.cur_vars.toNat :=
                      Nat.le_antisymm hl_le ‹2 * h.cur_vars.toNat ≤ l›
                    subst hl_eq
                    exact flush_range_defrag_wp hDefragF hb hlen hdkp hok0' hwv_l hwl_l hws_l
                      hwat_l hlt_l hsub_l hml hQ

end LeanQbe.T.Examples.Kissat.Proofs.Collect
