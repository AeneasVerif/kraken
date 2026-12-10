/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_inv_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_fresh_variable
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_init_fresh_variable` (`Proofs.Internal.kissat_init_fresh_variable`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal

private theorem zext32_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by grind

private theorem bv64_zext_shl1_or1 (v : BitVec 32) :
    ((BitVec.setWidth 64 v <<< (1 : Nat)) ||| (1 : BitVec 64)).toNat = 2 * v.toNat + 1 := by
  grind [BitVec.add_eq_or_of_and_eq_zero]

private theorem wvec4_at {xs : List (BitVec 32)} {fv k i0 i1 i2 i3 : Nat} {a b c d : BitVec 32}
    (hi0 : i0 = 4 * fv) (hi1 : i1 = 4 * fv + 1) (hi2 : i2 = 4 * fv + 2)
    (hi3 : i3 = 4 * fv + 3) (ha : a = 0#32) (hb : b = 0#32) (hc : c = 0#32) (hd : d = 0#32)
    (hbd : 4 * fv + 3 < xs.length) (hk : k < 4) :
    ((((xs.set i0 a).set i1 b).set i2 c).set i3 d)[4 * fv + k]?.getD 1#32 = 0#32 := by
  grind

private theorem wvec4_oth {xs : List (BitVec 32)} {fv i i0 i1 i2 i3 : Nat} {a b c d : BitVec 32}
    (hi0 : i0 = 4 * fv) (hi1 : i1 = 4 * fv + 1) (hi2 : i2 = 4 * fv + 2)
    (hi3 : i3 = 4 * fv + 3) (hneq : i / 4 ≠ fv) :
    ((((xs.set i0 a).set i1 b).set i2 c).set i3 d)[i]? = xs[i]? := by
  grind

private theorem vals2_at0 {xs : List (BitVec 8)} {fv i0 i1 : Nat} {a b : BitVec 8}
    (hi0 : i0 = 2 * fv) (hi1 : i1 = 2 * fv + 1) (ha : a = 0#8)
    (hbd : 2 * fv + 1 < xs.length) : ((xs.set i0 a).set i1 b)[2 * fv]?.getD 1#8 = 0#8 := by
  grind

private theorem vals2_at1 {xs : List (BitVec 8)} {fv i0 i1 : Nat} {a b : BitVec 8}
    (_hi0 : i0 = 2 * fv) (hi1 : i1 = 2 * fv + 1) (hb : b = 0#8)
    (hbd : 2 * fv + 1 < xs.length) :
    ((xs.set i0 a).set i1 b)[2 * fv + 1]?.getD 1#8 = 0#8 := by
  grind

private theorem vals2_oth {xs : List (BitVec 8)} {fv i i0 i1 : Nat} {a b : BitVec 8}
    (hi0 : i0 = 2 * fv) (hi1 : i1 = 2 * fv + 1) (hneq : i / 2 ≠ fv) :
    ((xs.set i0 a).set i1 b)[i]? = xs[i]? := by
  grind

private theorem list_set_at_eq {α : Type _} {xs : List α} {i i0 : Nat} {v d : α}
    (hi : i0 = i) (hbd : i < xs.length) : (xs.set i0 v)[i]?.getD d = v := by
  grind

private theorem list_set_oth_eq {α : Type _} {xs : List α} {i j i0 : Nat} {v : α}
    (hi : i0 = i) (hne : j ≠ i) : (xs.set i0 v)[j]? = xs[j]? := by
  grind

public structure IfvArrs where
  (vals mrk ph ptgt pbst wbst : List (BitVec 8))
  (fl lvl rsns wvec qp qn qs hp ps gu : List (BitVec 32))
  (sc : List (BitVec 64))

@[expose] public def ifvMem (p : BitVec 64) (h : FullHdr) (a : IfvArrs) : Mem 64 → Prop :=
  initFreshVarMem p h a.vals a.mrk a.ph a.ptgt a.pbst a.wbst a.fl a.lvl a.rsns a.wvec
    a.qp a.qn a.qs a.hp a.ps a.gu a.sc

@[expose] public def IfvCompat (h0 h1 : FullHdr) (a0 a1 : IfvArrs) : Prop :=
  h1.cfg = h0.cfg ∧ h1.cur_vars = h0.cur_vars ∧
  h1.arena_len = h0.arena_len ∧ h1.wlen = h0.wlen ∧ h1.trail_end = h0.trail_end ∧
  h1.propagated = h0.propagated ∧ h1.tmp_len = h0.tmp_len ∧
  h1.min_clr_len = h0.min_clr_len ∧ h1.extend_len = h0.extend_len ∧ h1.res_sz = h0.res_sz ∧
  a1.vals.length = a0.vals.length ∧ a1.mrk.length = a0.mrk.length ∧
  a1.ph.length = a0.ph.length ∧ a1.ptgt.length = a0.ptgt.length ∧
  a1.pbst.length = a0.pbst.length ∧ a1.wbst.length = a0.wbst.length ∧
  a1.fl.length = a0.fl.length ∧ a1.lvl.length = a0.lvl.length ∧
  a1.rsns.length = a0.rsns.length ∧ a1.wvec.length = a0.wvec.length ∧
  a1.qp.length = a0.qp.length ∧ a1.qn.length = a0.qn.length ∧
  a1.qs.length = a0.qs.length ∧ a1.hp.length = a0.hp.length ∧
  a1.ps.length = a0.ps.length ∧ a1.gu.length = a0.gu.length ∧ a1.sc.length = a0.sc.length

@[expose] public def IfvPushCall (Γ : Env)
    (P : BitVec 64 → FullHdr → IfvArrs → (Mem 64 → Prop) → Prop) : Prop :=
  ∀ p fv h a R m Q X,
    P p h a R → h.cur_vars.toNat < 2 ^ 32 → fv.toNat < h.cur_vars.toNat →
    h.cur_vars.toNat ≤ a.hp.length → h.cur_vars.toNat ≤ a.ps.length →
    h.cur_vars.toNat ≤ a.sc.length →
    (ifvMem p h a ⋆ R) m →
    (∀ hl' hp' ps' m', hp'.length = a.hp.length → ps'.length = a.ps.length →
      (ifvMem p (h.set_heap_len hl') { a with hp := hp', ps := ps' } ⋆ R) m' →
      Q () m') →
    Γ "kissat_push_heap" [i64, i32] [] (p, fv, ()) m Q X

private theorem with_ifv {p : BitVec 64} {h : FullHdr}
    {vals mrk ph ptgt pbst wbst : List (BitVec 8)}
    {fl lvl rsns wvec qp qn qs hp ps gu : List (BitVec 32)} {sc : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {G : Prop}
    (hm : (Eq (h.At p) ⋆ (array (t := i8) h.values vals ⋆ (array (t := i8) h.mark mrk ⋆
      (array (t := i8) h.phases ph ⋆ (array (t := i8) h.phases_target ptgt ⋆
      (array (t := i8) h.phases_best pbst ⋆ (array (t := i8) h.walk_best wbst ⋆
      (array (t := i32) h.flags fl ⋆ (array (t := i32) h.level lvl ⋆
      (array (t := i32) h.reason rsns ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.q_prev qp ⋆ (array (t := i32) h.q_next qn ⋆
      (array (t := i32) h.q_stamp qs ⋆ (array (t := i32) h.heap hp ⋆
      (array (t := i32) h.pos ps ⋆ (array (t := i32) h.glue_used gu ⋆
      (array64 h.score sc ⋆ R)))))))))))))))))) m)
    (k : ∀ a : IfvArrs, a = ⟨vals, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, wvec,
      qp, qn, qs, hp, ps, gu, sc⟩ → (ifvMem p h a ⋆ R) m → G) : G :=
  k ⟨vals, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, wvec, qp, qn, qs, hp, ps, gu, sc⟩ rfl
    (by unfold ifvMem initFreshVarMem; exact sep_ac hm)

private theorem bv64_shl2_mul4_div4 (v : BitVec 32) :
    ((BitVec.setWidth 64 v <<< (2 : Nat)) * (4 : BitVec 64)).toNat / 4 = 4 * v.toNat := by
  grind

private theorem bv64_shl2_add_mul4_div4 (v : BitVec 32) (k : Nat) (hk : k ≤ 3) :
    (((BitVec.setWidth 64 v <<< (2 : Nat)) + BitVec.ofNat 64 k) * (4 : BitVec 64)).toNat / 4 =
      4 * v.toNat + k := by
  grind

private theorem bv64_shl1_or1_div1 (v : BitVec 32) :
    ((BitVec.setWidth 64 v <<< (1 : Nat)) ||| (1 : BitVec 64)).toNat / 1 = 2 * v.toNat + 1 := by
  grind [bv64_zext_shl1_or1]

private theorem nat_mul2_div1 (v : BitVec 32) : 2 * v.toNat / 1 = 2 * v.toNat :=
  Nat.div_one _

private def ifvFixed10 (h : FullHdr) (a : IfvArrs) : Mem 64 → Prop :=
  array (t := i8) h.values a.vals ⋆ array (t := i8) h.mark a.mrk ⋆
  array (t := i8) h.phases a.ph ⋆ array (t := i8) h.phases_target a.ptgt ⋆
  array (t := i8) h.phases_best a.pbst ⋆ array (t := i8) h.walk_best a.wbst ⋆
  array (t := i32) h.flags a.fl ⋆ array (t := i32) h.level a.lvl ⋆
  array (t := i32) h.reason a.rsns ⋆ array (t := i32) h.watch_vec a.wvec

private def ifvRestMem (p : BitVec 64) (h : FullHdr) (qp qn qs hp ps gu : List (BitVec 32))
    (sc : List (BitVec 64)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
  array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.heap hp ⋆
  array (t := i32) h.pos ps ⋆ array (t := i32) h.glue_used gu ⋆ array64 h.score sc

private theorem ifvMem_eq_pack (p : BitVec 64) (h : FullHdr) (a : IfvArrs) (R : Mem 64 → Prop) :
    (ifvMem p h a ⋆ R) =
      (ifvRestMem p h a.qp a.qn a.qs a.hp a.ps a.gu a.sc ⋆ (ifvFixed10 h a ⋆ R)) := by
  funext m
  apply propext
  constructor
  · intro hm; unfold ifvMem initFreshVarMem at hm; unfold ifvRestMem ifvFixed10; exact sep_ac hm
  · intro hm; unfold ifvRestMem ifvFixed10 at hm; unfold ifvMem initFreshVarMem; exact sep_ac hm

private theorem ifvFixed10_cfg {h1 h2 : FullHdr} (hc : h1.cfg = h2.cfg) (a : IfvArrs) :
    ifvFixed10 h1 a = ifvFixed10 h2 a := by
  have hv : h1.values = h2.values := congrArg FullHdrCfg.values hc
  have hm : h1.mark = h2.mark := congrArg FullHdrCfg.mark hc
  have hp : h1.phases = h2.phases := congrArg FullHdrCfg.phases hc
  have hpt : h1.phases_target = h2.phases_target := congrArg FullHdrCfg.phases_target hc
  have hpb : h1.phases_best = h2.phases_best := congrArg FullHdrCfg.phases_best hc
  have hwb : h1.walk_best = h2.walk_best := congrArg FullHdrCfg.walk_best hc
  have hfl : h1.flags = h2.flags := congrArg FullHdrCfg.flags hc
  have hlv : h1.level = h2.level := congrArg FullHdrCfg.level hc
  have hrs : h1.reason = h2.reason := congrArg FullHdrCfg.reason hc
  have hwv : h1.watch_vec = h2.watch_vec := congrArg FullHdrCfg.watch_vec hc
  simp only [ifvFixed10, hv, hm, hp, hpt, hpb, hwb, hfl, hlv, hrs, hwv]

private theorem ifvRestMem_cfg {p : BitVec 64} {h1 h2 : FullHdr} (hc : h1.cfg = h2.cfg)
    (qp qn qs hp ps gu : List (BitVec 32)) (sc : List (BitVec 64)) :
    ifvRestMem p h1 qp qn qs hp ps gu sc =
      (Eq (h1.At p) ⋆ array (t := i32) h2.q_prev qp ⋆ array (t := i32) h2.q_next qn ⋆
        array (t := i32) h2.q_stamp qs ⋆ array (t := i32) h2.heap hp ⋆
        array (t := i32) h2.pos ps ⋆ array (t := i32) h2.glue_used gu ⋆
        array64 h2.score sc) := by
  have hqp : h1.q_prev = h2.q_prev := congrArg FullHdrCfg.q_prev hc
  have hqn : h1.q_next = h2.q_next := congrArg FullHdrCfg.q_next hc
  have hqs : h1.q_stamp = h2.q_stamp := congrArg FullHdrCfg.q_stamp hc
  have hhp : h1.heap = h2.heap := congrArg FullHdrCfg.heap hc
  have hps : h1.pos = h2.pos := congrArg FullHdrCfg.pos hc
  have hgu : h1.glue_used = h2.glue_used := congrArg FullHdrCfg.glue_used hc
  have hsc : h1.score = h2.score := congrArg FullHdrCfg.score hc
  simp only [ifvRestMem, hqp, hqn, hqs, hhp, hps, hgu, hsc]

private theorem heapMem_cfg {p : BitVec 64} {h1 h2 : FullHdr} (hc : h1.cfg = h2.cfg)
    (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) :
    HeapMem p h1 hp ps sc =
      (Eq (h1.At p) ⋆ array (t := i32) h2.heap hp ⋆
        array (t := i32) h2.pos ps ⋆ array64 h2.score sc) := by
  have hhp : h1.heap = h2.heap := congrArg FullHdrCfg.heap hc
  have hps : h1.pos = h2.pos := congrArg FullHdrCfg.pos hc
  have hsc : h1.score = h2.score := congrArg FullHdrCfg.score hc
  simp only [HeapMem, hhp, hps, hsc]

private theorem ifv_b2_wp {Γ : Env} {Q : Post []} {X : XPost} {p : BitVec 64} {h : FullHdr}
    {a : IfvArrs} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ifvMem p h a ⋆ R) m)
    (hcont : ∀ m', (ifvMem p (h.set_unassigned (h.unassigned + 1#64)) a ⋆ R) m' → Q () m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 792, ())) fun p_8 =>
        .load i64 (Arg.var p_8.fst) fun ld =>
          .let_ (Op.mk (.add i64) (Arg.var ld, Arg.imm 1, ())) fun p_9 =>
            .let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 792, ())) fun p_10 =>
              .store (Arg.var p_9.fst) (Arg.var p_10.fst) (.ret ())) m := by
  rw [ifvMem_eq_pack] at hm
  have hru := hm
  unfold ifvRestMem at hru
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i hm'
      clear hm hru
      rw [ifvMem_eq_pack, ifvRestMem_cfg
          (h1 := h.set_unassigned (h.unassigned + 1#64)) (h2 := h) rfl,
        ifvFixed10_cfg (h1 := h.set_unassigned (h.unassigned + 1#64)) (h2 := h) rfl]
      dsimp only [FullHdr.At]
      exact sep_ac hm'

private theorem ifv_b1_wp {Γ : Env}
    {P : BitVec 64 → FullHdr → IfvArrs → (Mem 64 → Prop) → Prop}
    (hPush : IfvPushCall Γ P)
    {Q : Post []} {X : XPost} {p : BitVec 64} {fv : BitVec 32} {h : FullHdr}
    {a : IfvArrs} {R : Mem 64 → Prop} {m : Mem 64}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32) (hfv : fv.toNat < h.cur_vars.toNat)
    (hqs : h.cur_vars.toNat ≤ a.qs.length) (hhp : h.cur_vars.toNat ≤ a.hp.length)
    (hps : h.cur_vars.toNat ≤ a.ps.length) (hsc : h.cur_vars.toNat ≤ a.sc.length)
    (hP : P p (h.set_q_first (BitVec.setWidth 64 fv)) { a with qs := a.qs.set fv.toNat 0#32 } R)
    (hm : (ifvMem p h a ⋆ R) m)
    (hcont : ∀ hl' hp' ps' m', hp'.length = a.hp.length → ps'.length = a.ps.length →
      (ifvMem p (((h.set_unassigned (h.unassigned + 1#64)).set_heap_len hl').set_q_first
        (BitVec.setWidth 64 fv))
        ⟨a.vals, a.mrk, a.ph, a.ptgt, a.pbst, a.wbst, a.fl, a.lvl, a.rsns, a.wvec,
          a.qp, a.qn, a.qs.set fv.toNat 0#32, hp', ps', a.gu, a.sc⟩ ⋆ R) m' → Q () m') :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (Arg.var fv, ())) fun p_2 =>
        .let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 608, ())) fun p_3 =>
          .store (Arg.var p_2.fst) (Arg.var p_3.fst)
            (.let_ (Op.mk (.zext 32 64) (Arg.var fv, ())) fun p_4 =>
              .let_ (Op.mk (.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
                .let_ (Op.mk (.add i64) (Arg.var h.q_stamp, Arg.var p_5.fst, ())) fun p_6 =>
                  .store (Arg.imm 0 : Arg Val i32) (Arg.var p_6.fst)
                    (.group (sig := [[]])
                      (fun _ => Blocks.cons (fun _ =>
                        .let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 792, ())) fun p_8 =>
                          .load i64 (Arg.var p_8.fst) fun ld =>
                            .let_ (Op.mk (.add i64) (Arg.var ld, Arg.imm 1, ())) fun p_9 =>
                              .let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 792, ())) fun p_10 =>
                                .store (Arg.var p_9.fst) (Arg.var p_10.fst) (.ret ()))
                        Blocks.nil)
                      fun Js =>
                      .let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 552, ())) fun p_7 =>
                        .load i64 (Arg.var p_7.fst) fun ld =>
                          .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ()))
                            fun p_8 =>
                            .jnz (Arg.var p_8.fst)
                              (.call "kissat_push_heap" (as := [i64, i32]) (bs := [])
                                (Arg.var p, Arg.var fv, ()) fun _ => .jump Js.fst ())
                              (.jump Js.fst ())))) m := by
  have hz32 := zext32_toNat fv
  rw [ifvMem_eq_pack] at hm
  dsimp only [ifvRestMem] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun _ m2 =>
        ∃ (hl' : BitVec 64) (hp2 ps2 : List (BitVec 32)),
          hp2.length = a.hp.length ∧ ps2.length = a.ps.length ∧
          (ifvMem p ((h.set_q_first (BitVec.setWidth 64 fv)).set_heap_len hl')
            ⟨a.vals, a.mrk, a.ph, a.ptgt, a.pbst, a.wbst, a.fl, a.lvl, a.rsns, a.wvec,
              a.qp, a.qn, a.qs.set fv.toNat 0#32, hp2, ps2, a.gu, a.sc⟩ ⋆ R) m2) ?_ ?_
      · rintro _ ⟨⟩ m2 ⟨hl', hp2, ps2, lhp2, lps2, hm2⟩
        rw [Blocks.get_here]
        refine ifv_b2_wp hm2 fun m' hm' => ?_
        have hunass : ((((h.set_q_first (BitVec.setWidth 64 fv)).set_heap_len hl').set_unassigned
            (((h.set_q_first (BitVec.setWidth 64 fv)).set_heap_len hl').unassigned + 1#64))) =
            (((h.set_unassigned (h.unassigned + 1#64)).set_heap_len hl').set_q_first
              (BitVec.setWidth 64 fv)) := by
          cases h; rfl
        rw [hunass] at hm'
        exact hcont hl' hp2 ps2 m' lhp2 lps2 hm'
      · intro J2 hJ2
        have hself_hl : (h.set_q_first (BitVec.setWidth 64 fv)).set_heap_len h.heap_len =
            h.set_q_first (BitVec.setWidth 64 fv) := by
          cases h; rfl
        have hcv_qf : (h.set_q_first (BitVec.setWidth 64 fv)).cur_vars = h.cur_vars := by
          cases h; rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine ⟨_, X, hPush p fv (h.set_q_first (BitVec.setWidth 64 fv))
                { a with qs := a.qs.set fv.toNat 0#32 } R _ _ X hP
                (by rw [hcv_qf]; exact hcv32) (by rw [hcv_qf]; exact hfv)
                (by rw [hcv_qf]; exact hhp) (by rw [hcv_qf]; exact hps)
                (by rw [hcv_qf]; exact hsc) ?_ ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
              · rw [ifvMem_eq_pack,
                  ifvRestMem_cfg (h1 := h.set_q_first (BitVec.setWidth 64 fv)) (h2 := h) rfl,
                  ifvFixed10_cfg (h1 := h.set_q_first (BitVec.setWidth 64 fv)) (h2 := h) rfl]
                dsimp only [FullHdr.At, ifvRestMem]
                subst_vars
                exact sep_ac (by assumption)
              · intro hl' hp2 ps2 m2 lhp2 lps2 hm2
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨hl', hp2, ps2, lhp2, lps2, hm2⟩
          · ftactic =>
              refine ⟨h.heap_len, a.hp, a.ps, rfl, rfl, ?_⟩
              rw [ifvMem_eq_pack,
                ifvRestMem_cfg
                  (h1 := (h.set_q_first (BitVec.setWidth 64 fv)).set_heap_len h.heap_len)
                  (h2 := h) rfl,
                ifvFixed10_cfg
                  (h1 := (h.set_q_first (BitVec.setWidth 64 fv)).set_heap_len h.heap_len)
                  (h2 := h) rfl,
                hself_hl,
                show ifvFixed10 h ⟨a.vals, a.mrk, a.ph, a.ptgt, a.pbst, a.wbst, a.fl, a.lvl,
                  a.rsns, a.wvec, a.qp, a.qn, a.qs.set fv.toNat 0#32, a.hp, a.ps, a.gu, a.sc⟩ =
                  ifvFixed10 h a from rfl]
              dsimp only [FullHdr.At]
              framecalc

private theorem ifv_q_group_wp {Γ : Env} {Q : Post []} {X : XPost} {p : BitVec 64}
    {fv : Val i32} {h : FullHdr} {a1 : IfvArrs} {R : Mem 64 → Prop} {m : Mem 64}
    {J1 : Cont []}
    (hfv : fv.toNat < h.cur_vars.toNat) (hqp : h.cur_vars.toNat ≤ a1.qp.length)
    (hqn : h.cur_vars.toNat ≤ a1.qn.length)
    (hJ1 : ∀ xs m1,
      (∃ (ql' : BitVec 64) (qp1 qn1 : List (BitVec 32)),
        qp1.length = a1.qp.length ∧ qn1.length = a1.qn.length ∧
        (ifvMem p (h.set_q_last ql') { a1 with qp := qp1, qn := qn1 } ⋆ R) m1) →
      J1 xs m1)
    (hm1 : (ifvMem p h a1 ⋆ R) m) :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64)
          (Arg.var (t := i32) (BitVec.setWidth 32 h.q_first, ()).fst, ())) fun p_1 =>
        .let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 776, ())) fun p_2 =>
          .load i64 (Arg.var p_2.fst) fun ld =>
            .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var p_1.fst, Arg.var ld, ()))
              fun p_3 =>
              .jnz (Arg.var p_3.fst)
                (.let_ (Op.mk (.zext 32 64) (Arg.var fv, ())) fun p_4 =>
                  .let_ (Op.mk (.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
                    .let_ (Op.mk (.add i64) (Arg.var h.q_next, Arg.var p_5.fst, ())) fun p_6 =>
                      .store (Arg.var (t := i32) (BitVec.setWidth 32 h.q_first, ()).fst)
                        (Arg.var p_6.fst)
                        (.let_ (Op.mk (.zext 32 64)
                            (Arg.var (t := i32) (BitVec.setWidth 32 h.q_first, ()).fst, ()))
                            fun p_7 =>
                          .let_ (Op.mk (.mul i64) (Arg.var p_7.fst, Arg.imm 4, ())) fun p_8 =>
                            .let_ (Op.mk (.add i64) (Arg.var h.q_prev, Arg.var p_8.fst, ()))
                              fun p_9 =>
                              .store (Arg.var fv) (Arg.var p_9.fst) (.jump J1 ())))
                (.let_ (Op.mk (.zext 32 64) (Arg.var fv, ())) fun p_4 =>
                  .let_ (Op.mk (.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
                    .let_ (Op.mk (.add i64) (Arg.var h.q_next, Arg.var p_5.fst, ())) fun p_6 =>
                      .store (Arg.imm 4294967295 : Arg Val i32) (Arg.var p_6.fst)
                        (.let_ (Op.mk (.zext 32 64) (Arg.var fv, ())) fun p_7 =>
                          .let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 616, ())) fun p_8 =>
                            .store (Arg.var p_7.fst) (Arg.var p_8.fst) (.jump J1 ())))) m := by
  rw [ifvMem_eq_pack] at hm1
  dsimp only [ifvRestMem] at hm1
  have hself_ql : h.set_q_last h.q_last = h := by cases h; rfl
  sym =>
    fsteps_nogrp
    · ftactic =>
        subst_vars
        refine ⟨h.q_last, a1.qp.set (BitVec.setWidth 32 h.q_first).toNat fv,
          a1.qn.set fv.toNat (BitVec.setWidth 32 h.q_first),
          by simp, by simp, ?_⟩
        rw [ifvMem_eq_pack, ifvRestMem_cfg (h1 := h.set_q_last h.q_last) (h2 := h) rfl,
          ifvFixed10_cfg (h1 := h.set_q_last h.q_last) (h2 := h) rfl, hself_ql,
          show ifvFixed10 h { a1 with
              qp := a1.qp.set (BitVec.setWidth 32 h.q_first).toNat fv,
              qn := a1.qn.set fv.toNat (BitVec.setWidth 32 h.q_first) } =
            ifvFixed10 h a1 from rfl]
        dsimp only [FullHdr.At]
        framecalc
    · ftactic =>
        subst_vars
        refine ⟨BitVec.setWidth 64 fv, a1.qp,
          a1.qn.set fv.toNat 0xFFFFFFFF#32, rfl, by simp, ?_⟩
        rw [ifvMem_eq_pack,
          ifvRestMem_cfg (h1 := h.set_q_last (BitVec.setWidth 64 fv)) (h2 := h) rfl,
          ifvFixed10_cfg (h1 := h.set_q_last (BitVec.setWidth 64 fv)) (h2 := h) rfl,
          show ifvFixed10 h { a1 with qn := a1.qn.set fv.toNat 0xFFFFFFFF#32 } =
            ifvFixed10 h a1 from rfl]
        dsimp only [FullHdr.At]
        framecalc

private theorem ifv_score_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hInv : Γ.Has "f64u_inv_u64" f64uInvU64Spec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    {p : BitVec 64} {fv k : BitVec 32} {h : FullHdr} {a : IfvArrs} {R : Mem 64 → Prop}
    {m : Mem 64} {cont : Expr Val Cont []}
    (hfv : fv.toNat < h.cur_vars.toNat) (hgu : a.gu.length = 64)
    (hsc : h.cur_vars.toNat ≤ a.sc.length)
    (hm : (ifvMem p h a ⋆ R) m)
    (hcont : ∀ sc_r m',
      (ifvMem p h { a with gu := a.gu.set 31 k, sc := a.sc.set fv.toNat sc_r } ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (Arg.imm 31, Arg.imm 4, ())) fun p_1 =>
        .let_ (Op.mk (.add i64) (Arg.var h.glue_used, Arg.var p_1.fst, ())) fun p_2 =>
          .store (t := i32) (Arg.var (t := i32) k) (Arg.var p_2.fst)
            (.let_ (Op.mk (.zext 32 64) (Arg.var fv, ())) fun p_3 =>
              .let_ (Op.mk (.mul i64) (Arg.var p_3.fst, Arg.imm 8, ())) fun p_4 =>
                .let_ (Op.mk (.add i64) (Arg.var h.score, Arg.var p_4.fst, ())) fun p_5 =>
                  .let_ (Op.mk (.zext 32 64) (Arg.var (t := i32) k, ())) fun p_6 =>
                    .call "f64u_inv_u64" (as := [i64]) (bs := [i64]) (Arg.var p_6.fst, ())
                      fun p_7 =>
                      .call "f64u_sub" (as := [i64, i64]) (bs := [i64])
                        (Arg.imm 4607182418800017408, Arg.var p_7.fst, ()) fun p_8 =>
                        .store (Arg.var p_8.fst) (Arg.var p_5.fst) cont)) m := by
  have hz32 := zext32_toNat fv
  have h8 : ((BitVec.setWidth 64 fv) * 8#64).toNat / 8 = fv.toNat := by grind
  rw [ifvMem_eq_pack] at hm
  dsimp only [ifvRestMem] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hInv
      intro inv_r
      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hSub
      intro sc_r
      sym =>
        fsteps_nogrp
        ftactic =>
          subst_vars
          refine hcont sc_r _ ?_
          rw [ifvMem_eq_pack,
            show ifvFixed10 h { a with gu := a.gu.set 31 k, sc := a.sc.set fv.toNat sc_r } =
              ifvFixed10 h a from rfl]
          dsimp only [ifvRestMem, FullHdr.At]
          framecalc

private theorem ifv_mark_tail_wp {Γ : Env}
    {P : BitVec 64 → FullHdr → IfvArrs → (Mem 64 → Prop) → Prop}
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hPush : IfvPushCall Γ P)
    (hCompat : ∀ p h0 h1 a0 a1 R, IfvCompat h0 h1 a0 a1 → P p h0 a0 R → P p h1 a1 R)
    {p : BitVec 64} {fv : BitVec 32} {h : FullHdr} {a : IfvArrs} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post []} {X : XPost}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32) (hfv : fv.toNat < h.cur_vars.toNat)
    (hfl : h.cur_vars.toNat ≤ a.fl.length) (hqp : h.cur_vars.toNat ≤ a.qp.length)
    (hqn : h.cur_vars.toNat ≤ a.qn.length) (hqs : h.cur_vars.toNat ≤ a.qs.length)
    (hhp : h.cur_vars.toNat ≤ a.hp.length) (hps : h.cur_vars.toNat ≤ a.ps.length)
    (hgu : a.gu.length = 64) (hsc : h.cur_vars.toNat ≤ a.sc.length)
    (hP : P p h a R)
    (hm : (ifvMem p h a ⋆ R) m)
    (hcont : ∀ hl' qf' ql' fl' qp' qn' qs' hp' ps' gu' m',
      fl'.length = a.fl.length → qp'.length = a.qp.length → qn'.length = a.qn.length →
      qs'.length = a.qs.length → hp'.length = a.hp.length → ps'.length = a.ps.length →
      gu'.length = 64 → gu'[23]? = a.gu[23]? →
      (ifvMem p ((((h.set_unassigned (h.unassigned + 1#64)).set_heap_len hl').set_q_first
        qf').set_q_last ql')
        { a with fl := fl', qp := qp', qn := qn', qs := qs', hp := hp', ps := ps', gu := gu' }
        ⋆ R) m' → Q () m') :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (Arg.var fv, ())) fun p_9 =>
        .let_ (Op.mk (.mul i64) (Arg.var p_9.fst, Arg.imm 4, ())) fun p_10 =>
          .let_ (Op.mk (.add i64) (Arg.var h.flags, Arg.var p_10.fst, ())) fun p_11 =>
            .let_ (Op.mk (.or i32) (Arg.imm 1, Arg.imm 8, ())) fun p_12 =>
              .let_ (Op.mk (.or i32) (Arg.var p_12.fst, Arg.imm 16, ())) fun p_13 =>
                .store (Arg.var p_13.fst) (Arg.var p_11.fst)
                    (.let_ (Op.mk (.shl i32) (Arg.var fv, Arg.imm 1, ())) fun p_15 =>
                      .call "kissat_mark_added_literal" (as := [i64, i32]) (bs := [])
                        (Arg.var p, Arg.var p_15.fst, ()) fun _ =>
                        .let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 608, ())) fun p_17 =>
                          .load i64 (Arg.var p_17.fst) fun ld =>
                            .let_ (Op.mk (.trunc 64 32) (Arg.var ld, ())) fun p_18 =>
                              .let_ (Op.mk (.zext 32 64) (Arg.var fv, ())) fun p_19 =>
                                .let_ (Op.mk (.mul i64) (Arg.var p_19.fst, Arg.imm 4, ()))
                                  fun p_20 =>
                                  .let_ (Op.mk (.add i64) (Arg.var h.q_prev, Arg.var p_20.fst, ()))
                                    fun p_21 =>
                                    .store (Arg.imm 4294967295 : Arg Val i32) (Arg.var p_21.fst)
                                      (.group (sig := [[]])
                                        (fun _ => Blocks.cons (fun _ =>
                                          .let_ (Op.mk (.zext 32 64) (Arg.var fv, ())) fun p_2 =>
                                            .let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 608, ()))
                                              fun p_3 =>
                                              .store (Arg.var p_2.fst) (Arg.var p_3.fst)
                                                (.let_ (Op.mk (.zext 32 64) (Arg.var fv, ()))
                                                  fun p_4 =>
                                                  .let_ (Op.mk (.mul i64)
                                                      (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
                                                    .let_ (Op.mk (.add i64)
                                                        (Arg.var h.q_stamp, Arg.var p_5.fst, ()))
                                                      fun p_6 =>
                                                      .store (Arg.imm 0 : Arg Val i32)
                                                        (Arg.var p_6.fst)
                                                        (.group (sig := [[]])
                                                          (fun _ => Blocks.cons (fun _ =>
                                                            .let_ (Op.mk (.add i64)
                                                                (Arg.var p, Arg.imm 792, ()))
                                                              fun p_8 =>
                                                              .load i64 (Arg.var p_8.fst) fun ld =>
                                                                .let_ (Op.mk (.add i64)
                                                                    (Arg.var ld, Arg.imm 1, ()))
                                                                  fun p_9 =>
                                                                  .let_ (Op.mk (.add i64)
                                                                      (Arg.var p, Arg.imm 792, ()))
                                                                    fun p_10 =>
                                                                    .store (Arg.var p_9.fst)
                                                                      (Arg.var p_10.fst) (.ret ()))
                                                            Blocks.nil)
                                                          fun Js =>
                                                          .let_ (Op.mk (.add i64)
                                                              (Arg.var p, Arg.imm 552, ()))
                                                            fun p_7 =>
                                                            .load i64 (Arg.var p_7.fst) fun ld =>
                                                              .let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                                                  (Arg.var ld, Arg.imm 0, ()))
                                                                fun p_8 =>
                                                                .jnz (Arg.var p_8.fst)
                                                                  (.call "kissat_push_heap"
                                                                    (as := [i64, i32]) (bs := [])
                                                                    (Arg.var p, Arg.var fv, ())
                                                                    fun _ => .jump Js.fst ())
                                                                  (.jump Js.fst ()))))
                                          Blocks.nil)
                                        fun Js =>
                                        .let_ (Op.mk (.zext 32 64) (Arg.var p_18.fst, ()))
                                          fun p_1 =>
                                          .let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 776, ()))
                                            fun p_2 =>
                                            .load i64 (Arg.var p_2.fst) fun ld =>
                                              .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
                                                  (Arg.var p_1.fst, Arg.var ld, ())) fun p_3 =>
                                                .jnz (Arg.var p_3.fst)
                                                  (.let_ (Op.mk (.zext 32 64) (Arg.var fv, ()))
                                                    fun p_4 =>
                                                    .let_ (Op.mk (.mul i64)
                                                        (Arg.var p_4.fst, Arg.imm 4, ()))
                                                      fun p_5 =>
                                                      .let_ (Op.mk (.add i64)
                                                          (Arg.var h.q_next, Arg.var p_5.fst, ()))
                                                        fun p_6 =>
                                                        .store (Arg.var p_18.fst) (Arg.var p_6.fst)
                                                          (.let_ (Op.mk (.zext 32 64)
                                                              (Arg.var p_18.fst, ())) fun p_7 =>
                                                            .let_ (Op.mk (.mul i64)
                                                                (Arg.var p_7.fst, Arg.imm 4, ()))
                                                              fun p_8 =>
                                                              .let_ (Op.mk (.add i64)
                                                                  (Arg.var h.q_prev,
                                                                    Arg.var p_8.fst, ()))
                                                                fun p_9 =>
                                                                .store (t := i32)
                                                                  (Arg.var (t := i32) fv)
                                                                  (Arg.var p_9.fst)
                                                                  (.jump Js.fst ())))
                                                  (.let_ (Op.mk (.zext 32 64) (Arg.var fv, ()))
                                                    fun p_4 =>
                                                    .let_ (Op.mk (.mul i64)
                                                        (Arg.var p_4.fst, Arg.imm 4, ()))
                                                      fun p_5 =>
                                                      .let_ (Op.mk (.add i64)
                                                          (Arg.var h.q_next, Arg.var p_5.fst, ()))
                                                        fun p_6 =>
                                                        .store (Arg.imm 4294967295 : Arg Val i32)
                                                          (Arg.var p_6.fst)
                                                          (.let_ (Op.mk (.zext 32 64)
                                                              (Arg.var fv, ())) fun p_7 =>
                                                            .let_ (Op.mk (.add i64)
                                                                (Arg.var p, Arg.imm 616, ()))
                                                              fun p_8 =>
                                                              .store (Arg.var p_7.fst)
                                                                (Arg.var p_8.fst)
                                                                (.jump Js.fst ())))))) m := by
  have hz32 := zext32_toNat fv
  unfold ifvMem initFreshVarMem at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMark
      dsimp only [markAddedLiteralSpec]
      have hle : (fv <<< (1 : Nat)).toNat / 2 ≤ fv.toNat := by
        rw [BitVec.toNat_shiftLeft]
        have := Nat.mod_le (fv.toNat * 2 ^ 1) (2 ^ 32)
        omega
      have hnot_le' : ¬ h.cur_vars.toNat ≤ (fv <<< (1 : Nat)).toNat / 2 := by omega
      subst_vars
      refine ⟨h, _, a.gu, _, hcv32, ?_, hgu, by framecalc, ?_⟩
      · simp [List.length_set, hfl]
      rw [ite_eq_right (fun hc => absurd hc (by simpa [BitVec.shiftLeft_eq'] using hnot_le'))]
      intro m_m hm_m
      sym =>
        fsteps_nogrp
        ftactic =>
          let gu1_val := if ((a.fl.set fv.toNat 25#32)[(fv <<< 1).toNat / 2]?.getD 0#32 &&&
              if ¬fv <<< 1 &&& 1#32 = 0#32 then 64#32 else 32#32) = 0#32
            then extSet64List a.gu 24 (extGet64Val a.gu 24 + 1#64) else a.gu
          have l_gu_val : gu1_val.length = 64 := by
            dsimp only [gu1_val]
            by_cases hc : ((a.fl.set fv.toNat 25#32)[(fv <<< 1).toNat / 2]?.getD 0#32 &&&
                if ¬fv <<< 1 &&& 1#32 = 0#32 then 64#32 else 32#32) = 0#32
            · simp only [hc, ↓reduceIte, extSet64List, List.length_set, hgu]
            · simp only [hc, ↓reduceIte, hgu]
          have l_gu23_val : gu1_val[23]? = a.gu[23]? := by
            dsimp only [gu1_val]
            by_cases hc : ((a.fl.set fv.toNat 25#32)[(fv <<< 1).toNat / 2]?.getD 0#32 &&&
                if ¬fv <<< 1 &&& 1#32 = 0#32 then 64#32 else 32#32) = 0#32
            · simp only [hc, ↓reduceIte, extSet64List]
              simp only [List.getElem?_set_ne (by decide : 24 + 1 ≠ 23),
                List.getElem?_set_ne (by decide : 24 ≠ 23)]
            · simp only [hc, ↓reduceIte]
          rename_i pk_fl h_fl _ pk_qp h_qp _ hm_fin
          generalize h_gu1_eq :
              (if ((a.fl.set fv.toNat 25#32)[(fv <<< 1).toNat / 2]?.getD 0#32 &&&
                  if ¬fv <<< 1 &&& 1#32 = 0#32 then 64#32 else 32#32) = 0#32
                then extSet64List a.gu 24 (extGet64Val a.gu 24 + 1#64) else a.gu) = gu1 at hm_fin
          have l_gu : gu1.length = 64 := h_gu1_eq ▸ l_gu_val
          have l_gu23 : gu1[23]? = a.gu[23]? := h_gu1_eq ▸ l_gu23_val
          clear h_gu1_eq l_gu_val l_gu23_val gu1_val hm hm_m
          let a1 : IfvArrs := { a with fl := pk_fl, qp := pk_qp, gu := gu1 }
          have l_fl : a1.fl.length = a.fl.length := by simp [a1, h_fl, List.length_set]
          have l_qp : a1.qp.length = a.qp.length := by simp [a1, h_qp, List.length_set]
          refine (fun (h_go : ∀ m', (ifvMem p h a1 ⋆ R) m' →
              wp Γ Q X (_ : Expr Val Cont []) m') => h_go _ ?_) ?_
          · unfold ifvMem initFreshVarMem; dsimp only [a1, FullHdr.At]; framecalc using hm_fin
          intro m_fin hm1
          clear hm_fin
          refine wp_join_group (ts := []) (fun _ m1 =>
            ∃ (ql' : BitVec 64) (qp1 qn1 : List (BitVec 32)),
              qp1.length = a.qp.length ∧ qn1.length = a.qn.length ∧
              (ifvMem p (h.set_q_last ql') { a1 with qp := qp1, qn := qn1 } ⋆ R) m1) ?_ ?_
          · rintro _ ⟨⟩ m1 ⟨ql', qp1, qn1, lqp1, lqn1, hm1⟩
            rw [Blocks.get_here]
            have hcv_ql : (h.set_q_last ql').cur_vars = h.cur_vars := by cases h; rfl
            refine ifv_b1_wp (h := h.set_q_last ql') hPush (by rw [hcv_ql]; exact hcv32)
              (by rw [hcv_ql]; exact hfv) (by rw [hcv_ql]; exact hqs)
              (by rw [hcv_ql]; exact hhp) (by rw [hcv_ql]; exact hps)
              (by rw [hcv_ql]; exact hsc)
              (hCompat p h ((h.set_q_last ql').set_q_first (BitVec.setWidth 64 fv)) a
                { a1 with qp := qp1, qn := qn1, qs := a1.qs.set fv.toNat 0#32 } R
                ⟨by cases h; rfl, by cases h; rfl, by cases h; rfl, by cases h; rfl,
                  by cases h; rfl, by cases h; rfl, by cases h; rfl, by cases h; rfl,
                  by cases h; rfl, by cases h; rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, l_fl, rfl, rfl, rfl,
                  lqp1, lqn1, by simp [a1], rfl, rfl, by rw [l_gu, hgu], rfl⟩ hP)
              hm1 ?_
            intro hl' hp' ps' m' lhp' lps' hm'
            have hhdr_eq : (((h.set_q_last ql').set_unassigned
                ((h.set_q_last ql').unassigned + 1#64)).set_heap_len hl').set_q_first
                (BitVec.setWidth 64 fv) =
                (((h.set_unassigned (h.unassigned + 1#64)).set_heap_len hl').set_q_first
                  (BitVec.setWidth 64 fv)).set_q_last ql' := by
              cases h; rfl
            rw [hhdr_eq] at hm'
            exact hcont hl' (BitVec.setWidth 64 fv) ql' a1.fl qp1 qn1 (a1.qs.set fv.toNat 0#32)
              hp' ps' a1.gu m' l_fl lqp1 lqn1 (by simp [a1]) lhp' lps' l_gu l_gu23 hm'
          · intro J1 hJ1
            exact ifv_q_group_wp (a1 := a1) hfv (by rw [l_qp]; exact hqp) hqn
              (fun xs m1 ⟨ql', qp1, qn1, h1, h2, hm'⟩ =>
                hJ1 xs m1 ⟨ql', qp1, qn1, h1.trans l_qp, h2, hm'⟩) hm1

/-- Generic WP soundness proof for `kissat_init_fresh_variable`. -/
public theorem kissat_init_fresh_variable_wp_gen (Γ : Env)
    (P : BitVec 64 → FullHdr → IfvArrs → (Mem 64 → Prop) → Prop)
    (hInv : Γ.Has "f64u_inv_u64" f64uInvU64Spec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hPush : IfvPushCall Γ P)
    (hCompat : ∀ p h0 h1 a0 a1 R, IfvCompat h0 h1 a0 a1 → P p h0 a0 R → P p h1 a1 R)
    {p : BitVec 64} {fv : BitVec 32} {h : FullHdr} {vals mrk ph ptgt pbst wbst : List (BitVec 8)}
    {fl lvl rsns wvec qp qn qs hp ps gu : List (BitVec 32)} {sc : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32) (hfv : fv.toNat < h.cur_vars.toNat)
    (hvals : 2 * h.cur_vars.toNat ≤ vals.length) (hwvec : 4 * h.cur_vars.toNat ≤ wvec.length)
    (hmrk : h.cur_vars.toNat ≤ mrk.length) (hph : h.cur_vars.toNat ≤ ph.length)
    (hptgt : h.cur_vars.toNat ≤ ptgt.length) (hpbst : h.cur_vars.toNat ≤ pbst.length)
    (hwbst : h.cur_vars.toNat ≤ wbst.length) (hfl : h.cur_vars.toNat ≤ fl.length)
    (hlvl : h.cur_vars.toNat ≤ lvl.length) (hrsns : h.cur_vars.toNat ≤ rsns.length)
    (hqp : h.cur_vars.toNat ≤ qp.length) (hqn : h.cur_vars.toNat ≤ qn.length)
    (hqs : h.cur_vars.toNat ≤ qs.length) (hhp : h.cur_vars.toNat ≤ hp.length)
    (hps : h.cur_vars.toNat ≤ ps.length) (hgu : gu.length = 64)
    (hsc : h.cur_vars.toNat ≤ sc.length)
    (hP : P p h ⟨vals, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, wvec,
      qp, qn, qs, hp, ps, gu, sc⟩ R)
    (hm : (initFreshVarMem p h vals mrk ph ptgt pbst wbst fl lvl rsns wvec
      qp qn qs hp ps gu sc ⋆ R) m)
    (hQ : ∀ unass' hl' qf' ql' vals' mrk' ph' ptgt' pbst' wbst' fl' lvl' rsns' wvec'
        qp' qn' qs' hp' ps' gu' sc' m',
      vals'.length = vals.length → mrk'.length = mrk.length → ph'.length = ph.length →
      ptgt'.length = ptgt.length → pbst'.length = pbst.length → wbst'.length = wbst.length →
      fl'.length = fl.length → lvl'.length = lvl.length → rsns'.length = rsns.length →
      wvec'.length = wvec.length → qp'.length = qp.length → qn'.length = qn.length →
      qs'.length = qs.length → hp'.length = hp.length → ps'.length = ps.length →
      gu'.length = 64 → gu'[23]? = gu[23]? → sc'.length = sc.length →
      vals'[2 * fv.toNat]?.getD 1#8 = 0#8 → vals'[2 * fv.toNat + 1]?.getD 1#8 = 0#8 →
      (∀ l < vals.length, l / 2 ≠ fv.toNat → vals'[l]? = vals[l]?) →
      mrk'[fv.toNat]?.getD 1#8 = 0#8 →
      (∀ v < mrk.length, v ≠ fv.toNat → mrk'[v]? = mrk[v]?) →
      lvl'[fv.toNat]?.getD 1#32 = 0#32 →
      (∀ v < lvl.length, v ≠ fv.toNat → lvl'[v]? = lvl[v]?) →
      rsns'[fv.toNat]?.getD 0#32 = 0xFFFFFFFF#32 →
      (∀ v < rsns.length, v ≠ fv.toNat → rsns'[v]? = rsns[v]?) →
      (∀ k < 4, wvec'[4 * fv.toNat + k]?.getD 1#32 = 0#32) →
      (∀ i < wvec.length, i / 4 ≠ fv.toNat → wvec'[i]? = wvec[i]?) →
      (initFreshVarMem p ((((h.set_unassigned unass').set_heap_len hl').set_q_first qf').set_q_last
        ql') vals' mrk' ph' ptgt' pbst' wbst' fl' lvl' rsns' wvec'
        qp' qn' qs' hp' ps' gu' sc' ⋆ R) m' →
      Q () m') :
    Func.wp Γ kissat_init_fresh_variable_body (p, fv, ()) m Q X := by
  unfold Func.wp kissat_init_fresh_variable_body
  unfold initFreshVarMem at hm
  have hshl2 := bv64_shl2_mul4_div4 fv
  have hshl2_1 := bv64_shl2_add_mul4_div4 fv 1 (by omega)
  have hshl2_2 := bv64_shl2_add_mul4_div4 fv 2 (by omega)
  have hshl2_3 := bv64_shl2_add_mul4_div4 fv 3 (by omega)
  have hshl1 := nat_mul2_div1 fv
  have hshl1_or1 := bv64_shl1_or1_div1 fv
  have hz32 := zext32_toNat fv
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_k0 _ _ _ hm_k0
      subst_vars
      refine with_ifv hm_k0 fun a0 ha0 hm_a0 => ?_
      clear hm hm_k0
      refine wp_join_group (ts := [i32]) (fun (_, ()) m_k => m_k = m_k0) ?_ ?_
      · rintro _ ⟨k, ⟨⟩⟩ m_k rfl
        rw [Blocks.get_here]; dsimp only
        have l_v : a0.vals.length = vals.length := by rw [ha0]; simp [List.length_set]
        have l_m : a0.mrk.length = mrk.length := by rw [ha0]; simp [List.length_set]
        have l_ph : a0.ph.length = ph.length := by rw [ha0]; simp [List.length_set]
        have l_pt : a0.ptgt.length = ptgt.length := by rw [ha0]; simp [List.length_set]
        have l_pb : a0.pbst.length = pbst.length := by rw [ha0]; simp [List.length_set]
        have l_wb : a0.wbst.length = wbst.length := by rw [ha0]; simp [List.length_set]
        have l_lv : a0.lvl.length = lvl.length := by rw [ha0]; simp [List.length_set]
        have l_rs : a0.rsns.length = rsns.length := by rw [ha0]; simp [List.length_set]
        have l_wv : a0.wvec.length = wvec.length := by rw [ha0]; simp [List.length_set]
        have l_ps : a0.ps.length = ps.length := by rw [ha0]; simp [List.length_set]
        have hfl0 : a0.fl = fl := by rw [ha0]
        have hqp0 : a0.qp = qp := by rw [ha0]
        have hqn0 : a0.qn = qn := by rw [ha0]
        have hqs0 : a0.qs = qs := by rw [ha0]
        have hhp0 : a0.hp = hp := by rw [ha0]
        have hgu0 : a0.gu = gu := by rw [ha0]
        have hsc0 : a0.sc = sc := by rw [ha0]
        refine ifv_score_step_wp hInv hSub hfv (by rw [hgu0]; exact hgu) (by rw [hsc0]; exact hsc)
          hm_a0 fun sc_r m_sc hm_sc => ?_
        let a_sc : IfvArrs := { a0 with gu := a0.gu.set 31 k, sc := a0.sc.set fv.toNat sc_r }
        have hP_sc : P p h a_sc R := hCompat p h h
          ⟨vals, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, wvec, qp, qn, qs, hp, ps, gu, sc⟩ a_sc R
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            l_v, l_m, l_ph, l_pt, l_pb, l_wb, by simp [a_sc, hfl0], l_lv, l_rs, l_wv,
            by simp [a_sc, hqp0], by simp [a_sc, hqn0], by simp [a_sc, hqs0],
            by simp [a_sc, hhp0], l_ps, by simp [a_sc, hgu0, List.length_set],
            by simp [a_sc, hsc0, List.length_set]⟩ hP
        refine ifv_mark_tail_wp hMark hPush hCompat hcv32 hfv (by simp [a_sc, hfl0, hfl])
          (by simp [a_sc, hqp0, hqp]) (by simp [a_sc, hqn0, hqn]) (by simp [a_sc, hqs0, hqs])
          (by simp [a_sc, hhp0, hhp]) (by simp [a_sc, l_ps, hps])
          (by simp [a_sc, hgu0, List.length_set, hgu])
          (by simp [a_sc, hsc0, List.length_set, hsc]) hP_sc hm_sc ?_
        intro hl' qf' ql' fl' qp' qn' qs' hp' ps' gu' m'
          lfl' lqp' lqn' lqs' lhp' lps' lgu' lgu23' hm'
        have lgu23_0 : a_sc.gu[23]? = gu[23]? := by
          dsimp only [a_sc]; rw [hgu0, List.getElem?_set_ne (by decide)]
        exact hQ (h.unassigned + 1#64) hl' qf' ql'
          a0.vals a0.mrk a0.ph a0.ptgt a0.pbst a0.wbst fl' a0.lvl a0.rsns a0.wvec
          qp' qn' qs' hp' ps' gu' (a0.sc.set fv.toNat sc_r) m'
          l_v l_m l_ph l_pt l_pb l_wb (by simpa [a_sc, hfl0] using lfl') l_lv l_rs l_wv
          (by simpa [a_sc, hqp0] using lqp') (by simpa [a_sc, hqn0] using lqn')
          (by simpa [a_sc, hqs0] using lqs') (by simpa [a_sc, hhp0] using lhp')
          (by simpa [a_sc, l_ps] using lps') lgu' (lgu23'.trans lgu23_0)
          (by simp [hsc0, List.length_set])
          (by rw [ha0]; exact vals2_at0 hshl1 hshl1_or1 rfl (by omega))
          (by rw [ha0]; exact vals2_at1 hshl1 hshl1_or1 rfl (by omega))
          (fun l _ hne => by rw [ha0]; exact vals2_oth hshl1 hshl1_or1 hne)
          (by rw [ha0]; exact list_set_at_eq hz32 (by omega))
          (fun v _ hne => by rw [ha0]; exact list_set_oth_eq hz32 hne)
          (by rw [ha0]; exact list_set_at_eq hz32 (by omega))
          (fun v _ hne => by rw [ha0]; exact list_set_oth_eq hz32 hne)
          (by rw [ha0]; exact list_set_at_eq hz32 (by omega))
          (fun v _ hne => by rw [ha0]; exact list_set_oth_eq hz32 hne)
          (fun k' hk => by
            rw [ha0]; exact wvec4_at hshl2 hshl2_1 hshl2_2 hshl2_3 rfl rfl rfl rfl (by omega) hk)
          (fun i _ hne => by rw [ha0]; exact wvec4_oth hshl2 hshl2_1 hshl2_2 hshl2_3 hne)
          hm'
      · intro Jk hJk
        sym =>
          fsteps_nogrp
          · ftactic => rfl
          · ftactic => rfl

/-- WP soundness proof for `kissat_init_fresh_variable`. -/
public theorem kissat_init_fresh_variable_wp (Γ : Env)
    (hInv : Γ.Has "f64u_inv_u64" f64uInvU64Spec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec) :
    ∀ a m Q X, kissatInitFreshVariableSpec a m Q X →
      Func.wp Γ kissat_init_fresh_variable_body a m Q X := by
  rintro ⟨p, fv, ⟨⟩⟩ m Q X ⟨h, vals, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, wvec,
    qp, qn, qs, hp, ps, gu, sc, R, hcv32, hfv, hvals, hwvec, hmrk, hph, hptgt, hpbst, hwbst,
    hfl, hlvl, hrsns, hqp, hqn, hqs, hhp, hps, hgu, hsc, hm, hQ⟩
  refine kissat_init_fresh_variable_wp_gen Γ (fun _ _ _ _ => True) hInv hSub hMark
    (fun p' fv' h' a' R' m' Q' X' _ hcv' hfv' hhp' hps' hsc' hm' hk =>
      hPush (p', fv', ()) m' Q' X' ⟨h', a'.hp, a'.ps, a'.sc,
        (array (t := i32) h'.q_prev a'.qp ⋆ array (t := i32) h'.q_next a'.qn ⋆
          array (t := i32) h'.q_stamp a'.qs ⋆ array (t := i32) h'.glue_used a'.gu ⋆
          ifvFixed10 h' a' ⋆ R'),
        ⟨hcv', hhp', hps', hsc'⟩, by
          unfold ifvMem initFreshVarMem at hm'
          unfold HeapMem ifvFixed10
          exact sep_ac hm',
        fun hl' hp' ps' m1 lhp lps hm1 => hk hl' hp' ps' m1 lhp lps (by
          unfold ifvMem initFreshVarMem
          rw [heapMem_cfg (h1 := h'.set_heap_len hl') (h2 := h') rfl] at hm1
          unfold ifvFixed10 at hm1
          exact sep_ac hm1)⟩)
    (fun _ _ _ _ _ _ _ _ => trivial)
    hcv32 hfv hvals hwvec hmrk hph hptgt hpbst hwbst hfl hlvl hrsns hqp hqn hqs hhp hps hgu hsc
    trivial hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Internal
