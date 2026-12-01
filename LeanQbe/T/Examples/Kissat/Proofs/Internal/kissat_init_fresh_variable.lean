/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_fresh_variable
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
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
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal

private theorem zext32_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

private theorem bv64_shl2_toNat (v : BitVec 32) :
    (BitVec.setWidth 64 v <<< (2 : Nat)).toNat = 4 * v.toNat := by
  have hv : (BitVec.setWidth 64 v).toNat = v.toNat := zext32_toNat v
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  rw [BitVec.toNat_shiftLeft, hv]
  simp only [Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat * 2 ^ 2 < 2 ^ 64)]
  omega

private theorem bv64_shl2_add1_toNat (v : BitVec 32) :
    ((BitVec.setWidth 64 v <<< (2 : Nat)) + (1 : BitVec 64)).toNat = 4 * v.toNat + 1 := by
  have hs := bv64_shl2_toNat v
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  rw [BitVec.toNat_add, hs, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega : 4 * v.toNat + 1 < 2 ^ 64)]

private theorem bv64_shl2_add2_toNat (v : BitVec 32) :
    ((BitVec.setWidth 64 v <<< (2 : Nat)) + (2 : BitVec 64)).toNat = 4 * v.toNat + 2 := by
  have hs := bv64_shl2_toNat v
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  rw [BitVec.toNat_add, hs, show (2 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (by omega : 4 * v.toNat + 2 < 2 ^ 64)]

private theorem bv64_shl2_add3_toNat (v : BitVec 32) :
    ((BitVec.setWidth 64 v <<< (2 : Nat)) + (3 : BitVec 64)).toNat = 4 * v.toNat + 3 := by
  have hs := bv64_shl2_toNat v
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  rw [BitVec.toNat_add, hs, show (3 : BitVec 64).toNat = 3 from rfl,
    Nat.mod_eq_of_lt (by omega : 4 * v.toNat + 3 < 2 ^ 64)]

private theorem bv64_shl1_toNat (v : BitVec 32) :
    (BitVec.setWidth 64 v <<< (1 : Nat)).toNat = 2 * v.toNat := by
  have hv : (BitVec.setWidth 64 v).toNat = v.toNat := zext32_toNat v
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  rw [BitVec.toNat_shiftLeft, hv]
  simp only [Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat * 2 ^ 1 < 2 ^ 64)]
  omega

private theorem bv64_zext_shl1_or1 (v : BitVec 32) :
    ((BitVec.setWidth 64 v <<< (1 : Nat)) ||| (1 : BitVec 64)).toNat = 2 * v.toNat + 1 := by
  have hs := bv64_shl1_toNat v
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  have h1 : ((BitVec.setWidth 64 v <<< (1 : Nat)) &&& (1 : BitVec 64)) = (0 : BitVec 64) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, hs]
  have hadd :=
    BitVec.add_eq_or_of_and_eq_zero (BitVec.setWidth 64 v <<< (1 : Nat)) (1 : BitVec 64) h1
  rw [← hadd, BitVec.toNat_add, hs, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega : 2 * v.toNat + 1 < 2 ^ 64)]

private theorem wvec4_at {xs : List (BitVec 32)} {fv k i0 i1 i2 i3 : Nat} {a b c d : BitVec 32}
    (hi0 : i0 = 4 * fv) (hi1 : i1 = 4 * fv + 1) (hi2 : i2 = 4 * fv + 2)
    (hi3 : i3 = 4 * fv + 3) (ha : a = 0#32) (hb : b = 0#32) (hc : c = 0#32) (hd : d = 0#32)
    (hbd : 4 * fv + 3 < xs.length) (hk : k < 4) :
    ((((xs.set i0 a).set i1 b).set i2 c).set i3 d)[4 * fv + k]?.getD 1#32 = 0#32 := by
  subst hi0 hi1 hi2 hi3 ha hb hc hd
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), Nat.add_zero, List.getElem?_set_self (by omega)]; rfl
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp; omega)]; rfl
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]; rfl
  · rw [List.getElem?_set_self (by simp; omega)]; rfl

private theorem wvec4_oth {xs : List (BitVec 32)} {fv i i0 i1 i2 i3 : Nat} {a b c d : BitVec 32}
    (hi0 : i0 = 4 * fv) (hi1 : i1 = 4 * fv + 1) (hi2 : i2 = 4 * fv + 2)
    (hi3 : i3 = 4 * fv + 3) (hneq : i / 4 ≠ fv) :
    ((((xs.set i0 a).set i1 b).set i2 c).set i3 d)[i]? = xs[i]? := by
  subst hi0 hi1 hi2 hi3
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

private theorem vals2_at0 {xs : List (BitVec 8)} {fv i0 i1 : Nat} {a b : BitVec 8}
    (hi0 : i0 = 2 * fv) (hi1 : i1 = 2 * fv + 1) (ha : a = 0#8)
    (hbd : 2 * fv + 1 < xs.length) : ((xs.set i0 a).set i1 b)[2 * fv]?.getD 1#8 = 0#8 := by
  subst hi0 hi1 ha
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl

private theorem vals2_at1 {xs : List (BitVec 8)} {fv i0 i1 : Nat} {a b : BitVec 8}
    (hi0 : i0 = 2 * fv) (hi1 : i1 = 2 * fv + 1) (hb : b = 0#8)
    (hbd : 2 * fv + 1 < xs.length) :
    ((xs.set i0 a).set i1 b)[2 * fv + 1]?.getD 1#8 = 0#8 := by
  subst hi0 hi1 hb
  rw [List.getElem?_set_self (by simp; omega)]; rfl

private theorem vals2_oth {xs : List (BitVec 8)} {fv i i0 i1 : Nat} {a b : BitVec 8}
    (hi0 : i0 = 2 * fv) (hi1 : i1 = 2 * fv + 1) (hneq : i / 2 ≠ fv) :
    ((xs.set i0 a).set i1 b)[i]? = xs[i]? := by
  subst hi0 hi1
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

private theorem list_set_at_eq {α : Type _} {xs : List α} {i i0 : Nat} {v d : α}
    (hi : i0 = i) (hbd : i < xs.length) : (xs.set i0 v)[i]?.getD d = v := by
  subst hi; rw [List.getElem?_set_self hbd]; rfl

private theorem list_set_oth_eq {α : Type _} {xs : List α} {i j i0 : Nat} {v : α}
    (hi : i0 = i) (hne : j ≠ i) : (xs.set i0 v)[j]? = xs[j]? := by
  subst hi; exact List.getElem?_set_ne (by omega)

public structure IfvArrs where
  (vals mrk ph ptgt pbst wbst : List (BitVec 8))
  (fl lvl rsns wvec qp qn qs hp ps : List (BitVec 32))
  (sc : List (BitVec 64))

@[expose] public def ifvMem (p : BitVec 64) (h : FullHdr) (a : IfvArrs) : Mem 64 → Prop :=
  initFreshVarMem p h a.vals a.mrk a.ph a.ptgt a.pbst a.wbst a.fl a.lvl a.rsns a.wvec
    a.qp a.qn a.qs a.hp a.ps a.sc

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
  a1.ps.length = a0.ps.length ∧ a1.sc.length = a0.sc.length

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
    {fl lvl rsns wvec qp qn qs hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {G : Prop}
    (hm : (Eq (h.At p) ⋆ (array (t := i8) h.values vals ⋆ (array (t := i8) h.mark mrk ⋆
      (array (t := i8) h.phases ph ⋆ (array (t := i8) h.phases_target ptgt ⋆
      (array (t := i8) h.phases_best pbst ⋆ (array (t := i8) h.walk_best wbst ⋆
      (array (t := i32) h.flags fl ⋆ (array (t := i32) h.level lvl ⋆
      (array (t := i32) h.reason rsns ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.q_prev qp ⋆ (array (t := i32) h.q_next qn ⋆
      (array (t := i32) h.q_stamp qs ⋆ (array (t := i32) h.heap hp ⋆
      (array (t := i32) h.pos ps ⋆ (array64 h.score sc ⋆ R))))))))))))))))) m)
    (k : ∀ a : IfvArrs, a = ⟨vals, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, wvec,
      qp, qn, qs, hp, ps, sc⟩ → (ifvMem p h a ⋆ R) m → G) : G :=
  k ⟨vals, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, wvec, qp, qn, qs, hp, ps, sc⟩ rfl
    (by unfold ifvMem initFreshVarMem; exact sep_ac hm)

private theorem bv64_shl2_mul4_div4 (v : BitVec 32) :
    ((BitVec.setWidth 64 v <<< (2 : Nat)) * (4 : BitVec 64)).toNat / 4 = 4 * v.toNat := by
  have hs := bv64_shl2_toNat v
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  rw [BitVec.toNat_mul, hs, show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : 4 * v.toNat * 4 < 2 ^ 64)]
  omega

private theorem bv64_shl2_add_mul4_div4 (v : BitVec 32) (k : Nat) (hk : k ≤ 3) :
    (((BitVec.setWidth 64 v <<< (2 : Nat)) + BitVec.ofNat 64 k) * (4 : BitVec 64)).toNat / 4 =
      4 * v.toNat + k := by
  have hs := bv64_shl2_toNat v
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  have ha : ((BitVec.setWidth 64 v <<< (2 : Nat)) + BitVec.ofNat 64 k).toNat =
      4 * v.toNat + k := by
    rw [BitVec.toNat_add, hs, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * v.toNat + k < 2 ^ 64)]
  rw [BitVec.toNat_mul, ha, show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : (4 * v.toNat + k) * 4 < 2 ^ 64)]
  omega

private theorem bv64_shl1_or1_div1 (v : BitVec 32) :
    ((BitVec.setWidth 64 v <<< (1 : Nat)) ||| (1 : BitVec 64)).toNat / 1 = 2 * v.toNat + 1 := by
  rw [Nat.div_one]; exact bv64_zext_shl1_or1 v

private theorem nat_mul2_div1 (v : BitVec 32) : 2 * v.toNat / 1 = 2 * v.toNat :=
  Nat.div_one _

private def ifvFixed10 (h : FullHdr) (a : IfvArrs) : Mem 64 → Prop :=
  array (t := i8) h.values a.vals ⋆ array (t := i8) h.mark a.mrk ⋆
  array (t := i8) h.phases a.ph ⋆ array (t := i8) h.phases_target a.ptgt ⋆
  array (t := i8) h.phases_best a.pbst ⋆ array (t := i8) h.walk_best a.wbst ⋆
  array (t := i32) h.flags a.fl ⋆ array (t := i32) h.level a.lvl ⋆
  array (t := i32) h.reason a.rsns ⋆ array (t := i32) h.watch_vec a.wvec

private def ifvRestMem (p : BitVec 64) (h : FullHdr) (qp qn qs hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
  array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.heap hp ⋆
  array (t := i32) h.pos ps ⋆ array64 h.score sc

private theorem ifvMem_eq_pack (p : BitVec 64) (h : FullHdr) (a : IfvArrs) (R : Mem 64 → Prop) :
    (ifvMem p h a ⋆ R) = (ifvRestMem p h a.qp a.qn a.qs a.hp a.ps a.sc ⋆ (ifvFixed10 h a ⋆ R)) := by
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
    (qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) :
    ifvRestMem p h1 qp qn qs hp ps sc =
      (Eq (h1.At p) ⋆ array (t := i32) h2.q_prev qp ⋆ array (t := i32) h2.q_next qn ⋆
        array (t := i32) h2.q_stamp qs ⋆ array (t := i32) h2.heap hp ⋆
        array (t := i32) h2.pos ps ⋆ array64 h2.score sc) := by
  have hqp : h1.q_prev = h2.q_prev := congrArg FullHdrCfg.q_prev hc
  have hqn : h1.q_next = h2.q_next := congrArg FullHdrCfg.q_next hc
  have hqs : h1.q_stamp = h2.q_stamp := congrArg FullHdrCfg.q_stamp hc
  have hhp : h1.heap = h2.heap := congrArg FullHdrCfg.heap hc
  have hps : h1.pos = h2.pos := congrArg FullHdrCfg.pos hc
  have hsc : h1.score = h2.score := congrArg FullHdrCfg.score hc
  simp only [ifvRestMem, hqp, hqn, hqs, hhp, hps, hsc]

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
          a.qp, a.qn, a.qs.set fv.toNat 0#32, hp', ps', a.sc⟩ ⋆ R) m' → Q () m') :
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
              a.qp, a.qn, a.qs.set fv.toNat 0#32, hp2, ps2, a.sc⟩ ⋆ R) m2) ?_ ?_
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
                  a.rsns, a.wvec, a.qp, a.qn, a.qs.set fv.toNat 0#32, a.hp, a.ps, a.sc⟩ =
                  ifvFixed10 h a from rfl]
              dsimp only [FullHdr.At]
              framecalc

/-- Generic WP soundness proof for `kissat_init_fresh_variable`. -/
public theorem kissat_init_fresh_variable_wp_gen (Γ : Env)
    (P : BitVec 64 → FullHdr → IfvArrs → (Mem 64 → Prop) → Prop)
    (hPush : IfvPushCall Γ P)
    (hCompat : ∀ p h0 h1 a0 a1 R, IfvCompat h0 h1 a0 a1 → P p h0 a0 R → P p h1 a1 R)
    {p : BitVec 64} {fv : BitVec 32} {h : FullHdr} {vals mrk ph ptgt pbst wbst : List (BitVec 8)}
    {fl lvl rsns wvec qp qn qs hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32) (hfv : fv.toNat < h.cur_vars.toNat)
    (hvals : 2 * h.cur_vars.toNat ≤ vals.length) (hwvec : 4 * h.cur_vars.toNat ≤ wvec.length)
    (hmrk : h.cur_vars.toNat ≤ mrk.length) (hph : h.cur_vars.toNat ≤ ph.length)
    (hptgt : h.cur_vars.toNat ≤ ptgt.length) (hpbst : h.cur_vars.toNat ≤ pbst.length)
    (hwbst : h.cur_vars.toNat ≤ wbst.length) (hfl : h.cur_vars.toNat ≤ fl.length)
    (hlvl : h.cur_vars.toNat ≤ lvl.length) (hrsns : h.cur_vars.toNat ≤ rsns.length)
    (hqp : h.cur_vars.toNat ≤ qp.length) (hqn : h.cur_vars.toNat ≤ qn.length)
    (hqs : h.cur_vars.toNat ≤ qs.length) (hhp : h.cur_vars.toNat ≤ hp.length)
    (hps : h.cur_vars.toNat ≤ ps.length) (hsc : h.cur_vars.toNat ≤ sc.length)
    (hP : P p h ⟨vals, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, wvec,
      qp, qn, qs, hp, ps, sc⟩ R)
    (hm : (initFreshVarMem p h vals mrk ph ptgt pbst wbst fl lvl rsns wvec
      qp qn qs hp ps sc ⋆ R) m)
    (hQ : ∀ unass' hl' qf' ql' vals' mrk' ph' ptgt' pbst' wbst' fl' lvl' rsns' wvec'
        qp' qn' qs' hp' ps' sc' m',
      vals'.length = vals.length → mrk'.length = mrk.length → ph'.length = ph.length →
      ptgt'.length = ptgt.length → pbst'.length = pbst.length → wbst'.length = wbst.length →
      fl'.length = fl.length → lvl'.length = lvl.length → rsns'.length = rsns.length →
      wvec'.length = wvec.length → qp'.length = qp.length → qn'.length = qn.length →
      qs'.length = qs.length → hp'.length = hp.length → ps'.length = ps.length →
      sc'.length = sc.length →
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
        qp' qn' qs' hp' ps' sc' ⋆ R) m' →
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
      rename_i m0 hm0
      clear hm
      subst_vars
      refine with_ifv hm0 fun a1 ha1 hm1 => ?_
      clear hm0
      have l_v : a1.vals.length = vals.length := by rw [ha1]; simp [List.length_set]
      have l_m : a1.mrk.length = mrk.length := by rw [ha1]; simp [List.length_set]
      have l_ph : a1.ph.length = ph.length := by rw [ha1]; simp [List.length_set]
      have l_pt : a1.ptgt.length = ptgt.length := by rw [ha1]; simp [List.length_set]
      have l_pb : a1.pbst.length = pbst.length := by rw [ha1]; simp [List.length_set]
      have l_wb : a1.wbst.length = wbst.length := by rw [ha1]; simp [List.length_set]
      have l_fl : a1.fl.length = fl.length := by rw [ha1]; simp [List.length_set]
      have l_lv : a1.lvl.length = lvl.length := by rw [ha1]; simp [List.length_set]
      have l_rs : a1.rsns.length = rsns.length := by rw [ha1]; simp [List.length_set]
      have l_wv : a1.wvec.length = wvec.length := by rw [ha1]; simp [List.length_set]
      have l_qp : a1.qp.length = qp.length := by rw [ha1]; simp [List.length_set]
      have l_qn : a1.qn.length = qn.length := by rw [ha1]
      have l_qs : a1.qs.length = qs.length := by rw [ha1]
      have l_hp : a1.hp.length = hp.length := by rw [ha1]
      have l_ps : a1.ps.length = ps.length := by rw [ha1]; simp [List.length_set]
      have l_sc : a1.sc.length = sc.length := by rw [ha1]; simp [List.length_set]
      have hv0 : a1.vals[2 * fv.toNat]?.getD 1#8 = 0#8 := by
        rw [ha1]; exact vals2_at0 hshl1 hshl1_or1 rfl (by omega)
      have hv1 : a1.vals[2 * fv.toNat + 1]?.getD 1#8 = 0#8 := by
        rw [ha1]; exact vals2_at1 hshl1 hshl1_or1 rfl (by omega)
      have hvo : ∀ l < vals.length, l / 2 ≠ fv.toNat → a1.vals[l]? = vals[l]? := by
        intro l _ hne; rw [ha1]; exact vals2_oth hshl1 hshl1_or1 hne
      have hm0' : a1.mrk[fv.toNat]?.getD 1#8 = 0#8 := by
        rw [ha1]; exact list_set_at_eq hz32 (by omega)
      have hmo : ∀ v < mrk.length, v ≠ fv.toNat → a1.mrk[v]? = mrk[v]? := by
        intro v _ hne; rw [ha1]; exact list_set_oth_eq hz32 hne
      have hl0 : a1.lvl[fv.toNat]?.getD 1#32 = 0#32 := by
        rw [ha1]; exact list_set_at_eq hz32 (by omega)
      have hlo : ∀ v < lvl.length, v ≠ fv.toNat → a1.lvl[v]? = lvl[v]? := by
        intro v _ hne; rw [ha1]; exact list_set_oth_eq hz32 hne
      have hr0 : a1.rsns[fv.toNat]?.getD 0#32 = 0xFFFFFFFF#32 := by
        rw [ha1]; exact list_set_at_eq hz32 (by omega)
      have hro : ∀ v < rsns.length, v ≠ fv.toNat → a1.rsns[v]? = rsns[v]? := by
        intro v _ hne; rw [ha1]; exact list_set_oth_eq hz32 hne
      have hw0 : ∀ k < 4, a1.wvec[4 * fv.toNat + k]?.getD 1#32 = 0#32 := by
        intro k hk; rw [ha1]
        exact wvec4_at hshl2 hshl2_1 hshl2_2 hshl2_3 rfl rfl rfl rfl (by omega) hk
      have hwo : ∀ i < wvec.length, i / 4 ≠ fv.toNat → a1.wvec[i]? = wvec[i]? := by
        intro i _ hne; rw [ha1]; exact wvec4_oth hshl2 hshl2_1 hshl2_2 hshl2_3 hne
      clear ha1
      refine wp_join_group (ts := []) (fun _ m1 =>
        ∃ (ql' : BitVec 64) (qp1 qn1 : List (BitVec 32)),
          qp1.length = qp.length ∧ qn1.length = qn.length ∧
          (ifvMem p (h.set_q_last ql') { a1 with qp := qp1, qn := qn1 } ⋆ R) m1) ?_ ?_
      · rintro _ ⟨⟩ m1 ⟨ql', qp1, qn1, lqp1, lqn1, hm1⟩
        rw [Blocks.get_here]
        have hcv_ql : (h.set_q_last ql').cur_vars = h.cur_vars := by cases h; rfl
        refine ifv_b1_wp (h := h.set_q_last ql') hPush (by rw [hcv_ql]; exact hcv32)
          (by rw [hcv_ql]; exact hfv) (by rw [hcv_ql, l_qs]; exact hqs)
          (by rw [hcv_ql, l_hp]; exact hhp) (by rw [hcv_ql, l_ps]; exact hps)
          (by rw [hcv_ql, l_sc]; exact hsc)
          (hCompat p h (((h.set_q_last ql').set_q_first (BitVec.setWidth 64 fv)))
            ⟨vals, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, wvec, qp, qn, qs, hp, ps, sc⟩
            { a1 with qp := qp1, qn := qn1, qs := a1.qs.set fv.toNat 0#32 } R
            ⟨by cases h; rfl, by cases h; rfl, by cases h; rfl, by cases h; rfl,
              by cases h; rfl, by cases h; rfl, by cases h; rfl, by cases h; rfl,
              by cases h; rfl, by cases h; rfl,
              l_v, l_m, l_ph, l_pt, l_pb, l_wb, l_fl, l_lv,
              l_rs, l_wv, lqp1, lqn1, by simp [l_qs], l_hp, l_ps, l_sc⟩ hP)
          hm1 ?_
        intro hl' hp' ps' m' lhp' lps' hm'
        have hhdr_eq : (((h.set_q_last ql').set_unassigned
            ((h.set_q_last ql').unassigned + 1#64)).set_heap_len hl').set_q_first
            (BitVec.setWidth 64 fv) =
            (((h.set_unassigned (h.unassigned + 1#64)).set_heap_len hl').set_q_first
              (BitVec.setWidth 64 fv)).set_q_last ql' := by
          cases h; rfl
        rw [hhdr_eq] at hm'
        exact hQ (h.unassigned + 1#64) hl' (BitVec.setWidth 64 fv) ql'
          a1.vals a1.mrk a1.ph a1.ptgt a1.pbst a1.wbst a1.fl a1.lvl a1.rsns a1.wvec
          qp1 qn1 (a1.qs.set fv.toNat 0#32) hp' ps' a1.sc _
          l_v l_m l_ph l_pt l_pb l_wb l_fl l_lv l_rs l_wv lqp1 lqn1
          (by simp [l_qs]) (by dsimp only at lhp'; rw [lhp', l_hp])
          (by dsimp only at lps'; rw [lps', l_ps]) l_sc
          hv0 hv1 hvo hm0' hmo hl0 hlo hr0 hro hw0 hwo hm'
      · intro J1 hJ1
        rw [ifvMem_eq_pack] at hm1
        dsimp only [ifvRestMem] at hm1
        have hself_ql : h.set_q_last h.q_last = h := by cases h; rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              subst_vars
              refine ⟨h.q_last, a1.qp.set (BitVec.setWidth 32 h.q_first).toNat fv,
                a1.qn.set fv.toNat (BitVec.setWidth 32 h.q_first),
                by simp [l_qp], by simp [l_qn], ?_⟩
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
                a1.qn.set fv.toNat 0xFFFFFFFF#32, l_qp, by simp [l_qn], ?_⟩
              rw [ifvMem_eq_pack,
                ifvRestMem_cfg (h1 := h.set_q_last (BitVec.setWidth 64 fv)) (h2 := h) rfl,
                ifvFixed10_cfg (h1 := h.set_q_last (BitVec.setWidth 64 fv)) (h2 := h) rfl,
                show ifvFixed10 h { a1 with qn := a1.qn.set fv.toNat 0xFFFFFFFF#32 } =
                  ifvFixed10 h a1 from rfl]
              dsimp only [FullHdr.At]
              framecalc

/-- WP soundness proof for `kissat_init_fresh_variable`. -/
public theorem kissat_init_fresh_variable_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec) :
    ∀ a m Q X, kissatInitFreshVariableSpec a m Q X →
      Func.wp Γ kissat_init_fresh_variable_body a m Q X := by
  rintro ⟨p, fv, ⟨⟩⟩ m Q X ⟨h, vals, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, wvec,
    qp, qn, qs, hp, ps, sc, R, hcv32, hfv, hvals, hwvec, hmrk, hph, hptgt, hpbst, hwbst,
    hfl, hlvl, hrsns, hqp, hqn, hqs, hhp, hps, hsc, hm, hQ⟩
  refine kissat_init_fresh_variable_wp_gen Γ (fun _ _ _ _ => True)
    (fun p' fv' h' a' R' m' Q' X' _ hcv' hfv' hhp' hps' hsc' hm' hk =>
      hPush (p', fv', ()) m' Q' X' ⟨h', a'.hp, a'.ps, a'.sc,
        (array (t := i32) h'.q_prev a'.qp ⋆ array (t := i32) h'.q_next a'.qn ⋆
          array (t := i32) h'.q_stamp a'.qs ⋆ ifvFixed10 h' a' ⋆ R'),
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
    hcv32 hfv hvals hwvec hmrk hph hptgt hpbst hwbst hfl hlvl hrsns hqp hqn hqs hhp hps hsc
    trivial hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Internal
