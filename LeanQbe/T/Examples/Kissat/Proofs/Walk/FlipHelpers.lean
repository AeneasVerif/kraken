/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_flip_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Memory & Stepper Helpers for `kissat_walk_flip_literal`
(`Proofs.Walk.FlipHelpers`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk

/-- Unfolded `4`-array memory predicate for `kissat_walk_flip_literal`. -/
public abbrev FlipMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (wv : List (BitVec 8)) (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i8) h.walk_vals wv ⋆
    array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
    array (t := i32) h.scratch_buf scr ⋆ R) m

public theorem flip_pack_lo_le {clp cur_u ncl : BitVec 64}
    (hcur : cur_u.toNat ≤ ncl.toNat) :
    ((((clp <<< (BitVec.signExtend 64 32#32).toNat) |||
        (cur_u &&& 4294967295#64)) &&& 4294967295#64).toNat) ≤ ncl.toNat := by
  have hsh : (BitVec.signExtend 64 32#32).toNat = 32 := rfl
  rw [hsh]
  have hzero : (clp <<< (32 : Nat)) &&& 4294967295#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hpow : (2 ^ 32 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
    rw [Nat.mod_mod_of_dvd _ hpow]
    exact Nat.mul_mod_left _ _
  rw [BitVec.and_or_distrib_right, hzero, BitVec.zero_or, BitVec.and_assoc, BitVec.and_self,
    BitVec.toNat_and]
  exact Nat.le_trans Nat.and_le_left hcur

public theorem flip_ret_apply {h : FullHdr} {hp ncl r : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {wv : List (BitVec 8)} {scr : List (BitVec 32)} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hwv : wv.length = vs.walk_vals.length)
    (hscr : scr.length = vs.scratch_buf.length)
    (hpres : WalkScrPrefixPres vs.scratch_buf scr)
    (hr : (r &&& 4294967295#64).toNat ≤ ncl.toNat)
    (hm : FlipMem h hp vs R wv scr m)
    (hQ : ∀ (wvals' : List (BitVec 8)) (scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      wvals'.length = vs.walk_vals.length → scr'.length = vs.scratch_buf.length →
      WalkScrPrefixPres vs.scratch_buf scr' → (r &&& 4294967295#64).toNat ≤ ncl.toNat →
      (Eq (h.At hp) ⋆
        ArrSet h walkFlipArrs ((vs.set .walk_vals wvals').set .scratch_buf scr') ⋆ R) m' →
      Q (r, ()) m') :
    Q (r, ()) m := by
  refine hQ wv scr r m hwv hscr hpres hr ?_
  simp only [walkFlipArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  unfold FlipMem at hm
  exact by framecalc using hm

public theorem flip_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp ncl fsteps cur_u : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {wv : List (BitVec 8)} {scr : List (BitVec 32)} {m : Mem 64}
    (hcur : cur_u.toNat ≤ ncl.toNat)
    (hwv : wv.length = vs.walk_vals.length)
    (hscr : scr.length = vs.scratch_buf.length)
    (hpres : WalkScrPrefixPres vs.scratch_buf scr)
    (hm : FlipMem h hp vs R wv scr m)
    (hQ : ∀ (wvals' : List (BitVec 8)) (scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      wvals'.length = vs.walk_vals.length → scr'.length = vs.scratch_buf.length →
      WalkScrPrefixPres vs.scratch_buf scr' → (r &&& 4294967295#64).toNat ≤ ncl.toNat →
      (Eq (h.At hp) ⋆
        ArrSet h walkFlipArrs ((vs.set .walk_vals wvals').set .scratch_buf scr') ⋆ R) m' →
      Q (r, ()) m') :
    wp Γ Q X
      (Expr.group
        (fun _Js =>
          Blocks.cons
            (fun (p : Tup Val [i64]) =>
              Expr.let_
                { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) } fun p1 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.shl i64,
                  args := (Arg.var p.fst, Arg.var p1.fst, ()) } fun p2 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.and i64,
                  args := (Arg.var cur_u, Arg.imm 4294967295, ()) } fun p3 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.or i64,
                  args := (Arg.var p2.fst, Arg.var p3.fst, ()) } fun p4 =>
              Expr.ret (Arg.var p4.fst, ()))
            Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
            args := (Arg.var fsteps, Arg.imm 4294967295, ()) } fun p1 =>
        Expr.jnz (Arg.var p1.fst)
          (Expr.jump Js.fst (Arg.imm 4294967295, ()))
          (Expr.jump Js.fst (Arg.var fsteps, ()))) m := by
  refine wp_join_group (ts := [i64]) (fun _ m1 => m1 = m) ?_ ?_
  · intro _ ⟨clp, ⟨⟩⟩ m1 hm1
    rw [hm1, Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        exact flip_ret_apply hwv hscr hpres (flip_pack_lo_le hcur) hm hQ
  · intro _ _
    sym => fsteps_nogrp <;> ftactic => rfl

public theorem flip_idx_add_32_ge_2200 (base : BitVec 64) (x : BitVec 32) {cap : Nat}
    (h1 : 2200 ≤ base.toNat) (h2 : base.toNat + x.toNat < cap) (hcap : cap < dimacsBound) :
    2200 ≤ (base + x.setWidth 64).toNat ∧ (base + x.setWidth 64).toNat < cap ∧
    ((base + x.setWidth 64) * 4#64).toNat / 4 < cap := by
  unfold dimacsBound at hcap
  have hx := x.isLt
  have h64 : (x.setWidth 64).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have ha : (base + x.setWidth 64).toNat = base.toNat + x.toNat := by
    rw [BitVec.toNat_add, h64, Nat.mod_eq_of_lt (by omega)]
  have hm : ((base + x.setWidth 64) * 4#64).toNat = 4 * (base.toNat + x.toNat) := by
    rw [BitVec.toNat_mul, ha, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  omega

public theorem flip_idx_add_64_ge_2200 (base y : BitVec 64) {cap : Nat}
    (h1 : 2200 ≤ base.toNat) (h2 : base.toNat + y.toNat < cap) (hcap : cap < dimacsBound) :
    2200 ≤ (base + y).toNat ∧ (base + y).toNat < cap ∧
    ((base + y) * 4#64).toNat / 4 < cap := by
  unfold dimacsBound at hcap
  have ha : (base + y).toNat = base.toNat + y.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hm : ((base + y) * 4#64).toNat = 4 * (base.toNat + y.toNat) := by
    rw [BitVec.toNat_mul, ha, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  omega

end LeanQbe.T.Examples.Kissat.Proofs.Walk
