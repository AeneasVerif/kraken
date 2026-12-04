/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_pick_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.PickHelpers
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Tail & Branch WP Helpers for `kissat_walk_pick_literal`
(`Proofs.Walk.PickTailHelpers`)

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
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Walk

private theorem pick_rnd_grp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (r__ : BitVec 64) {m : Mem 64} {body : Val i64 → Expr Val Cont [i64]}
    (hbody : ∀ rnd, wp Γ Q X (body rnd) m) :
    wp Γ Q X
      (Expr.let_
        { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) } fun p1 =>
       Expr.let_
        { sig := [i64, i64], code := OpCode.lshr i64,
          args := (Arg.var r__, Arg.var p1.fst, ()) } fun p2 =>
       Expr.group
         (fun _Js => Blocks.cons (fun (p : Tup Val [i64]) => body p.fst) Blocks.nil)
         fun Js =>
       Expr.let_
        { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
          args := (Arg.var p2.fst, Arg.imm 0, ()) } fun p3 =>
       Expr.jnz (Arg.var p3.fst)
         (Expr.jump Js.fst (Arg.imm 0, ()))
         (Expr.call (as := [i64]) (bs := [i64]) "f64u_from_u64" (Arg.var p2.fst, ()) fun p4 =>
          Expr.let_
            { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 52, ()) } fun p5 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.shl i64,
              args := (Arg.imm 32, Arg.var p5.fst, ()) } fun p6 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.sub i64,
              args := (Arg.var p4.fst, Arg.var p6.fst, ()) } fun p7 =>
          Expr.jump Js.fst (Arg.var p7.fst, ()))) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64]) (fun _ m1 => m1 = m)
        (fun _ ⟨rnd, ⟨⟩⟩ m1 hm1 => by rw [hm1]; exact hbody rnd)
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic =>
                sym =>
                  fsteps_nogrp
                  fcall! hFrom
                  fsteps_nogrp
                  ftactic => rfl)

public theorem pick_rng_rnd_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)} {scr : List (BitVec 32)}
    {m : Mem 64} {body : Tup Val [i64] → Expr Val Cont [i64]}
    (hscr_len : scr.length = vs.scratch_buf.length)
    (hcap : 2200 ≤ vs.scratch_buf.length)
    (hexps : WalkTblExpsOk scr)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hbody : ∀ rnd scr' m', scr'.length = vs.scratch_buf.length → WalkTblExpsOk scr' →
      PickMem h hp vs R wk1 wk2_64 scr' m' → wp Γ Q X (body (rnd, ())) m') :
    wp Γ Q X
      (pickRngStepExpr h.scratch_buf fun r__ =>
       Expr.let_
        { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) } fun p1 =>
       Expr.let_
        { sig := [i64, i64], code := OpCode.lshr i64,
          args := (Arg.var r__, Arg.var p1.fst, ()) } fun p2 =>
       Expr.group
         (fun _Js => Blocks.cons body Blocks.nil)
         fun Js =>
       Expr.let_
        { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
          args := (Arg.var p2.fst, Arg.imm 0, ()) } fun p3 =>
       Expr.jnz (Arg.var p3.fst)
         (Expr.jump Js.fst (Arg.imm 0, ()))
         (Expr.call (as := [i64]) (bs := [i64]) "f64u_from_u64" (Arg.var p2.fst, ()) fun p4 =>
          Expr.let_
            { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 52, ()) } fun p5 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.shl i64,
              args := (Arg.imm 32, Arg.var p5.fst, ()) } fun p6 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.sub i64,
              args := (Arg.var p4.fst, Arg.var p6.fst, ()) } fun p7 =>
          Expr.jump Js.fst (Arg.var p7.fst, ()))) m := by
  refine pick_rng_step_wp (cont := fun r__ =>
    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) } fun p1 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.lshr i64, args := (Arg.var r__, Arg.var p1.fst, ()) }
      fun p2 =>
    Expr.group (fun _Js => Blocks.cons body Blocks.nil) fun Js =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
        args := (Arg.var p2.fst, Arg.imm 0, ()) } fun p3 =>
    Expr.jnz (Arg.var p3.fst) (Expr.jump Js.fst (Arg.imm 0, ()))
      (Expr.call (as := [i64]) (bs := [i64]) "f64u_from_u64" (Arg.var p2.fst, ()) fun p4 =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 52, ()) } fun p5 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.shl i64,
           args := (Arg.imm 32, Arg.var p5.fst, ()) } fun p6 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.sub i64,
           args := (Arg.var p4.fst, Arg.var p6.fst, ()) } fun p7 =>
       Expr.jump Js.fst (Arg.var p7.fst, ()))) hscr_len hcap hexps hm ?_
  intro r__ scr' m' hscr' hexps' hm'
  exact pick_rnd_grp_wp hFrom r__ (body := fun rnd => body (rnd, ())) fun rnd =>
    hbody rnd scr' m' hscr' hexps' hm'

private theorem pick_clamp_psteps_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {psteps : BitVec 64} {chosen : BitVec 32} {m : Mem 64}
    (hret : ∀ clp : BitVec 64,
      wp Γ Q X
        (Expr.let_
          { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) } fun p1 =>
         Expr.let_
          { sig := [i64, i64], code := OpCode.shl i64,
            args := (Arg.var clp, Arg.var p1.fst, ()) } fun p2 =>
         Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var chosen, ()) } fun p3 =>
         Expr.let_
          { sig := [i64, i64], code := OpCode.or i64,
            args := (Arg.var p2.fst, Arg.var p3.fst, ()) } fun p4 =>
         Expr.ret (Arg.var p4.fst, ())) m) :
    wp Γ Q X
      (Expr.group
        (fun _Js =>
          Blocks.cons
            (fun (p : Tup Val [i64]) =>
              Expr.let_
                { sig := [i32], code := OpCode.sext 32 64,
                  args := (Arg.imm 32, ()) } fun p1 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.shl i64,
                  args := (Arg.var p.fst, Arg.var p1.fst, ()) } fun p2 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var chosen, ()) } fun p3 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.or i64,
                  args := (Arg.var p2.fst, Arg.var p3.fst, ()) } fun p4 =>
              Expr.ret (Arg.var p4.fst, ()))
            Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
            args := (Arg.var psteps, Arg.imm 4294967295, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.jump Js.fst (Arg.imm 4294967295, ()))
          (Expr.jump Js.fst (Arg.var psteps, ()))) m := by
  refine wp_join_group (fun _ m1 => m1 = m)
    (fun _ ⟨clp, ⟨⟩⟩ m1 hm1 => by rw [hm1]; exact hret clp)
    (fun _ _ => by sym => fsteps_nogrp <;> ftactic => rfl)

public theorem xor1_lt_twice_bv {lit : BitVec 32} {n : Nat}
    (hlt : lit.toNat < 2 * n) : (lit ^^^ 1#32).toNat < 2 * n := by
  have hdiv : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := by
    rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow,
      ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
    simp
  rw [BitVec.toNat_xor]
  change (lit.toNat ^^^ 1) < 2 * n
  omega

public theorem xor1_trc_idx_lt {lit : BitVec 32} {h : FullHdr} {vs : ArrVals}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat) :
    (((lit ^^^ 1#32).setWidth 64) * 4#64).toNat / 4 < vs.tarjan_reach.length := by
  have hnot := xor1_lt_twice_bv hlit
  have hw := (lit ^^^ 1#32).isLt
  have h64 : ((lit ^^^ 1#32).setWidth 64).toNat = (lit ^^^ 1#32).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have h4 : (((lit ^^^ 1#32).setWidth 64) * 4#64).toNat = 4 * (lit ^^^ 1#32).toNat := by
    rw [BitVec.toNat_mul, h64]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  omega

public theorem pick_ok_grp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp two_v : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)} {scr : List (BitVec 32)}
    {m : Mem 64} {lit : BitVec 32}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (htwo : two_v.toNat = 2 * h.cur_vars.toNat)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    {body : Tup Val [.bool] → Expr Val Cont [i64]}
    (hbody : ∀ (p : Tup Val [.bool]),
      (p.fst = true → lit.toNat < 2 * h.cur_vars.toNat) → wp Γ Q X (body p) m) :
    wp Γ Q X
      (Expr.group
        (fun _Js => Blocks.cons body Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) } fun p1 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
            args := (Arg.var p1.fst, Arg.var two_v, ()) }
          fun p2 =>
        Expr.jnz (Arg.var p2.fst)
          (Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) } fun p3 =>
           Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h.values, Arg.var p3.fst, ()) } fun p4 =>
           Expr.load i8 (Arg.var p4.fst) fun ld =>
           Expr.let_
            { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p5 =>
           Expr.let_
            { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) } fun p6 =>
           Expr.let_
            { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p5.fst, ()) } fun p7 =>
           Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .eq i32 .bool rfl,
              args := (Arg.var p6.fst, Arg.var p7.fst, ()) } fun p8 =>
           Expr.jnz (Arg.var p8.fst)
             (Expr.jump Js.fst (Arg.imm true, ()))
             (Expr.jump Js.fst (Arg.imm false, ())))
          (Expr.jump Js.fst (Arg.imm false, ()))) m := by
  refine wp_join_group (ts := [.bool])
    (fun (p : Tup Val [.bool]) m1 => m1 = m ∧ (p.fst = true → lit.toNat < 2 * h.cur_vars.toNat))
    (fun _ p m1 ⟨hm1, hok⟩ => by rw [hm1]; exact hbody p hok)
    (fun _ _ => by
      unfold PickMem at hm
      have hlen_lt : (lit.setWidth 64).toNat < vs.values.length →
          vs.values.length = 2 * h.max_vars.toNat := fun _ => hvals_len
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : lit.toNat < 2 * h.cur_vars.toNat := by
              have hlw := lit.isLt
              have h64 : (lit.setWidth 64).toNat = lit.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
              omega
            exact ⟨rfl, fun _ => hlt⟩
        · ftactic => exact ⟨rfl, fun hfalse => by cases hfalse⟩
        · ftactic => exact ⟨rfl, fun hfalse => by cases hfalse⟩)

public theorem pick_one_lit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp ncl : BitVec 64} {lit : BitVec 32} {vs : ArrVals} {R : Mem 64 → Prop}
    {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)} {scr : List (BitVec 32)} {m : Mem 64}
    (hBreak : Γ.Has "kissat_walk_break_value" walkBreakValueSpec)
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hsc : h.scratch_cap.toNat < dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwk1 : wk1.length = vs.work_stk1.length)
    (hwk2_cap : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (hwk2 : wk2_64.length = h.max_vars.toNat)
    (htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hscr_cap : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr_len : scr.length = vs.scratch_buf.length)
    (h2200 : 2200 ≤ vs.scratch_buf.length)
    (hexps : WalkTblExpsOk scr)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hQ : ∀ (wk1' wk2' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      wk1'.length = vs.work_stk1.length → wk2'.length = vs.work_stk2.length →
      scr'.length = vs.scratch_buf.length → WalkTblExpsOk scr' →
      (Eq (h.At hp) ⋆
        ArrSet h walkPickArrs
          (((vs.set .work_stk1 wk1').set .work_stk2 wk2').set .scratch_buf scr') ⋆
        R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var lit, Arg.imm 1, ()) }
        fun p1 =>
       Expr.call (as := [i64, i32, i64]) (bs := [i32]) "kissat_walk_break_value"
         (Arg.var hp, Arg.var p1.fst, Arg.var ncl, ()) fun _p2 =>
       pickRngStepExpr h.scratch_buf fun _r =>
       Expr.let_
        { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var lit, Arg.imm 1, ()) }
        fun p3 =>
       Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p3.fst, ()) } fun p4 =>
       Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p4.fst, Arg.imm 4, ()) }
        fun p5 =>
       Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h.tarjan_reach, Arg.var p5.fst, ()) } fun p6 =>
       Expr.load i32 (Arg.var p6.fst) fun ld =>
       Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p7 =>
       Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.imm 1, Arg.var p7.fst, ()) }
        fun p8 =>
       Expr.group
        (fun _Js =>
          Blocks.cons
            (fun (p : Tup Val [i64]) =>
              Expr.let_
                { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) } fun p9 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.shl i64,
                  args := (Arg.var p.fst, Arg.var p9.fst, ()) } fun p10 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) } fun p11 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.or i64,
                  args := (Arg.var p10.fst, Arg.var p11.fst, ()) } fun p12 =>
              Expr.ret (Arg.var p12.fst, ()))
            Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
            args := (Arg.var p8.fst, Arg.imm 4294967295, ()) } fun p9 =>
        Expr.jnz (Arg.var p9.fst)
          (Expr.jump Js.fst (Arg.imm 4294967295, ()))
          (Expr.jump Js.fst (Arg.var p8.fst, ()))) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine pick_call_break_wp hBreak hmx hsc htmk_len htrc_len hscr_cap hscr_len hm ?_
      intro _b m1 hm1
      refine pick_rng_step_wp (cont := fun _ => _) hscr_len h2200 hexps hm1 ?_
      intro _r scr1 m2 hscr1 hexps1 hm2
      have hnot : (lit ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := xor1_lt_twice_bv hlit
      have htrc_idx : (((lit ^^^ 1#32).setWidth 64) * 4#64).toNat / 4 < vs.tarjan_reach.length := by
        have hw := (lit ^^^ 1#32).isLt
        have h64 : ((lit ^^^ 1#32).setWidth 64).toNat = (lit ^^^ 1#32).toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        have h4 : (((lit ^^^ 1#32).setWidth 64) * 4#64).toNat = 4 * (lit ^^^ 1#32).toNat := by
          rw [BitVec.toNat_mul, h64]
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        omega
      unfold PickMem at hm2
      sym =>
        fsteps_nogrp
        ftactic =>
          refine pick_clamp_psteps_wp fun clp => ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              exact pick_ret_apply hwk2_cap hwk1 hwk2 hscr1 hexps1 (by unfold PickMem; exact hm2) hQ

public theorem pick_score_grp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp exps eps : BitVec 64} {b : BitVec 32} {vs : ArrVals}
    {R : Mem 64 → Prop} {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)}
    {scr : List (BitVec 32)} {m : Mem 64}
    (hscr_len : scr.length = vs.scratch_buf.length)
    (h2200 : 2200 ≤ vs.scratch_buf.length)
    (hexps_le : exps.toNat ≤ 1080)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    {body : Tup Val [i64] → Expr Val Cont [i64]}
    (hbody : ∀ sc, wp Γ Q X (body sc) m) :
    wp Γ Q X
      (Expr.group
        (fun _Js => Blocks.cons body Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var b, ()) } fun p1 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
            args := (Arg.var p1.fst, Arg.var exps, ()) } fun p2 =>
        Expr.jnz (Arg.var p2.fst)
          (Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var b, ()) } fun p3 =>
           Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p3.fst, Arg.imm 8, ()) } fun p4 =>
           Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h.scratch_buf, Arg.var p4.fst, ()) } fun p5 =>
           Expr.load i64 (Arg.var p5.fst) fun ld =>
           Expr.jump Js.fst (Arg.var ld, ()))
          (Expr.jump Js.fst (Arg.var eps, ()))) m := by
  refine wp_join_group (ts := [i64]) (fun _ m1 => m1 = m)
    (fun _ sc m1 hm1 => by rw [hm1]; exact hbody sc)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => rfl
        · ftactic => rfl)

public theorem pick_bin_both_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec) (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hBreak : Γ.Has "kissat_walk_break_value" walkBreakValueSpec)
    {h : FullHdr} {hp ncl exps eps : BitVec 64} {l0 l1 : BitVec 32} {vs : ArrVals}
    {R : Mem 64 → Prop} {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)}
    {scr : List (BitVec 32)} {m : Mem 64}
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hsc : h.scratch_cap.toNat < dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwk1 : wk1.length = vs.work_stk1.length)
    (hwk2_cap : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (hwk2 : wk2_64.length = h.max_vars.toNat)
    (htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hscr_cap : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr_len : scr.length = vs.scratch_buf.length)
    (h2200 : 2200 ≤ vs.scratch_buf.length)
    (hexps : WalkTblExpsOk scr) (hexps_eq : exps.toNat ≤ 1080)
    (hl0 : l0.toNat < 2 * h.cur_vars.toNat) (hl1 : l1.toNat < 2 * h.cur_vars.toNat)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hQ : ∀ (wk1' wk2' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      wk1'.length = vs.work_stk1.length → wk2'.length = vs.work_stk2.length →
      scr'.length = vs.scratch_buf.length → WalkTblExpsOk scr' →
      (Eq (h.At hp) ⋆
        ArrSet h walkPickArrs
          (((vs.set .work_stk1 wk1').set .work_stk2 wk2').set .scratch_buf scr') ⋆
        R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var l0, Arg.imm 1, ()) } fun p1 =>
       Expr.call (as := [i64, i32, i64]) (bs := [i32]) "kissat_walk_break_value"
         (Arg.var hp, Arg.var p1.fst, Arg.var ncl, ()) fun b0 =>
       Expr.let_
        { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var l1, Arg.imm 1, ()) } fun p2 =>
       Expr.call (as := [i64, i32, i64]) (bs := [i32]) "kissat_walk_break_value"
         (Arg.var hp, Arg.var p2.fst, Arg.var ncl, ()) fun b1 =>
       Expr.group
        (fun _Js =>
          Blocks.cons
            (fun (s0 : Tup Val [i64]) =>
              Expr.group
                (fun _Js =>
                  Blocks.cons
                    (fun (s1 : Tup Val [i64]) =>
                      Expr.call (as := [i64, i64]) (bs := [i64]) "f64u_add"
                        (Arg.var s0.fst, Arg.var s1.fst, ()) fun p3 =>
                      pickRngStepExpr h.scratch_buf fun r__ =>
                      Expr.let_
                        { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 32, ()) } fun p4 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.lshr i64,
                          args := (Arg.var r__, Arg.var p4.fst, ()) } fun p5 =>
                      Expr.group
                        (fun _Js =>
                          Blocks.cons
                            (fun (rnd : Tup Val [i64]) =>
                              Expr.call (as := [i64, i64]) (bs := [i64]) "f64u_mul"
                                (Arg.var p3.fst, Arg.var rnd.fst, ()) fun thr =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.xor i32,
                                  args := (Arg.var l0, Arg.imm 1, ()) } fun p6 =>
                              Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var p6.fst, ()) } fun p7 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p7.fst, Arg.imm 4, ()) } fun p8 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var h.tarjan_reach, Arg.var p8.fst, ()) } fun p9 =>
                              Expr.load i32 (Arg.var p9.fst) fun ld0 =>
                              Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var ld0, ()) } fun p10 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.imm 2, Arg.var p10.fst, ()) } fun p11 =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.xor i32,
                                  args := (Arg.var l1, Arg.imm 1, ()) } fun p12 =>
                              Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var p12.fst, ()) } fun p13 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p13.fst, Arg.imm 4, ()) } fun p14 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var h.tarjan_reach, Arg.var p14.fst, ()) } fun p15 =>
                              Expr.load i32 (Arg.var p15.fst) fun ld1 =>
                              Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var ld1, ()) } fun p16 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var p11.fst, Arg.var p16.fst, ()) } fun psteps =>
                              Expr.group
                                (fun _Js =>
                                  Blocks.cons
                                    (fun (clp : Tup Val [i64]) =>
                                      Expr.group
                                        (fun _Js =>
                                          Blocks.cons
                                            (fun (ch : Tup Val [i32]) =>
                                              Expr.let_
                                                { sig := [i32], code := OpCode.sext 32 64,
                                                  args := (Arg.imm 32, ()) } fun p17 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.shl i64,
                                                  args := (Arg.var clp.fst, Arg.var p17.fst, ()) }
                                                fun p18 =>
                                              Expr.let_
                                                { sig := [i32], code := OpCode.zext 32 64,
                                                  args := (Arg.var ch.fst, ()) } fun p19 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.or i64,
                                                  args := (Arg.var p18.fst, Arg.var p19.fst, ()) }
                                                fun p20 =>
                                              Expr.ret (Arg.var p20.fst, ()))
                                            Blocks.nil)
                                        fun Js =>
                                        Expr.let_
                                          { sig := [i64, i64],
                                            code := OpCode.cmp .ult i64 .bool rfl,
                                            args := (Arg.var thr.fst, Arg.var s0.fst, ()) }
                                          fun p17 =>
                                        Expr.jnz (Arg.var p17.fst)
                                          (Expr.jump Js.fst (Arg.var l0, ()))
                                          (Expr.jump Js.fst (Arg.var l1, ())))
                                    Blocks.nil)
                                fun Js =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                                    args := (Arg.var psteps.fst, Arg.imm 4294967295, ()) }
                                  fun p17 =>
                                Expr.jnz (Arg.var p17.fst)
                                  (Expr.jump Js.fst (Arg.imm 4294967295, ()))
                                  (Expr.jump Js.fst (Arg.var psteps.fst, ())))
                            Blocks.nil)
                        fun Js =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                            args := (Arg.var p5.fst, Arg.imm 0, ()) } fun p6 =>
                        Expr.jnz (Arg.var p6.fst)
                          (Expr.jump Js.fst (Arg.imm 0, ()))
                          (Expr.call (as := [i64]) (bs := [i64]) "f64u_from_u64"
                            (Arg.var p5.fst, ()) fun p7 =>
                           Expr.let_
                            { sig := [i32], code := OpCode.sext 32 64,
                              args := (Arg.imm 52, ()) } fun p8 =>
                           Expr.let_
                            { sig := [i64, i64], code := OpCode.shl i64,
                              args := (Arg.imm 32, Arg.var p8.fst, ()) } fun p9 =>
                           Expr.let_
                            { sig := [i64, i64], code := OpCode.sub i64,
                              args := (Arg.var p7.fst, Arg.var p9.fst, ()) } fun p10 =>
                           Expr.jump Js.fst (Arg.var p10.fst, ())))
                    Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var b1.fst, ()) }
                  fun p3 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                    args := (Arg.var p3.fst, Arg.var exps, ()) } fun p4 =>
                Expr.jnz (Arg.var p4.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var b1.fst, ()) }
                    fun p5 =>
                   Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p5.fst, Arg.imm 8, ()) } fun p6 =>
                   Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var h.scratch_buf, Arg.var p6.fst, ()) } fun p7 =>
                   Expr.load i64 (Arg.var p7.fst) fun ld =>
                   Expr.jump Js.fst (Arg.var ld, ()))
                  (Expr.jump Js.fst (Arg.var eps, ())))
            Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var b0.fst, ()) } fun p3 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
            args := (Arg.var p3.fst, Arg.var exps, ()) } fun p4 =>
        Expr.jnz (Arg.var p4.fst)
          (Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var b0.fst, ()) } fun p5 =>
           Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p5.fst, Arg.imm 8, ()) } fun p6 =>
           Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h.scratch_buf, Arg.var p6.fst, ()) } fun p7 =>
           Expr.load i64 (Arg.var p7.fst) fun ld =>
           Expr.jump Js.fst (Arg.var ld, ()))
          (Expr.jump Js.fst (Arg.var eps, ()))) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine pick_call_break_wp hBreak hmx hsc htmk_len htrc_len hscr_cap hscr_len hm
        fun _b0 m1 hm1 => ?_
      refine pick_call_break_wp hBreak hmx hsc htmk_len htrc_len hscr_cap hscr_len hm1
        fun _b1 m2 hm2 => ?_
      refine pick_score_grp_wp (b := _b0) hscr_len h2200 hexps_eq hm2 fun _s0 => ?_
      refine pick_score_grp_wp (b := _b1) hscr_len h2200 hexps_eq hm2 fun _s1 => ?_
      sym =>
        fsteps_nogrp
        fcall! hAdd
        ftactic =>
          refine pick_rng_rnd_wp hFrom hscr_len h2200 hexps hm2
            fun _rnd scr1 m3 hscr1 hexps1 hm3 => ?_
          sym =>
            fsteps_nogrp
            fcall! hMul
            ftactic =>
              have hnot0 := xor1_lt_twice_bv hl0
              have hnot1 := xor1_lt_twice_bv hl1
              have hti0 : (l0 ^^^ 1#32).toNat < vs.tarjan_reach.length := by omega
              have hti1 : (l1 ^^^ 1#32).toNat < vs.tarjan_reach.length := by omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  try dsimp only [Prod.fst]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      try dsimp only [Prod.fst]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [i64]) (fun _ m4 => m4 = m3) ?_ ?_
                          · intro _ ⟨clp, ⟨⟩⟩ m4 hm4
                            rw [hm4]; simp only [Blocks.get]
                            refine wp_join_group (ts := [i32]) (fun _ m5 => m5 = m3) ?_ ?_
                            · intro _ ⟨_chosen, ⟨⟩⟩ m5 hm5
                              rw [hm5]; simp only [Blocks.get]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact pick_ret_apply hwk2_cap hwk1 hwk2 hscr1 hexps1 hm3 hQ
                            · intro _ _
                              sym => fsteps_nogrp <;> ftactic => rfl
                          · intro _ _
                            sym => fsteps_nogrp <;> ftactic => rfl

public theorem pick_large_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hBreak : Γ.Has "kissat_walk_break_value" walkBreakValueSpec)
    {h : FullHdr} {hp ncl exps eps psteps thr stored : BitVec 64}
    {w0 csz tail_i last_lit : BitVec 32} {two_v : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)}
    {scr : List (BitVec 32)} {m : Mem 64}
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hsc : h.scratch_cap.toNat < dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ vs.arena.length)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hwk1 : wk1.length = vs.work_stk1.length)
    (hwk1_cap : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (hwk2_cap : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (hwk2 : wk2_64.length = h.max_vars.toNat)
    (htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hscr_cap : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr_len : scr.length = vs.scratch_buf.length)
    (h2200 : 2200 ≤ vs.scratch_buf.length)
    (htwo_v : two_v = h.cur_vars <<< (1 : Nat))
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hexps : WalkTblExpsOk scr) (hexps_eq : exps.toNat ≤ 1080)
    (hw0_ar : w0.toNat + 3 + csz.toNat ≤ h.arena_len.toNat)
    (hstored : stored.toNat ≤ h.max_vars.toNat)
    (htail : tail_i.toNat ≤ csz.toNat)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hQ : ∀ (wk1' wk2' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      wk1'.length = vs.work_stk1.length → wk2'.length = vs.work_stk2.length →
      scr'.length = vs.scratch_buf.length → WalkTblExpsOk scr' →
      (Eq (h.At hp) ⋆
        ArrSet h walkPickArrs
          (((vs.set .work_stk1 wk1').set .work_stk2 wk2').set .scratch_buf scr') ⋆
        R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.group
        (fun _Js =>
          Blocks.cons
            (fun (p : Tup Val [i64, i32, i64]) =>
              Expr.group
                (fun _Js =>
                  Blocks.cons
                    (fun (p : Tup Val [i64, i32]) =>
                      Expr.group
                        (fun _Js =>
                          Blocks.cons
                            (fun (p : Tup Val [i32]) =>
                              Expr.group
                                (fun _Js =>
                                  Blocks.cons
                                    (fun (p_1 : Tup Val [i64]) =>
                                      Expr.let_
                                        { sig := [i32], code := OpCode.sext 32 64,
                                          args := (Arg.imm 32, ()) } fun p_2 =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.shl i64,
                                          args := (Arg.var p_1.fst, Arg.var p_2.fst, ()) }
                                        fun p_3 =>
                                      Expr.let_
                                        { sig := [i32], code := OpCode.zext 32 64,
                                          args := (Arg.var p.fst, ()) } fun p =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.or i64,
                                          args := (Arg.var p_3.fst, Arg.var p.fst, ()) } fun p =>
                                      Expr.ret (Arg.var p.fst, ()))
                                    Blocks.nil)
                                fun Js =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                                    args := (Arg.var psteps, Arg.imm 4294967295, ()) } fun p =>
                                Expr.jnz (Arg.var p.fst)
                                  (Expr.jump Js.fst (Arg.imm 4294967295, ()))
                                  (Expr.jump Js.fst (Arg.var psteps, ())))
                            Blocks.nil)
                        fun Js =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.cmp .eq i32 .bool rfl,
                            args := (Arg.var p.snd.fst, Arg.imm 4294967295, ()) } fun p_1 =>
                        Expr.jnz (Arg.var p_1.fst)
                          (Expr.jump Js.fst (Arg.var last_lit, ()))
                          (Expr.jump Js.fst (Arg.var p.snd.fst, ())))
                    Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .eq i32 .bool rfl,
                    args := (Arg.var p.snd.fst, Arg.imm 4294967295, ()) } fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .ult i32 .bool rfl,
                      args := (Arg.var tail_i, Arg.var csz, ()) } fun p_2 =>
                   Expr.jnz (Arg.var p_2.fst)
                    (Expr.group
                      (fun _Js_1 =>
                        Blocks.cons
                          (fun (p : Tup Val [i64, i32, i32]) =>
                            Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
                          Blocks.nil)
                      fun Js_3b =>
                      Expr.group
                        (fun Js_1 =>
                          Blocks.cons
                            (fun (p_3 : Tup Val [i64, i32]) =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.cmp .ult i32 .bool rfl,
                                  args := (Arg.var p_3.snd.fst, Arg.var csz, ()) } fun p_4 =>
                              Expr.jnz (Arg.var p_4.fst)
                                (Expr.let_
                                  { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var w0, ()) } fun p_5 =>
                                 Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p_5.fst, Arg.imm 3, ()) } fun p_6 =>
                                 Expr.let_
                                  { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var p_3.snd.fst, ()) } fun p_7 =>
                                 Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p_6.fst, Arg.var p_7.fst, ()) } fun p_8 =>
                                 Expr.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p_8.fst, Arg.imm 4, ()) } fun p_9 =>
                                 Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var h.arena, Arg.var p_9.fst, ()) } fun p_10 =>
                                 Expr.load i32 (Arg.var p_10.fst) fun ld =>
                                 Expr.group
                                  (fun _Js =>
                                    Blocks.cons
                                      (fun (p : Tup Val [i64, i32]) =>
                                        Expr.let_
                                          { sig := [i32, i32], code := OpCode.add i32,
                                            args := (Arg.var p_3.snd.fst, Arg.imm 1, ()) }
                                          fun p_11 =>
                                        Expr.jump Js_1.fst (Arg.var p.fst, Arg.var p_11.fst, ()))
                                      Blocks.nil)
                                  fun Js_2 =>
                                  Expr.let_
                                    { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var ld, ()) } fun p_11 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                                      args := (Arg.var p_11.fst, Arg.var two_v, ()) } fun p_12 =>
                                  Expr.jnz (Arg.var p_12.fst)
                                    (Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var ld, ()) } fun p_13 =>
                                     Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var h.values, Arg.var p_13.fst, ()) }
                                      fun p_14 =>
                                     Expr.load i8 (Arg.var p_14.fst) fun ld_1 =>
                                     Expr.let_
                                      { sig := [i32], code := OpCode.trunc 32 8,
                                        args := (Arg.imm 0, ()) } fun p_15 =>
                                     Expr.let_
                                      { sig := [i8], code := OpCode.sext 8 32,
                                        args := (Arg.var ld_1, ()) } fun p_16 =>
                                     Expr.let_
                                      { sig := [i8], code := OpCode.sext 8 32,
                                        args := (Arg.var p_15.fst, ()) } fun p_17 =>
                                     Expr.let_
                                      { sig := [i32, i32], code := OpCode.cmp .eq i32 .bool rfl,
                                        args := (Arg.var p_16.fst, Arg.var p_17.fst, ()) }
                                      fun p_18 =>
                                     Expr.jnz (Arg.var p_18.fst)
                                      (Expr.let_
                                        { sig := [i32, i32], code := OpCode.xor i32,
                                          args := (Arg.var ld, Arg.imm 1, ()) } fun p_19 =>
                                       Expr.call (as := [i64, i32, i64]) (bs := [i32])
                                        "kissat_walk_break_value"
                                        (Arg.var hp, Arg.var p_19.fst, Arg.var ncl, ()) fun b =>
                                       Expr.group
                                        (fun _Js =>
                                          Blocks.cons
                                            (fun (p_19 : Tup Val [i64]) =>
                                              Expr.call (as := [i64, i64]) (bs := [i64]) "f64u_add"
                                                (Arg.var p_3.fst, Arg.var p_19.fst, ()) fun acc' =>
                                              Expr.let_
                                                { sig := [i64, i64],
                                                  code := OpCode.cmp .ult i64 .bool rfl,
                                                  args := (Arg.var thr, Arg.var acc'.fst, ()) }
                                                fun p_20 =>
                                              Expr.jnz (Arg.var p_20.fst)
                                                (Expr.jump Js_3b.fst
                                                  (Arg.var acc'.fst, Arg.var ld,
                                                    Arg.var p_3.snd.fst, ()))
                                                (Expr.jump Js_2.fst
                                                  (Arg.var acc'.fst, Arg.var p.snd.fst, ())))
                                            Blocks.nil)
                                        fun Js =>
                                        Expr.let_
                                          { sig := [i32], code := OpCode.zext 32 64,
                                            args := (Arg.var b.fst, ()) } fun p_19 =>
                                        Expr.let_
                                          { sig := [i64, i64],
                                            code := OpCode.cmp .ult i64 .bool rfl,
                                            args := (Arg.var p_19.fst, Arg.var exps, ()) }
                                          fun p_20 =>
                                        Expr.jnz (Arg.var p_20.fst)
                                          (Expr.let_
                                            { sig := [i32], code := OpCode.zext 32 64,
                                              args := (Arg.var b.fst, ()) } fun p_21 =>
                                           Expr.let_
                                            { sig := [i64, i64], code := OpCode.mul i64,
                                              args := (Arg.var p_21.fst, Arg.imm 8, ()) }
                                            fun p_22 =>
                                           Expr.let_
                                            { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var h.scratch_buf,
                                                Arg.var p_22.fst, ()) }
                                            fun p_23 =>
                                           Expr.load i64 (Arg.var p_23.fst) fun s_ld =>
                                           Expr.jump Js.fst (Arg.var s_ld, ()))
                                          (Expr.jump Js.fst (Arg.var eps, ())))
                                      (Expr.jump Js_2.fst (Arg.var p_3.fst, Arg.var p.snd.fst, ())))
                                    (Expr.jump Js_2.fst (Arg.var p_3.fst, Arg.var p.snd.fst, ())))
                                (Expr.jump Js_3b.fst
                                  (Arg.var p_3.fst, Arg.var p.snd.fst, Arg.var p_3.snd.fst, ())))
                            Blocks.nil)
                        fun Js => Expr.jump Js.fst (Arg.var p.fst, Arg.var tail_i, ()))
                    (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())))
                  (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())))
            Blocks.nil)
        fun Js =>
        Expr.group
          (fun Js_1 =>
            Blocks.cons
              (fun (p : Tup Val [i64, i64]) =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                    args := (Arg.var p.snd.fst, Arg.var stored, ()) } fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.snd.fst, Arg.imm 8, ()) } fun p_2 =>
                   Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var h.work_stk2, Arg.var p_2.fst, ()) } fun p_3 =>
                   Expr.load i64 (Arg.var p_3.fst) fun ld =>
                   Expr.call (as := [i64, i64]) (bs := [i64]) "f64u_add"
                    (Arg.var p.fst, Arg.var ld, ()) fun p_4 =>
                   Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                      args := (Arg.var thr, Arg.var p_4.fst, ()) } fun p_5 =>
                   Expr.jnz (Arg.var p_5.fst)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.snd.fst, Arg.imm 4, ()) } fun p_6 =>
                     Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var h.work_stk1, Arg.var p_6.fst, ()) } fun p_7 =>
                     Expr.load i32 (Arg.var p_7.fst) fun ld =>
                     Expr.jump Js.fst (Arg.var p_4.fst, Arg.var ld, Arg.var p.snd.fst, ()))
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p =>
                     Expr.jump Js_1.fst (Arg.var p_4.fst, Arg.var p.fst, ())))
                  (Expr.jump Js.fst (Arg.var p.fst, Arg.imm 4294967295, Arg.var p.snd.fst, ())))
              Blocks.nil)
          fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())) m := by
  subst htwo_v
  unfold dimacsBound at hmx hsc
  refine wp_join_group (ts := [i64, i32, i64]) (fun _ m2 => m2 = m) ?_ ?_
  · intro _ ⟨acc2, ch2, _si2, ⟨⟩⟩ m2 hm2
    rw [hm2]; simp only [Blocks.get]
    refine wp_join_group (ts := [i64, i32])
      (fun _ m3 =>
        ∃ wk1' wk2' scr',
          wk1'.length = vs.work_stk1.length ∧ wk2'.length = h.max_vars.toNat ∧
          scr'.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr' ∧
          PickMem h hp vs R wk1' wk2' scr' m3) ?_ ?_
    · intro _ ⟨_acc3, _ch3, ⟨⟩⟩ m3 ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps', hm3⟩
      simp only [Blocks.get]
      refine wp_join_group (ts := [i32]) (fun _ m4 => m4 = m3) ?_ ?_
      · intro _ ⟨_chosen, ⟨⟩⟩ m4 hm4
        rw [hm4]; simp only [Blocks.get]
        refine wp_join_group (ts := [i64]) (fun _ m5 => m5 = m3) ?_ ?_
        · intro _ ⟨clp, ⟨⟩⟩ m5 hm5
          rw [hm5]; simp only [Blocks.get]
          sym =>
            fsteps_nogrp
            ftactic => exact pick_ret_apply hwk2_cap hwk1' hwk2' hscr' hexps' hm3 hQ
        · intro _ _
          sym => fsteps_nogrp <;> ftactic => rfl
      · intro _ _
        sym => fsteps_nogrp <;> ftactic => rfl
    · intro _ _
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join_group (ts := [i64, i32, i32])
              (fun _ m3 =>
                ∃ wk1' wk2' scr',
                  wk1'.length = vs.work_stk1.length ∧ wk2'.length = h.max_vars.toNat ∧
                  scr'.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr' ∧
                  PickMem h hp vs R wk1' wk2' scr' m3) ?_ ?_
            · intro _ ⟨acc3, ch3, _k3, ⟨⟩⟩ m3 hinv
              simp only [Blocks.get]
              sym =>
                fsteps_nogrp
                ftactic => exact hinv
            · intro _ _
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv (ts := [i64, i32])
                    (fun q m3 =>
                      ∃ wk1' wk2' scr',
                        wk1'.length = vs.work_stk1.length ∧
                        wk2'.length = h.max_vars.toNat ∧
                        scr'.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr' ∧
                        q.snd.fst.toNat ≤ csz.toNat ∧ PickMem h hp vs R wk1' wk2' scr' m3)
                    (fun q _ => csz.toNat - q.snd.fst.toNat) ?_ ?_
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨wk1, wk2_64, scr, hwk1, hwk2, hscr_len, hexps, htail, hm⟩
                  · intro _ ⟨accL, k, ⟨⟩⟩ mL
                      ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps', hk, hmL⟩ ih3
                    simp only [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hk_lt : k.toNat < csz.toNat := by assumption
                          have hk1_lt : k.toNat + 1 < 2 ^ 32 := by have := csz.isLt; omega
                          have har_get3 : w0.toNat + k.toNat + 3 < vs.arena.length := by omega
                          have har_idx :
                              (((w0.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4) <
                              vs.arena.length := by
                            have hw0w := w0.isLt; have hkw := k.isLt
                            have hw64 : (w0.setWidth 64).toNat = w0.toNat := by
                              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                            have hk64 : (k.setWidth 64).toNat = k.toNat := by
                              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                            have ha1 : (w0.setWidth 64 + 3#64 + k.setWidth 64).toNat =
                                w0.toNat + 3 + k.toNat := by
                              rw [BitVec.toNat_add, BitVec.toNat_add, hw64, hk64]
                              simp only [BitVec.toNat_ofNat]
                              repeat rw [Nat.mod_eq_of_lt (by omega)]
                            rw [BitVec.toNat_mul, ha1]; simp only [BitVec.toNat_ofNat]
                            rw [Nat.mod_eq_of_lt (by omega)]; omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := [i64, i32])
                                (fun _ mN =>
                                  ∃ wk1'' wk2'' scr'',
                                    wk1''.length = vs.work_stk1.length ∧
                                    wk2''.length = h.max_vars.toNat ∧
                                    scr''.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr'' ∧
                                    PickMem h hp vs R wk1'' wk2'' scr'' mN) ?_ ?_
                              · intro _ ⟨accN, chN, ⟨⟩⟩ mN
                                  ⟨wk1'', wk2'', scr'', hwk1'', hwk2'', hscr'', hexps'', hmN⟩
                                simp only [Blocks.get]
                                have hk1_eq : (k + 1).toNat = k.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt hk1_lt]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hk1_eq]; omega
                                  · ftactic =>
                                      exact ⟨wk1'', wk2'', scr'', hwk1'', hwk2'', hscr'',
                                        hexps'', by rw [hk1_eq]; omega, hmN⟩
                              · intro _ hJs2
                                let _lit3 := vs.arena[w0.toNat + k.toNat + 3]'har_get3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine pick_call_break_wp hBreak hmx hsc htmk_len htrc_len
                                        hscr_cap hscr' hmL fun _b m1 hm1 => ?_
                                      refine pick_score_grp_wp (b := _b) hscr' h2200 hexps_eq
                                        hm1 fun _sc => ?_
                                      sym =>
                                        fsteps_nogrp
                                        fcall! hAdd
                                        ftactic =>
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact ⟨wk1', wk2', scr', hwk1', hwk2', hscr',
                                                  hexps', hm1⟩
                                            · ftactic =>
                                                exact ⟨wk1', wk2', scr', hwk1', hwk2', hscr',
                                                  hexps', hm1⟩
                                  · ftactic =>
                                      exact ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps', hmL⟩
                                  · ftactic =>
                                      exact ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps', hmL⟩
                      · ftactic => exact ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps', hmL⟩
        · ftactic => exact ⟨wk1, wk2_64, scr, hwk1, hwk2, hscr_len, hexps, hm⟩
        · ftactic => exact ⟨wk1, wk2_64, scr, hwk1, hwk2, hscr_len, hexps, hm⟩
  · intro _ _
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_loop_inv (ts := [i64, i64])
          (fun p m2 => m2 = m ∧ p.snd.fst.toNat ≤ stored.toNat)
          (fun p _ => stored.toNat - p.snd.fst.toNat) ?_ ?_
        · intro _ _
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨rfl, Nat.zero_le _⟩
        · intro _ ⟨acc2, sidx, ⟨⟩⟩ m2 ⟨hm2, hsidx⟩ _ih2
          simp only [Blocks.get]
          rw [hm2]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hs_lt : sidx.toNat < stored.toNat := by assumption
                have hwk2_s : sidx.toNat < wk2_64.length := by omega
                have hwk2_i : (sidx * 8#64).toNat / 8 < wk2_64.length := by
                  rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                sym =>
                  fsteps_nogrp
                  fcall! hAdd
                  ftactic =>
                    have hwk1_s : sidx.toNat < wk1.length := by omega
                    have hwk1_i : (sidx * 4#64).toNat / 4 < wk1.length := by
                      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]
                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                    have hs1_eq : (sidx + 1).toNat = sidx.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic => rw [hs1_eq]; omega
                      · ftactic => exact ⟨rfl, by rw [hs1_eq]; omega⟩
            · ftactic => rfl

end LeanQbe.T.Examples.Kissat.Proofs.Walk
