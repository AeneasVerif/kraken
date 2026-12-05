/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_sort_reducibles
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_set_watermark
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.InvHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.CallHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0HeadStep

/-!
# Modular Phase Proofs for `kissat_reduce` (`Proofs.Reduce.ReducePhases`)

Factors the `5` clean straight-line/loop tail phases of `kissat_reduce_body` so every declaration
in `Proofs.Reduce` stays well under `450` lines:
1. `red_epilogue_wp`: `kissat_set_watermark` (2, 3), `kissat_classify`, `return ret`.
2. `red_unflushed_wp`: `if (h->unflushed > 0)` backtrack + propagate + `unflushed = 0`.
3. `red_sort_drop_wp`: `if (rc > 0)` sort + `f64u_*` drop target + mark-garbage loop.
4. `red_sweep_tail_wp`: `if (force || do_compact || ...)` sweep loop else unmark reasons.
5. `red_compact_wp`: `if (ret == 1 && do_compact)` root-level `kissat_compact`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Reduce

/-! ## 1. Epilogue (`set_watermark` x2 + `classify` + `return ret`) -/

/-- Phase helper: `kissat_set_watermark(h, 2, conflicts)`, `kissat_set_watermark(h, 3, ticks)`,
`kissat_classify(h)`, `return ret`. -/
public theorem red_epilogue_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp r : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {force : Bool} {Q : Post [i64]} {X : XPost}
    (hSetWm : Γ.Has "kissat_set_watermark" wmSetSpec)
    (hCls : Γ.Has "kissat_classify" classifySpec)
    (hst : RedEndSt F0 F_cur hp h0 vs0 R force r h ext vs m)
    (hQ : ∀ r' h' ext' vs' m',
      ReduceCfgCompat h0 h' → ReduceInv F0 hp h' ext' vs' →
      (r' = 0#64 ∨ r' = 1#64 ∨ r' = 20#64) →
      h'.cur_vars.toNat ≤ h0.cur_vars.toNat → h'.fuel.toNat ≤ h0.fuel.toNat →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      (r' = 20#64 → F0.Unsat) → (r' = 1#64 → h'.cur_level.toNat ≤ h0.cur_level.toNat) →
      (force = true → ReduceForcePost F0 F_cur hp h0 h' ext' vs0 vs' r') →
      ((vs0.glue_used[23]?.getD 0#32).toNat ≤ h0.max_vars.toNat + 1 →
        (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
      (RedWorkMem hp h' ext' vs' ⋆ R) m' → Q (r', ()) m') :
    wp Γ Q X
      (Expr.let_ {
          sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 336, ()) } fun p_12 =>
        Expr.load i64 (Arg.var p_12.fst) fun ld =>
        Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_set_watermark"
          (Arg.var hp, Arg.imm 2, Arg.var ld, ()) fun _ =>
        Expr.let_ {
            sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 600, ()) } fun p_14 =>
        Expr.load i64 (Arg.var p_14.fst) fun ld =>
        Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_set_watermark"
          (Arg.var hp, Arg.imm 3, Arg.var ld, ()) fun _ =>
        Expr.call (as := [i64]) (bs := []) "kissat_classify"
          (Arg.var hp, ()) fun _ =>
        Expr.ret (Arg.var r, ())) m := by
  have hm := hst.mem
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hm
      refine red_call_set_watermark hSetWm (by decide) hst fun ext1 m1 hst1 => ?_
      have hm1 := hst1.mem
      sym =>
        fsteps_nogrp
        ftactic =>
          clear hm1
          refine red_call_set_watermark hSetWm (by decide) hst1 fun ext2 m2 hst2 => ?_
          refine red_call_classify hCls hst2 fun ext3 m3 hst3 => ?_
          exact hQ r h ext3 vs m3 hst3.compat hst3.inv hst3.ret_cases hst3.cur_vars_le
            hst3.fuel_le hst3.tmp_len_eq hst3.min_clr_len_eq hst3.unsat_of_20
            hst3.cur_level_of_1 hst3.force_post hst3.glue_used23_le hst3.mem

/-! ## 2. Unflushed Root Propagation (`if (h->unflushed > 0)`) -/

private abbrev RedBtInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (ext : List (BitVec 64)) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (hB, vsB) mB =>
    RedSt F0 F_cur hp h0 vs0 R hB ext vsB mB ∧ hB.cur_level = 0#64 ∧ hB.oom = h0.oom

/-- Phase helper: `if (h->unflushed > 0)` backtrack to level `0`, propagate, and update `ret`. -/
public theorem red_unflushed_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Js : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m) (hoom_eq : h.oom = h0.oom)
    (hJs : ∀ r h' ext' vs' m',
      RedSt F0 F_cur hp h0 vs0 R h' ext' vs' m' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (r = 1#64 → h'.unflushed = 0#64) →
      (r = 1#64 → h0.oom = 0#64 → h'.oom = 0#64) → Js (r, ()) m') :
    wp Γ Q X
      (Expr.let_ {
          sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 512, ()) } fun p_10 =>
        Expr.load i64 (Arg.var p_10.fst) fun ld =>
        Expr.let_ {
            sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64,
            args := (Arg.var ld, Arg.imm 0, ()) } fun p_11 =>
        Expr.jnz (Arg.var p_11.fst)
          (Expr.group
            (fun _Js_1 => Blocks.cons (fun (_ : Tup Val []) =>
              Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
                (Arg.var hp, ()) fun p_13 =>
              Expr.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
                  Expr.jump Js (Arg.var p.fst, ())) Blocks.nil) fun Js_a =>
              Expr.let_ {
                  sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64,
                  args := (Arg.var p_13.fst, Arg.imm 1, ()) } fun p_14 =>
              Expr.jnz (Arg.var p_14.fst) (Expr.jump Js_a.fst (Arg.imm 20, ()))
                (Expr.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
                    Expr.jump Js_a.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_b =>
                  Expr.let_ {
                      sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64,
                      args := (Arg.var p_13.fst, Arg.imm 0, ()) } fun p_15 =>
                  Expr.jnz (Arg.var p_15.fst) (Expr.jump Js_b.fst (Arg.imm 0, ()))
                    (Expr.let_ {
                        sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 512, ()) } fun p_u =>
                      Expr.store (Arg.imm (t := i64) 0) (Arg.var p_u.fst)
                        (Expr.jump Js_b.fst (Arg.imm 1, ()))))) Blocks.nil)
            (fun Js_1 =>
              Expr.let_ {
                  sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var hp, Arg.imm 160, ()) } fun p_12 =>
              Expr.load i64 (Arg.var p_12.fst) fun ld =>
              Expr.let_ {
                  sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64,
                  args := (Arg.var ld, Arg.imm 0, ()) } fun p_13 =>
              Expr.jnz (Arg.var p_13.fst)
                (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
                  (Arg.var hp, Arg.imm 0, ()) fun _ => Expr.jump Js_1.fst ())
                (Expr.jump Js_1.fst ())))
          (Expr.jump Js (Arg.imm 1, ()))) m := by
  have hm := hst.mem
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_state0 (RedBtInv F0 F_cur hp h0 ext vs0 R) ?_ ?_
        · rintro _ ⟨hB, vsB⟩ mB ⟨hstB, hcl0B, hoomB⟩
          rw [Blocks.get_here]
          refine red_call_propagate0 hProp hstB hcl0B
            fun pr hP extP vsP mP hstP _ _ _ h0P h1P => ?_
          refine wp_join_group Js
            (fun _ xs mA hA => by rcases xs with ⟨x, ⟨⟩⟩; exact hA) (fun _ hJa => ?_)
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hJs 20#64 hP extP vsP mP hstP
                  (Or.inr (Or.inr rfl)) (fun _ => h1P ‹_›) (fun h => by cases h)
                  (fun h => by cases h)
            · ftactic =>
                refine wp_join_group Js
                  (fun _ xs mB hB => by exact hJa xs mB hB)
                  (fun _ hJb => ?_)
                have hmP := hstP.mem
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hJs 0#64 hP extP vsP mP hstP (Or.inl rfl)
                        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
                  · ftactic =>
                      have hcfgU : hP.CfgEq (hP.set_unflushed 0#64) := by cases hP; rfl
                      exact hJs 1#64 (hP.set_unflushed 0#64) extP vsP _
                        (redSt_with_hdr hstP hcfgU (by cases hP; rfl) (by cases hP; rfl)
                          (by cases hP; rfl) (by cases hP; rfl) (by cases hP; rfl)
                          (by cases hP; rfl) (by cases hP; rfl) (by cases hP; rfl)
                          (by cases hP; rfl) (by cases hP; rfl) (by cases hP; rfl)
                          (by cases hP; rfl) (by cases hP; rfl) (by cases hP; rfl) (by
                            unfold RedWorkMem; rw [← ArrSet.congr_hdr hcfgU]; framecalc))
                        (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by cases hP; rfl)
                        (fun _ ho0 => by change hP.oom = 0#64; exact h0P ‹_› (hoomB.trans ho0))
        · intro _ hJbt
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact red_call_backtrack0 hBt hst fun hB vsB mB hstB hcl0B hoomB =>
                  hJbt ⟨hB, vsB⟩ mB ⟨hstB, hcl0B, hoomB.trans hoom_eq⟩
            · ftactic =>
                exact hJbt ⟨h, vs⟩ m ⟨hst, by bv_omega, hoom_eq⟩
    · ftactic =>
        exact hJs 1#64 h ext vs m hst (Or.inr (Or.inl rfl)) (fun h => by cases h)
          (fun _ => by bv_omega) (fun _ ho0 => hoom_eq.trans ho0)

/-! ## 3. Sort & Drop Reducibles (`if (rc > 0)`) -/

private abbrev RedDropLoopInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 hS : FullHdr) (ext : List (BitVec 64)) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (rc : BitVec 64) : (BitVec 64 × BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (_, i, hL, vsL) mL =>
    i.toNat ≤ rc.toNat ∧
    RedSt F0 F_cur hp h0 vs0 R hL ext vsL mL ∧
    ReasonsMarked hL vsL ∧ RedRefsOk hL vsL rc.toNat ∧
    hL.cur_level = hS.cur_level ∧ hL.oom = hS.oom ∧ hL.unflushed = hS.unflushed

public abbrev redDecrNumRedundantExpr {rs : List Ty} (hp : BitVec 64)
    (hdr : BitVec 32) (J : Cont []) : Expr Val Cont rs :=
  Expr.let_ {
      sig := [i32, i32], code := OpCode.and i32,
      args := (Arg.var hdr, Arg.imm 4194304, ()) } fun p_53 =>
  Expr.let_ {
      sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32,
      args := (Arg.var p_53.fst, Arg.imm 0, ()) } fun p_54 =>
  Expr.jnz (Arg.var p_54.fst)
    (Expr.let_ {
        sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var hp, Arg.imm 496, ()) } fun p_55 =>
      Expr.load i64 (Arg.var p_55.fst) fun ld_9 =>
      Expr.let_ {
          sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64,
          args := (Arg.var ld_9, Arg.imm 0, ()) } fun p_56 =>
      Expr.jnz (Arg.var p_56.fst)
        (Expr.let_ {
            sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 496, ()) } fun p_57 =>
          Expr.load i64 (Arg.var p_57.fst) fun ld_10 =>
          Expr.let_ {
              sig := [i64, i64], code := OpCode.sub i64,
              args := (Arg.var ld_10, Arg.imm 1, ()) } fun p_58 =>
          Expr.let_ {
              sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 496, ()) } fun p_59 =>
          Expr.store (Arg.var p_58.fst) (Arg.var p_59.fst) (Expr.jump J ()))
        (Expr.jump J ()))
    (Expr.jump J ())

private theorem red_decr_num_redundant_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {hdr : BitVec 32} {h : FullHdr} {R' : Mem 64 → Prop} {m : Mem 64}
    {J : Cont []} (hm : (Eq (h.At hp) ⋆ R') m)
    (hJ : ∀ (nr' : BitVec 64) m', (Eq ((h.set_num_redundant nr').At hp) ⋆ R') m' → J () m') :
    wp Γ Q X (redDecrNumRedundantExpr hp hdr J) m := by
  have hnr_id : h.set_num_redundant h.num_redundant = h := by cases h; rfl
  unfold redDecrNumRedundantExpr
  sym =>
    fsteps_nogrp
    · ftactic => exact hJ (h.num_redundant - 1#64) _ (by framecalc)
    · ftactic => exact hJ h.num_redundant m (by rwa [hnr_id])
    · ftactic => exact hJ h.num_redundant m (by rwa [hnr_id])

/-- Inner mark-garbage loop (`while (i < target && i < rc)`). -/
@[expose] public def redMarkGarbExpr (hp pArena pRedRefs rc target : BitVec 64)
    (J4 : Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js_5 => Blocks.cons (fun (p_33 : Tup Val [i64, i64]) =>
      Expr.let_ {
          sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64,
          args := (Arg.var p_33.snd.fst, Arg.var target, ()) } fun p_34 =>
      Expr.jnz (Arg.var p_34.fst)
        (Expr.let_ {
            sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64,
            args := (Arg.var p_33.snd.fst, Arg.var rc, ()) } fun p_35 =>
          Expr.jnz (Arg.var p_35.fst)
            (Expr.let_ {
                sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_33.snd.fst, Arg.imm 4, ()) } fun p_36 =>
              Expr.let_ {
                  sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pRedRefs, Arg.var p_36.fst, ()) } fun p_37 =>
              Expr.load i32 (Arg.var p_37.fst) fun ld_6 =>
              Expr.let_ {
                  sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var ld_6, ()) } fun p_38 =>
              Expr.let_ {
                  sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_38.fst, Arg.imm 4, ()) } fun p_39 =>
              Expr.let_ {
                  sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pArena, Arg.var p_39.fst, ()) } fun p_40 =>
              Expr.load i32 (Arg.var p_40.fst) fun ld_7 =>
              Expr.group
                (fun _Js => Blocks.cons (fun (p_mk : Tup Val [i64]) =>
                    Expr.let_ {
                        sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_33.snd.fst, Arg.imm 1, ()) } fun p =>
                    Expr.jump Js_5.fst (Arg.var p_mk.fst, Arg.var p.fst, ())) Blocks.nil)
                fun Js =>
              Expr.let_ {
                  sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld_7, Arg.imm 524288, ()) } fun p_41 =>
              Expr.let_ {
                  sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32,
                  args := (Arg.var p_41.fst, Arg.imm 0, ()) } fun p_42 =>
              Expr.jnz (Arg.var p_42.fst)
                (Expr.let_ {
                    sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_38.fst, Arg.imm 4, ()) } fun p_43 =>
                  Expr.let_ {
                      sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pArena, Arg.var p_43.fst, ()) } fun p_44 =>
                  Expr.let_ {
                      sig := [i32, i32], code := OpCode.or i32,
                      args := (Arg.var ld_7, Arg.imm 524288, ()) } fun p_45 =>
                  Expr.store (Arg.var p_45.fst) (Arg.var p_44.fst)
                    (Expr.let_ {
                        sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 472, ()) } fun p_46 =>
                      Expr.load i64 (Arg.var p_46.fst) fun ld_8 =>
                      Expr.let_ {
                          sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ld_8, Arg.imm 3, ()) } fun p_47 =>
                      Expr.let_ {
                          sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_38.fst, Arg.imm 2, ()) } fun p_48 =>
                      Expr.let_ {
                          sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_48.fst, Arg.imm 4, ()) } fun p_49 =>
                      Expr.let_ {
                          sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pArena, Arg.var p_49.fst, ()) } fun p_50 =>
                      Expr.load i32 (Arg.var p_50.fst) fun ld =>
                      Expr.let_ {
                          sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var ld, ()) } fun p_51 =>
                      Expr.let_ {
                          sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_47.fst, Arg.var p_51.fst, ()) } fun p_52 =>
                      Expr.let_ {
                          sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hp, Arg.imm 472, ()) } fun p =>
                      Expr.store (Arg.var p_52.fst) (Arg.var p.fst)
                        (Expr.group (fun _Js_nr => Blocks.cons (fun (_ : Tup Val []) =>
                            Expr.let_ {
                                sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p_33.fst, Arg.imm 1, ()) } fun p =>
                            Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                          fun Js_nr => redDecrNumRedundantExpr hp ld_7 Js_nr.fst)))
                (Expr.jump Js.fst (Arg.var p_33.fst, ())))
            (Expr.jump J4 (Arg.var p_33.fst, ())))
        (Expr.jump J4 (Arg.var p_33.fst, ()))) Blocks.nil)
    (fun Js_5 => Expr.jump Js_5.fst (Arg.imm 0, Arg.imm 0, ()))

private theorem red_mark_garb_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp pArena pRedRefs rc target : BitVec 64} {h0 hS : FullHdr}
    {ext : List (BitVec 64)} {vs0 vsS : ArrVals} {R : Mem 64 → Prop} {mS : Mem 64}
    {J4 : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hpAr : h0.arena = pArena) (hpRr : h0.red_refs = pRedRefs)
    (hrc_le : rc.toNat ≤ hS.red_cap.toNat)
    (hstS : RedSt F0 F_cur hp h0 vs0 R hS ext vsS mS)
    (hrmS : ReasonsMarked hS vsS) (hrrS : RedRefsOk hS vsS rc.toNat)
    (hJ4 : ∀ marked h4 vs4 m4,
      RedSt F0 F_cur hp h0 vs0 R h4 ext vs4 m4 → ReasonsMarked h4 vs4 →
      h4.cur_level = hS.cur_level → h4.oom = hS.oom → h4.unflushed = hS.unflushed →
      J4 (marked, ()) m4) :
    wp Γ Q X (redMarkGarbExpr hp pArena pRedRefs rc target J4) mS := by
  unfold redMarkGarbExpr
  have hred_cap := hstS.invW.lengths.red_cap_lt
  unfold dimacsBound at hred_cap
  refine wp_while_state (fun st : BitVec 64 × BitVec 64 × FullHdr × ArrVals => (st.1, st.2.1, ()))
    (fun st => rc.toNat - st.2.1.toNat)
    (RedDropLoopInv F0 F_cur hp h0 hS ext vs0 R rc) ?_ ?_
  · intro _ hLp
    exact hLp ⟨0#64, 0#64, hS, vsS⟩ mS ⟨Nat.zero_le _, hstS, hrmS, hrrS, rfl, rfl, rfl⟩
  · rintro _ ⟨mk, i, hL, vsL⟩ mL ⟨hi_le, hstL, hrmL, hrrL, hclL, hoomL, hufL⟩ hLp
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < rc.toNat := by bv_omega
          have hi_rr : i.toNat < vsL.red_refs.length := by
            have hrc_eq : hL.red_cap = hS.red_cap :=
              (congrArg FullHdrCfg.red_cap hstL.cfg_eq).trans
                (congrArg FullHdrCfg.red_cap hstS.cfg_eq).symm
            rw [hstL.invW.lengths.red_refs_len, hrc_eq]; omega
          have hi4 : (i * 4#64).toNat / 4 = i.toNat := by bv_omega
          have har_ptr : hL.arena = pArena :=
            (congrArg FullHdrCfg.arena hstL.cfg_eq).trans hpAr
          have hrr_ptr : hL.red_refs = pRedRefs :=
            (congrArg FullHdrCfg.red_refs hstL.cfg_eq).trans hpRr
          have hm_ext := reduceMem_extract_arena_red hstL.mem
          rw [har_ptr, hrr_ptr] at hm_ext
          obtain ⟨hcr_mem, hcr_nr⟩ := hrrL i.toNat hi_lt
          rw [List.getElem?_eq_getElem hi_rr, Option.getD_some] at hcr_mem hcr_nr
          let cr32 := vsL.red_refs[i.toNat]'hi_rr
          have hcr_wf := hstL.invW.core.arena.refs_wf cr32.toNat hcr_mem
          have har_cap := hstL.invW.lengths.arena_cap_lt
          unfold dimacsBound at har_cap
          have halL := hstL.invW.lengths.arena_len_le
          have haarL := hstL.invW.lengths.arena_len_arr
          have hcr_arr : cr32.toNat < vsL.arena.length := by omega
          have hcr64 : (cr32.setWidth 64).toNat = cr32.toNat := by
            rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
          have hcr4 : (cr32.setWidth 64 * 4#64).toNat / 4 = cr32.toNat := by bv_omega
          have hcur_eq : vsL.arena[cr32.toNat]'hcr_arr = arenaHdr vsL.arena cr32.toNat := by
            unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_arr, Option.getD_some]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (t := i64) (fun st : BitVec 64 × FullHdr × ArrVals => st.1)
                (fun st mJ =>
                  RedSt F0 F_cur hp h0 vs0 R st.2.1 ext st.2.2 mJ ∧
                  ReasonsMarked st.2.1 st.2.2 ∧ RedRefsOk st.2.1 st.2.2 rc.toNat ∧
                  st.2.1.cur_level = hS.cur_level ∧ st.2.1.oom = hS.oom ∧
                  st.2.1.unflushed = hS.unflushed) ?_ ?_
              · rintro _ ⟨mk', hJ, vsJ⟩ mJ ⟨hstJ, hrmJ, hrrJ, hclJ, hoomJ, hufJ⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hLp ⟨mk', i + 1#64, hJ, vsJ⟩ mJ
                      (by change rc.toNat - (i + 1#64).toNat < rc.toNat - i.toNat; bv_omega)
                      ⟨by bv_omega, hstJ, hrmJ, hrrJ, hclJ, hoomJ, hufJ⟩
              · intro _ hJif
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i pk hpk hpk_len _ mG' hmG
                      have hpk' : pk = vsL.arena.set cr32.toNat
                          (arenaHdr vsL.arena cr32.toNat ||| 0x00080000#32) := by
                        simpa only [hi4, cr32, hcur_eq] using hpk
                      have hpk2 :
                          (((vsL.red_refs[(i * 4#64).toNat / 4]'(by omega)).setWidth 64 + 2#64) *
                            4#64).toNat / 4 < pk.length := by
                        rw [hpk_len]; simp only [hi4]
                        have : ((cr32.setWidth 64 + 2#64) * 4#64).toNat / 4 = cr32.toNat + 2 := by
                          bv_omega
                        change ((cr32.setWidth 64 + 2#64) * 4#64).toNat / 4 < vsL.arena.length
                        rw [this]; omega
                      let ag' := hL.arena_garbage + 3#64 +
                        BitVec.setWidth 64 (pk[(((vsL.red_refs[(i * 4#64).toNat / 4]'(by
                          omega)).setWidth 64 + 2#64) * 4#64).toNat / 4]'hpk2)
                      have hcfgG : hL.CfgEq (hL.set_arena_garbage ag') := by cases hL; rfl
                      have hmG' : (Eq ((hL.set_arena_garbage ag').At hp) ⋆
                          array (t := i32) hL.arena (vsL.arena.set cr32.toNat
                            (arenaHdr vsL.arena cr32.toNat ||| 0x00080000#32)) ⋆
                          array (t := i32) hL.red_refs vsL.red_refs ⋆
                          (array64 (hp - 2304#64) ext ⋆
                            ArrSet hL (reduceArrays.filter (· ∉ [.arena, .red_refs])) vsL ⋆ R))
                          mG' := by
                        rw [← hpk', har_ptr, hrr_ptr]; framecalc
                      have hmG_ins := reduceMem_insert_arena_red hcfgG hmG'
                      have hvs_eq : ((vsL.set .arena (vsL.arena.set cr32.toNat
                          (arenaHdr vsL.arena cr32.toNat ||| 0x00080000#32))).set .red_refs
                          vsL.red_refs) = vsL.set .arena (vsL.arena.set cr32.toNat
                          (arenaHdr vsL.arena cr32.toNat ||| 0x00080000#32)) := by
                        ext a; cases a <;> rfl
                      rw [hvs_eq] at hmG_ins
                      obtain ⟨hstG, hrmG, hrrG⟩ :=
                        redSt_mark_garb hstL hrmL hrrL hcr_mem hcr_nr ag' hmG_ins
                      let hG := hL.set_arena_garbage ag'
                      let vsG := vsL.set .arena (vsL.arena.set cr32.toNat
                        (arenaHdr vsL.arena cr32.toNat ||| 0x00080000#32))
                      have hmG_wrap : (Eq (hG.At hp) ⋆ (array (t := i32) pArena pk ⋆
                          array (t := i32) pRedRefs vsL.red_refs ⋆
                          array64 (hp - 2304#64) ext ⋆
                          ArrSet hG (reduceArrays.filter (· ∉ [.arena, .red_refs])) vsL ⋆ R))
                          mG' := by
                        rw [← har_ptr, ← hrr_ptr, ArrSet.congr_hdr hcfgG] at hmG
                        framecalc
                      refine wp_join_state0 (fun st : FullHdr × ArrVals => fun mN =>
                        RedSt F0 F_cur hp h0 vs0 R st.1 ext st.2 mN ∧
                        ReasonsMarked st.1 st.2 ∧ RedRefsOk st.1 st.2 rc.toNat ∧
                        st.1.cur_level = hS.cur_level ∧ st.1.oom = hS.oom ∧
                        st.1.unflushed = hS.unflushed) ?_ ?_
                      · rintro _ ⟨hN, vsN⟩ mN ⟨hstN, hrmN, hrrN, hclN, hoomN, hufN⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hJif ⟨mk + 1#64, hN, vsN⟩ mN ⟨hstN, hrmN, hrrN, hclN, hoomN, hufN⟩
                      · intro _ hJnr
                        refine red_decr_num_redundant_wp hmG_wrap fun nr' mN' hmN' => ?_
                        let hN := hG.set_num_redundant nr'
                        have hcfgN : hG.CfgEq hN := by cases hL; rfl
                        have hmN_ins : (RedWorkMem hp hN ext vsG ⋆ R) mN' := by
                          have harG : hG.arena = pArena := har_ptr
                          have hrrG : hG.red_refs = pRedRefs := hrr_ptr
                          have hmN'' : (Eq (hN.At hp) ⋆ array (t := i32) hG.arena
                              (vsL.arena.set cr32.toNat
                                (arenaHdr vsL.arena cr32.toNat ||| 0x00080000#32)) ⋆
                              array (t := i32) hG.red_refs vsL.red_refs ⋆
                              (array64 (hp - 2304#64) ext ⋆
                                ArrSet hG (reduceArrays.filter (· ∉ [.arena, .red_refs]))
                                  vsL ⋆ R)) mN' := by
                            rw [harG, hrrG, ← hpk']
                            framecalc
                          have hmN1 := reduceMem_insert_arena_red hcfgN hmN''
                          rw [hvs_eq] at hmN1
                          exact hmN1
                        have hstN := redSt_with_hdr hstG hcfgN (by cases hL; rfl)
                          (by cases hL; rfl) (by cases hL; rfl) (by cases hL; rfl)
                          (by cases hL; rfl) (by cases hL; rfl) (by cases hL; rfl)
                          (by cases hL; rfl) (by cases hL; rfl) (by cases hL; rfl)
                          (by cases hL; rfl) (by cases hL; rfl) (by cases hL; rfl)
                          (by cases hL; rfl) hmN_ins
                        exact hJnr ⟨hN, vsG⟩ mN'
                          ⟨hstN, (fun idx hidx => hrmG idx hidx), (fun j hj => hrrG j hj),
                           (by cases hL; exact hclL), (by cases hL; exact hoomL),
                           (by cases hL; exact hufL)⟩
                  · ftactic =>
                      exact hJif ⟨mk, hL, vsL⟩ mL ⟨hstL, hrmL, hrrL, hclL, hoomL, hufL⟩
      · ftactic =>
          exact hJ4 mk hL vsL mL hstL hrmL hclL hoomL hufL
      · ftactic =>
          exact hJ4 mk hL vsL mL hstL hrmL hclL hoomL hufL

/-- Phase AST for `if (rc > 0) { kissat_sort_reducibles; f64u target; mark garbage; }`. -/
@[expose] public def redSortDropExpr (hp pArena pRedRefs : BitVec 64)
    (J4 : Cont [i64]) (rc : BitVec 64) :
    Expr Val Cont [i64] :=
  Expr.let_ {
      sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64,
      args := (Arg.var rc, Arg.imm 0, ()) } fun p_22 =>
  Expr.jnz (Arg.var p_22.fst)
    (Expr.call (as := [i64, i64]) (bs := []) "kissat_sort_reducibles"
      (Arg.var hp, Arg.var rc, ()) fun _ =>
    Expr.group
      (fun _Js_3 => Blocks.cons (fun (p_24 : Tup Val [i64]) =>
          Expr.call (as := [i64]) (bs := [i64]) "f64u_log10_u64"
            (Arg.var p_24.fst, ()) fun p_25 =>
          Expr.group
            (fun _Js_4 => Blocks.cons (fun (p_26 : Tup Val [i64]) =>
                Expr.call (as := [i64, i64]) (bs := [i64]) "f64u_div"
                  (Arg.imm 4630826316843712512, Arg.var p_26.fst, ()) fun p_27 =>
                Expr.call (as := [i64, i64]) (bs := [i64]) "f64u_sub"
                  (Arg.imm 4636033603912859648, Arg.var p_27.fst, ()) fun p_28 =>
                Expr.call (as := [i64, i64]) (bs := [i64]) "f64u_div"
                  (Arg.var p_28.fst, Arg.imm 4636737291354636288, ()) fun p_29 =>
                Expr.call (as := [i64]) (bs := [i64]) "f64u_from_u64"
                  (Arg.var rc, ()) fun p_30 =>
                Expr.call (as := [i64, i64]) (bs := [i64]) "f64u_mul"
                  (Arg.var p_30.fst, Arg.var p_29.fst, ()) fun p_31 =>
                Expr.call (as := [i64]) (bs := [i64]) "f64u_to_u64"
                  (Arg.var p_31.fst, ()) fun p_32 =>
                redMarkGarbExpr hp pArena pRedRefs rc p_32.fst J4) Blocks.nil)
            fun Js_4 =>
            Expr.let_ {
                sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64,
                args := (Arg.var p_25.fst, Arg.imm 4607182418800017408, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.jump Js_4.fst (Arg.imm 4607182418800017408, ()))
              (Expr.jump Js_4.fst (Arg.var p_25.fst, ()))) Blocks.nil)
      fun Js_3 =>
      Expr.let_ {
          sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 688, ()) } fun p_24 =>
      Expr.load i64 (Arg.var p_24.fst) fun ld =>
      Expr.let_ {
          sig := [i64], code := OpCode.not i64,
          args := (Arg.imm 0, ()) } fun p_25 =>
      Expr.let_ {
          sig := [i64, i64], code := OpCode.sub i64,
          args := (Arg.var p_25.fst, Arg.imm 9, ()) } fun p_26 =>
      Expr.let_ {
          sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64,
          args := (Arg.var ld, Arg.var p_26.fst, ()) } fun p_27 =>
      Expr.jnz (Arg.var p_27.fst)
        (Expr.let_ {
            sig := [i64], code := OpCode.not i64,
            args := (Arg.imm 0, ()) } fun p =>
          Expr.jump Js_3.fst (Arg.var p.fst, ()))
        (Expr.let_ {
            sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 688, ()) } fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ {
              sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var ld, Arg.imm 9, ()) } fun p =>
          Expr.jump Js_3.fst (Arg.var p.fst, ())))
    (Expr.jump J4 (Arg.imm 0, ()))

/-- Phase helper: `if (rc > 0)` sort reducibles, compute drop target, mark garbage. -/
public theorem red_sort_drop_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp pArena pRedRefs rc : BitVec 64} {h0 h3 : FullHdr}
    {ext : List (BitVec 64)} {vs0 vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {J4 : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hSort : Γ.Has "kissat_sort_reducibles" sortReduciblesSpec)
    (hLog10 : Γ.Has "f64u_log10_u64" pure1Spec)
    (hDiv : Γ.Has "f64u_div" pure2Spec)
    (hSub : Γ.Has "f64u_sub" pure2Spec)
    (hFromU : Γ.Has "f64u_from_u64" pure1Spec)
    (hMul : Γ.Has "f64u_mul" pure2Spec)
    (hToU : Γ.Has "f64u_to_u64" pure1Spec)
    (hpAr : h0.arena = pArena) (hpRr : h0.red_refs = pRedRefs)
    (hrc_le : rc.toNat ≤ h3.red_cap.toNat)
    (hst3 : RedSt F0 F_cur hp h0 vs0 R h3 ext vs3 m3)
    (hrm3 : ReasonsMarked h3 vs3) (hrr3 : RedRefsOk h3 vs3 rc.toNat)
    (hJ4 : ∀ marked h4 vs4 m4,
      RedSt F0 F_cur hp h0 vs0 R h4 ext vs4 m4 → ReasonsMarked h4 vs4 →
      h4.cur_level = h3.cur_level → h4.oom = h3.oom → h4.unflushed = h3.unflushed →
      J4 (marked, ()) m4) :
    wp Γ Q X (redSortDropExpr hp pArena pRedRefs J4 rc) m3 := by
  unfold redSortDropExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine red_call_sort_reducibles hSort hst3 hrm3 hrc_le hrr3
          fun vsS mS hstS hrmS hrrS => ?_
        refine wp_join_state_pure (fun x : BitVec 64 => (x, ())) (fun _ => True) ?_ ?_
        · intro _ _ _
          rw [Blocks.get_here]
          refine wp_call_of_spec _ _ (hLog10 _ _ _ _ fun lg => ?_)
          refine wp_join_state_pure (fun x : BitVec 64 => (x, ())) (fun _ => True) ?_ ?_
          · intro _ _ _
            rw [Blocks.get_here]
            refine wp_call_of_spec _ _ (hDiv _ _ _ _ fun _ => ?_)
            refine wp_call_of_spec _ _ (hSub _ _ _ _ fun _ => ?_)
            refine wp_call_of_spec _ _ (hDiv _ _ _ _ fun _ => ?_)
            refine wp_call_of_spec _ _ (hFromU _ _ _ _ fun _ => ?_)
            refine wp_call_of_spec _ _ (hMul _ _ _ _ fun _ => ?_)
            refine wp_call_of_spec _ _ (hToU _ _ _ _ fun target => ?_)
            exact red_mark_garb_wp hpAr hpRr hrc_le hstS hrmS hrrS hJ4
          · intro _ _
            sym =>
              fsteps_nogrp
              · ftactic => trivial
              · ftactic => trivial
        · intro _ _
          have hmS := hstS.mem
          sym =>
            fsteps_nogrp
            · ftactic => trivial
            · ftactic => trivial
    · ftactic =>
        exact hJ4 0#64 h3 vs3 m3 hst3 hrm3 rfl rfl rfl

/-! ## 4. Sweep Loop or Unmark Reasons (`if (force || do_compact || ...)`) -/

private abbrev RedSweepInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (FullHdr × List (BitVec 64) × ArrVals) → Mem 64 → Prop :=
  fun (hL, extL, vsL) mL =>
    RedSt F0 F_cur hp h0 vs0 R hL extL vsL mL ∧
    (h0.oom = 0#64 → hL.oom = 0#64) ∧
    (0 < hL.cur_level.toNat → ReasonsMarked hL vsL)

/-- Phase AST for `if (force || do_compact || marked > 0) { sweep loop } else { unmark }`. -/
@[expose] public def redSweepTailExpr (hp : BitVec 64)
    (Js_ret : Cont [i64]) (force do_compact : Bool)
    (marked r_unfl : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group
    (fun _Js_4 => Blocks.cons (fun (_ : Tup Val []) =>
      Expr.group
        (fun _Js_u => Blocks.cons (fun (p_u : Tup Val [.bool]) =>
          Expr.group (fun _Js_x => Blocks.cons (fun (p : Tup Val [i64]) =>
              Expr.jump Js_ret (Arg.var p.fst, ())) Blocks.nil)
            fun Js_ex =>
            Expr.group
              (fun Js_5 => Blocks.cons (fun (_ : Tup Val []) =>
                Expr.jnz (Arg.imm true)
                  (Expr.call (as := [i64, .bool]) (bs := [i64]) "kissat_sparse_collect_reduce"
                    (Arg.var hp, Arg.var p_u.fst, ()) fun p_25 =>
                    Expr.let_ {
                        sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64,
                        args := (Arg.var p_25.fst, Arg.imm 2, ()) } fun p_26 =>
                    Expr.jnz (Arg.var p_26.fst) (Expr.jump Js_ex.fst (Arg.imm 20, ()))
                      (Expr.let_ {
                          sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64,
                          args := (Arg.var p_25.fst, Arg.imm 3, ()) } fun p_27 =>
                        Expr.jnz (Arg.var p_27.fst) (Expr.jump Js_ex.fst (Arg.imm 0, ()))
                          (Expr.let_ {
                              sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64,
                              args := (Arg.var p_25.fst, Arg.imm 0, ()) } fun p_28 =>
                            Expr.jnz (Arg.var p_28.fst) (Expr.jump Js_ex.fst (Arg.var r_unfl, ()))
                              (Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
                                (Arg.var hp, ()) fun p_29 =>
                                Expr.let_ {
                                    sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64,
                                    args := (Arg.var p_29.fst, Arg.imm 1, ()) } fun p_30 =>
                                Expr.jnz (Arg.var p_30.fst) (Expr.jump Js_ex.fst (Arg.imm 20, ()))
                                  (Expr.let_ {
                                      sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64,
                                      args := (Arg.var p_29.fst, Arg.imm 0, ()) } fun p_31 =>
                                    Expr.jnz (Arg.var p_31.fst)
                                      (Expr.jump Js_ex.fst (Arg.imm 0, ()))
                                      (Expr.let_ {
                                          sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var hp, Arg.imm 512, ()) } fun p_u =>
                                        Expr.store (Arg.imm (t := i64) 0) (Arg.var p_u.fst)
                                          (Expr.jump Js_5.fst ())))))))
                  (Expr.jump Js_ex.fst (Arg.var r_unfl, ()))) Blocks.nil)
              (fun Js_5 => Expr.jump Js_5.fst ())) Blocks.nil)
        fun Js_u =>
        Expr.jnz (Arg.var force) (Expr.jump Js_u.fst (Arg.imm false, ()))
          (Expr.jnz (Arg.var do_compact) (Expr.jump Js_u.fst (Arg.imm false, ()))
            (Expr.jump Js_u.fst (Arg.imm true, ())))) Blocks.nil)
    (fun Js_4 =>
      Expr.jnz (Arg.var force) (Expr.jump Js_4.fst ())
        (Expr.jnz (Arg.var do_compact) (Expr.jump Js_4.fst ())
          (Expr.let_ {
              sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64,
              args := (Arg.var marked, Arg.imm 0, ()) } fun p_m =>
            Expr.jnz (Arg.var p_m.fst) (Expr.jump Js_4.fst ())
              (Expr.call (as := [i64, .bool]) (bs := []) "kissat_mark_reason_clauses"
                (Arg.var hp, Arg.imm false, ()) fun _ =>
                Expr.jump Js_ret (Arg.var r_unfl, ())))))

/-- Phase helper: conditional sparse-collect sweep loop or unmark-reasons fallback. -/
public theorem red_sweep_tail_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp marked r_unfl : BitVec 64} {h0 h4 : FullHdr} {ext4 : List (BitVec 64)} {vs0 vs4 : ArrVals}
    {R : Mem 64 → Prop} {m4 : Mem 64} {force do_compact : Bool}
    {Js_ret : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hSweep : Γ.Has "kissat_sparse_collect_reduce" sparseCollectReduceSpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hMark : Γ.Has "kissat_mark_reason_clauses" markReasonsSpec)
    (hr_u : r_unfl = 1#64) (hst4 : RedSt F0 F_cur hp h0 vs0 R h4 ext4 vs4 m4)
    (hrm4 : ReasonsMarked h4 vs4) (hoom4 : h0.oom = 0#64 → h4.oom = 0#64)
    (hRet : ∀ r h5 ext5 vs5 m5,
      RedSt F0 F_cur hp h0 vs0 R h5 ext5 vs5 m5 →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (r = 1#64 → h0.oom = 0#64 → h5.oom = 0#64) → Js_ret (r, ()) m5) :
    wp Γ Q X (redSweepTailExpr hp Js_ret force do_compact marked r_unfl) m4 := by
  unfold redSweepTailExpr
  refine wp_join0 (fun mJ => mJ = m4) ?_ ?_
  · intro _ mJ hmJ; rcases hmJ with rfl
    rw [Blocks.get_here]
    refine wp_join_state_pure (fun b : Bool => (b, ())) (fun _ => True) ?_ ?_
    · intro _ _ _
      rw [Blocks.get_here]
      refine wp_join_group Js_ret
        (fun _ xs mE hE => by rcases xs with ⟨x, ⟨⟩⟩; exact hE) (fun _ _ => ?_)
      refine wp_while_state0
        (fun st => (if st.1.cur_level == 0#64 then 0 else 1) * (2 * h0.cur_vars.toNat + 1) +
          (2 * h0.cur_vars.toNat - assignedLitCount (2 * h0.cur_vars.toNat) st.2.2.values))
        (RedSweepInv F0 F_cur hp h0 vs0 R) ?_ ?_
      · intro _ hLsw
        exact hLsw ⟨h4, ext4, vs4⟩ mJ ⟨hst4, hoom4, fun _ => hrm4⟩
      · rintro _ ⟨hL, extL, vsL⟩ mL ⟨hstL, hoomL, hrmL⟩ hLsw
        rw [Blocks.get_here]
        refine wp_jnz_true rfl ?_
        refine red_call_sparse_collect_reduce hSweep hstL hrmL
          fun sr hA vsA mA hstA hdomA hoomA hvpA hsr1 hsr2 => ?_
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hRet 20#64 hA extL vsA mA hstA
                (Or.inr (Or.inr rfl)) (fun _ => hsr2 ‹_›) (fun h => by cases h)
          · ftactic =>
              exact hRet 0#64 hA extL vsA mA hstA (Or.inl rfl)
                (fun h => by cases h) (fun h => by cases h)
          · ftactic =>
              exact hRet r_unfl hA extL vsA mA hstA
                (Or.inr (Or.inl hr_u)) (fun h => by rw [hr_u] at h; cases h)
                (fun _ _ => hoomA (Or.inl ‹_›))
          · ftactic =>
              have hsr_eq1 : sr = 1#64 := by
                rcases hdomA with rfl | rfl | rfl | rfl <;> first | rfl | contradiction
              obtain ⟨hcl0A, l_u, hl_u_lt, hv_u1, hv_u0⟩ := hsr1 hsr_eq1
              have hoomA0 : hA.oom = 0#64 := hoomA (Or.inr hsr_eq1)
              refine red_call_propagate0 hProp hstA hcl0A
                fun pr hB extB vsB mB hstB hcl0B hvpB _ h0B h1B => ?_
              have hmB := hstB.mem
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hRet 20#64 hB extB vsB mB hstB
                      (Or.inr (Or.inr rfl)) (fun _ => h1B ‹_›) (fun h => by cases h)
                · ftactic =>
                    exact hRet 0#64 hB extB vsB mB hstB (Or.inl rfl)
                      (fun h => by cases h) (fun h => by cases h)
                · ftactic =>
                    have hcntB_le := assignedLitCount_le (2 * h0.cur_vars.toNat) vsB.values
                    have hcfgU : hB.CfgEq (hB.set_unflushed 0#64) := by cases hB; rfl
                    refine hLsw ⟨hB.set_unflushed 0#64, extB, vsB⟩ _
                      (by
                        have hclU : (hB.set_unflushed 0#64).cur_level = 0#64 := hcl0B
                        by_cases hclL0 : hL.cur_level = 0#64
                        · have hvpA' : ∀ l < 2 * h0.cur_vars.toNat, vsL.values[l]?.getD 0#8 ≠ 0#8 →
                              vsA.values[l]? = vsL.values[l]? := by
                            simpa [hstL.cur_vars_eq] using hvpA hclL0
                          have hvpB' : ∀ l < 2 * h0.cur_vars.toNat, vsA.values[l]?.getD 0#8 ≠ 0#8 →
                              vsB.values[l]? = vsA.values[l]? := by
                            simpa [hstA.cur_vars_eq] using hvpB
                          have hl_u_lt0 : l_u < 2 * h0.cur_vars.toNat := by
                            simpa [hstA.cur_vars_eq] using hl_u_lt
                          have hlt_A := assignedLitCount_lt hvpA' hl_u_lt0 (hv_u0 hclL0)
                            (by rw [hv_u1]; decide)
                          have hle_B := assignedLitCount_mono hvpB'
                          simp only [hclL0, hclU, beq_self_eq_true, ↓reduceIte,
                            Nat.zero_mul, Nat.zero_add]
                          change 2 * h0.cur_vars.toNat - assignedLitCount (2 * h0.cur_vars.toNat)
                              vsB.values <
                            2 * h0.cur_vars.toNat - assignedLitCount (2 * h0.cur_vars.toNat)
                              vsL.values
                          omega
                        · have hneL : (hL.cur_level == 0#64) = false := beq_false_of_ne hclL0
                          simp only [hclU, beq_self_eq_true, ↓reduceIte, Nat.zero_mul,
                            Nat.zero_add, hneL, Bool.false_eq_true, Nat.one_mul]
                          change 2 * h0.cur_vars.toNat - assignedLitCount (2 * h0.cur_vars.toNat)
                              vsB.values <
                            2 * h0.cur_vars.toNat + 1 +
                              (2 * h0.cur_vars.toNat - assignedLitCount (2 * h0.cur_vars.toNat)
                                vsL.values)
                          omega)
                      ⟨redSt_with_hdr hstB hcfgU (by cases hB; rfl) (by cases hB; rfl)
                        (by cases hB; rfl) (by cases hB; rfl) (by cases hB; rfl)
                        (by cases hB; rfl) (by cases hB; rfl) (by cases hB; rfl)
                        (by cases hB; rfl) (by cases hB; rfl) (by cases hB; rfl)
                        (by cases hB; rfl) (by cases hB; rfl) (by cases hB; rfl) (by
                          unfold RedWorkMem; rw [← ArrSet.congr_hdr hcfgU]; framecalc),
                       fun _ => by change hB.oom = 0#64; exact h0B ‹_› hoomA0,
                       fun hpos => by
                         change 0 < hB.cur_level.toNat at hpos; rw [hcl0B] at hpos; simp at hpos⟩
    · intro _ _
      sym =>
        fsteps_nogrp
        · ftactic => trivial
        · ftactic => trivial
        · ftactic => trivial
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic => rfl
      · ftactic => rfl
      · ftactic => rfl
      · ftactic =>
          refine red_call_mark_reasons hMark hst4 fun vs5 m5 hst5 _ => ?_
          exact hRet r_unfl h4 ext4 vs5 m5 hst5 (Or.inr (Or.inl hr_u))
            (fun h => by rw [hr_u] at h; cases h) (fun _ => hoom4)

/-! ## 5. Optional Root-Level Compaction (`if (ret == 1 && do_compact)`) -/

/-- Phase AST for `if (ret == 1 && do_compact) { cr = kissat_compact(h); ... }`. -/
@[expose] public def redCompactExpr (hp : BitVec 64)
    (Js_exit : Cont [i64, Ty.bool]) (do_compact : Bool)
    (r_u : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (fun _Js_5 => Blocks.cons (fun (p : Tup Val [i64]) =>
      Expr.jump Js_exit (Arg.var p.fst, Arg.var do_compact, ())) Blocks.nil)
    fun Js =>
    Expr.let_ {
        sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64,
        args := (Arg.var r_u, Arg.imm 1, ()) } fun p_24 =>
    Expr.jnz (Arg.var p_24.fst)
      (Expr.jnz (Arg.var do_compact)
        (Expr.call (as := [i64]) (bs := [i64]) "kissat_compact" (Arg.var hp, ()) fun p =>
        Expr.group (fun _Js_5 => Blocks.cons (fun (p : Tup Val [i64]) =>
            Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_in =>
        Expr.let_ {
            sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64,
            args := (Arg.var p.fst, Arg.imm 20, ()) } fun p_25 =>
        Expr.jnz (Arg.var p_25.fst)
          (Expr.jump Js_in.fst (Arg.imm 20, ()))
          (Expr.group (fun _Js_5 => Blocks.cons (fun (p : Tup Val [i64]) =>
              Expr.jump Js_in.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_in2 =>
          Expr.let_ {
              sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64,
              args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_26 =>
          Expr.jnz (Arg.var p_26.fst)
            (Expr.jump Js_in2.fst (Arg.imm 0, ()))
            (Expr.jump Js_in2.fst (Arg.var r_u, ()))))
        (Expr.jump Js.fst (Arg.var r_u, ())))
      (Expr.jump Js.fst (Arg.var r_u, ()))

/-- Phase helper: optional root-level `kissat_compact` producing `RedEndSt`. -/
public theorem red_compact_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp r_u : BitVec 64} {h0 h5 : FullHdr} {ext5 : List (BitVec 64)} {vs0 vs5 : ArrVals}
    {R0 R : Mem 64 → Prop} {m5 : Mem 64} {force do_compact : Bool}
    {Js_exit : Cont [i64, Ty.bool]} {Q : Post [i64]} {X : XPost}
    (hCmp : Γ.Has "kissat_compact" compactSpec)
    (hbva0 : h0.bva_cap.toNat = h0.max_vars.toNat - h0.d.mv.toNat)
    (h_nf : do_compact = true → force = false)
    (hf0 : force = false → h0.delayed_cap.toNat < dimacsBound)
    (hR : R = if force then R0 else swpSchedRegion h0 ⋆ R0)
    (hst5 : RedSt F0 F_cur hp h0 vs0 R h5 ext5 vs5 m5)
    (hr5 : r_u = 0#64 ∨ r_u = 1#64 ∨ r_u = 20#64)
    (huns5 : r_u = 20#64 → F0.Unsat)
    (hoom5 : r_u = 1#64 → h0.oom = 0#64 → h5.oom = 0#64)
    (hExit : ∀ r h' ext' vs' m',
      RedEndSt F0 F_cur hp h0 vs0 R force r h' ext' vs' m' →
      Js_exit (r, do_compact, ()) m') :
    wp Γ Q X (redCompactExpr hp Js_exit do_compact r_u) m5 := by
  unfold redCompactExpr
  refine wp_join_group (fun xs mJ => Js_exit (xs.fst, do_compact, ()) mJ)
    (fun _ xs mJ hJ => by rcases xs with ⟨x, ⟨⟩⟩; exact hJ) (fun _ hJs => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hru1 : r_u = 1#64 := by assumption
        have hdc : do_compact = true := by assumption
        have hff : force = false := h_nf hdc
        have hdel0 := hf0 hff
        have hR0 : R = (swpSchedRegion h0 ⋆ R0) := by
          simpa [hff, Bool.false_eq_true, ↓reduceIte] using hR
        refine red_call_compact hCmp hbva0 hff hdel0 hR0 hst5
          fun cr h6 ext6 vs6 m6 hend => ?_
        refine wp_join_group (fun xs mJ => Js_exit (xs.fst, do_compact, ()) mJ)
          (fun _ xs mJ hJ => by rcases xs with ⟨x, ⟨⟩⟩; exact hJs (x, ()) mJ hJ)
          (fun _ hJin => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcr20 : cr = 20#64 := by assumption
              simp only [hcr20, ↓reduceIte] at hend
              exact hExit _ _ _ _ _ hend
          · ftactic =>
              have hcr_ne20 : cr ≠ 20#64 := by assumption
              refine wp_join_group (fun xs mJ => Js_exit (xs.fst, do_compact, ()) mJ)
                (fun _ xs mJ hJ => by rcases xs with ⟨x, ⟨⟩⟩; exact hJin (x, ()) mJ hJ)
                (fun _ _ => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hcr_ne1 : cr ≠ 1#64 := by assumption
                    simp only [hcr_ne20, hcr_ne1, ↓reduceIte] at hend
                    exact hExit _ _ _ _ _ hend
                · ftactic =>
                    have hcr1 : cr = 1#64 := by assumption
                    simp only [hcr1, not_true_eq_false, ↓reduceIte] at hend
                    rw [hru1]
                    exact hExit _ _ _ _ _ hend
    · ftactic =>
        exact hExit _ _ _ _ _ (redEndSt_of_redSt hbva0 hst5 hr5 huns5 hoom5)
    · ftactic =>
        exact hExit _ _ _ _ _ (redEndSt_of_redSt hbva0 hst5 hr5 huns5 hoom5)

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
