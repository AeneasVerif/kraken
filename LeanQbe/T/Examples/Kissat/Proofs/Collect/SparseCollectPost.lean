/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPhases
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Post-Sweep Exit Combinators & Proofs (`Proofs.Collect.SparseCollectPost`)

Compact AST shorthands, post-sweep exit invariants, `postMoveJoin_wp`, and `postSweep_wp`
extracted from `kissat_sparse_collect_impl` to keep every module `<= 1,500` lines.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private def PostJoinTailBox (hp : BitVec 64) (hS : FullHdr) (vsM : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hS.At hp) ⋆
    ArrSet hS (sparseCollectArrs.filter (· ∉ ([.last_learned] : List ArrayFieldTag))) vsM ⋆ R

private theorem postJoinTailBox_eq (hp : BitVec 64) (hS : FullHdr) (vsM : ArrVals)
    (R : Mem 64 → Prop) :
    PostJoinTailBox hp hS vsM R =
      (Eq (hS.At hp) ⋆
        ArrSet hS (sparseCollectArrs.filter (· ∉ ([.last_learned] : List ArrayFieldTag)))
          vsM ⋆ R) := rfl

private def PostClrTailBox (hp : BitVec 64) (hC1 : FullHdr) (vsC : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hC1.At hp) ⋆
    ArrSet hC1 (sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag))) vsC ⋆ R

private theorem postClrTailBox_eq (hp : BitVec 64) (hC1 : FullHdr) (vsC : ArrVals)
    (R : Mem 64 → Prop) :
    PostClrTailBox hp hC1 vsC R =
      (Eq (hC1.At hp) ⋆
        ArrSet hC1 (sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag)))
          vsC ⋆ R) := rfl

/-! ## 0. Compact QBE AST Shorthands -/

public noncomputable abbrev qAdd (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) } k
public noncomputable abbrev qMul (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) } k
public noncomputable abbrev qAdd32 (a b : Arg Val i32)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32, args := (a, b, ()) } k
public noncomputable abbrev qAnd32 (a b : Arg Val i32)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (a, b, ()) } k
public noncomputable abbrev qOr32 (a b : Arg Val i32)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (a, b, ()) } k
public noncomputable abbrev qNot32 (a : Arg Val i32)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32], code := OpCode.not i32, args := (a, ()) } k
public noncomputable abbrev qLshr1 (a : Val i32)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var a, Arg.imm 1, ()) } k
public noncomputable abbrev qCmp (c : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp c i64 Ty.bool rfl, args := (a, b, ()) } k
public noncomputable abbrev qCmp32 (c : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp c i32 Ty.bool rfl, args := (a, b, ()) } k
public noncomputable abbrev qZext (a : Val i32)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var a, ()) } k
public noncomputable abbrev qTrunc (a : Val i64)
    (k : Tup Val [i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var a, ()) } k
public noncomputable abbrev qIdx (ar off : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  qMul off (Arg.imm 4) fun p => qAdd ar (Arg.var p.fst) k

/-! ## 1. Post-Sweep Invariants & ASTs -/

private theorem set_oom_cfg_eq (h : FullHdr) (x : BitVec 64) : (h.set_oom x).cfg = h.cfg := by
  cases h; rfl

public theorem cfgEq_fields {h1 h2 : FullHdr} (hc : h1.CfgEq h2) :
    h1.arena_cap = h2.arena_cap ∧ h1.arena = h2.arena ∧ h1.scratch_cap = h2.scratch_cap := by
  simp only [FullHdr.CfgEq] at hc
  have h1c : h1.cfg.arena_cap = h1.arena_cap := by cases h1; rfl
  have h2c : h2.cfg.arena_cap = h2.arena_cap := by cases h2; rfl
  have h1a : h1.cfg.arena = h1.arena := by cases h1; rfl
  have h2a : h2.cfg.arena = h2.arena := by cases h2; rfl
  have h1s : h1.cfg.scratch_cap = h1.scratch_cap := by cases h1; rfl
  have h2s : h2.cfg.scratch_cap = h2.scratch_cap := by cases h2; rfl
  exact ⟨h1c ▸ h2c ▸ (congrArg FullHdrCfg.arena_cap hc).symm,
    h1a ▸ h2a ▸ (congrArg FullHdrCfg.arena hc).symm,
    h1s ▸ h2s ▸ (congrArg FullHdrCfg.scratch_cap hc).symm⟩

private theorem sweepHdrRel_of_set_oom {h0 hE : FullHdr} {vs0 vsE : ArrVals}
    (hom : hE.oom = h0.oom) (h : SweepHdrRel h0 (hE.set_oom h0.oom) vs0 vsE) :
    SweepHdrRel h0 hE vs0 vsE := by
  have heq : hE.set_oom h0.oom = hE := by rw [← hom]; cases hE; rfl
  exact heq ▸ h

public abbrev SweepExitInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 hPre : FullHdr) (vs0 vsPre : ArrVals) (R : Mem 64 → Prop) (start : Nat)
    (dst first_red _irred _redd : BitVec 64) (pre_garb : Nat)
    (use_first_red at_root has_iar unsat new_unit : Bool) (mE : Mem 64) : Prop :=
  start ≤ dst.toNat ∧ dst.toNat ≤ h0.arena_len.toNat ∧ pre_garb ≤ start ∧
  (use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0) ∧
  (has_iar = true → first_red ≠ 0xFFFFFFFF#64) ∧
  (unsat = true → F0.Unsat) ∧
  ∃ (hE : FullHdr) (vsE : ArrVals) (rwE : Nat),
    DenseHdrBounds hE ∧ ArrLensOk hE sparseCollectArrs vsE ∧
    SweepHdrRel h0 (hE.set_oom h0.oom) vs0 vsE ∧
    (hE.oom = h0.oom ∨ (hE.cur_level = 0#64 ∧ hE.oom = 1#64)) ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsE.arena ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start start vsE.arena ∧
    WatchStackLayout hE.cur_vars.toNat hE.wlen.toNat vsE.watch_vec vsE.watch_stk ∧
    (∀ l < 2 * hE.cur_vars.toNat,
      WatchSliceLtOk start F_cur hE.cur_vars.toNat hE.arena_len.toNat vsE.arena vsE.watch_stk l
        (watchOff vsE.watch_vec l) (watchSize vsE.watch_vec l)) ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsE.arena start) vsE.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsE.watch_stk (watchOff vsE.watch_vec l)
          (watchSize vsE.watch_vec l))) ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsE.arena dst.toNat) ∧
    SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwE hPre.trail_end.toNat
      vsPre.trail vsE.reason vsE.arena vsE.values hE.cur_level.toNat first_red ∧
    (unsat = true → hE.cur_level = 0#64) ∧
    (at_root = true → hE.cur_level = 0#64) ∧
    (hE.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hE.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsE ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hE.trail_end.toNat) ∧
        ∃ l < 2 * hE.cur_vars.toNat, vsE.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8))) ∧
    (new_unit = true → hE.cur_level = 0#64) ∧
    (0 < hE.cur_level.toNat → new_unit = false ∧ hE.cur_level = h0.cur_level ∧
      vsE.values = vs0.values ∧ vsE.level = vs0.level ∧ vsE.trail = vs0.trail ∧
      vsE.trail_pos = vs0.trail_pos ∧ hE.trail_end = h0.trail_end ∧
      hE.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsE.reason vsE.arena vsPre.level vsPre.values) ∧
    (Eq (hE.At hp) ⋆ ArrSet hE sparseCollectArrs vsE ⋆ R) mE

private abbrev PostMoveInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (start : Nat)
    (dst fredOut : BitVec 64) (pre_garb : Nat) (use_first_red unsat new_unit : Bool)
    (mM : Mem 64) : Prop :=
  pre_garb ≤ dst.toNat ∧
  (use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0) ∧
  ∃ (hM : FullHdr) (vsM : ArrVals),
    DenseHdrBounds hM ∧ ArrLensOk hM sparseCollectArrs vsM ∧
    SweepHdrRel h0 (hM.set_oom h0.oom) vs0 vsM ∧
    (hM.oom = h0.oom ∨ (hM.cur_level = 0#64 ∧ hM.oom = 1#64)) ∧
    (unsat = true → hM.cur_level = 0#64 ∧ F0.Unsat) ∧
    CoreWitnessInv F0 F_cur (hM.set_arena_len dst) vsM ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena dst.toNat) vsM.arena hM.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l))) ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      ∀ pr ∈ Arena.arenaWatchLargePairs vsM.watch_stk
          (watchOff vsM.watch_vec l) (watchSize vsM.watch_vec l),
        pr.2.toNat < start) ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsM.arena ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsM.arena dst.toNat) ∧
    (hM.cur_level = 0#64 →
      new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hM.trail_end.toNat) ∧
        ∃ l < 2 * hM.cur_vars.toNat, vsM.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) ∧
    (new_unit = true → hM.cur_level = 0#64) ∧
    (0 < hM.cur_level.toNat → new_unit = false ∧ hM.cur_level = h0.cur_level ∧
      vsM.values = vs0.values ∧ vsM.level = vs0.level ∧ vsM.trail = vs0.trail ∧
      vsM.trail_pos = vs0.trail_pos ∧ hM.trail_end = h0.trail_end ∧
      hM.unflushed = h0.unflushed) ∧
    FirstReducibleOk dst.toNat fredOut vsM.arena ∧
    (Eq ((hM.set_first_reducible fredOut).At hp) ⋆
      ArrSet (hM.set_first_reducible fredOut) sparseCollectArrs vsM ⋆ R) mM

@[expose] public noncomputable def postSweepClrBody (arPtr dst : Val i64)
    (Js_exit : Cont []) (Js_loop : Cont [i64])
    (p : Tup Val [i64]) : Expr Val Cont [i64] :=
  qCmp .ult (Arg.var p.fst) (Arg.var dst) fun p_12 =>
  Expr.jnz (Arg.var p_12.fst)
    (qAdd (Arg.var p.fst) (Arg.imm 2) fun p_13 =>
     qIdx (Arg.var arPtr) (Arg.var p_13.fst) fun p_15 =>
     Expr.load i32 (Arg.var p_15.fst) fun ld_6 =>
     qIdx (Arg.var arPtr) (Arg.var p.fst) fun p_17 =>
     qIdx (Arg.var arPtr) (Arg.var p.fst) fun p_19 => Expr.load i32 (Arg.var p_19.fst) fun ld =>
     qNot32 (Arg.imm 2097152) fun p_20 =>
     qAnd32 (Arg.var ld) (Arg.var p_20.fst) fun p_21 =>
     Expr.store (Arg.var p_21.fst) (Arg.var p_17.fst)
       (qAdd (Arg.var p.fst) (Arg.imm 3) fun p => qZext ld_6 fun p_22 =>
        qAdd (Arg.var p.fst) (Arg.var p_22.fst) fun p => Expr.jump Js_loop (Arg.var p.fst, ())))
    (Expr.jump Js_exit ())

@[expose] public noncomputable def postMoveJoinAst
    (hp startVal dst pre_garb irred redd : Val i64)
    (unsat new_unit : Val Ty.bool) : Expr Val Cont [i64] :=
  qAdd (Arg.var hp) (Arg.imm 48) fun p_12 => Expr.store (Arg.var dst) (Arg.var p_12.fst)
  (qAdd (Arg.var hp) (Arg.imm 472) fun p_13 => Expr.store (Arg.var pre_garb) (Arg.var p_13.fst)
  (qAdd (Arg.var hp) (Arg.imm 488) fun p_14 => Expr.store (Arg.var irred) (Arg.var p_14.fst)
  (qAdd (Arg.var hp) (Arg.imm 496) fun p_15 => Expr.store (Arg.var redd) (Arg.var p_15.fst)
  (qAdd (Arg.var hp) (Arg.imm 936) fun p_16 => Expr.load i64 (Arg.var p_16.fst) fun ld =>
  Expr.group
    (fun (Js : Tup Cont [[i64]]) =>
      Blocks.cons
        (fun p_17 => qCmp .ult (Arg.var p_17.fst) (Arg.imm 16) fun p_18 =>
          Expr.jnz (Arg.var p_18.fst)
            (qIdx (Arg.var ld) (Arg.var p_17.fst) fun p =>
             Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
               (qAdd (Arg.var p_17.fst) (Arg.imm 1) fun p => Expr.jump Js.fst (Arg.var p.fst, ())))
            (Expr.jnz (Arg.var unsat)
              (Expr.ret ((Arg.imm 2, ()) : Tup (Arg Val) [i64]))
              (qAdd (Arg.var hp) (Arg.imm 760) fun p_19 =>
               Expr.load i64 (Arg.var p_19.fst) fun ld =>
               qCmp .ne (Arg.var ld) (Arg.imm 0) fun p_20 =>
               Expr.jnz (Arg.var p_20.fst)
                 (Expr.ret ((Arg.imm 3, ()) : Tup (Arg Val) [i64]))
                 (Expr.call (as := [i64, i64, i64]) (bs := [Ty.bool])
                   "kissat_rewatch_clauses_range"
                   (Arg.var hp, Arg.var startVal, Arg.var dst, ())
                   fun p =>
                   Expr.jnz (Arg.var p.fst)
                     (Expr.group
                       (fun (_ : Tup Cont [[i64]]) =>
                         Blocks.cons (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
                       fun Js => Expr.jnz (Arg.var new_unit)
                         (Expr.jump Js.fst (Arg.imm 1, ())) (Expr.jump Js.fst (Arg.imm 0, ())))
                     (Expr.ret ((Arg.imm 3, ()) : Tup (Arg Val) [i64]))))))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())))))

@[expose] public noncomputable def postSweepAst
    (hp arPtr startVal dst first_red pre_garb irred redd : Val i64)
    (at_root has_iar unsat new_unit : Val Ty.bool) : Expr Val Cont [i64] :=
  Expr.group
    (fun (_ : Tup Cont [[]]) =>
      Blocks.cons
        (fun (_ : Tup Val []) =>
          postMoveJoinAst hp startVal dst pre_garb irred redd unsat new_unit)
        Blocks.nil)
    fun Js =>
    Expr.group
      (fun (_ : Tup Cont [[]]) =>
        Blocks.cons
          (fun (_ : Tup Val []) =>
            qAdd (Arg.var hp) (Arg.imm 480) fun p =>
            Expr.store (Arg.var first_red) (Arg.var p.fst)
              (Expr.group (fun (_ : Tup Cont [[]]) => Blocks.cons (fun _ => Expr.jump Js.fst ())
                Blocks.nil)
                fun Js =>
                Expr.jnz (Arg.var at_root) (Expr.jump Js.fst ())
                  (qCmp .ult (Arg.var first_red) (Arg.var dst) fun p =>
                   Expr.jnz (Arg.var p.fst)
                     (Expr.group
                       (fun (Js_2 : Tup Cont [[i64]]) =>
                         Blocks.cons (fun p => postSweepClrBody arPtr dst Js.fst Js_2.fst p)
                           Blocks.nil)
                       fun Js => Expr.jump Js.fst (Arg.var first_red, ()))
                     (Expr.jump Js.fst ()))))
          Blocks.nil)
      fun Js_1 =>
      Expr.jnz (Arg.var unsat) (Expr.jump Js_1.fst ())
        (qAdd (Arg.var hp) (Arg.imm 760) fun p_11 => Expr.load i64 (Arg.var p_11.fst) fun ld =>
         qCmp .eq (Arg.var ld) (Arg.imm 0) fun p_12 =>
         Expr.jnz (Arg.var p_12.fst)
           (Expr.jnz (Arg.var has_iar)
             (qCmp .ult (Arg.var first_red) (Arg.var dst) fun p_13 =>
              Expr.jnz (Arg.var p_13.fst)
                (Expr.call (as := [i64, i64, i64]) (bs := [])
                  "kissat_move_redundant_clauses_to_end"
                  (Arg.var hp, Arg.var first_red, Arg.var dst, ())
                  fun _ => Expr.jump Js.fst ())
                (Expr.jump Js_1.fst ()))
             (Expr.jump Js_1.fst ()))
           (Expr.jump Js_1.fst ()))

/-! ## 2. Post-Move Join WP (`postMoveJoin_wp`) -/

private noncomputable def postMoveRewatchAst (hp startVal dst : Val i64)
    (new_unit : Val Ty.bool) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64]) (bs := [Ty.bool])
    "kissat_rewatch_clauses_range"
    (Arg.var hp, Arg.var startVal, Arg.var dst, ())
    fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.group
        (fun (_ : Tup Cont [[i64]]) =>
          Blocks.cons (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
        fun Js => Expr.jnz (Arg.var new_unit)
          (Expr.jump Js.fst (Arg.imm 1, ())) (Expr.jump Js.fst (Arg.imm 0, ())))
      (Expr.ret ((Arg.imm 3, ()) : Tup (Arg Val) [i64]))

private theorem postMoveRewatch_wp (Γ : Env)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec)
    (hp : BitVec 64) (mL : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hM : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 vsM : ArrVals)
    (llL : List (BitVec 32)) (R : Mem 64 → Prop) (start : Nat)
    (dst fredOut irred redd : BitVec 64) (pre_garb : Nat) (use_first_red new_unit : Bool)
    (hb0 : DenseHdrBounds h0) (hdm0 : h0.dense_mode = 0#64)
    (hst_dst : start ≤ dst.toNat) (hdst_al : dst.toNat ≤ h0.arena_len.toNat)
    (hpg_le : pre_garb ≤ dst.toNat)
    (hpg_0 : use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0)
    (hbM : DenseHdrBounds hM) (hlenM : ArrLensOk hM sparseCollectArrs vsM)
    (hrelM : SweepHdrRel h0 (hM.set_oom h0.oom) vs0 vsM)
    (hoomM : hM.oom = h0.oom ∨ (hM.cur_level = 0#64 ∧ hM.oom = 1#64))
    (hoom_0 : hM.oom = 0#64)
    (hwEnd : CoreWitnessInv F0 F_cur (hM.set_arena_len dst) vsM)
    (hwokM : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena dst.toNat) vsM.arena hM.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l)))
    (hltM : ∀ l < 2 * h0.cur_vars.toNat,
      ∀ pr ∈ Arena.arenaWatchLargePairs vsM.watch_stk
          (watchOff vsM.watch_vec l) (watchSize vsM.watch_vec l),
        pr.2.toNat < start)
    (_hcmpM : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsM.arena)
    (hst_inM : start < dst.toNat → start ∈ arenaClauseRefs vsM.arena dst.toNat)
    (hunitM : new_unit = true → hM.cur_level = 0#64 ∧
      (h0.cur_level = 0#64 → h0.trail_end.toNat < hM.trail_end.toNat) ∧
      ∃ l < 2 * hM.cur_vars.toNat, vsM.values[l]?.getD 0#8 = 1#8 ∧
        (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8))
    (hposM : 0 < hM.cur_level.toNat → new_unit = false ∧ hM.cur_level = h0.cur_level ∧
      vsM.values = vs0.values ∧ vsM.level = vs0.level ∧ vsM.trail = vs0.trail ∧
      vsM.trail_pos = vs0.trail_pos ∧ hM.trail_end = h0.trail_end ∧
      hM.unflushed = h0.unflushed)
    (hfrM : FirstReducibleOk dst.toNat fredOut vsM.arena)
    (hll_l : llL.length = 16) (hll_pre : ∀ k < 16, llL[k]? = some 0xFFFFFFFF#32)
    (hm_pk : (Eq ((sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fredOut irred redd
        hM.wlen hM.wusable hM.oom).At hp) ⋆
      ArrSet (sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fredOut irred redd
        hM.wlen hM.wusable hM.oom) sparseCollectArrs (vsM.set .last_learned llL) ⋆ R) mL)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SparseCollectHdrFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
      (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.arena_garbage.toNat ≤ h'.arena_len.toNat →
      (use_first_red = false → h0.cur_level = 0#64 → h'.arena_garbage = 0#64) →
      h'.cur_level.toNat ≤ h0.cur_level.toNat →
      (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
      (0 < h'.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h0.cur_level ∧
        vs'.values = vs0.values ∧ vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧
        vs'.trail_pos = vs0.trail_pos ∧ h'.trail_end = h0.trail_end ∧
        h'.unflushed = h0.unflushed) →
      (h0.cur_level = 0#64 → h0.trail_end.toNat ≤ h'.trail_end.toNat) →
      (r = 1#64 → h'.cur_level = 0#64 ∧
        (h0.cur_level = 0#64 → h0.trail_end.toNat < h'.trail_end.toNat)) →
      (h0.cur_level = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
        vs0.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs0.values[l]?) →
      (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
        vs'.values[l]?.getD 0#8 = 1#8 ∧
        (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) →
      (r = 2#64 → F0.Unsat) → (r = 3#64 → h'.oom ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (postMoveRewatchAst hp (BitVec.ofNat 64 start) dst new_unit) mL := by
  unfold postMoveRewatchAst
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_al hb0.arena_len_le
  have hst_lt_264 : start < 2 ^ 64 := by
    have := hb0.arena_cap_lt; have := hb0.arena_len_le; omega
  have hcapM : hM.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hrelM.cf.cfg
  have hdst_capM : dst.toNat ≤ hM.arena_cap.toNat := by rw [hcapM]; exact hdst_cap
  let hS := sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fredOut irred redd hM.wlen
    hM.wusable hM.oom
  change (Eq (hS.At hp) ⋆ ArrSet hS sparseCollectArrs (vsM.set .last_learned llL) ⋆ R) mL at hm_pk
  have hrelM_exact : SweepHdrRel h0 hM vs0 vsM := by
    have hom : hM.oom = h0.oom := by
      rcases hoomM with heq | ⟨_, h1⟩
      · exact heq
      · rw [hoom_0] at h1; exact absurd h1 (by decide)
    exact sweepHdrRel_of_set_oom hom hrelM
  have hS_al : hS.arena_len = dst := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hS_cv : hS.cur_vars = hM.cur_vars := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hS_wl : hS.wlen = hM.wlen := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hS_capM : hS.arena_cap = hM.arena_cap := by
    dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
  have hwatM : WatchesInv F_cur hM.cur_vars.toNat dst.toNat hM.wlen.toNat
      vsM.arena vsM.watch_vec vsM.watch_stk := by
    have hw := hwEnd.watches; unfold ModeWatchesInv at hw
    have hdm_M : (hM.set_arena_len dst).dense_mode = 0#64 := by
      have hd1 : (hM.set_arena_len dst).dense_mode = hM.dense_mode := by cases hM; rfl
      exact hd1.trans (hrelM_exact.cf.dense_mode.trans hdm0)
    rw [ite_eq_left hdm_M] at hw
    have hal1 : (hM.set_arena_len dst).arena_len = dst := by cases hM; rfl
    have hcv1 : (hM.set_arena_len dst).cur_vars = hM.cur_vars := by cases hM; rfl
    have hwl1 : (hM.set_arena_len dst).wlen = hM.wlen := by cases hM; rfl
    rwa [hal1, hcv1, hwl1] at hw
  have hRwSpec : ∀ (xs : Tup Val [i64, i64, i64]) m' Q' X',
      (∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
        WatchArenaBounds h ∧ ArrLensOk h sparseCollectArrs vs ∧
        xs.2.1.toNat ≤ h.arena_len.toNat ∧
        (xs.2.1.toNat < h.arena_len.toNat →
          xs.2.1.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
        xs.2.2.1.toNat = h.arena_len.toNat ∧ h.dense_mode = 0#64 ∧
        ArenaVarsNodup h.arena_len.toNat vs.arena ∧
        Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
        DenseWatchLargeOk h vs ∧
        (∀ l < 2 * h.cur_vars.toNat,
          ∀ pr ∈ Arena.arenaWatchLargePairs vs.watch_stk
              (watchOff vs.watch_vec l) (watchSize vs.watch_vec l),
            pr.2.toNat < xs.2.1.toNat) ∧
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
        WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
          vs.arena vs.watch_vec vs.watch_stk ∧
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, xs.2.1.toNat ≤ r →
          arenaClauseGarb vs.arena r = false ∧
          (arenaHdr vs.arena r &&& 0x00800000#32) = 0#32) ∧
        (Eq (h.At xs.1) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m' ∧
        ∀ (ok : Bool) (arena' wvec' wstk' wsort' : List (BitVec 32))
          (wlen' wu' oom' : BitVec 64) (m'' : Mem 64),
          let h' := collectRewatchHdr h wlen' wu' oom'
          let vs' := (((vs.set .arena arena').set .watch_vec wvec').set
            .watch_stk wstk').set .wsort wsort'
          WatchArenaBounds h' → ArrLensOk h' sparseCollectArrs vs' →
          ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat arena' →
          WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
            arena' wvec' wstk' →
          ArenaPermEq h.arena_len.toNat vs.arena arena' →
          (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
            arenaHdr arena' r = arenaHdr vs.arena r ∧
            arenaClauseSize arena' r = arenaClauseSize vs.arena r) →
          Arena.arenaLargeSrchOk (arenaClauseRefs arena' h'.arena_len.toNat) arena' →
          DenseWatchLargeOk h' vs' →
          (ok = false → oom' = 1#64) → (ok = true → oom' = h.oom) →
          (Eq (h'.At xs.1) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m'' →
          Q' (ok, ()) m'') →
      Γ "kissat_rewatch_clauses_range" [i64, i64, i64] [Ty.bool] xs m' Q' X' := by
    rintro ⟨p0, s0, d0, ⟨⟩⟩ m' Q' X' ⟨h, vs, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14, h15⟩
    exact rewatchRangeSparseSpec_of_spec hRewatch (p0, s0, d0, ()) m' Q' X'
      ⟨h, F_cur, vs, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  sym =>
    fcall hRwSpec
    · ftactic =>
        rename_i ok arW wvecW wstkW wsortW wlenW wuW oomW mW hbW hlenW haW hwatW
          hpermW _hhdrW hsrchW hdwlW hok_f hok_t
        have hS_fin : collectRewatchHdr hS wlenW wuW oomW =
            sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fredOut irred redd
              wlenW wuW oomW := by
          dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
        have hS_rew_old : hS = (((((hM.set_arena_len dst).set_arena_garbage
            (BitVec.ofNat 64 pre_garb)).set_first_reducible fredOut).set_num_irred
            irred).set_num_redundant redd) := by
          dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
        rw [hS_rew_old] at hbW hlenW
        rw [hS_al] at hpermW
        have hcr_al : (collectRewatchHdr hS wlenW wuW oomW).arena_len = dst := by
          rw [hS_fin]; dsimp only [sparseCollectOutHdr]; cases hM; rfl
        rw [hcr_al] at hsrchW
        have hwEnd_ll : CoreWitnessInv F0 F_cur (hM.set_arena_len dst)
            (vsM.set .last_learned llL) :=
          { ext_sound := hwEnd.ext_sound, inconsistent_sound := hwEnd.inconsistent_sound,
            arena := hwEnd.arena, srch_ok := hwEnd.srch_ok, watches := hwEnd.watches,
            cur_level_le := hwEnd.cur_level_le, trail_lits_lt := hwEnd.trail_lits_lt,
            trail_vars_nodup := hwEnd.trail_vars_nodup, vals_domain := hwEnd.vals_domain,
            vals_neg_iff := hwEnd.vals_neg_iff, trail_vals_true := hwEnd.trail_vals_true,
            vals_pos_on_trail := hwEnd.vals_pos_on_trail, vals_lvl_le := hwEnd.vals_lvl_le,
            dec_earliest := hwEnd.dec_earliest, levels_inhabited := hwEnd.levels_inhabited,
            vals_level0_sound := hwEnd.vals_level0_sound, trail_pos_inv := hwEnd.trail_pos_inv,
            vals_level0_rsn_none := hwEnd.vals_level0_rsn_none,
            frame_trail_lt := hwEnd.frame_trail_lt, frame_trail_mono := hwEnd.frame_trail_mono,
            frame_trail_before_lt := hwEnd.frame_trail_before_lt,
            reason_inv := hwEnd.reason_inv, reason_lit_mem := hwEnd.reason_lit_mem }
        have hwokW : ∀ l < 2 * hM.cur_vars.toNat,
            Arena.arenaWatchLargePairsOk (arenaClauseRefs arW dst.toNat) arW oomW
              hM.cur_vars.toNat l
              (Arena.arenaWatchLargePairs wstkW (watchOff wvecW l) (watchSize wvecW l)) := by
          have hdmW : (collectRewatchHdr hS wlenW wuW oomW).dense_mode = 0#64 := by
            rw [hS_fin]; dsimp only [sparseCollectOutHdr]; cases hM
            exact hrelM_exact.cf.dense_mode.trans hdm0
          have hd := hdwlW hdmW
          have halW : (collectRewatchHdr hS wlenW wuW oomW).arena_len = dst := hcr_al
          have hcvW : (collectRewatchHdr hS wlenW wuW oomW).cur_vars = hM.cur_vars := by
            rw [hS_fin]; dsimp only [sparseCollectOutHdr]; cases hM; rfl
          have hoomW : (collectRewatchHdr hS wlenW wuW oomW).oom = oomW := by cases hS; rfl
          rw [halW, hcvW, hoomW] at hd; exact hd
        have hpost := post_rewatch_exit hbM hrelM_exact hdm0 hdst_capM hpg_le hpg_0
          hll_l hll_pre hwEnd_ll _hcmpM.nodup hunitM hposM
          hbW hlenW haW hwatW hpermW hsrchW hwokW hok_f (fun ht => (hok_t ht).trans
            (by dsimp only [hS, sparseCollectOutHdr]; cases hM; exact hoom_0)) hfrM
        rw [hS_fin] at hm
        obtain ⟨hscf', hb', hlen', hunw', hr_or, hll', hfrok', hw', hdwl', hnd', hpg', hpg0',
          hcl', hoom', hpos', hr1', hte0', hvm', hr1v', hr2', hr3'⟩ := hpost
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hok_t' : ok = true := by assumption
              subst hok_t'
              simp only [↓reduceIte] at hr_or hoom' hpos' hte0' hr1' hvm' hr1v' hr2' hr3'
              refine wp_join_state (fun r : BitVec 64 => (r, PUnit.unit))
                (fun r mJ => mJ = mW ∧ r = (if new_unit then 1#64 else 0#64)) ?_ ?_
              · rintro _ r mJ ⟨hmJ, rfl⟩; subst mJ
                sym => fsteps_nogrp; ftactic =>
                  exact hQ (if new_unit then 1#64 else 0#64) _
                    (((((vsM.set .last_learned llL).set .arena arW).set
                      .watch_vec wvecW).set .watch_stk wstkW).set .wsort wsortW) mW
                    hscf' hb' hlen' hunw' hr_or hll' hfrok' hw' hdwl' hnd' hpg' hpg0' hcl'
                    hoom' hpos' hte0' hr1' hvm' hr1v' hr2' hr3' (by fperm hm)
              · intro _ _
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hn : new_unit = true := by assumption
                      exact ⟨rfl, by simp [hn]⟩
                  · ftactic =>
                      have hn : new_unit = false := by assumption
                      exact ⟨rfl, by simp [hn]⟩
          · ftactic =>
              have hok_f' : ok = false := by assumption
              subst hok_f'
              simp only [Bool.false_eq_true, ↓reduceIte] at hoom' hpos' hr1' hte0' hr1v' hr2'
              exact hQ 3#64 _
                (((((vsM.set .last_learned llL).set .arena arW).set
                  .watch_vec wvecW).set .watch_stk wstkW).set .wsort wsortW)
                mW hscf' hb' hlen' hunw' (Or.inr (Or.inr (Or.inr rfl))) hll' hfrok' hw' hdwl'
                hnd' hpg' hpg0' hcl' hoom' hpos' hte0' (fun h => absurd h (by decide))
                hvm' (fun h => absurd h (by decide)) hr2' (fun _ => hr3' rfl)
                (by fperm hm)
    · ftactic =>
        have hS_mv : hS.max_vars = hM.max_vars := by
          dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
        have hS_wc : hS.wcap = hM.wcap := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
        exact ⟨⟨hS_mv ▸ hbM.max_vars_lt, hS_wc ▸ hbM.wcap_lt,
          hS_cv ▸ hS_mv ▸ hbM.cur_vars_le, hS_wl ▸ hS_wc ▸ hbM.wlen_le⟩,
          hS_capM ▸ hbM.arena_cap_lt, by rw [hS_al, hS_capM, hcapM]; exact hdst_cap⟩
    · ftactic =>
        have hcS : hM.CfgEq hS := rfl
        exact col_arrLensOk_congr_hdr hcS (arrLensOk_sparse_set_ll hlenM hll_l)
    · ftactic =>
        intro hlt_s
        have hst_tn : (BitVec.ofNat 64 start).toNat = start := Nat.mod_eq_of_lt hst_lt_264
        rw [hst_tn, hS_al] at hlt_s ⊢; exact hst_inM hlt_s
    · ftactic =>
        have hS_dm : hS.dense_mode = hM.dense_mode := by
          dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
        first
        | exact hS_al.symm
        | exact hS_dm.trans (hrelM_exact.cf.dense_mode.trans hdm0)
    · ftactic => rw [hS_al]; exact _hcmpM.nodup
    · ftactic => rw [hS_al]; exact _hcmpM.srch_ok
    · ftactic =>
        intro _
        have hS_oom : hS.oom = hM.oom := by dsimp only [hS, sparseCollectOutHdr]; cases hM; rfl
        change ∀ l < 2 * hS.cur_vars.toNat,
          Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena hS.arena_len.toNat)
            vsM.arena hS.oom hS.cur_vars.toNat l
            (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
              (watchSize vsM.watch_vec l))
        rw [hS_cv, hS_al, hS_oom, hrelM_exact.cf.cur_vars]; exact hwokM
    · ftactic =>
        intro l hl pr hpr
        have hst_tn : (BitVec.ofNat 64 start).toNat = start := Nat.mod_eq_of_lt hst_lt_264
        have hwv : (vsM.set .last_learned llL).watch_vec = vsM.watch_vec := rfl
        have hws : (vsM.set .last_learned llL).watch_stk = vsM.watch_stk := rfl
        rw [hwv, hws] at hpr; rw [hst_tn]
        exact hltM l (by rw [hS_cv, hrelM_exact.cf.cur_vars] at hl; exact hl) pr hpr
    · ftactic => rw [hS_cv, hS_al, hrelM_exact.cf.cur_vars]; exact _hcmpM.arena
    · ftactic => rw [hS_cv, hS_al, hS_wl]; exact hwatM
    · ftactic =>
        have hst_tn : (BitVec.ofNat 64 start).toNat = start := Nat.mod_eq_of_lt hst_lt_264
        rw [hS_al, hst_tn]; intro r hr hrs
        exact ⟨(_hcmpM.no_shrk_garb r hr hrs).2, (_hcmpM.no_shrk_garb r hr hrs).1⟩

private theorem postMoveJoin_wp (Γ : Env)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec)
    (hp : BitVec 64) (mM : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (start : Nat) (dst fredOut irred redd : BitVec 64)
    (pre_garb : Nat) (use_first_red unsat new_unit : Bool)
    (hb0 : DenseHdrBounds h0) (hdm0 : h0.dense_mode = 0#64)
    (hst_dst : start ≤ dst.toNat) (hdst_al : dst.toNat ≤ h0.arena_len.toNat)
    (hpostM : PostMoveInv hp F0 F_cur h0 vs0 R start dst fredOut pre_garb use_first_red unsat
      new_unit mM)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SparseCollectHdrFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
      (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.arena_garbage.toNat ≤ h'.arena_len.toNat →
      (use_first_red = false → h0.cur_level = 0#64 → h'.arena_garbage = 0#64) →
      h'.cur_level.toNat ≤ h0.cur_level.toNat →
      (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
      (0 < h'.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h0.cur_level ∧
        vs'.values = vs0.values ∧ vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧
        vs'.trail_pos = vs0.trail_pos ∧ h'.trail_end = h0.trail_end ∧
        h'.unflushed = h0.unflushed) →
      (h0.cur_level = 0#64 → h0.trail_end.toNat ≤ h'.trail_end.toNat) →
      (r = 1#64 → h'.cur_level = 0#64 ∧
        (h0.cur_level = 0#64 → h0.trail_end.toNat < h'.trail_end.toNat)) →
      (h0.cur_level = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
        vs0.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs0.values[l]?) →
      (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
        vs'.values[l]?.getD 0#8 = 1#8 ∧
        (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) →
      (r = 2#64 → F0.Unsat) → (r = 3#64 → h'.oom ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (postMoveJoinAst hp (BitVec.ofNat 64 start) dst (BitVec.ofNat 64 pre_garb) irred redd
      unsat new_unit) mM := by
  obtain ⟨hpg_le, hpg_0, hM, vsM, hbM, hlenM, hrelM, hoomM, hunsatM, hwEnd, hwokM, hltM, _hcmpM,
    hst_inM, hrootM, hnu_rootM, hposM, hfrM, hmM⟩ := hpostM
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_al hb0.arena_len_le
  have hst_lt_264 : start < 2 ^ 64 := by
    have := hb0.arena_cap_lt; have := hb0.arena_len_le; omega
  have hpg_lt_264 : pre_garb < 2 ^ 64 := by omega
  have hpg_tn : (BitVec.ofNat 64 pre_garb).toNat = pre_garb := Nat.mod_eq_of_lt hpg_lt_264
  have hcapM : hM.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hrelM.cf.cfg
  have hdst_capM : dst.toNat ≤ hM.arena_cap.toNat := by rw [hcapM]; exact hdst_cap
  let hM1 := hM.set_first_reducible fredOut
  let hS := sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fredOut irred redd hM.wlen
    hM.wusable hM.oom
  have hS_rew : hS = ((((hM1.set_arena_len dst).set_arena_garbage
      (BitVec.ofNat 64 pre_garb)).set_num_irred irred).set_num_redundant redd) := by
    dsimp only [hS, hM1, sparseCollectOutHdr]; cases hM; rfl
  have hS_at_ll : ∀ (m' : Mem 64), (Eq (hS.At hp) ⋆ ArrSet hM1 sparseCollectArrs vsM ⋆ R) m' →
      (array (t := i32) hS.last_learned vsM.last_learned ⋆ PostJoinTailBox hp hS vsM R) m' := by
    intro m' hmS
    have hsub : ([.last_learned] : List ArrayFieldTag) ⊆ sparseCollectArrs := by decide
    have hcfg_eq : hM1.CfgEq hS := rfl
    rw [ArrSet.congr_hdr hcfg_eq,
      ArrSet.carve [.last_learned] hsub sparseCollectArrs_nodup (by decide),
      ArrSet.cons, ArrSet.nil, arrAtom_eq_array] at hmS
    dsimp only [ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get] at hmS
    rw [postJoinTailBox_eq]; fperm hmS
  have hS_pack_ll : ∀ (llL : List (BitVec 32)) (mL : Mem 64),
      (array (t := i32) hS.last_learned llL ⋆ PostJoinTailBox hp hS vsM R) mL →
      (Eq (hS.At hp) ⋆ ArrSet hS sparseCollectArrs (vsM.set .last_learned llL) ⋆ R) mL := by
    intro llL mL hmL
    rw [postJoinTailBox_eq] at hmL
    let llRest := sparseCollectArrs.filter (· ∉ ([.last_learned] : List ArrayFieldTag))
    have hrest_eq : ArrSet hS llRest vsM = ArrSet hS llRest (vsM.set .last_learned llL) :=
      ArrSet.congr_vals fun a ha =>
        (ArrVals.get_set_ne vsM (a := .last_learned) (b := a) (fun e => by
          have := (List.mem_filter.mp ha).2; simp [e] at this) llL).symm
    rw [ArrSet.carve [.last_learned] (by decide) sparseCollectArrs_nodup (by decide), ← hrest_eq,
      ArrSet.cons, ArrSet.nil, arrAtom_eq_array]
    dsimp only [ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]; fperm hmL
  have hll_len0 : vsM.last_learned.length = 16 := hlenM .last_learned (by decide)
  have hunitM : new_unit = true → hM.cur_level = 0#64 ∧
      (h0.cur_level = 0#64 → h0.trail_end.toNat < hM.trail_end.toNat) ∧
      ∃ l < 2 * hM.cur_vars.toNat, vsM.values[l]?.getD 0#8 = 1#8 ∧
        (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8) := fun ht =>
    ⟨hnu_rootM ht, hrootM (hnu_rootM ht) ht⟩
  unfold postMoveJoinAst
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (fun j : Nat => (BitVec.ofNat 64 j, PUnit.unit)) (fun j => 16 - j)
        (fun j mL => j ≤ 16 ∧ ∃ llL : List (BitVec 32), llL.length = 16 ∧
          (∀ k < j, llL[k]? = some 0xFFFFFFFF#32) ∧
          (array (t := i32) hS.last_learned llL ⋆ PostJoinTailBox hp hS vsM R) mL) ?_ ?_
      · intro JL hLoop
        refine hLoop 0 _ ⟨Nat.zero_le _, vsM.last_learned, hll_len0,
          fun _ hk => absurd hk (Nat.not_lt_zero _), hS_at_ll _ ?_⟩
        rw [hS_rew]; fperm
      · intro JL j mL ⟨hj_le, llL, hll_l, hll_pre, hmL⟩ hLoop
        have hjm : (BitVec.ofNat 64 j).toNat = j := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j < 16 := by first | omega | bv_omega
              have h1m : BitVec.toNat (1 : BitVec 64) = 1 := rfl
              rw [hjm, h1m]; omega
          · ftactic =>
              have hj_lt : j < 16 := by first | omega | bv_omega
              have h1m : BitVec.toNat (1 : BitVec 64) = 1 := rfl
              have hidx_eq : ((BitVec.ofNat 64 j) * 4#64).toNat / 4 = j := by
                rw [Lib.BvIndex.bv64_mul4_div4 (by rw [hjm]; omega), hjm]
              rw [hjm, h1m]
              refine ⟨by omega, llL.set j 0xFFFFFFFF#32, by rw [List.length_set, hll_l],
                fun k hk => ?_, ?_⟩
              · by_cases hkj : k = j
                · subst hkj; rw [List.getElem?_set_self (by omega)]
                · rw [List.getElem?_set_ne (Ne.symm hkj)]; exact hll_pre k (by omega)
              · rename_i hm_s; fold_pk at hm_s; fperm hm_s
          · ftactic =>
              have hj_eq : j = 16 := by first | omega | bv_omega
              subst hj_eq
              have hm_pk := hS_pack_ll llL mL hmL
              have huns_t : unsat = true := by assumption
              have hpost := post_unsat_oom_exit (fred' := fredOut) (ni := irred) (nr := redd)
                (pre_garb := pre_garb) (use_first_red := use_first_red) hbM hlenM hrelM
                hdst_capM hpg_le hpg_0 hll_l hll_pre hwEnd hwokM _hcmpM.nodup
                (fun hp0 => (hposM hp0).2) (Or.inl rfl)
                (fun _ => hunsatM huns_t) (fun h => absurd h (by decide)) hfrM
              obtain ⟨hscf', hb', hlen', hunw', hr_or, hll', hfrok', hw', hdwl', hnd', hpg',
                hpg0', hcl', hoom', hpos', hte0', hr1', hvm', hr1v', hr2', hr3'⟩ := hpost
              exact hQ 2#64 hS (vsM.set .last_learned llL) mL hscf' hb' hlen' hunw' hr_or hll'
                hfrok' hw' hdwl' hnd' hpg' hpg0' hcl' hoom' hpos' hte0' hr1' hvm' hr1v' hr2'
                hr3' hm_pk
          · ftactic =>
              have hj_eq : j = 16 := by first | omega | bv_omega
              subst hj_eq
              have hm_pk := hS_pack_ll llL mL hmL
              clear hmL
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hM_oom : hM.oom ≠ 0#64 := by assumption
                    have hpost := post_unsat_oom_exit (fred' := fredOut) (ni := irred) (nr := redd)
                      (pre_garb := pre_garb) (use_first_red := use_first_red) hbM hlenM hrelM
                      hdst_capM hpg_le hpg_0 hll_l hll_pre hwEnd hwokM _hcmpM.nodup
                      (fun hp0 => (hposM hp0).2) (Or.inr rfl)
                      (fun h => absurd h (by decide)) (fun _ => hM_oom) hfrM
                    obtain ⟨hscf', hb', hlen', hunw', hr_or, hll', hfrok', hw', hdwl', hnd', hpg',
                      hpg0', hcl', hoom', hpos', hte0', hr1', hvm', hr1v', hr2', hr3'⟩ := hpost
                    exact hQ 3#64 hS (vsM.set .last_learned llL) mL hscf' hb' hlen' hunw' hr_or hll'
                      hfrok' hw' hdwl' hnd' hpg' hpg0' hcl' hoom' hpos' hte0' hr1' hvm' hr1v' hr2'
                      hr3' hm_pk
                · ftactic =>
                    have hoom_0 : hM.oom = 0#64 := by assumption
                    exact postMoveRewatch_wp Γ hRewatch hp mL Q X h0 hM F0 F_cur vs0 vsM llL R start
                      dst fredOut irred redd pre_garb use_first_red new_unit hb0 hdm0 hst_dst
                      hdst_al hpg_le hpg_0 hbM hlenM hrelM hoomM hoom_0 hwEnd hwokM hltM _hcmpM
                      hst_inM hunitM hposM hfrM hll_l hll_pre hm_pk hQ

/-! ## 3. Post-Sweep Move & Clear WP (`postSweep_wp`) -/

private theorem postSweep_move_witness
    {h0 hPre hE : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {vs0 vsPre vsE : ArrVals} {arM scrM rsnsM : List (BitVec 32)}
    {start : Nat} {dst first_red : BitVec 64} {new_unit : Bool} {rwE rwOut : Nat}
    (hb0 : DenseHdrBounds h0) (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_cl : hPre.cur_level = h0.cur_level) (hpre_inc : hPre.inconsistent = h0.inconsistent)
    (hpre_ft : vsPre.frame_trail = vs0.frame_trail) (hdm0 : h0.dense_mode = 0#64)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hst_dst : start ≤ dst.toNat) (hdst_al : dst.toNat ≤ h0.arena_len.toNat)
    (hbE : DenseHdrBounds hE) (hlenE : ArrLensOk hE sparseCollectArrs vsE)
    (hrelE_ex : SweepHdrRel h0 hE vs0 vsE)
    (hcmpD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsE.arena)
    (hcmpS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsE.arena)
    (hlayE : WatchStackLayout hE.cur_vars.toNat hE.wlen.toNat vsE.watch_vec vsE.watch_stk)
    (hltE : ∀ l < 2 * hE.cur_vars.toNat,
      WatchSliceLtOk start F_cur hE.cur_vars.toNat hE.arena_len.toNat vsE.arena vsE.watch_stk l
        (watchOff vsE.watch_vec l) (watchSize vsE.watch_vec l))
    (hwokE : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsE.arena start) vsE.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsE.watch_stk (watchOff vsE.watch_vec l)
          (watchSize vsE.watch_vec l)))
    (hst_inE : start < dst.toNat → start ∈ arenaClauseRefs vsE.arena dst.toNat)
    (hrootE : hE.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hE.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsE ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hE.trail_end.toNat) ∧
        ∃ l < 2 * hE.cur_vars.toNat, vsE.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))
    (hnu_rootE : new_unit = true → hE.cur_level = 0#64)
    (hposE : 0 < hE.cur_level.toNat → new_unit = false ∧ hE.cur_level = h0.cur_level ∧
      vsE.values = vs0.values ∧ vsE.level = vs0.level ∧ vsE.trail = vs0.trail ∧
      vsE.trail_pos = vs0.trail_pos ∧ hE.trail_end = h0.trail_end ∧
      hE.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsE.reason vsE.arena vsPre.level vsPre.values)
    (hfr_lt : first_red.toNat < dst.toNat) (hs_fr : start ≤ first_red.toNat)
    (hcmpE_fr : CompactRangeOk F_cur h0.cur_vars.toNat start first_red.toNat vsE.arena)
    (hmvE : MoveRangeChain vsE.arena first_red.toNat dst.toNat rwE)
    (hfr_inE : first_red.toNat ∈ arenaClauseRefs vsE.arena dst.toNat)
    (hrmkE : 0 < hE.cur_level.toNat → ReasonMarkRange hPre.trail_end.toNat vsPre.trail vsE.arena
      vsE.reason vsE.values first_red.toNat dst.toNat)
    (hcapE : hE.arena_cap = h0.arena_cap) (harE_l : vsE.arena.length = h0.arena_cap.toNat)
    (harM_l : arM.length = hE.arena_cap.toNat) (hscrM_l : scrM.length = hE.scratch_cap.toNat)
    (hrsnM_l : rsnsM.length = vsE.reason.length)
    (hpreM : ∀ i < first_red.toNat, arM[i]? = vsE.arena[i]?)
    (hmvM : MoveRangeChain arM first_red.toNat dst.toNat rwOut)
    (hblkM : ∀ r, RefInChain arM first_red.toNat dst.toNat r →
      (arM[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ ∃ src,
        RefInChain vsE.arena first_red.toNat dst.toNat src ∧
        (arM[r + 1]? = some 2#32 ∨ arM[r + 1]? = vsE.arena[src + 1]?) ∧
        (arM[r + 2]?.getD 0#32).toNat = (vsE.arena[src + 2]?.getD 0#32).toNat ∧
        ∀ j < (vsE.arena[src + 2]?.getD 0#32).toNat, arM[r + 3 + j]? = vsE.arena[src + 3 + j]?)
    (hrsnsM : ∀ v < hE.cur_vars.toNat,
      let r0 := vsE.reason[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn vsE.arena vsE.values vsE.reason first_red.toNat dst.toNat v then
        let r' := (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat
        first_red.toNat ≤ r' ∧ r' < dst.toNat ∧ r' < 0x80000000 ∧
        RefInChain arM first_red.toNat dst.toNat r' ∧
        (arM[r' + 2]?.getD 0#32).toNat = (vsE.arena[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (vsE.arena[r0.toNat + 2]?.getD 0#32).toNat,
          arM[r' + 3 + j]? = vsE.arena[r0.toNat + 3 + j]?
      else rsnsM[v]?.getD 0xFFFFFFFF#32 = r0) :
    let vsM := ((vsE.set .arena arM).set .scratch_buf scrM).set .reason rsnsM
    ArrLensOk hE sparseCollectArrs vsM ∧
    SweepHdrRel h0 hE vs0 vsM ∧
    CoreWitnessInv F0 F_cur (hE.set_arena_len dst) vsM ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena dst.toNat) vsM.arena hE.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l))) ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      ∀ pr ∈ Arena.arenaWatchLargePairs vsM.watch_stk
          (watchOff vsM.watch_vec l) (watchSize vsM.watch_vec l),
        pr.2.toNat < start) ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat arM ∧
    first_red.toNat ∈ arenaClauseRefs arM dst.toNat ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsM.arena dst.toNat) ∧
    (hE.cur_level = 0#64 →
      new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hE.trail_end.toNat) ∧
        ∃ l < 2 * hE.cur_vars.toNat, vsM.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) ∧
    (new_unit = true → hE.cur_level = 0#64) ∧
    (0 < hE.cur_level.toNat → new_unit = false ∧ hE.cur_level = h0.cur_level ∧
      vsM.values = vs0.values ∧ vsM.level = vs0.level ∧ vsM.trail = vs0.trail ∧
      vsM.trail_pos = vs0.trail_pos ∧ hE.trail_end = h0.trail_end ∧
      hE.unflushed = h0.unflushed) := by
  dsimp only
  let vsM := ((vsE.set .arena arM).set .scratch_buf scrM).set .reason rsnsM
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_al hb0.arena_len_le
  have hst_al : start ≤ h0.arena_len.toNat := Nat.le_trans hst_dst hdst_al
  have hst_cap : start ≤ h0.arena_cap.toNat := Nat.le_trans hst_al hb0.arena_len_le
  have hdst_lt_264 : dst.toNat < 2 ^ 64 := dst.isLt
  have hcmp_rsm := move_red_end_compact_and_rsn (_vs0 := vs0) hwPre hpre_cv hcmpD
    hcmpE_fr hcap_lt harE_l (by rw [← hcapE]; exact harM_l)
    hs_fr hfr_lt hdst_cap hfr_inE hmvE hmvM hpreM hblkM
    (fun hp0 => (hposE hp0).2.2.2.2.2.2.2.2) hrmkE
    (hrelE_ex.cf.cur_vars.trans hpre_cv.symm) hrsnsM
  have hlenM : ArrLensOk hE sparseCollectArrs vsM := by
    have h1 := col_arrLensOk_set hlenE (a := .arena) harM_l
    have h2 := col_arrLensOk_set h1 (a := .scratch_buf) hscrM_l
    refine col_arrLensOk_set h2 (a := .reason) ?_
    change rsnsM.length = expectedArrLen hE .reason
    rw [hrsnM_l]; exact hlenE .reason (by decide)
  have hvsM_unw : ∀ a, a ∉ ([.arena, .scratch_buf, .reason] : List ArrayFieldTag) →
      vsM a = vsE a := fun a ha => by
    dsimp only [vsM]
    rw [ArrVals.get_set_ne _ (a := .reason) (b := a) (fun e => ha (by subst e; decide)) rsnsM,
      ArrVals.get_set_ne _ (a := .scratch_buf) (b := a) (fun e => ha (by subst e; decide)) scrM,
      ArrVals.get_set_ne _ (a := .arena) (b := a) (fun e => ha (by subst e; decide)) arM]
  have hrelM : SweepHdrRel h0 hE vs0 vsM :=
    { hrelE_ex with
      ft_pos := fun hp => (hvsM_unw .frame_trail (by decide)).trans (hrelE_ex.ft_pos hp),
      ll := (hvsM_unw .last_learned (by decide)).trans hrelE_ex.ll,
      unw := fun a ha =>
        (hvsM_unw a (fun hm => ha (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;> decide))).trans (hrelE_ex.unw a ha),
      vals_mono0 := fun h0c l hl hne => by
        have hvsM_v : vsM.values = vsE.values := hvsM_unw .values (by decide)
        rw [hvsM_v]; exact hrelE_ex.vals_mono0 h0c l hl hne }
  have harM_c : arM.length = h0.arena_cap.toNat := by rw [← hcapE]; exact harM_l
  obtain ⟨hcmpSM, hrefSM⟩ := compactRange_of_prefix_agree hcmpS
    (by rw [harE_l]; exact hst_cap) (by rw [harM_c]; exact hst_cap)
    (fun i hi => hpreM i (by omega))
  have hmwv : vsM.watch_vec = vsE.watch_vec := hvsM_unw .watch_vec (by decide)
  have hmws : vsM.watch_stk = vsE.watch_stk := hvsM_unw .watch_stk (by decide)
  have hltM : ∀ l < 2 * hE.cur_vars.toNat,
      WatchSliceLtOk start F_cur hE.cur_vars.toNat hE.arena_len.toNat vsM.arena
        vsM.watch_stk l (watchOff vsM.watch_vec l) (watchSize vsM.watch_vec l) := by
    intro l hl
    rw [hmwv, hmws]
    refine watchSliceLtOk_relocate (fun r hr hrlt => ?_) (fun _ _ => rfl) (hltE l hl)
    have hrc := compactRange_refs_lt hcmpS
      (by rw [hrelE_ex.cf.arena_len]; exact hst_al) r hr hrlt
    exact (arenaClauseRefs_mono_prefix (by rw [hrelE_ex.cf.arena_len]; exact hst_al)
      hcmpSM.arena r (hrefSM.1 ▸ hrc)).1
  have hst_inM : start < dst.toNat → start ∈ arenaClauseRefs vsM.arena dst.toNat := by
    intro hlt_s
    rcases (show start < first_red.toNat ∨ start = first_red.toNat by omega) with hsf | rfl
    · have hcf := compactRange_of_prefix_agree hcmpE_fr
        (by rw [harE_l]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le hfr_lt hdst_cap))
        (by rw [harM_c]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le hfr_lt hdst_cap)) hpreM
      have href_e := compactRange_refs_lt hcmpE_fr (by omega) start (hst_inE hlt_s) hsf
      exact (arenaClauseRefs_mono_prefix (Nat.le_of_lt hfr_lt)
        hcf.1.arena start (hcf.2.1 ▸ href_e)).1
    · exact hcmp_rsm.2.1
  have hlayM : WatchStackLayout hE.cur_vars.toNat hE.wlen.toNat vsM.watch_vec vsM.watch_stk := by
    rw [hmwv, hmws]; exact hlayE
  have hwEndM : CoreWitnessInv F0 F_cur (hE.set_arena_len dst) vsM := by
    simpa [BitVec.ofNat_toNat] using sweep_end_witness hwPre hrelM hpre_cl hpre_cv
      hpre_al hpre_ft hpre_inc (fun _ => hrelM.cf.dense_mode.trans hdm0) hcmp_rsm.1 hcmpSM
      hlayM hltM hst_dst hst_al hdst_lt_264
      (fun hc0 => by
        have hwE0 : CoreWitnessInv F0 F_cur (hE.set_arena_len dst) vsE := by
          simpa [BitVec.ofNat_toNat] using (hrootE hc0).1
        have hwatM : ModeWatchesInv F_cur hE.cur_vars.toNat dst.toNat
            hE.wlen.toNat hE.dense_mode vsM.arena vsM.watch_vec vsM.watch_stk := by
          unfold ModeWatchesInv
          rw [ite_eq_left (hrelM.cf.dense_mode.trans hdm0)]
          refine ⟨hlayM, fun l hl => watchSliceLtOk_to_watch (watchSliceLtOk_relocate
            (fun r hr hrlt => ?_) (fun _ _ => rfl) (hltM l hl))⟩
          have h1 := compactRange_refs_lt hcmpSM (by rw [hrelM.cf.arena_len]; exact hst_al)
            r hr hrlt
          exact (arenaClauseRefs_mono_prefix hst_dst hcmpSM.arena r h1).1
        have hte_lt : hE.trail_end.toNat ≤ (vsE.get .trail).length := by
          have h1 := hbE.trail_end_le; have h2 := hbE.cur_vars_le
          rw [hlenE .trail (by decide), show expectedArrLen hE .trail = hE.max_vars.toNat from rfl]
          omega
        have hrsn0 : ∀ v < hE.cur_vars.toNat,
            vsE.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
            vsM.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := fun v hv hff => by
          have hnl : ¬ MoveLiveRsn vsE.arena vsE.values vsE.reason first_red.toNat dst.toNat v :=
            fun hlv => by
              have h2 := hlv.2.1; rw [hff] at h2
              have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
          have hsp := hrsnsM v hv
          rw [ite_eq_right hnl] at hsp
          change rsnsM[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
          rw [hsp, hff]
        exact coreWitnessInv_zero_upd (hL := hE) hwE0 hc0 rfl rfl rfl rfl hdst_lt_264
          (hvsM_unw .values (by decide)) (hvsM_unw .level (by decide))
          (hvsM_unw .trail (by decide)) (hvsM_unw .trail_pos (by decide))
          (hvsM_unw .frame_trail (by decide)) hrsn0
          (by
            change ArenaClausesInv F_cur hE.cur_vars.toNat dst.toNat vsM.arena
            rw [hrelE_ex.cf.cur_vars]; exact hcmp_rsm.1.arena) hcmp_rsm.1.srch_ok hwatM)
      (fun hp0 => by
        obtain ⟨_, hclE, hv, hl, ht, htp, hte, _, hrm⟩ := hposE hp0
        have hp0' : 0 < h0.cur_level.toNat := Nat.lt_of_lt_of_le hp0 hrelE_ex.cl_le
        obtain ⟨hpv, hpl, hpt, hptp, hpte⟩ := hpre_pos hp0'
        exact ⟨hclE, (hvsM_unw .values (by decide)).trans (hv.trans hpv.symm),
          (hvsM_unw .level (by decide)).trans (hl.trans hpl.symm),
          (hvsM_unw .trail (by decide)).trans (ht.trans hpt.symm),
          (hvsM_unw .trail_pos (by decide)).trans (htp.trans hptp.symm),
          hte.trans hpte.symm, hcmp_rsm.2.2 hp0⟩)
  have hwokM : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena dst.toNat) vsM.arena hE.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l)) := by
    change ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs arM dst.toNat) arM hE.oom h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l))
    rw [hmwv, hmws, hrelE_ex.oom_eq]
    have hwok_st := sc_watchLargePairsOk_of_prefix hcmpS (Nat.le_refl _)
      (by rw [harE_l]; exact hst_cap) (by rw [harM_c]; exact hst_cap)
      (fun i hi => hpreM i (by omega)) hwokE
    exact sc_watchLargePairsOk_mono_refs hcmpSM hst_dst hwok_st
  have hltM_out : ∀ l < 2 * h0.cur_vars.toNat,
      ∀ pr ∈ Arena.arenaWatchLargePairs vsM.watch_stk
          (watchOff vsM.watch_vec l) (watchSize vsM.watch_vec l),
        pr.2.toNat < start := fun l hl pr hpr => by
    rw [hmwv, hmws] at hpr
    exact sc_wlp_lt_of_watchSliceLtOk (hltE l (by rw [hrelE_ex.cf.cur_vars]; exact hl)) pr hpr
  exact ⟨hlenM, hrelM, hwEndM, hwokM, hltM_out, hcmp_rsm.1, hcmp_rsm.2.1, hst_inM,
    fun hc0 hnu => by
      obtain ⟨hte, l, hl_lt, hv1, hv0⟩ := (hrootE hc0).2 hnu
      have hvsM_v : vsM.values = vsE.values := hvsM_unw .values (by decide)
      exact ⟨hte, l, hl_lt, by rw [hvsM_v]; exact hv1, hv0⟩,
    hnu_rootE, fun hp0 => by
      obtain ⟨hnu, hclE, hv, hl, ht, htp, hte, hu, _⟩ := hposE hp0
      exact ⟨hnu, hclE, (hvsM_unw .values (by decide)).trans hv,
        (hvsM_unw .level (by decide)).trans hl,
        (hvsM_unw .trail (by decide)).trans ht,
        (hvsM_unw .trail_pos (by decide)).trans htp, hte, hu⟩⟩

private abbrev PostClrInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 hPre : FullHdr) (vs0 vsPre : ArrVals) (R : Mem 64 → Prop) (start : Nat)
    (dst first_red : BitVec 64) (at_root unsat new_unit : Bool) (mC : Mem 64) : Prop :=
  ∃ (hC : FullHdr) (vsC : ArrVals) (rwC : Nat),
    DenseHdrBounds hC ∧ ArrLensOk hC sparseCollectArrs vsC ∧
    SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsC ∧
    (hC.oom = h0.oom ∨ (hC.cur_level = 0#64 ∧ hC.oom = 1#64)) ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsC.arena ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start start vsC.arena ∧
    WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
    (∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l)) ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsC.arena start) vsC.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
          (watchSize vsC.watch_vec l))) ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsC.arena dst.toNat) ∧
    SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwC hPre.trail_end.toNat
      vsPre.trail vsC.reason vsC.arena vsC.values hC.cur_level.toNat first_red ∧
    (unsat = true → hC.cur_level = 0#64) ∧
    (at_root = true → hC.cur_level = 0#64) ∧
    (hC.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hC.trail_end.toNat) ∧
        ∃ l < 2 * hC.cur_vars.toNat, vsC.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8))) ∧
    (new_unit = true → hC.cur_level = 0#64) ∧
    (0 < hC.cur_level.toNat → new_unit = false ∧ hC.cur_level = h0.cur_level ∧
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧
      hC.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat
        dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason vsC.arena vsPre.level
        vsPre.values) ∧
    (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC

private theorem postSweep_clr_to_moveInv
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hC : FullHdr} {vs0 vsPre vsC : ArrVals} {R : Mem 64 → Prop}
    {start pre_garb : Nat} {dst first_red : BitVec 64}
    {use_first_red unsat new_unit : Bool}
    (hb0 : DenseHdrBounds h0) (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_cl : hPre.cur_level = h0.cur_level) (hpre_inc : hPre.inconsistent = h0.inconsistent)
    (hpre_ft : vsPre.frame_trail = vs0.frame_trail) (hdm0 : h0.dense_mode = 0#64)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hst_dst : start ≤ dst.toNat) (hdst_al : dst.toNat ≤ h0.arena_len.toNat)
    (hpg_dst : pre_garb ≤ dst.toNat)
    (hpg_0 : use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0)
    (hunsat_F0 : unsat = true → F0.Unsat)
    (hbC : DenseHdrBounds hC) (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hrelC : SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsC)
    (hoomC : hC.oom = h0.oom ∨ (hC.cur_level = 0#64 ∧ hC.oom = 1#64))
    (hcmpCS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsC.arena)
    (hlayC : WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk)
    (hltC : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l))
    (hwokC : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsC.arena start) vsC.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
          (watchSize vsC.watch_vec l)))
    (hunsatC : unsat = true → hC.cur_level = 0#64)
    (hrootC : hC.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hC.trail_end.toNat) ∧
        ∃ l < 2 * hC.cur_vars.toNat, vsC.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))
    (hnu_rootC : new_unit = true → hC.cur_level = 0#64)
    (hposC : 0 < hC.cur_level.toNat → new_unit = false ∧ hC.cur_level = h0.cur_level ∧
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧
      hC.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat
        dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason vsC.arena vsPre.level
        vsPre.values)
    (arL : List (BitVec 32)) (mL : Mem 64)
    (harL_l : arL.length = h0.arena_cap.toNat)
    (hpre_s : ∀ i < start, arL[i]? = vsC.arena[i]?)
    (hcmpL : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat arL)
    (hstL : start < dst.toNat → start ∈ arenaClauseRefs arL dst.toNat)
    (hrmL : 0 < hC.cur_level.toNat →
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat
        dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason arL vsPre.level vsPre.values)
    (hfrL : FirstReducibleOk dst.toNat first_red arL)
    (hmL : (Eq ((hC.set_first_reducible first_red).At hp) ⋆
      ArrSet (hC.set_first_reducible first_red) sparseCollectArrs (vsC.set .arena arL) ⋆ R) mL) :
    PostMoveInv hp F0 F_cur h0 vs0 R start dst first_red pre_garb use_first_red unsat
      new_unit mL := by
  have hst_al : start ≤ h0.arena_len.toNat := Nat.le_trans hst_dst hdst_al
  have hst_cap : start ≤ h0.arena_cap.toNat := Nat.le_trans hst_al hb0.arena_len_le
  have hdst_lt_264 : dst.toNat < 2 ^ 64 := dst.isLt
  have hcapC : hC.arena_cap = h0.arena_cap :=
    (cfgEq_fields (hrelC.cf.cfg.trans (by
      change (hC.set_oom h0.oom).cfg = hC.cfg; exact set_oom_cfg_eq hC h0.oom))).1.symm
  have halC : hC.arena_len = h0.arena_len := by cases hC; exact hrelC.cf.arena_len
  have hcvC : hC.cur_vars = h0.cur_vars := by cases hC; exact hrelC.cf.cur_vars
  have harC_l : vsC.arena.length = h0.arena_cap.toNat := by
    rw [← hcapC]; exact hlenC .arena (by decide)
  have harL_c : arL.length = hC.arena_cap.toNat := by rw [hcapC]; exact harL_l
  let vsL := vsC.set .arena arL
  have hlenL : ArrLensOk hC sparseCollectArrs vsL := arrLensOk_sparse_set_arena hlenC harL_c
  have hrelL : SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsL :=
    { hrelC with
      ft_pos := fun hp =>
        (ArrVals.get_set_ne vsC (a := .arena) (b := .frame_trail) (by decide) arL).trans
          (hrelC.ft_pos hp),
      ll := (ArrVals.get_set_ne vsC (a := .arena) (b := .last_learned) (by decide) arL).trans
        hrelC.ll,
      unw := fun a ha => (ArrVals.get_set_ne vsC (a := .arena) (b := a)
        (fun h => ha (h ▸ by decide)) arL).trans (hrelC.unw a ha),
      vals_mono0 := fun h0c l hl => hrelC.vals_mono0 h0c l hl }
  obtain ⟨hcmpSL, href_s⟩ := compactRange_of_prefix_agree hcmpCS
    (by rw [harC_l]; exact hst_cap) (by rw [harL_l]; exact hst_cap) hpre_s
  have hltL : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsL.arena
        vsL.watch_stk l (watchOff vsL.watch_vec l)
        (watchSize vsL.watch_vec l) := fun l hl => by
    change WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat arL
      vsC.watch_stk l (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l)
    refine watchSliceLtOk_relocate (fun r hr hrlt => ?_) (fun _ _ => rfl) (hltC l hl)
    have hrc := compactRange_refs_lt hcmpCS (by rw [halC]; exact hst_al) r hr hrlt
    exact (arenaClauseRefs_mono_prefix (by rw [halC]; exact hst_al) hcmpSL.arena r
      (href_s.1 ▸ hrc)).1
  have hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)) :=
    sc_watchLargePairsOk_of_prefix hcmpCS (Nat.le_refl _)
      (by rw [harC_l]; exact hst_cap)
      (by rw [show vsL.arena = arL from rfl, harL_l]; exact hst_cap) hpre_s hwokC
  have hwokL_dst : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena dst.toNat) vsL.arena hC.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)) := by
    have hw0 := sc_watchLargePairsOk_mono_refs hcmpSL hst_dst hwokL
    intro l hl; refine ⟨(hw0 l hl).1, fun pr hpr => ?_⟩
    have hpr0 := (hw0 l hl).2 pr hpr
    refine ⟨hpr0.1, hpr0.2.1, fun hCc hng => hpr0.2.2 ?_ hng⟩
    rcases hoomC with h | ⟨_, h1⟩
    · exact h ▸ hCc
    · rw [h1] at hCc; exact absurd hCc (by decide)
  have hltL_out : ∀ l < 2 * h0.cur_vars.toNat,
      ∀ pr ∈ Arena.arenaWatchLargePairs vsL.watch_stk
          (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l),
        pr.2.toNat < start := fun l hl pr hpr =>
    sc_wlp_lt_of_watchSliceLtOk (hltL l (by rw [hcvC]; exact hl)) pr hpr
  have hwEndL : CoreWitnessInv F0 F_cur (hC.set_arena_len dst) vsL := by
    by_cases hC_pos : 0 < hC.cur_level.toNat
    · have hom_eq : hC.oom = h0.oom := by
        rcases hoomC with h | ⟨hc0, _⟩
        · exact h
        · rw [hc0] at hC_pos; exact absurd hC_pos (Nat.lt_irrefl _)
      have hrelL_ex := sweepHdrRel_of_set_oom hom_eq hrelL
      simpa [BitVec.ofNat_toNat] using sweep_end_witness hwPre hrelL_ex hpre_cl hpre_cv
        hpre_al hpre_ft hpre_inc (fun _ => hrelL_ex.cf.dense_mode.trans hdm0) hcmpL hcmpSL
        hlayC hltL hst_dst hst_al hdst_lt_264
        (fun hc0 => by rw [hc0] at hC_pos; exact absurd hC_pos (Nat.lt_irrefl _))
        (fun hp0' => by
          obtain ⟨_, hclC, hv, hl, ht, htp, hte, _, _⟩ := hposC hp0'
          obtain ⟨hpv, hpl, hpt, hptp, hpte⟩ :=
            hpre_pos (Nat.lt_of_lt_of_le hp0' hrelL_ex.cl_le)
          exact ⟨hclC, by change vsC.values = _; rw [hv, hpv],
            by change vsC.level = _; rw [hl, hpl], by change vsC.trail = _; rw [ht, hpt],
            by change vsC.trail_pos = _; rw [htp, hptp], hte.trans hpte.symm, hrmL hp0'⟩)
    · have hC_cl0 : hC.cur_level = 0#64 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_not_pos hC_pos)
      have hwC0 : CoreWitnessInv F0 F_cur (hC.set_arena_len dst) vsC := by
        simpa [BitVec.ofNat_toNat] using (hrootC hC_cl0).1
      have hwatL : ModeWatchesInv F_cur hC.cur_vars.toNat dst.toNat
          hC.wlen.toNat hC.dense_mode vsL.arena vsL.watch_vec vsL.watch_stk := by
        unfold ModeWatchesInv
        have hdmC : hC.dense_mode = 0#64 := by
          have h1 := hrelC.cf.dense_mode; cases hC; exact h1.trans hdm0
        rw [ite_eq_left hdmC]
        refine ⟨hlayC, fun l hl => watchSliceLtOk_to_watch (watchSliceLtOk_relocate
          (fun r hr hrlt => ?_) (fun _ _ => rfl) (hltL l hl))⟩
        have h1 := compactRange_refs_lt hcmpSL (by rw [halC]; exact hst_al) r hr hrlt
        exact (arenaClauseRefs_mono_prefix hst_dst hcmpSL.arena r h1).1
      simpa [BitVec.ofNat_toNat] using
        coreWitnessInv_zero_upd (hL := hC) (vsL := vsL) hwC0 hC_cl0 rfl rfl rfl rfl
          hdst_lt_264 rfl rfl rfl rfl rfl (fun _ _ hff => hff)
          (by change ArenaClausesInv F_cur hC.cur_vars.toNat dst.toNat arL
              rw [hcvC]; exact hcmpL.arena)
          hcmpL.srch_ok hwatL
  exact ⟨hpg_dst, hpg_0, hC, vsL, hbC, hlenL, hrelL, hoomC,
    fun hu => ⟨hunsatC hu, hunsat_F0 hu⟩, hwEndL, hwokL_dst, hltL_out, hcmpL, hstL,
    fun hc0 hnu => (hrootC hc0).2 hnu, hnu_rootC, fun hp0 => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := hposC hp0
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hfrL, hmL⟩

private theorem postSweep_clr_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp arPtr : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hC : FullHdr} {vs0 vsPre vsC : ArrVals} {R : Mem 64 → Prop}
    {start rwC pre_garb : Nat} {dst first_red : BitVec 64}
    {use_first_red unsat new_unit : Bool} {Js_ex : Cont []} {mC1 : Mem 64}
    (harPtr : arPtr = h0.arena) (hb0 : DenseHdrBounds h0)
    (hdst_cap : dst.toNat ≤ h0.arena_cap.toNat)
    (_hcapC : hC.arena_cap = h0.arena_cap) (harC_l : vsC.arena.length = h0.arena_cap.toNat)
    (hrelC : SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsC)
    (hcmpCD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsC.arena)
    (hst_inC : start < dst.toNat → start ∈ arenaClauseRefs vsC.arena dst.toNat)
    (hfrC : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwC hPre.trail_end.toNat
      vsPre.trail vsC.reason vsC.arena vsC.values hC.cur_level.toNat first_red)
    (hrmC : 0 < hC.cur_level.toNat →
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat
        dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason vsC.arena vsPre.level
        vsPre.values)
    (hfr_lt : first_red.toNat < dst.toNat)
    (hmC1 : (Eq ((hC.set_first_reducible first_red).At hp) ⋆
      ArrSet (hC.set_first_reducible first_red) sparseCollectArrs vsC ⋆ R) mC1)
    (hclr_pre : ∀ (arL : List (BitVec 32)) (mL : Mem 64),
      arL.length = h0.arena_cap.toNat → (∀ i < start, arL[i]? = vsC.arena[i]?) →
      CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat arL →
      (start < dst.toNat → start ∈ arenaClauseRefs arL dst.toNat) →
      (0 < hC.cur_level.toNat →
        SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat
          dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason arL vsPre.level vsPre.values) →
      FirstReducibleOk dst.toNat first_red arL →
      (Eq ((hC.set_first_reducible first_red).At hp) ⋆
        ArrSet (hC.set_first_reducible first_red) sparseCollectArrs (vsC.set .arena arL) ⋆ R) mL →
      PostMoveInv hp F0 F_cur h0 vs0 R start dst first_red pre_garb use_first_red unsat
        new_unit mL)
    (hJs_ex : ∀ (x : Tup Val []) (mM : Mem 64),
      PostMoveInv hp F0 F_cur h0 vs0 R start dst first_red pre_garb use_first_red unsat
        new_unit mM → wp Γ Q X (Expr.jump Js_ex x) mM) :
    wp Γ Q X
      (Expr.group
        (fun (Js_2 : Tup Cont [[i64]]) =>
          Blocks.cons (fun p => postSweepClrBody arPtr dst Js_ex Js_2.fst p) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var first_red, ())) mC1 := by
  let hC1 := hC.set_first_reducible first_red
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by
    have := hb0.arena_cap_lt; unfold dimacsBound at this; omega
  cases hfrC with
  | none heq =>
    rw [heq] at hfr_lt; have : (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 := rfl; omega
  | some hsome =>
    obtain ⟨hs_fr, _, _, _, hmvC, hfr_inC, _⟩ := hsome
    let arenaRest := sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag))
    have hsub_ar : ([.arena] : List ArrayFieldTag) ⊆ sparseCollectArrs := by decide
    have hnd_ar1 : ([.arena] : List ArrayFieldTag).Nodup := by decide
    have hC1_ar_eq : hC1.arena = arPtr := by
      have hc1_c : hC1.CfgEq hC := rfl
      have hco_c : (hC.set_oom h0.oom).CfgEq hC := set_oom_cfg_eq hC h0.oom
      exact (cfgEq_fields ((hc1_c.trans hco_c.symm).trans hrelC.cf.cfg.symm)).2.1.trans harPtr.symm
    have hmC_carve : (array (t := i32) arPtr vsC.arena ⋆ PostClrTailBox hp hC1 vsC R) mC1 := by
      have hm := hmC1
      rw [ArrSet.carve [.arena] hsub_ar sparseCollectArrs_nodup hnd_ar1,
        ArrSet.cons, ArrSet.nil, arrAtom_eq_array] at hm
      dsimp only [ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get] at hm
      rw [hC1_ar_eq] at hm
      rw [postClrTailBox_eq]; fperm hm
    have pack_arC : ∀ (arL : List (BitVec 32)) (mL : Mem 64),
        (array (t := i32) arPtr arL ⋆ PostClrTailBox hp hC1 vsC R) mL →
        (Eq (hC1.At hp) ⋆ ArrSet hC1 sparseCollectArrs (vsC.set .arena arL) ⋆ R) mL := by
      intro arL mL hmL
      rw [postClrTailBox_eq] at hmL
      have hrest_eq : ArrSet hC1 arenaRest vsC = ArrSet hC1 arenaRest (vsC.set .arena arL) :=
        ArrSet.congr_vals fun a ha =>
          (ArrVals.get_set_ne vsC (a := .arena) (b := a) (fun e => by
            have h2 := (List.mem_filter.mp ha).2; subst e; simp at h2) arL).symm
      rw [ArrSet.carve [.arena] hsub_ar sparseCollectArrs_nodup hnd_ar1, ← hrest_eq,
        ArrSet.cons, ArrSet.nil, arrAtom_eq_array]
      dsimp only [ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
      rw [hC1_ar_eq]; fperm hmL
    refine wp_while_state (fun cp : Nat => (BitVec.ofNat 64 cp, PUnit.unit))
      (fun cp => dst.toNat - cp)
      (fun cp mL =>
        first_red.toNat ≤ cp ∧ cp ≤ dst.toNat ∧
        ∃ (arL : List (BitVec 32)) (rwRem : Nat),
          arL.length = h0.arena_cap.toNat ∧
          (∀ i < first_red.toNat, arL[i]? = vsC.arena[i]?) ∧
          (∀ i, cp ≤ i → i < dst.toNat → arL[i]? = vsC.arena[i]?) ∧
          MoveRangeChain vsC.arena cp dst.toNat rwRem ∧
          CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat arL ∧
          (0 < hC.cur_level.toNat →
            SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat
              hPre.arena_len.toNat dst.toNat vsPre.trail vsPre.reason vsPre.arena
              vsC.reason arL vsPre.level vsPre.values) ∧
          arenaClauseRefs arL dst.toNat = arenaClauseRefs vsC.arena dst.toNat ∧
          (cp < dst.toNat → cp ∈ arenaClauseRefs arL dst.toNat) ∧
          (array (t := i32) arPtr arL ⋆ PostClrTailBox hp hC1 vsC R) mL) ?_ ?_
    · intro _ hLoop
      sym =>
        fsteps_nogrp
        ftactic =>
          have hfr_id : BitVec.ofNat 64 first_red.toNat = first_red := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt first_red.isLt]
          rw [← hfr_id]
          exact hLoop first_red.toNat _ ⟨Nat.le_refl _, Nat.le_of_lt hfr_lt,
            vsC.arena, rwC, harC_l, fun _ _ => rfl, fun _ _ _ => rfl, hmvC,
            hcmpCD, hrmC, rfl, fun _ => hfr_inC, hmC_carve⟩
    · intro _ cp mL ⟨hfr_cp, hcp_le, arL, rwRem, harL_l, hpreL, htailL, hmvRem,
        hcmpL, hrmL, hrefsL, hcp_inL, hmL⟩ hLoop
      unfold postSweepClrBody
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcp_lt : cp < dst.toNat := by first | omega | bv_omega
            have hcp_in' := hcp_inL hcp_lt
            have h3 := moveRangeChain_three_le hmvRem hcp_lt
            have hcp_bd : cp < arL.length := by omega
            have hcp2_bd : cp + 2 < arL.length := by omega
            have hstep := nonroot_clear_rsn_step (hE := hC) hs_fr hfr_cp hcp_lt
              hdst_cap harL_l harC_l hpreL htailL hmvRem hcmpL hrmL hrefsL hcp_in' rfl
            rcases hstep with ⟨h1, h2, h3', h4, h5, ⟨rwR', h6⟩, h7, h8, h9, h10⟩
            have hsz_lt : (arL[cp + 2]'hcp2_bd).toNat < 2 ^ 29 := by omega
            have h1' : (BitVec.ofNat 64 cp + (3 : BitVec 64)).toNat = cp + 3 := by
              change (BitVec.ofNat 64 cp + BitVec.ofNat 64 3).toNat = cp + 3
              rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have h2' : ((arL[cp + 2]'hcp2_bd).setWidth 64).toNat =
                (arL[cp + 2]'hcp2_bd).toNat :=
              Lib.BvIndex.bv32_zext64_toNat _
            sym =>
              fsteps_nogrp
              · ftactic => rw [h1', h2']; omega
              · ftactic =>
                  rw [h1', h2']
                  rename_i hm_s; fold_pk at hm_s
                  refine ⟨h1, h2, _, rwR', h3', h4, h5, h6, h7, h8, h9, h10, by fperm hm_s⟩
        · ftactic =>
            have hcp_eq : cp = dst.toNat := by first | omega | bv_omega
            subst hcp_eq
            have hstL : start < dst.toNat → start ∈ arenaClauseRefs arL dst.toNat :=
              fun hlt_s => hrefsL.symm ▸ hst_inC hlt_s
            exact hJs_ex () mL (hclr_pre arL mL harL_l
              (fun i hi => hpreL i (by omega)) hcmpL hstL hrmL (Or.inr (hrefsL.symm ▸ hfr_inC))
              (pack_arC arL mL hmL))

public theorem postSweep_wp (Γ : Env)
    (hMoveRed : Γ.Has "kissat_move_redundant_clauses_to_end" moveEndSpec)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec)
    (hp arPtr : BitVec 64) (mE : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 vsPre : ArrVals)
    (R : Mem 64 → Prop) (start : Nat) (dst first_red irred redd : BitVec 64)
    (pre_garb : Nat) (use_first_red at_root has_iar unsat new_unit : Bool) (harPtr : arPtr =
        h0.arena)
    (hb0 : DenseHdrBounds h0) (hcap_b : h0.scratch_cap.toNat < dimacsBound)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hpre_al : hPre.arena_len = h0.arena_len) (hpre_cl : hPre.cur_level = h0.cur_level)
    (hpre_inc : hPre.inconsistent = h0.inconsistent) (hpre_ft : vsPre.frame_trail = vs0.frame_trail)
    (hdm0 : h0.dense_mode = 0#64)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hexit : SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst first_red irred redd pre_garb
      use_first_red at_root has_iar unsat new_unit mE)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SparseCollectHdrFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
      (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.arena_garbage.toNat ≤ h'.arena_len.toNat →
      (use_first_red = false → h0.cur_level = 0#64 → h'.arena_garbage = 0#64) →
      h'.cur_level.toNat ≤ h0.cur_level.toNat →
      (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
      (0 < h'.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h0.cur_level ∧
        vs'.values = vs0.values ∧ vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧
        vs'.trail_pos = vs0.trail_pos ∧ h'.trail_end = h0.trail_end ∧
        h'.unflushed = h0.unflushed) →
      (h0.cur_level = 0#64 → h0.trail_end.toNat ≤ h'.trail_end.toNat) →
      (r = 1#64 → h'.cur_level = 0#64 ∧
        (h0.cur_level = 0#64 → h0.trail_end.toNat < h'.trail_end.toNat)) →
      (h0.cur_level = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
        vs0.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs0.values[l]?) →
      (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
        vs'.values[l]?.getD 0#8 = 1#8 ∧
        (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) →
      (r = 2#64 → F0.Unsat) → (r = 3#64 → h'.oom ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (postSweepAst hp arPtr (BitVec.ofNat 64 start) dst first_red (BitVec.ofNat 64 pre_garb) irred
        redd at_root has_iar unsat new_unit) mE := by
  unfold postSweepAst
  obtain ⟨hst_dst, hdst_al, hpg_le, hpg_0, hhas_iar, hunsat_F0, hE, vsE, rwE, hbE, hlenE, hrelE,
    hoomE, hcmpD, hcmpS, hlayE, hltE, hwokE, hst_inE, hfrE, hunsat_cl0, hat_rootE, hrootE,
    hnu_rootE, hposE, hmE⟩ := hexit
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_al hb0.arena_len_le
  have hdk : 0 < start → hE.dense_mode = 0#64 := fun _ => hrelE.cf.dense_mode.trans hdm0
  have hst_al : start ≤ h0.arena_len.toNat := Nat.le_trans hst_dst hdst_al
  have hst_cap : start ≤ h0.arena_cap.toNat := Nat.le_trans hst_al hb0.arena_len_le
  have hdst_lt_264 : dst.toNat < 2 ^ 64 := dst.isLt
  have hpg_dst : pre_garb ≤ dst.toNat := Nat.le_trans hpg_le hst_dst
  refine wp_join_state (fun _ : BitVec 64 => PUnit.unit)
    (fun fredOut mM => PostMoveInv hp F0 F_cur h0 vs0 R start dst fredOut pre_garb use_first_red
      unsat new_unit mM) ?_ ?_
  · rintro _ fredOut mM hpostM
    exact postMoveJoin_wp Γ hRewatch hp mM Q X h0 F0 F_cur vs0 R start dst fredOut irred redd
      pre_garb use_first_red unsat new_unit hb0 hdm0 hst_dst hdst_al hpostM hQ
  · intro Js hJs
    refine wp_join_state (fun _ : Unit => ())
      (fun _ mC => PostClrInv hp F0 F_cur h0 hPre vs0 vsPre R start dst first_red at_root unsat
        new_unit mC) ?_ ?_
    · rintro _ ⟨⟩ mC ⟨hC, vsC, rwC, hbC, hlenC, hrelC, hoomC, hcmpCD, hcmpCS, hlayC, hltC,
        hwokC, hst_inC, hfrC, hunsatC, hat_rootC, hrootC, hnu_rootC, hposC, hmC⟩
      let hC1 := hC.set_first_reducible first_red
      have hcapC : hC.arena_cap = h0.arena_cap :=
        (cfgEq_fields (hrelC.cf.cfg.trans (by
          change (hC.set_oom h0.oom).cfg = hC.cfg; exact set_oom_cfg_eq hC h0.oom))).1.symm
      have harC_l : vsC.arena.length = h0.arena_cap.toNat := by
        rw [← hcapC]; exact hlenC .arena (by decide)
      have hclr_pre := postSweep_clr_to_moveInv (hp := hp) (R := R) (first_red := first_red)
        hb0 hwPre hpre_cv hpre_al hpre_cl hpre_inc hpre_ft hdm0 hpre_pos hst_dst hdst_al hpg_dst
        hpg_0 hunsat_F0 hbC hlenC hrelC hoomC hcmpCS hlayC hltC hwokC hunsatC hrootC hnu_rootC
        hposC
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_state (fun _ : Unit => ())
            (fun _ mM => PostMoveInv hp F0 F_cur h0 vs0 R start dst first_red pre_garb
              use_first_red unsat new_unit mM) ?_ ?_
          · rintro _ ⟨⟩ mM hM
            sym => fsteps_nogrp; ftactic => exact hJs first_red mM hM
          · intro Js_ex hJs_ex
            have hvs_id : vsC.set .arena vsC.arena = vsC := by cases vsC; rfl
            have hfrC_ok : FirstReducibleOk dst.toNat first_red vsC.arena := by
              cases hfrC with
              | none heq => exact Or.inl heq
              | some hs => exact Or.inr hs.2.2.2.2.2.1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hat_t : at_root = true := by assumption
                  exact hJs_ex () _ (hclr_pre vsC.arena _ harC_l (fun _ _ => rfl)
                    hcmpCD hst_inC (fun hp0 => by
                      have hcl0 := hat_rootC hat_t
                      rw [hcl0] at hp0; exact absurd hp0 (Nat.lt_irrefl _))
                    hfrC_ok (by
                      rw [hvs_id, ArrSet.congr_hdr (h := hC.set_first_reducible first_red)
                        (h' := hC) rfl]; fperm))
              · ftactic =>
                  have hfr_lt : first_red.toNat < dst.toNat := by bv_omega
                  exact postSweep_clr_loop_wp harPtr hb0 hdst_cap hcapC harC_l hrelC hcmpCD
                    hst_inC hfrC (fun hp0 => (hposC hp0).2.2.2.2.2.2.2.2) hfr_lt
                    (by
                      rw [ArrSet.congr_hdr (h := hC.set_first_reducible first_red)
                        (h' := hC) rfl]; fperm)
                    hclr_pre hJs_ex
              · ftactic =>
                  exact hJs_ex () _ (hclr_pre vsC.arena _ harC_l (fun _ _ => rfl)
                    hcmpCD hst_inC (fun hp0 => (hposC hp0).2.2.2.2.2.2.2.2)
                    hfrC_ok (by
                      rw [hvs_id, ArrSet.congr_hdr (h := hC.set_first_reducible first_red)
                        (h' := hC) rfl]; fperm))
    · intro Js_1 hJs1
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hJs1 () mE ⟨hE, vsE, rwE, hbE, hlenE, hrelE, hoomE, hcmpD, hcmpS,
              hlayE, hltE, hwokE, hst_inE, hfrE, hunsat_cl0, hat_rootE, hrootE, hnu_rootE, hposE,
              by fperm⟩
        · ftactic =>
            have huns_f : unsat = false := by assumption
            have hoom0 : hE.oom = 0#64 := by assumption
            have hfr_lt : first_red.toNat < dst.toNat := by bv_omega
            cases hfrE with
            | none heq =>
              rw [heq] at hfr_lt; have : (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 := rfl
              omega
            | some hsome =>
              obtain ⟨hs_fr, _, hcmpE_fr, hrw_pos, hmvE, hfr_inE, hrmkE⟩ := hsome
              have hrelE_ex : SweepHdrRel h0 hE vs0 vsE := by
                have hom : hE.oom = h0.oom := by
                  rcases hoomE with h1 | ⟨_, h1⟩
                  · exact h1
                  · rw [hoom0] at h1; exact absurd h1 (by decide)
                exact sweepHdrRel_of_set_oom hom hrelE
              have hwEndE : CoreWitnessInv F0 F_cur (hE.set_arena_len dst) vsE := by
                simpa [BitVec.ofNat_toNat] using sweep_end_witness hwPre hrelE_ex hpre_cl hpre_cv
                  hpre_al hpre_ft hpre_inc hdk hcmpD hcmpS hlayE hltE hst_dst hst_al
                  hdst_lt_264 (fun hc0 => by simpa [BitVec.ofNat_toNat] using (hrootE hc0).1)
                  (fun hp0 => by
                    obtain ⟨_, hclE, hv, hl, ht, htp, hte, _, hrm⟩ := hposE hp0
                    have hp0' : 0 < h0.cur_level.toNat := Nat.lt_of_lt_of_le hp0 hrelE_ex.cl_le
                    obtain ⟨hpv, hpl, hpt, hptp, hpte⟩ := hpre_pos hp0'
                    exact ⟨hclE, by change vsE.values = _; rw [hv, hpv],
                      by change vsE.level = _; rw [hl, hpl],
                      by change vsE.trail = _; rw [ht, hpt],
                      by change vsE.trail_pos = _; rw [htp, hptp],
                      hte.trans hpte.symm, hrm⟩)
              have heo_c : (hE.set_oom h0.oom).CfgEq hE := set_oom_cfg_eq hE h0.oom
              have hcapE : hE.arena_cap = h0.arena_cap :=
                (cfgEq_fields (hrelE.cf.cfg.trans heo_c)).1.symm
              have hscE : hE.scratch_cap = h0.scratch_cap :=
                (cfgEq_fields (hrelE.cf.cfg.trans heo_c)).2.2.symm
              have harE_l : vsE.arena.length = h0.arena_cap.toNat := by
                rw [← hcapE]; exact hlenE .arena (by decide)
              have hmvPre : MoveEndPre hE vsE.arena vsE.scratch_buf vsE.reason vsE.values
                  first_red.toNat dst.toNat rwE := by
                have hmv_lt := hbE.max_vars_lt
                have hcv_le := hbE.cur_vars_le
                have hvl : vsE.values.length = 2 * hE.max_vars.toNat := hlenE .values (by decide)
                have hrl : vsE.reason.length = hE.max_vars.toNat := hlenE .reason (by decide)
                have h2db : 2 * dimacsBound = 2 ^ 29 := by rw [hdb]
                have h4db : 4 * dimacsBound = 2 ^ 30 := by rw [hdb]
                refine ⟨hfr_lt, by rw [hcapE]; exact hdst_cap, hbE.arena_cap_lt,
                  hlenE .arena (by decide),
                  by rw [hscE]; exact Nat.lt_trans hcap_b (by rw [hdb]; omega),
                  hlenE .scratch_buf (by decide),
                  by omega, by omega, by omega, by omega, by omega, hrw_pos, hmvE,
                  fun l hl => hwEndE.vals_domain l hl,
                  moveRedRsnUnique_of_core hwEndE (by omega)⟩
              sym =>
                fcall (moveEndSparseSpec_of_spec hMoveRed)
                · ftactic =>
                    rename_i arM scrM rsnsM fredM rwOut mM hpostM hfredM
                    let vsM := ((vsE.set .arena arM).set .scratch_buf scrM).set .reason rsnsM
                    obtain ⟨harM_l, hscrM_l, hrsnM_l, hpreM, hmvM, hblkM, hrsnsM⟩ := hpostM
                    obtain ⟨hlenM, hrelM, hwEndM, hwokM, hltM, hcmpM, hfr_inM, hst_inM, hrootM,
                      hnuM, hposM⟩ :=
                      postSweep_move_witness hb0 hwPre hpre_cv hpre_al hpre_cl hpre_inc hpre_ft hdm0
                        hpre_pos hst_dst hdst_al hbE hlenE hrelE_ex hcmpD hcmpS hlayE hltE hwokE
                        hst_inE hrootE hnu_rootE hposE hfr_lt hs_fr hcmpE_fr hmvE hfr_inE hrmkE
                        hcapE harE_l harM_l hscrM_l hrsnM_l hpreM hmvM hblkM hrsnsM
                    have hfredM_ok : FirstReducibleOk dst.toNat fredM vsM.arena :=
                      hfredM.imp id (fun hrc => refInChain_in_refs hcmpM.arena hfr_inM hrc)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hJs fredM mM ⟨hpg_dst, hpg_0, hE, vsM, hbE, hlenM,
                          { hrelM with cf := hrelE.cf, oom_eq := by cases hE; rfl },
                          Or.inl hrelM.oom_eq,
                          fun hu => ⟨hunsat_cl0 hu, hunsat_F0 hu⟩, hwEndM, hwokM, hltM, hcmpM,
                          hst_inM, hrootM, hnuM, hposM, hfredM_ok, by fperm⟩
        · ftactic =>
            exact hJs1 () mE ⟨hE, vsE, rwE, hbE, hlenE, hrelE, hoomE, hcmpD, hcmpS,
              hlayE, hltE, hwokE, hst_inE, hfrE, hunsat_cl0, hat_rootE, hrootE, hnu_rootE, hposE,
              by fperm⟩
        · ftactic =>
            exact hJs1 () mE ⟨hE, vsE, rwE, hbE, hlenE, hrelE, hoomE, hcmpD, hcmpS,
              hlayE, hltE, hwokE, hst_inE, hfrE, hunsat_cl0, hat_rootE, hrootE, hnu_rootE, hposE,
              by fperm⟩
        · ftactic =>
            exact hJs1 () mE ⟨hE, vsE, rwE, hbE, hlenE, hrelE, hoomE, hcmpD, hcmpS,
              hlayE, hltE, hwokE, hst_inE, hfrE, hunsat_cl0, hat_rootE, hrootE, hnu_rootE, hposE,
              by fperm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
