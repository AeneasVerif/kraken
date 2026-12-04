/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPhases
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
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
open Std.Sat Std.ExtHashMap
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

/-! ## 0. Compact QBE AST Shorthands -/

public abbrev qAdd (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) } k
public abbrev qMul (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) } k
public abbrev qAdd32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32, args := (a, b, ()) } k
public abbrev qAnd32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (a, b, ()) } k
public abbrev qOr32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (a, b, ()) } k
public abbrev qNot32 (a : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32], code := OpCode.not i32, args := (a, ()) } k
public abbrev qLshr1 (a : Val i32) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var a, Arg.imm 1, ()) } k
public abbrev qCmp (c : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp c i64 Ty.bool rfl, args := (a, b, ()) } k
public abbrev qCmp32 (c : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp c i32 Ty.bool rfl, args := (a, b, ()) } k
public abbrev qZext (a : Val i32) (k : Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var a, ()) } k
public abbrev qTrunc (a : Val i64) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var a, ()) } k
public abbrev qIdx (ar off : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  qMul off (Arg.imm 4) fun p => qAdd ar (Arg.var p.fst) k

/-! ## 1. Post-Sweep Invariants & ASTs -/

public theorem set_oom_cfg_eq (h : FullHdr) (x : BitVec 64) : (h.set_oom x).cfg = h.cfg := by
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

public abbrev SweepHdrShape (h0 hL : FullHdr) : Prop :=
  hL = collectSweepClauseHdr h0 hL.unassigned hL.unflushed hL.trail_end hL.wlen hL.wusable
    hL.num_binary hL.oom

public abbrev SweepExitInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 hPre : FullHdr) (vs0 vsPre : ArrVals) (R : Mem 64 → Prop) (start : Nat)
    (dst first_red _irred _redd : BitVec 64) (has_iar unsat new_unit : Bool)
    (mE : Mem 64) : Prop :=
  start ≤ dst.toNat ∧ dst.toNat ≤ h0.arena_len.toNat ∧
  (has_iar = true → first_red ≠ 0xFFFFFFFF#64) ∧
  (unsat = true → h0.cur_level = 0#64 ∧ F0.Unsat) ∧
  ∃ (hE : FullHdr) (vsE : ArrVals) (rwE : Nat),
    SweepHdrShape h0 hE ∧
    DenseHdrBounds hE ∧ ArrLensOk hE sparseCollectArrs vsE ∧
    SweepHdrRel h0 (hE.set_oom h0.oom) vs0 vsE ∧
    (unsat = false → hE.oom = h0.oom ∨ (h0.cur_level = 0#64 ∧ hE.oom = 1#64)) ∧
    CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsE.arena ∧
    CompactPrefixOk F_cur h0.cur_vars.toNat start vsE.arena ∧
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
      vsPre.trail vsE.reason vsE.arena vsE.values h0.cur_level.toNat first_red ∧
    (h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hE.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsE ∧
      (new_unit = true → h0.trail_end.toNat < hE.trail_end.toNat)) ∧
    (0 < h0.cur_level.toNat → new_unit = false ∧
      vsE.values = vs0.values ∧ vsE.level = vs0.level ∧ vsE.trail = vs0.trail ∧
      vsE.trail_pos = vs0.trail_pos ∧ hE.trail_end = h0.trail_end ∧
      hE.unflushed = h0.unflushed ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat hPre.arena_len.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsE.reason vsE.arena) ∧
    (Eq (hE.At hp) ⋆ ArrSet hE sparseCollectArrs vsE ⋆ R) mE

private abbrev PostMoveInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (start : Nat)
    (dst fredOut : BitVec 64) (unsat new_unit : Bool) (mM : Mem 64) : Prop :=
  ∃ (hM : FullHdr) (vsM : ArrVals),
    SweepHdrShape h0 hM ∧ DenseHdrBounds hM ∧ ArrLensOk hM sparseCollectArrs vsM ∧
    SweepHdrRel h0 (hM.set_oom h0.oom) vs0 vsM ∧
    (unsat = false → hM.oom = h0.oom ∨ (h0.cur_level = 0#64 ∧ hM.oom = 1#64)) ∧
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
    CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsM.arena ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsM.arena dst.toNat) ∧
    (h0.cur_level = 0#64 → start = 0 ∧
      (new_unit = true → h0.trail_end.toNat < hM.trail_end.toNat)) ∧
    (0 < h0.cur_level.toNat → new_unit = false ∧
      vsM.values = vs0.values ∧ vsM.level = vs0.level ∧ vsM.trail = vs0.trail ∧
      vsM.trail_pos = vs0.trail_pos ∧ hM.trail_end = h0.trail_end ∧
      hM.unflushed = h0.unflushed) ∧
    (Eq ((hM.set_first_reducible fredOut).At hp) ⋆
      ArrSet (hM.set_first_reducible fredOut) sparseCollectArrs vsM ⋆ R) mM

public abbrev postSweepClrBody (arPtr dst : Val i64) (Js_exit : Cont []) (Js_loop : Cont [i64])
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

public abbrev postMoveJoinAst (hp startVal dst irred redd : Val i64)
    (unsat new_unit : Val Ty.bool) : Expr Val Cont [i64] :=
  qAdd (Arg.var hp) (Arg.imm 48) fun p_12 => Expr.store (Arg.var dst) (Arg.var p_12.fst)
  (qAdd (Arg.var hp) (Arg.imm 472) fun p_13 => Expr.store (t := i64) (Arg.imm 0) (Arg.var p_13.fst)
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

public abbrev postSweepAst (hp arPtr startVal dst first_red irred redd : Val i64)
    (at_root has_iar unsat new_unit : Val Ty.bool) : Expr Val Cont [i64] :=
  Expr.group
    (fun (_ : Tup Cont [[]]) =>
      Blocks.cons
        (fun (_ : Tup Val []) => postMoveJoinAst hp startVal dst irred redd unsat new_unit)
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

private theorem postMoveJoin_wp (Γ : Env)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec)
    (hp : BitVec 64) (mM : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (start : Nat) (dst fredOut irred redd : BitVec 64)
    (unsat new_unit : Bool)
    (hb0 : DenseHdrBounds h0) (hdm0 : h0.dense_mode = 0#64)
    (hst_dst : start ≤ dst.toNat) (hdst_al : dst.toNat ≤ h0.arena_len.toNat)
    (hunsat_root : unsat = true → h0.cur_level = 0#64 ∧ F0.Unsat)
    (hpostM : PostMoveInv hp F0 F_cur h0 vs0 R start dst fredOut unsat new_unit mM)
    (hQ : ∀ (r unass' unfl' te' alen' wlen' wu' fred' ni' nr' nb' oom' : BitVec 64)
      (vs' : ArrVals) (m' : Mem 64),
      let h' := sparseCollectHdr h0 unass' unfl' te' alen' wlen' wu' fred' ni' nr' nb' oom'
      DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
      (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h0.trail_end.toNat ≤ te'.toNat → (r = 0#64 ∨ r = 1#64 → oom' = 0#64) →
      (0 < h0.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ vs'.values = vs0.values ∧
        vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧ vs'.trail_pos = vs0.trail_pos ∧
        te' = h0.trail_end ∧ unfl' = h0.unflushed) →
      (r = 1#64 → h0.cur_level = 0#64 ∧ h0.trail_end.toNat < te'.toNat) →
      (r = 2#64 → h0.cur_level = 0#64 ∧ F0.Unsat) → (r = 3#64 → oom' ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (postMoveJoinAst hp (BitVec.ofNat 64 start) dst irred redd unsat new_unit) mM := by
  obtain ⟨hM, vsM, hM_sh, hbM, hlenM, hrelM, hoomM, hwEnd, hwokM, hltM, hcmpM,
    hst_inM, hrootM, hposM, hmM⟩ := hpostM
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_al hb0.arena_len_le
  have hst_lt_264 : start < 2 ^ 64 := by
    have := hb0.arena_cap_lt; have := hb0.arena_len_le; omega
  let hM1 := hM.set_first_reducible fredOut
  let hS := (((hM1.set_arena_len dst).set_arena_garbage 0#64).set_num_irred irred).set_num_redundant
    redd
  have hS_at_ll : ∀ (m' : Mem 64), (Eq (hS.At hp) ⋆ ArrSet hM1 sparseCollectArrs vsM ⋆ R) m' →
      (Eq (hS.At hp) ⋆ array (t := i32) hS.last_learned vsM.last_learned ⋆
        ArrSet hS (sparseCollectArrs.filter (· ∉ ([.last_learned] : List ArrayFieldTag))) vsM ⋆ R)
        m' := by
    intro m' hmS
    have hsub : ([.last_learned] : List ArrayFieldTag) ⊆ sparseCollectArrs := by decide
    have hcfg_eq : hM1.CfgEq hS := rfl
    rw [ArrSet.congr_hdr hcfg_eq,
      ArrSet.carve [.last_learned] hsub sparseCollectArrs_nodup (by decide)] at hmS
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get] at hmS
    framecalc using hmS
  have hS_pack_ll : ∀ (llL : List (BitVec 32)) (mL : Mem 64),
      (Eq (hS.At hp) ⋆ array (t := i32) hS.last_learned llL ⋆
        ArrSet hS (sparseCollectArrs.filter (· ∉ ([.last_learned] : List ArrayFieldTag))) vsM ⋆ R)
        mL →
      (Eq (hS.At hp) ⋆ ArrSet hS sparseCollectArrs (vsM.set .last_learned llL) ⋆ R) mL := by
    intro llL mL hmL
    let llRest := sparseCollectArrs.filter (· ∉ ([.last_learned] : List ArrayFieldTag))
    have hrest_eq : ArrSet hS llRest vsM = ArrSet hS llRest (vsM.set .last_learned llL) :=
      ArrSet.congr_vals fun a ha =>
        (ArrVals.get_set_ne vsM (a := .last_learned) (b := a) (fun e => by
          have := (List.mem_filter.mp ha).2; simp [e] at this) llL).symm
    rw [ArrSet.carve [.last_learned] (by decide) sparseCollectArrs_nodup (by decide), ← hrest_eq]
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
    framecalc using hmL
  have hll_len0 : vsM.last_learned.length = 16 := hlenM .last_learned (by decide)
  have hunitM : new_unit = true →
      h0.cur_level = 0#64 ∧ h0.trail_end.toNat < hM.trail_end.toNat := fun ht => by
    have hcl0 : h0.cur_level = 0#64 := Classical.byContradiction fun hne => by
      have hp0 : 0 < h0.cur_level.toNat := by
        have := h0.cur_level.isLt
        exact Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
      exact absurd ht (by rw [(hposM hp0).1]; decide)
    exact ⟨hcl0, (hrootM hcl0).2 ht⟩
  have hS_sparse : hS = sparseCollectHdr h0 hM.unassigned hM.unflushed hM.trail_end
      dst hM.wlen hM.wusable fredOut irred redd hM.num_binary hM.oom := by
    dsimp only [hS, hM1]; rw [hM_sh]; cases h0; rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (fun j : Nat => (BitVec.ofNat 64 j, PUnit.unit)) (fun j => 16 - j)
        (fun j mL => j ≤ 16 ∧ ∃ llL : List (BitVec 32), llL.length = 16 ∧
          (∀ k < j, llL[k]? = some 0xFFFFFFFF#32) ∧
          (Eq (hS.At hp) ⋆ array (t := i32) hS.last_learned llL ⋆
            ArrSet hS (sparseCollectArrs.filter (· ∉ ([.last_learned] : List ArrayFieldTag)))
              vsM ⋆ R) mL) ?_ ?_
      · intro JL hLoop
        exact hLoop 0 _ ⟨Nat.zero_le _, vsM.last_learned, hll_len0,
          fun _ hk => absurd hk (Nat.not_lt_zero _), hS_at_ll _ (by framecalc)⟩
      · intro JL j mL ⟨hj_le, llL, hll_l, hll_pre, hmL⟩ hLoop
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j < 16 := by bv_omega
              have hjm : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
              have h1m : BitVec.toNat (1 : BitVec 64) = 1 := rfl
              rw [hjm, h1m]; omega
          · ftactic =>
              have hj_lt : j < 16 := by bv_omega
              have hjm : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
              have h1m : BitVec.toNat (1 : BitVec 64) = 1 := rfl
              have hidx_eq : ((BitVec.ofNat 64 j) * 4#64).toNat / 4 = j := by bv_omega
              rw [hjm, h1m]
              refine ⟨by omega, llL.set j 0xFFFFFFFF#32, by rw [List.length_set, hll_l],
                fun k hk => ?_, ?_⟩
              · by_cases hkj : k = j
                · subst hkj; rw [List.getElem?_set_self (by omega)]
                · rw [List.getElem?_set_ne (Ne.symm hkj)]; exact hll_pre k (by omega)
              · rw [← hidx_eq]; framecalc
          · ftactic =>
              have hj_eq : j = 16 := by bv_omega
              subst hj_eq
              have hm_pk := hS_pack_ll llL mL hmL
              have huns_t : unsat = true := by assumption
              have hpost := post_unsat_oom_exit (fred' := fredOut) (ni := irred) (nr := redd)
                hb0 hbM hlenM hrelM hdst_cap hll_l hll_pre hwEnd hwokM hcmpM.nodup
                (fun hp0 => (hposM hp0).2) (Or.inl rfl)
                (fun _ => hunsat_root huns_t) (fun h => absurd h (by decide))
              obtain ⟨hb', hlen', hunw', hr_or, hll', hw', hdwl', hnd', hte', hoom', hpos', hr1',
                hr2', hr3'⟩ := hpost
              rw [hS_sparse] at hm_pk
              exact hQ 2#64 hM.unassigned hM.unflushed hM.trail_end dst hM.wlen hM.wusable
                fredOut irred redd hM.num_binary hM.oom (vsM.set .last_learned llL) mL
                hb' hlen' hunw' hr_or hll' hw' hdwl' hnd' hte' hoom' hpos' hr1' hr2' hr3' hm_pk
          · ftactic =>
              have hj_eq : j = 16 := by bv_omega
              subst hj_eq
              have hm_pk := hS_pack_ll llL mL hmL
              have hM_oom : hM.oom ≠ 0#64 := by assumption
              have hpost := post_unsat_oom_exit (fred' := fredOut) (ni := irred) (nr := redd)
                hb0 hbM hlenM hrelM hdst_cap hll_l hll_pre hwEnd hwokM hcmpM.nodup
                (fun hp0 => (hposM hp0).2) (Or.inr rfl)
                (fun h => absurd h (by decide)) (fun _ => hM_oom)
              obtain ⟨hb', hlen', hunw', hr_or, hll', hw', hdwl', hnd', hte', hoom', hpos', hr1',
                hr2', hr3'⟩ := hpost
              rw [hS_sparse] at hm_pk
              exact hQ 3#64 hM.unassigned hM.unflushed hM.trail_end dst hM.wlen hM.wusable
                fredOut irred redd hM.num_binary hM.oom (vsM.set .last_learned llL) mL
                hb' hlen' hunw' hr_or hll' hw' hdwl' hnd' hte' hoom' hpos' hr1' hr2' hr3' hm_pk
          · ftactic =>
              have hj_eq : j = 16 := by bv_omega
              subst hj_eq
              have hm_pk := hS_pack_ll llL mL hmL
              have huns_f : unsat = false := by assumption
              have hoom_0 : hM.oom = 0#64 := by assumption
              have hrelM_exact : SweepHdrRel h0 hM vs0 vsM := by
                have hom : hM.oom = h0.oom := by
                  rcases hoomM huns_f with heq | ⟨_, h1⟩
                  · exact heq
                  · rw [hoom_0] at h1; exact absurd h1 (by decide)
                exact { hrelM with oom_eq := hom }
              have hS_rew : hS = ((((hM.set_arena_len dst).set_arena_garbage
                  0#64).set_first_reducible fredOut).set_num_irred irred).set_num_redundant
                  redd := by
                dsimp only [hS, hM1]; cases hM; rfl
              have hS_al : hS.arena_len = dst := by rw [hS_rew]; cases hM; rfl
              have hS_cv : hS.cur_vars = hM.cur_vars := by rw [hS_rew]; cases hM; rfl
              have hS_wl : hS.wlen = hM.wlen := by rw [hS_rew]; cases hM; rfl
              have hS_capM : hS.arena_cap = hM.arena_cap := by rw [hS_rew]; cases hM; rfl
              have hcapM : hM.arena_cap = h0.arena_cap := (cfgEq_fields hrelM_exact.cfg).1.symm
              have hwatM : WatchesInv F_cur hM.cur_vars.toNat dst.toNat hM.wlen.toNat
                  vsM.arena vsM.watch_vec vsM.watch_stk := by
                have hw := hwEnd.watches; unfold ModeWatchesInv at hw
                have hdm_M : (hM.set_arena_len dst).dense_mode = 0#64 := by
                  have hd1 : (hM.set_arena_len dst).dense_mode = hM.dense_mode := by cases hM; rfl
                  exact hd1.trans (hrelM_exact.dm.trans hdm0)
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
                    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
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
                  ⟨h, F_cur, vs, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                    h15⟩
              sym =>
                fcall hRwSpec
                · ftactic =>
                    rename_i ok arW wvecW wstkW wsortW wlenW wuW oomW mW hbW hlenW haW hwatW
                      hpermW hhdrW hsrchW hdwlW hok_f hok_t
                    rw [hS_rew] at hbW hlenW
                    rw [hS_al] at hpermW
                    have hcr_al : (collectRewatchHdr hS wlenW wuW oomW).arena_len = dst := by
                      rw [hS_rew]; cases hM; rfl
                    rw [hcr_al] at hsrchW
                    have hwEnd_ll : CoreWitnessInv F0 F_cur (hM.set_arena_len dst)
                        (vsM.set .last_learned llL) :=
                      { ext_sound := hwEnd.ext_sound,
                        inconsistent_sound := hwEnd.inconsistent_sound,
                        arena := hwEnd.arena,
                        srch_ok := hwEnd.srch_ok,
                        watches := hwEnd.watches,
                        cur_level_le := hwEnd.cur_level_le,
                        trail_lits_lt := hwEnd.trail_lits_lt,
                        trail_vars_nodup := hwEnd.trail_vars_nodup,
                        vals_domain := hwEnd.vals_domain,
                        vals_true_iff := hwEnd.vals_true_iff,
                        vals_false_iff := hwEnd.vals_false_iff,
                        lvl_le := hwEnd.lvl_le,
                        dec_earliest := hwEnd.dec_earliest,
                        levels_inhabited := hwEnd.levels_inhabited,
                        level0_sound := hwEnd.level0_sound,
                        trail_pos_inv := hwEnd.trail_pos_inv,
                        level0_rsn_none := hwEnd.level0_rsn_none,
                        frame_trail_lt := hwEnd.frame_trail_lt,
                        frame_trail_mono := hwEnd.frame_trail_mono,
                        frame_trail_before_lt := hwEnd.frame_trail_before_lt,
                        reason_inv := hwEnd.reason_inv,
                        reason_lit_mem := hwEnd.reason_lit_mem }
                    have hwokW : ∀ l < 2 * hM.cur_vars.toNat,
                        Arena.arenaWatchLargePairsOk (arenaClauseRefs arW dst.toNat) arW oomW
                          hM.cur_vars.toNat l
                          (Arena.arenaWatchLargePairs wstkW (watchOff wvecW l)
                            (watchSize wvecW l)) := by
                      have hdmW : (collectRewatchHdr hS wlenW wuW oomW).dense_mode = 0#64 := by
                        rw [hS_rew]; cases hM; exact hrelM_exact.dm.trans hdm0
                      have hd := hdwlW hdmW
                      have halW : (collectRewatchHdr hS wlenW wuW oomW).arena_len = dst := by
                        rw [hS_rew]; cases hM; rfl
                      have hcvW : (collectRewatchHdr hS wlenW wuW oomW).cur_vars = hM.cur_vars := by
                        rw [hS_rew]; cases hM; rfl
                      have hoomW : (collectRewatchHdr hS wlenW wuW oomW).oom = oomW := by
                        cases hS; rfl
                      rw [halW, hcvW, hoomW] at hd; exact hd
                    have hpost := post_rewatch_exit hb0 hbM hlenM hrelM_exact hdm0 hdst_cap
                      hll_l hll_pre hwEnd_ll hcmpM.nodup hunitM hposM hoom_0
                      hbW hlenW haW hwatW hpermW hsrchW hwokW
                      hok_f (fun ht => (hok_t ht).trans hoom_0)
                    have hS_fin : collectRewatchHdr hS wlenW wuW oomW =
                        sparseCollectHdr h0 hM.unassigned hM.unflushed hM.trail_end dst
                          wlenW wuW fredOut irred redd hM.num_binary oomW := by
                      rw [hS_rew, hM_sh]; cases h0; rfl
                    rw [hS_fin] at hm
                    obtain ⟨hb', hlen', hunw', hr_or, hll', hw', hdwl', hnd', hte', hoom', hpos',
                      hr1', hr2', hr3'⟩ := hpost
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hok_t' : ok = true := by assumption
                          subst hok_t'
                          simp only [↓reduceIte] at hr_or hoom' hpos' hr1' hr2' hr3'
                          refine wp_join_state (fun r : BitVec 64 => (r, PUnit.unit))
                            (fun r mJ => mJ = mW ∧ r = (if new_unit then 1#64 else 0#64))
                            ?_ ?_
                          · rintro _ r mJ ⟨hmJ, rfl⟩
                            subst mJ
                            sym => fsteps_nogrp; ftactic =>
                              exact hQ (if new_unit then 1#64 else 0#64)
                                hM.unassigned hM.unflushed hM.trail_end dst wlenW wuW
                                fredOut irred redd hM.num_binary oomW
                                (((((vsM.set .last_learned llL).set .arena arW).set
                                  .watch_vec wvecW).set .watch_stk wstkW).set
                                  .wsort wsortW) mW
                                hb' hlen' hunw' hr_or hll' hw' hdwl' hnd' hte' hoom' hpos' hr1'
                                hr2' hr3' (by framecalc using hm)
                          · intro Jr hJr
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
                          simp only [Bool.false_eq_true, ↓reduceIte] at hoom' hpos' hr1' hr2'
                          exact hQ 3#64 hM.unassigned hM.unflushed
                            hM.trail_end dst wlenW wuW fredOut irred redd hM.num_binary oomW
                            (((((vsM.set .last_learned llL).set .arena arW).set
                              .watch_vec wvecW).set .watch_stk wstkW).set .wsort wsortW)
                            mW hb' hlen' hunw' (Or.inr (Or.inr (Or.inr rfl))) hll' hw' hdwl' hnd'
                            hte' hoom' hpos' hr1' hr2' (fun _ => hr3' rfl) (by framecalc using hm)
                · ftactic =>
                    have hS_mv : hS.max_vars = hM.max_vars := by rw [hS_rew]; cases hM; rfl
                    have hS_wc : hS.wcap = hM.wcap := by rw [hS_rew]; cases hM; rfl
                    exact ⟨⟨hS_mv ▸ hbM.max_vars_lt, hS_wc ▸ hbM.wcap_lt,
                      hS_cv ▸ hS_mv ▸ hbM.cur_vars_le, hS_wl ▸ hS_wc ▸ hbM.wlen_le⟩,
                      hS_capM ▸ hbM.arena_cap_lt, by rw [hS_al, hS_capM, hcapM]; exact hdst_cap⟩
                · ftactic =>
                    have hcS : hM.CfgEq hS := by rw [hS_rew]; cases hM; rfl
                    exact col_arrLensOk_congr_hdr hcS (arrLensOk_sparse_set_ll hlenM hll_l)
                · ftactic =>
                    intro hlt_s
                    have hst_tn : (BitVec.ofNat 64 start).toNat = start :=
                      Nat.mod_eq_of_lt hst_lt_264
                    rw [hst_tn, hS_al] at hlt_s ⊢; exact hst_inM hlt_s
                · ftactic =>
                    have hS_dm : hS.dense_mode = hM.dense_mode := by rw [hS_rew]; cases hM; rfl
                    first
                    | exact hS_al.symm
                    | exact hS_dm.trans (hrelM_exact.dm.trans hdm0)
                · ftactic => rw [hS_al]; exact hcmpM.nodup
                · ftactic => rw [hS_al]; exact hcmpM.srch_ok
                · ftactic =>
                    intro _
                    have hS_oom : hS.oom = hM.oom := by rw [hS_rew]; cases hM; rfl
                    change ∀ l < 2 * hS.cur_vars.toNat,
                      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena hS.arena_len.toNat)
                        vsM.arena hS.oom hS.cur_vars.toNat l
                        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
                          (watchSize vsM.watch_vec l))
                    rw [hS_cv, hS_al, hS_oom, hrelM_exact.cv]
                    exact hwokM
                · ftactic =>
                    intro l hl pr hpr
                    have hst_tn : (BitVec.ofNat 64 start).toNat = start :=
                      Nat.mod_eq_of_lt hst_lt_264
                    have hwv : (vsM.set .last_learned llL).watch_vec = vsM.watch_vec := rfl
                    have hws : (vsM.set .last_learned llL).watch_stk = vsM.watch_stk := rfl
                    rw [hwv, hws] at hpr
                    rw [hst_tn]
                    exact hltM l (by rw [hS_cv, hrelM_exact.cv] at hl; exact hl) pr hpr
                · ftactic => rw [hS_cv, hS_al, hrelM_exact.cv]; exact hcmpM.arena
                · ftactic => rw [hS_cv, hS_al, hS_wl]; exact hwatM
                · ftactic =>
                    rw [hS_al]
                    intro r hr
                    exact ⟨(hcmpM.no_shrk_garb r hr).2, (hcmpM.no_shrk_garb r hr).1⟩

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
    (hlenE : ArrLensOk hE sparseCollectArrs vsE)
    (hrelE_ex : SweepHdrRel h0 hE vs0 vsE)
    (hcmpD : CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsE.arena)
    (hcmpS : CompactPrefixOk F_cur h0.cur_vars.toNat start vsE.arena)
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
    (hrootE : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hE.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsE ∧
      (new_unit = true → h0.trail_end.toNat < hE.trail_end.toNat))
    (hposE : 0 < h0.cur_level.toNat → new_unit = false ∧
      vsE.values = vs0.values ∧ vsE.level = vs0.level ∧ vsE.trail = vs0.trail ∧
      vsE.trail_pos = vs0.trail_pos ∧ hE.trail_end = h0.trail_end ∧
      hE.unflushed = h0.unflushed ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat hPre.arena_len.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsE.reason vsE.arena)
    (hfr_lt : first_red.toNat < dst.toNat) (hs_fr : start ≤ first_red.toNat)
    (hcmpE_fr : CompactPrefixOk F_cur h0.cur_vars.toNat first_red.toNat vsE.arena)
    (hmvE : MoveRangeChain vsE.arena first_red.toNat dst.toNat rwE)
    (hfr_inE : first_red.toNat ∈ arenaClauseRefs vsE.arena dst.toNat)
    (hrmkE : 0 < h0.cur_level.toNat → ReasonMarkRange hPre.trail_end.toNat vsPre.trail vsE.arena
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
    CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat arM ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsM.arena dst.toNat) ∧
    (h0.cur_level = 0#64 → start = 0 ∧
      (new_unit = true → h0.trail_end.toNat < hE.trail_end.toNat)) ∧
    (0 < h0.cur_level.toNat → new_unit = false ∧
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
  have hcmp_rsm := move_red_end_compact_and_rsn (_vs0 := vs0) hwPre hcmpD
    hcmpE_fr hcap_lt harE_l (by rw [← hcapE]; exact harM_l)
    hfr_lt hdst_cap hfr_inE hmvE hmvM hpreM hblkM
    (fun hp0 => (hposE hp0).2.2.2.2.2.2.2) hrmkE
    (hrelE_ex.cv.trans hpre_cv.symm) hrsnsM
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
      ft := (hvsM_unw .frame_trail (by decide)).trans hrelE_ex.ft,
      ll := (hvsM_unw .last_learned (by decide)).trans hrelE_ex.ll,
      unw := fun a ha =>
        (hvsM_unw a (fun hm => ha (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;> decide))).trans (hrelE_ex.unw a ha) }
  have harM_c : arM.length = h0.arena_cap.toNat := by rw [← hcapE]; exact harM_l
  obtain ⟨hcmpSM, hrefSM⟩ := compactPrefix_of_prefix_agree hcmpS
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
    have hrc := compactPrefix_refs_lt hcmpS
      (by rw [hrelE_ex.al]; exact hst_al) r hr hrlt
    exact (arenaClauseRefs_mono_prefix (by rw [hrelE_ex.al]; exact hst_al)
      hcmpSM.arena r (hrefSM.1 ▸ hrc)).1
  have hst_inM : start < dst.toNat → start ∈ arenaClauseRefs vsM.arena dst.toNat := by
    intro hlt_s
    rcases (show start < first_red.toNat ∨ start = first_red.toNat by omega) with hsf | rfl
    · have hcf := compactPrefix_of_prefix_agree hcmpE_fr
        (by rw [harE_l]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le hfr_lt hdst_cap))
        (by rw [harM_c]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le hfr_lt hdst_cap)) hpreM
      have href_e := compactPrefix_refs_lt hcmpE_fr (by omega) start (hst_inE hlt_s) hsf
      exact (arenaClauseRefs_mono_prefix (Nat.le_of_lt hfr_lt)
        hcf.1.arena start (hcf.2.1 ▸ href_e)).1
    · exact hcmp_rsm.2.1
  have hlayM : WatchStackLayout hE.cur_vars.toNat hE.wlen.toNat vsM.watch_vec vsM.watch_stk := by
    rw [hmwv, hmws]; exact hlayE
  have hwEndM : CoreWitnessInv F0 F_cur (hE.set_arena_len dst) vsM := by
    simpa [BitVec.ofNat_toNat] using sweep_end_witness hwPre hrelM hpre_cl hpre_cv
      hpre_al hpre_ft hpre_inc (fun _ => hrelM.dm.trans hdm0) hcmp_rsm.1 hcmpSM
      hlayM hltM hst_dst hpre_al hst_al hdst_lt_264
      (fun hc0 => by
        have hwE0 : CoreWitnessInv F0 F_cur (hE.set_arena_len dst) vsE := by
          simpa [BitVec.ofNat_toNat] using (hrootE hc0).2.1
        have hs0 : start = 0 := (hrootE hc0).1
        have hwatM : ModeWatchesInv F_cur hE.cur_vars.toNat dst.toNat
            hE.wlen.toNat hE.dense_mode vsM.arena vsM.watch_vec vsM.watch_stk :=
          modeWatchesInv_of_watchSliceLtOk (al := hE.arena_len.toNat)
            (keep := 0) (dst := dst.toNat)
            (fun h => absurd h (Nat.lt_irrefl _))
            (fun l hl => watchSliceLtOk_relocate (al' := hE.arena_len.toNat)
              (fun _ _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => rfl) (hs0 ▸ hltM l hl))
            hlayM (fun _ _ h => absurd h (Nat.not_lt_zero _))
        have hrsn0 : ∀ idx < hE.trail_end.toNat,
            vsM.reason[(vsE.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
              0xFFFFFFFF#32 := fun idx hidx => by
          have hv_lt : (vsE.trail[idx]?.getD 0#32).toNat / 2 < hE.cur_vars.toNat := by
            have := hwE0.trail_lits_lt idx (by simpa [FullHdr.set_arena_len] using hidx)
            change (vsE.trail[idx]?.getD 0#32).toNat < 2 * hE.cur_vars.toNat at this
            omega
          have hlv0 : (vsE.level[(vsE.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
            have hlv := hwE0.lvl_le idx (by simpa [FullHdr.set_arena_len] using hidx)
            change _ ≤ hE.cur_level.toNat at hlv
            rw [hrelE_ex.cl, hc0] at hlv; simpa using hlv
          have hr_ff : vsE.reason[(vsE.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
              0xFFFFFFFF#32 :=
            hwE0.level0_rsn_none idx (by simpa [FullHdr.set_arena_len] using hidx) hlv0
          have hnl : ¬ MoveLiveRsn vsE.arena vsE.values vsE.reason
              first_red.toNat dst.toNat ((vsE.trail[idx]?.getD 0#32).toNat / 2) :=
            fun hlv => by
              have h2 := hlv.2.1; rw [hr_ff] at h2
              have : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; omega
          have hsp := hrsnsM _ hv_lt
          rw [ite_eq_right hnl] at hsp
          change rsnsM[(vsE.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = _
          rw [hsp, hr_ff]
        exact coreWitnessInv_zero_upd (hL := hE) hwE0
          (hrelE_ex.cl.trans hc0) rfl rfl rfl rfl hdst_lt_264
          (hvsM_unw .values (by decide)) (hvsM_unw .level (by decide))
          (hvsM_unw .trail (by decide)) (hvsM_unw .trail_pos (by decide))
          (hvsM_unw .frame_trail (by decide)) hrsn0
          (by
            change ArenaClausesInv F_cur hE.cur_vars.toNat dst.toNat vsM.arena
            rw [hrelE_ex.cv]; exact hcmp_rsm.1.arena) hcmp_rsm.1.srch_ok hwatM)
      (fun hp0 => by
        obtain ⟨_, hv, hl, ht, htp, hte, _⟩ := hposE hp0
        obtain ⟨hpv, hpl, hpt, hptp, hpte⟩ := hpre_pos hp0
        exact ⟨(hvsM_unw .values (by decide)).trans (hv.trans hpv.symm),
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
    exact sc_wlp_lt_of_watchSliceLtOk (hltE l (by rw [hrelE_ex.cv]; exact hl)) pr hpr
  exact ⟨hlenM, hrelM, hwEndM, hwokM, hltM_out, hcmp_rsm.1, hst_inM,
    fun hc0 => ⟨(hrootE hc0).1, (hrootE hc0).2.2⟩,
    fun hp0 => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hposE hp0
      exact ⟨h1, (hvsM_unw .values (by decide)).trans h2,
        (hvsM_unw .level (by decide)).trans h3,
        (hvsM_unw .trail (by decide)).trans h4,
        (hvsM_unw .trail_pos (by decide)).trans h5, h6, h7⟩⟩

public theorem postSweep_wp (Γ : Env)
    (hMoveRed : Γ.Has "kissat_move_redundant_clauses_to_end" moveEndSpec)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec)
    (hp arPtr : BitVec 64) (mE : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 vsPre : ArrVals)
    (R : Mem 64 → Prop) (start : Nat) (dst first_red irred redd : BitVec 64)
    (has_iar unsat new_unit : Bool) (harPtr : arPtr = h0.arena)
    (hb0 : DenseHdrBounds h0) (hcap_b : DenseM6CapBounds h0)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hpre_al : hPre.arena_len = h0.arena_len) (hpre_cl : hPre.cur_level = h0.cur_level)
    (hpre_inc : hPre.inconsistent = h0.inconsistent) (hpre_ft : vsPre.frame_trail = vs0.frame_trail)
    (hdm0 : h0.dense_mode = 0#64)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hexit : SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst first_red irred redd
      has_iar unsat new_unit mE)
    (hQ : ∀ (r unass' unfl' te' alen' wlen' wu' fred' ni' nr' nb' oom' : BitVec 64)
      (vs' : ArrVals) (m' : Mem 64),
      let h' := sparseCollectHdr h0 unass' unfl' te' alen' wlen' wu' fred' ni' nr' nb' oom'
      DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
      (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h0.trail_end.toNat ≤ te'.toNat → (r = 0#64 ∨ r = 1#64 → oom' = 0#64) →
      (0 < h0.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ vs'.values = vs0.values ∧
        vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧ vs'.trail_pos = vs0.trail_pos ∧
        te' = h0.trail_end ∧ unfl' = h0.unflushed) →
      (r = 1#64 → h0.cur_level = 0#64 ∧ h0.trail_end.toNat < te'.toNat) →
      (r = 2#64 → h0.cur_level = 0#64 ∧ F0.Unsat) → (r = 3#64 → oom' ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (postSweepAst hp arPtr (BitVec.ofNat 64 start) dst first_red irred redd
        (decide (h0.cur_level = 0#64)) has_iar unsat new_unit) mE := by
  obtain ⟨hst_dst, hdst_al, hhas_iar, hunsat_root, hE, vsE, rwE, hE_sh, hbE, hlenE, hrelE,
    hoomE, hcmpD, hcmpS, hlayE, hltE, hwokE, hst_inE, hfrE, hrootE, hposE, hmE⟩ := hexit
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_al hb0.arena_len_le
  have hdk : 0 < start → hE.dense_mode = 0#64 := fun _ => hrelE.dm.trans hdm0
  have hst_al : start ≤ h0.arena_len.toNat := Nat.le_trans hst_dst hdst_al
  have hst_cap : start ≤ h0.arena_cap.toNat := Nat.le_trans hst_al hb0.arena_len_le
  have hdst_lt_264 : dst.toNat < 2 ^ 64 := dst.isLt
  refine wp_join_state (fun _ : BitVec 64 => PUnit.unit)
    (fun fredOut mM => PostMoveInv hp F0 F_cur h0 vs0 R start dst fredOut unsat new_unit mM) ?_ ?_
  · rintro _ fredOut mM hpostM
    exact postMoveJoin_wp Γ hRewatch hp mM Q X h0 F0 F_cur vs0 R start dst fredOut irred redd
      unsat new_unit hb0 hdm0 hst_dst hdst_al hunsat_root hpostM hQ
  · intro Js hJs
    let PostClrInv : Mem 64 → Prop := fun mC =>
      ∃ (hC : FullHdr) (vsC : ArrVals) (rwC : Nat),
        SweepHdrShape h0 hC ∧ DenseHdrBounds hC ∧ ArrLensOk hC sparseCollectArrs vsC ∧
        SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsC ∧
        (unsat = false → hC.oom = h0.oom ∨ (h0.cur_level = 0#64 ∧ hC.oom = 1#64)) ∧
        CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsC.arena ∧
        CompactPrefixOk F_cur h0.cur_vars.toNat start vsC.arena ∧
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
          vsPre.trail vsC.reason vsC.arena vsC.values h0.cur_level.toNat first_red ∧
        (h0.cur_level = 0#64 → start = 0 ∧
          CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
          (new_unit = true → h0.trail_end.toNat < hC.trail_end.toNat)) ∧
        (0 < h0.cur_level.toNat → new_unit = false ∧
          vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
          vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧
          hC.unflushed = h0.unflushed ∧
          SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat hPre.arena_len.toNat
            dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason vsC.arena) ∧
        (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC
    refine wp_join_state (fun _ : Unit => ()) (fun _ mC => PostClrInv mC) ?_ ?_
    · rintro _ ⟨⟩ mC ⟨hC, vsC, rwC, hC_sh, hbC, hlenC, hrelC, hoomC, hcmpCD, hcmpCS, hlayC, hltC,
        hwokC, hst_inC, hfrC, hrootC, hposC, hmC⟩
      let hC1 := hC.set_first_reducible first_red
      have hcapC : hC.arena_cap = h0.arena_cap :=
        (cfgEq_fields (hrelC.cfg.trans (by
          change (hC.set_oom h0.oom).cfg = hC.cfg; exact set_oom_cfg_eq hC h0.oom))).1.symm
      have halC : hC.arena_len = h0.arena_len := by
        cases hC; exact hrelC.al
      have harC_l : vsC.arena.length = h0.arena_cap.toNat := by
        rw [← hcapC]; exact hlenC .arena (by decide)
      have hclr_pre : ∀ (arL : List (BitVec 32)) (mL : Mem 64),
          0 < h0.cur_level.toNat →
          arL.length = h0.arena_cap.toNat → (∀ i < start, arL[i]? = vsC.arena[i]?) →
          CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat arL →
          (start < dst.toNat → start ∈ arenaClauseRefs arL dst.toNat) →
          SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat hPre.arena_len.toNat
            dst.toNat vsPre.trail vsPre.reason vsPre.arena vsC.reason arL →
          (Eq (hC1.At hp) ⋆ ArrSet hC1 sparseCollectArrs (vsC.set .arena arL) ⋆ R) mL →
          PostMoveInv hp F0 F_cur h0 vs0 R start dst first_red unsat new_unit mL := by
        intro arL mL hcl_pos harL_l hpre_s hcmpL hstL hrmL hmL
        have hcl0_ne : h0.cur_level ≠ 0#64 := fun hz => by rw [hz] at hcl_pos; simp at hcl_pos
        have harL_c : arL.length = hC.arena_cap.toNat := by rw [hcapC]; exact harL_l
        let vsL := vsC.set .arena arL
        have hlenL : ArrLensOk hC sparseCollectArrs vsL := arrLensOk_sparse_set_arena hlenC harL_c
        have hrelL : SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsL :=
          { hrelC with
            ft := (ArrVals.get_set_ne vsC (a := .arena) (b := .frame_trail) (by decide) arL).trans
              hrelC.ft,
            ll := (ArrVals.get_set_ne vsC (a := .arena) (b := .last_learned) (by decide) arL).trans
              hrelC.ll,
            unw := fun a ha =>
              (ArrVals.get_set_ne vsC (a := .arena) (b := a) (fun h => ha (h ▸ by decide))
                arL).trans (hrelC.unw a ha) }
        obtain ⟨hcmpSL, href_s⟩ := compactPrefix_of_prefix_agree hcmpCS
          (by rw [harC_l]; exact hst_cap) (by rw [harL_l]; exact hst_cap) hpre_s
        have hltL : ∀ l < 2 * hC.cur_vars.toNat,
            WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsL.arena
              vsL.watch_stk l (watchOff vsL.watch_vec l)
              (watchSize vsL.watch_vec l) := fun l hl => by
          change WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat arL
            vsC.watch_stk l (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l)
          refine watchSliceLtOk_relocate (fun r hr hrlt => ?_) (fun _ _ => rfl) (hltC l hl)
          have hrc := compactPrefix_refs_lt hcmpCS (by rw [halC]; exact hst_al) r hr hrlt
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
        have hom_eq : hC.oom = h0.oom := by
          cases huf : unsat with
          | false =>
            rcases hoomC huf with h1 | ⟨h00, _⟩
            · exact h1
            · exact absurd h00 hcl0_ne
          | true => exact absurd (hunsat_root huf).1 hcl0_ne
        have hrelL_ex : SweepHdrRel h0 hC vs0 vsL := { hrelL with oom_eq := hom_eq }
        have hwEndL : CoreWitnessInv F0 F_cur (hC.set_arena_len dst) vsL := by
          simpa [BitVec.ofNat_toNat] using sweep_end_witness hwPre hrelL_ex hpre_cl hpre_cv hpre_al
            hpre_ft hpre_inc (fun _ => hrelL_ex.dm.trans hdm0) hcmpL hcmpSL hlayC hltL hst_dst
            hpre_al hst_al hdst_lt_264 (fun hc0 => absurd hc0 hcl0_ne) (fun hp0' => by
              obtain ⟨_, hv, hl, ht, htp, hte, _⟩ := hposC hp0'
              obtain ⟨hpv, hpl, hpt, hptp, hpte⟩ := hpre_pos hp0'
              exact ⟨by change vsC.values = _; rw [hv, hpv], by change vsC.level = _; rw [hl, hpl],
                by change vsC.trail = _; rw [ht, hpt], by change vsC.trail_pos = _; rw [htp, hptp],
                hte.trans hpte.symm, hrmL⟩)
        have hwokL_dst : ∀ l < 2 * h0.cur_vars.toNat,
            Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena dst.toNat) vsL.arena hC.oom
              h0.cur_vars.toNat l
              (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
                (watchSize vsL.watch_vec l)) := by
          rw [hom_eq]
          exact sc_watchLargePairsOk_mono_refs hcmpSL hst_dst hwokL
        have hltL_out : ∀ l < 2 * h0.cur_vars.toNat,
            ∀ pr ∈ Arena.arenaWatchLargePairs vsL.watch_stk
                (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l),
              pr.2.toNat < start := fun l hl pr hpr =>
          sc_wlp_lt_of_watchSliceLtOk (hltL l (by rw [hrelL_ex.cv]; exact hl)) pr hpr
        exact ⟨hC, vsL, hC_sh, hbC, hlenL, hrelL, hoomC, hwEndL, hwokL_dst, hltL_out, hcmpL, hstL,
          fun hc0 => ⟨(hrootC hc0).1, (hrootC hc0).2.2⟩,
          fun hp0 => by obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hposC hp0
                        exact ⟨h1, h2, h3, h4, h5, h6, h7⟩, hmL⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_state (fun _ : Unit => ())
            (fun _ mM => PostMoveInv hp F0 F_cur h0 vs0 R start dst first_red unsat new_unit mM)
            ?_ ?_
          · rintro _ ⟨⟩ mM hM
            sym => fsteps_nogrp; ftactic => exact hJs first_red mM hM
          · intro Js_ex hJs_ex
            have hvs_id : vsC.set .arena vsC.arena = vsC := by cases vsC; rfl
            by_cases hcl0 : h0.cur_level = 0#64
            · rw [decide_eq_true hcl0]
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hroot_r : CoreWitnessInv F0 F_cur (hC.set_arena_len dst) vsC := by
                    simpa [BitVec.ofNat_toNat] using (hrootC hcl0).2.1
                  have hs0 : start = 0 := (hrootC hcl0).1
                  have hcvC : hC.cur_vars = h0.cur_vars :=
                    (show hC.cur_vars = (hC.set_oom h0.oom).cur_vars from by cases hC; rfl).trans
                      hrelC.cv
                  have hlt0 : ∀ l < 2 * h0.cur_vars.toNat,
                      WatchSliceLtOk 0 F_cur h0.cur_vars.toNat hC.arena_len.toNat vsC.arena
                        vsC.watch_stk l (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l) :=
                    fun l hl => by
                      rw [← hcvC, ← hs0]; exact hltC l (by rw [hcvC]; exact hl)
                  exact hJs_ex () _ ⟨hC, vsC, hC_sh, hbC, hlenC, hrelC, hoomC, hroot_r,
                    sc_watchLargePairsOk_nil_of_lt0 hlt0,
                    fun l hl pr hpr => by
                      have := sc_wlp_lt_of_watchSliceLtOk (hlt0 l hl) pr hpr; omega,
                    hcmpCD, hst_inC, fun hc0 => ⟨(hrootC hc0).1, (hrootC hc0).2.2⟩,
                    fun hp0 => by rw [hcl0] at hp0; exact absurd hp0 (Nat.lt_irrefl _),
                    by framecalc⟩
            · apply wp_jnz_false (c := Arg.var (decide (h0.cur_level = 0#64)))
                (decide_eq_false hcl0)
              have hcl_pos : 0 < h0.cur_level.toNat := by
                have := h0.cur_level.isLt
                exact Nat.pos_of_ne_zero fun hz => hcl0 (BitVec.eq_of_toNat_eq hz)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hfr_lt : first_red.toNat < dst.toNat := by bv_omega
                    cases hfrC with
                    | none heq =>
                      rw [heq] at hfr_lt
                      have : (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 := rfl
                      omega
                    | some hsome =>
                      obtain ⟨hs_fr, _, _, _, hmvC, hfr_inC, _⟩ := hsome
                      let arenaRest :=
                        sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag))
                      have hsub_ar : ([.arena] : List ArrayFieldTag) ⊆ sparseCollectArrs := by
                        decide
                      have hnd_ar1 : ([.arena] : List ArrayFieldTag).Nodup := by decide
                      have hC1_ar_eq : hC1.arena = arPtr := by
                        have hc1_c : hC1.CfgEq hC := rfl
                        have hco_c : (hC.set_oom h0.oom).CfgEq hC := set_oom_cfg_eq hC h0.oom
                        exact (cfgEq_fields ((hc1_c.trans hco_c.symm).trans
                          hrelC.cfg.symm)).2.1.trans harPtr.symm
                      have hmC_carve : ∀ (mL : Mem 64),
                          (Eq (hC1.At hp) ⋆ ArrSet hC1 sparseCollectArrs vsC ⋆ R) mL →
                          (Eq (hC1.At hp) ⋆ array (t := i32) arPtr vsC.arena ⋆
                            ArrSet hC1 arenaRest vsC ⋆ R) mL := by
                        intro mL hmC1
                        rw [ArrSet.carve [.arena] hsub_ar sparseCollectArrs_nodup hnd_ar1] at hmC1
                        simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
                          ArrayFieldTag.ptr, ArrVals.get, hC1_ar_eq] at hmC1
                        framecalc using hmC1
                      have pack_arC : ∀ (arL : List (BitVec 32)) (mL : Mem 64),
                          (Eq (hC1.At hp) ⋆ array (t := i32) arPtr arL ⋆
                            ArrSet hC1 arenaRest vsC ⋆ R) mL →
                          (Eq (hC1.At hp) ⋆ ArrSet hC1 sparseCollectArrs (vsC.set .arena arL) ⋆ R)
                            mL := by
                        intro arL mL hmL
                        have hrest_eq : ArrSet hC1 arenaRest vsC =
                            ArrSet hC1 arenaRest (vsC.set .arena arL) :=
                          ArrSet.congr_vals fun a ha =>
                            (ArrVals.get_set_ne vsC (a := .arena) (b := a) (fun e => by
                              have h2 := (List.mem_filter.mp ha).2
                              subst e; simp at h2) arL).symm
                        rw [ArrSet.carve [.arena] hsub_ar sparseCollectArrs_nodup hnd_ar1,
                          ← hrest_eq]
                        simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
                          ArrayFieldTag.ptr, ArrVals.get, ArrVals.set, hC1_ar_eq]
                        framecalc using hmL
                      refine wp_while_state (fun cp : Nat => (BitVec.ofNat 64 cp, PUnit.unit))
                        (fun cp => dst.toNat - cp)
                        (fun cp mL =>
                          first_red.toNat ≤ cp ∧ cp ≤ dst.toNat ∧
                          ∃ (arL : List (BitVec 32)) (rwRem : Nat),
                            arL.length = h0.arena_cap.toNat ∧
                            (∀ i < first_red.toNat, arL[i]? = vsC.arena[i]?) ∧
                            (∀ i, cp ≤ i → i < dst.toNat → arL[i]? = vsC.arena[i]?) ∧
                            MoveRangeChain vsC.arena cp dst.toNat rwRem ∧
                            CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat arL ∧
                            SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat
                              hPre.arena_len.toNat dst.toNat vsPre.trail vsPre.reason vsPre.arena
                              vsC.reason arL ∧
                            arenaClauseRefs arL dst.toNat = arenaClauseRefs vsC.arena dst.toNat ∧
                            (cp < dst.toNat → cp ∈ arenaClauseRefs arL dst.toNat) ∧
                            (Eq (hC1.At hp) ⋆ array (t := i32) arPtr arL ⋆
                              ArrSet hC1 arenaRest vsC ⋆ R) mL) ?_ ?_
                      · intro JL hLoop
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hfr_id : BitVec.ofNat 64 first_red.toNat = first_red := by simp
                            rw [← hfr_id]
                            refine hLoop first_red.toNat _ ⟨Nat.le_refl _, Nat.le_of_lt hfr_lt,
                              vsC.arena, rwC, harC_l, fun _ _ => rfl, fun _ _ _ => rfl, hmvC,
                              hcmpCD, (hposC hcl_pos).2.2.2.2.2.2.2, rfl, fun _ => hfr_inC, ?_⟩
                            exact hmC_carve _ (by framecalc)
                      · intro JL cp mL ⟨hfr_cp, hcp_le, arL, rwRem, harL_l, hpreL, htailL, hmvRem,
                          hcmpL, hrmL, hrefsL, hcp_inL, hmL⟩ hLoop
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hcp_lt : cp < dst.toNat := by bv_omega
                              have hcp_in' := hcp_inL hcp_lt
                              have h3 := moveRangeChain_three_le hmvRem hcp_lt
                              have hcp_bd : cp < arL.length := by omega
                              have hcp2_bd : cp + 2 < arL.length := by omega
                              have hstep := nonroot_clear_rsn_step hfr_cp hcp_lt hdst_cap harL_l
                                harC_l hpreL htailL hmvRem hcmpL (fun _ => hrmL) hrefsL hcp_in' rfl
                              rcases hstep with ⟨h1, h2, h3', h4, h5, ⟨rwR', h6⟩, h7, h8, h9, h10⟩
                              have hsz_lt : (arL[cp + 2]'hcp2_bd).toNat < 2 ^ 29 := by omega
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have h1' : (BitVec.ofNat 64 cp + (3 : BitVec 64)).toNat =
                                        cp + 3 := by bv_omega
                                    have h2' : ((arL[cp + 2]'hcp2_bd).setWidth 64).toNat =
                                        (arL[cp + 2]'hcp2_bd).toNat := by bv_omega
                                    rw [h1', h2']; omega
                                · ftactic =>
                                    have h1' : (BitVec.ofNat 64 cp + (3 : BitVec 64)).toNat =
                                        cp + 3 := by bv_omega
                                    have h2' : ((arL[cp + 2]'hcp2_bd).setWidth 64).toNat =
                                        (arL[cp + 2]'hcp2_bd).toNat := by bv_omega
                                    rw [h1', h2']
                                    refine ⟨h1, h2, _, rwR', h3', h4, h5, h6, h7, h8 hcl_pos, h9,
                                      h10, ?_⟩
                                    framecalc
                          · ftactic =>
                              have hcp_eq : cp = dst.toNat := by bv_omega
                              subst hcp_eq
                              have hstL : start < dst.toNat →
                                  start ∈ arenaClauseRefs arL dst.toNat :=
                                fun hlt_s => hrefsL.symm ▸ hst_inC hlt_s
                              exact hJs_ex () mL (hclr_pre arL mL hcl_pos harL_l
                                (fun i hi => hpreL i (by omega)) hcmpL hstL hrmL
                                (pack_arC arL mL hmL))
                · ftactic =>
                    exact hJs_ex () _ (hclr_pre vsC.arena _ hcl_pos harC_l (fun _ _ => rfl)
                      hcmpCD hst_inC (hposC hcl_pos).2.2.2.2.2.2.2
                      (by rw [hvs_id]; framecalc))
    · intro Js_1 hJs1
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hJs1 () mE ⟨hE, vsE, rwE, hE_sh, hbE, hlenE, hrelE, hoomE, hcmpD, hcmpS,
              hlayE, hltE, hwokE, hst_inE, hfrE, hrootE, hposE, by framecalc⟩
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
                  rcases hoomE huns_f with h1 | ⟨_, h1⟩
                  · exact h1
                  · rw [hoom0] at h1; exact absurd h1 (by decide)
                exact { hrelE with oom_eq := hom }
              have hwEndE : CoreWitnessInv F0 F_cur (hE.set_arena_len dst) vsE := by
                simpa [BitVec.ofNat_toNat] using sweep_end_witness hwPre hrelE_ex hpre_cl hpre_cv
                  hpre_al hpre_ft hpre_inc hdk hcmpD hcmpS hlayE hltE hst_dst hpre_al hst_al
                  hdst_lt_264 (fun hc0 => by simpa [BitVec.ofNat_toNat] using (hrootE hc0).2.1)
                  (fun hp0 => by
                    obtain ⟨_, hv, hl, ht, htp, hte, hu, hrm⟩ := hposE hp0
                    obtain ⟨hpv, hpl, hpt, hptp, hpte⟩ := hpre_pos hp0
                    exact ⟨by change vsE.values = _; rw [hv, hpv],
                      by change vsE.level = _; rw [hl, hpl],
                      by change vsE.trail = _; rw [ht, hpt],
                      by change vsE.trail_pos = _; rw [htp, hptp],
                      hte.trans hpte.symm, hrm⟩)
              have heo_c : (hE.set_oom h0.oom).CfgEq hE := set_oom_cfg_eq hE h0.oom
              have hcapE : hE.arena_cap = h0.arena_cap :=
                (cfgEq_fields (hrelE.cfg.trans heo_c)).1.symm
              have hscE : hE.scratch_cap = h0.scratch_cap :=
                (cfgEq_fields (hrelE.cfg.trans heo_c)).2.2.symm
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
                  by rw [hscE]; exact Nat.lt_trans hcap_b.scratch_cap_lt (by rw [hdb]; omega),
                  hlenE .scratch_buf (by decide),
                  by omega, by omega, by omega, by omega, by omega, hrw_pos, hmvE,
                  fun l hl => hwEndE.vals_domain l hl,
                  moveRedRsnUnique_of_core hwEndE (by omega)⟩
              sym =>
                fcall (moveEndSparseSpec_of_spec hMoveRed)
                · ftactic =>
                    rename_i arM scrM rsnsM fredM rwOut mM hpostM
                    let vsM := ((vsE.set .arena arM).set .scratch_buf scrM).set .reason rsnsM
                    obtain ⟨harM_l, hscrM_l, hrsnM_l, hpreM, hmvM, hblkM, hrsnsM⟩ := hpostM
                    obtain ⟨hlenM, hrelM, hwEndM, hwokM, hltM, hcmpM, hst_inM, hrootM, hposM⟩ :=
                      postSweep_move_witness hb0 hwPre hpre_cv hpre_al hpre_cl hpre_inc hpre_ft hdm0
                        hpre_pos hst_dst hdst_al hlenE hrelE_ex hcmpD hcmpS hlayE hltE hwokE hst_inE
                        hrootE hposE hfr_lt hs_fr hcmpE_fr hmvE hfr_inE hrmkE hcapE harE_l harM_l
                        hscrM_l hrsnM_l hpreM hmvM hblkM hrsnsM
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hJs fredM mM ⟨hE, vsM, hE_sh, hbE, hlenM,
                          { hrelM with cfg := hrelE.cfg, oom_eq := by cases hE; rfl },
                          fun _ => Or.inl hrelM.oom_eq, hwEndM, hwokM, hltM, hcmpM, hst_inM,
                          hrootM, hposM, by framecalc⟩
        · ftactic =>
            exact hJs1 () mE ⟨hE, vsE, rwE, hE_sh, hbE, hlenE, hrelE, hoomE, hcmpD, hcmpS,
              hlayE, hltE, hwokE, hst_inE, hfrE, hrootE, hposE, by framecalc⟩
        · ftactic =>
            exact hJs1 () mE ⟨hE, vsE, rwE, hE_sh, hbE, hlenE, hrelE, hoomE, hcmpD, hcmpS,
              hlayE, hltE, hwokE, hst_inE, hfrE, hrootE, hposE, by framecalc⟩
        · ftactic =>
            exact hJs1 () mE ⟨hE, vsE, rwE, hE_sh, hbE, hlenE, hrelE, hoomE, hcmpD, hcmpS,
              hlayE, hltE, hwokE, hst_inE, hfrE, hrootE, hposE, by framecalc⟩

/-! ## 5. Sweep-Loop Pure Helpers & `sweepClauseWithUnwSpec` -/

public theorem cwInv_to_level0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hcl0 : h.cur_level = 0#64) : Level0WitnessInv F0 F_cur h vs :=
  { cur_level_zero := hcl0
    ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := hw.arena
    srch_ok := hw.srch_ok
    watches := hw.watches
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_true_iff := hw.vals_true_iff
    vals_false_iff := hw.vals_false_iff
    lvl_zero := fun i hi => by
      have hlv := hw.lvl_le i hi; rw [hcl0] at hlv; simpa using hlv
    level0_sound := fun i hi => hw.level0_sound i hi (by
      have hlv := hw.lvl_le i hi; rw [hcl0] at hlv; simpa using hlv)
    trail_pos_inv := hw.trail_pos_inv
    level0_rsn_none := fun i hi => hw.level0_rsn_none i hi (by
      have hlv := hw.lvl_le i hi; rw [hcl0] at hlv; simpa using hlv) }

public theorem binOnlyWatchSlice_of_lt0 {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk 0 F_cur cv al ar wstk lit p rem) :
    BinOnlyWatchSliceOk F_cur cv wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih
  | large _ _ _ _ hlt0 => exact absurd hlt0 (Nat.not_lt_zero _)

public theorem sweepFirstRedOk_of_prefix_agree {F_cur : List (List Nat)} {cv start dst : Nat}
    {rwL tePre cur_level : Nat} {trlPre rsnsL rsns' arL ar' : List (BitVec 32)}
    (vL vals' : List (BitVec 8)) {fr : BitVec 64}
    (hcmpD : CompactPrefixOk F_cur cv dst arL)
    (harL : arL.length ≥ dst) (har' : ar'.length ≥ dst)
    (hpre : ∀ i < dst, ar'[i]? = arL[i]?)
    (hcl0 : cur_level = 0)
    (hfr : SweepFirstRedOk F_cur cv start dst rwL tePre trlPre rsnsL arL vL cur_level fr) :
    SweepFirstRedOk F_cur cv start dst rwL tePre trlPre rsns' ar' vals' cur_level fr := by
  cases hfr with
  | none heq => exact .none fr heq
  | some h =>
    have hpre_fr : ∀ i < fr.toNat, ar'[i]? = arL[i]? := fun i hi => hpre i (by omega)
    have hcmp_fr := (compactPrefix_of_prefix_agree h.2.2.1 (by omega) (by omega) hpre_fr).1
    have hmv' := moveRangeChain_congr h.2.2.2.2.1 (fun i _ hi => hpre i hi)
    have hrefs_eq := (compactPrefix_of_prefix_agree hcmpD harL har' hpre).2.1
    exact .some fr ⟨h.1, h.2.1, hcmp_fr, h.2.2.2.1, hmv', hrefs_eq ▸ h.2.2.2.2.2.1,
      fun hp0 => absurd hcl0 (Nat.ne_of_gt hp0)⟩

public theorem arenaClauseLits_of_tail {arL arPre : List (BitVec 32)} {src old_sz alen : Nat}
    (harL_l : alen ≤ arL.length) (harPre_l : alen ≤ arPre.length)
    (htail : ∀ i, src ≤ i → i < alen → arL[i]? = arPre[i]?) (hfit : src + 3 + old_sz ≤ alen) :
    ((arL.drop (src + 3)).take old_sz).map BitVec.toNat =
      ((arPre.drop (src + 3)).take old_sz).map BitVec.toNat := by
  congr 1; refine List.ext_getElem (by simp [Nat.min_eq_left,
    show old_sz ≤ arL.length - (src + 3) by omega,
    show old_sz ≤ arPre.length - (src + 3) by omega]) fun j hj1 _ => ?_
  have hj : j < old_sz := by
    simp only [List.length_take, List.length_drop] at hj1
    exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
  simp only [List.getElem_take, List.getElem_drop]
  have h1 := htail (src + 3 + j) (by omega) (by omega)
  rw [List.getElem?_eq_getElem (by omega : src + 3 + j < arL.length),
    List.getElem?_eq_getElem (by omega : src + 3 + j < arPre.length)] at h1
  exact Option.some.inj h1

@[expose] public def sweepClauseWithUnwSpec : Spec [i64, i64, i64, i32, .bool] [i64] :=
  fun (hp, src, dst, old_sz, at_root, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h sparseCollectArrs vs ∧
      dst.toNat ≤ src.toNat ∧ 3 ≤ old_sz.toNat ∧
      src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat ∧
      (at_root = true → h.cur_level = 0#64) ∧
      (∀ j < old_sz.toNat,
        (vs.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (at_root = true →
        Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs ∧
        BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause
            (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))) ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m ∧
      ∀ (r unass' unfl' te' wlen' wu' nb' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := collectSweepClauseHdr h unass' unfl' te' wlen' wu' nb' oom'
        DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
        (∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a) →
        (∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
          vs'.arena[i]? = vs.arena[i]?) →
        (at_root = false →
          r = old_sz.setWidth 64 ∧ h' = h ∧ (∀ a, a ≠ .arena → vs' a = vs a) ∧
          ∀ j < old_sz.toNat, vs'.arena[dst.toNat + 3 + j]? = vs.arena[src.toNat + 3 + j]?) →
        (at_root = true →
          Level0WitnessInv F0 F_cur (h'.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs' ∧
          BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
          h.trail_end.toNat ≤ te'.toNat ∧
          (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
            (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) ∧
          (r = 0xFFFFFFFE#64 → F0.Unsat) ∧ (r = 0xFFFFFFFD#64 → oom' = 1#64) ∧
          (r ≠ 0xFFFFFFFD#64 → oom' = h.oom) ∧ (r = 1#64 → h.trail_end.toNat < te'.toNat) ∧
          (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
            (∀ j < r.toNat,
              (vs'.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
            List.Sublist (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
              (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause
                (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)))) →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → Q (r, ()) m'

public theorem sweepClauseWithUnwSpec_of_spec {Γ : Env}
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec) :
    Γ.Has "kissat_sparse_sweep_clause" sweepClauseWithUnwSpec := by
  rintro ⟨hp, src, dst, old_sz, at_root, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hlen, hds, hsz, hfit, hroot, hlits, hinv, hm, hQ⟩
  have hm_carve : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆
      (ArrSet h (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs ⋆ R)) m := by
    rw [ArrSet.carve collectSweepClauseArrs collectSweepClauseArrs_sub_sparse
      sparseCollectArrs_nodup collectSweepClauseArrs_nodup] at hm
    framecalc using hm
  refine hSweep (hp, src, dst, old_sz, at_root, ()) m Q X
    ⟨h, F0, F_cur, vs, ArrSet h (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs ⋆ R,
      hb, col_arrLensOk_mono collectSweepClauseArrs_sub_sparse hlen, hds, hsz, hfit, hroot, hlits,
      hinv, hm_carve,
      fun r unass' unfl' te' wlen' wu' nb' oom' vs' m' hb' hlen' _ hout hnf htr hm' => ?_⟩
  let h' := collectSweepClauseHdr h unass' unfl' te' wlen' wu' nb' oom'
  let vsM := colMergeArrVals collectSweepClauseArrs vs' vs
  have hc : h.CfgEq h' := rfl
  have hlen_full := col_arrLensOk_merge hc hlen' hlen
  have har_eq : vsM.arena = vs'.arena := colMergeArrVals_mem (a := .arena) (by decide)
  have hwv_eq : vsM.watch_vec = vs'.watch_vec := colMergeArrVals_mem (a := .watch_vec) (by decide)
  have hws_eq : vsM.watch_stk = vs'.watch_stk := colMergeArrVals_mem (a := .watch_stk) (by decide)
  have hnfM : at_root = false →
      r = old_sz.setWidth 64 ∧ h' = h ∧ (∀ a, a ≠ .arena → vsM a = vs a) ∧
      ∀ j < old_sz.toNat, vsM.arena[dst.toNat + 3 + j]? = vs.arena[src.toNat + 3 + j]? := by
    intro hf; obtain ⟨hr, hh, hna, hcp⟩ := hnf hf
    refine ⟨hr, hh, fun a ha => ?_, fun j hj => by rw [har_eq]; exact hcp j hj⟩
    by_cases hs : a ∈ collectSweepClauseArrs
    · rw [colMergeArrVals_mem hs]; exact hna a ha
    · exact colMergeArrVals_not_mem hs
  have htrM : at_root = true →
      Level0WitnessInv F0 F_cur (h'.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsM ∧
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vsM.watch_vec vsM.watch_stk ∧
      h.trail_end.toNat ≤ te'.toNat ∧
      (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
        (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) ∧
      (r = 0xFFFFFFFE#64 → F0.Unsat) ∧ (r = 0xFFFFFFFD#64 → oom' = 1#64) ∧
      (r ≠ 0xFFFFFFFD#64 → oom' = h.oom) ∧ (r = 1#64 → h.trail_end.toNat < te'.toNat) ∧
      (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
        (∀ j < r.toNat,
          (vsM.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
        List.Sublist (((vsM.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
          (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause
            (((vsM.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat))) := by
    intro ht; obtain ⟨hw, hb2, hte, hrc, h2, hd, hnd, h1, hsub⟩ := htr ht
    have hva : vsM.values = vs'.values := colMergeArrVals_mem (a := .values) (by decide)
    have hlv : vsM.level = vs'.level := colMergeArrVals_mem (a := .level) (by decide)
    have hrs : vsM.reason = vs'.reason := colMergeArrVals_mem (a := .reason) (by decide)
    have htl : vsM.trail = vs'.trail := colMergeArrVals_mem (a := .trail) (by decide)
    have htp : vsM.trail_pos = vs'.trail_pos := colMergeArrVals_mem (a := .trail_pos) (by decide)
    have hwM : Level0WitnessInv F0 F_cur (h'.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsM :=
      { cur_level_zero := hw.cur_level_zero, ext_sound := hw.ext_sound
        inconsistent_sound := hw.inconsistent_sound
        arena := by have ha := hw.arena; simpa only [har_eq] using ha
        srch_ok := by have hs := hw.srch_ok; simpa only [har_eq] using hs
        watches := by have hwt := hw.watches; simpa only [har_eq, hwv_eq, hws_eq] using hwt
        trail_lits_lt := by simpa only [htl] using hw.trail_lits_lt
        trail_vars_nodup := by simpa only [htl] using hw.trail_vars_nodup
        vals_domain := by simpa only [hva] using hw.vals_domain
        vals_true_iff := by simpa only [hva, htl] using hw.vals_true_iff
        vals_false_iff := by simpa only [hva, htl] using hw.vals_false_iff
        lvl_zero := by simpa only [hlv, htl] using hw.lvl_zero
        level0_sound := by simpa only [htl] using hw.level0_sound
        trail_pos_inv := by simpa only [htp, htl] using hw.trail_pos_inv
        level0_rsn_none := by simpa only [hrs, htl] using hw.level0_rsn_none }
    exact ⟨hwM, by simpa only [hwv_eq, hws_eq] using hb2, hte, hrc, h2, hd, hnd, h1,
      by simpa only [har_eq] using hsub⟩
  refine hQ r unass' unfl' te' wlen' wu' nb' oom' vsM m' hb' hlen_full
    (fun _ ha => colMergeArrVals_not_mem ha) (fun i hi => by rw [har_eq]; exact hout i hi)
    hnfM htrM ?_
  have hc1 : ArrSet h' collectSweepClauseArrs vs' = ArrSet h' collectSweepClauseArrs vsM :=
    ArrSet.congr_vals fun a ha => (colMergeArrVals_mem ha).symm
  have hc2 : ArrSet h (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs =
      ArrSet h' (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vsM := by
    rw [ArrSet.congr_hdr hc]
    exact ArrSet.congr_vals fun a ha => by
      have hnin : a ∉ collectSweepClauseArrs := by simpa using (List.mem_filter.mp ha).2
      exact (colMergeArrVals_not_mem hnin).symm
  have hm'' : (Eq (h'.At hp) ⋆ (ArrSet h' collectSweepClauseArrs vs' ⋆
      ArrSet h (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs) ⋆ R) m' := by
    simpa only [Std.ExtHashMap.sep_assoc] using hm'
  rw [ArrSet.carve collectSweepClauseArrs collectSweepClauseArrs_sub_sparse sparseCollectArrs_nodup
    collectSweepClauseArrs_nodup, ← hc1, ← hc2]
  exact hm''

end LeanQbe.T.Examples.Kissat.Proofs.Collect
