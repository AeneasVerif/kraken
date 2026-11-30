/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.ReduceLitInv
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# BFS Watch-Scan Proof for `kissat_transitive_reduce_literal` (`Proofs.Transitive.ReduceLitBfs`)

Defines `trLitBfsExpr` (one queue iteration scanning negated binary watches in `TransUnrollInv`)
and proves `tr_lit_bfs_wp` via FrameCalc (`set_option framecalc.check true`, `0` `Proof.*`
imports, `0` module-wide `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive

private theorem litMem_eq_unroll (hp : BitVec 64) {h_l h : FullHdr}
    (heq : h = h_l.set_trail_end h.trail_end) (vs : ArrVals) (R_ctx R : Mem 64 → Prop) :
    LitMem hp h vs R_ctx R =
      (Eq (h.toBytes.At hp) ⋆ array (t := i8) h_l.values vs.values ⋆
        array (t := i32) h_l.flags vs.flags ⋆ array (t := i32) h_l.trail vs.trail ⋆
        array (t := i32) h_l.watch_vec vs.watch_vec ⋆
        array (t := i32) h_l.watch_stk vs.watch_stk ⋆
        ArrSet h_l transLitRestArrs vs ⋆ R_ctx ⋆ R) := by
  unfold LitMem
  have h1 : h.values = h_l.values := by rw [heq]; rfl
  have h2 : h.flags = h_l.flags := by rw [heq]; rfl
  have h3 : h.trail = h_l.trail := by rw [heq]; rfl
  have h4 : h.watch_vec = h_l.watch_vec := by rw [heq]; rfl
  have h5 : h.watch_stk = h_l.watch_stk := by rw [heq]; rfl
  have hr : ArrSet h transLitRestArrs vs = ArrSet h_l transLitRestArrs vs := by
    rw [heq]; cases h_l; rfl
  rw [h1, h2, h3, h4, h5, hr]

private theorem litMem_hdr_swap (hp : BitVec 64) {h_l h : FullHdr}
    (heq : h = h_l.set_trail_end h.trail_end) (vs : ArrVals) (R_ctx R : Mem 64 → Prop) :
    (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.trail vs.trail ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        ArrSet h transLitRestArrs vs ⋆ R_ctx ⋆ R) =
      (Eq (h.toBytes.At hp) ⋆ array (t := i8) h_l.values vs.values ⋆
        array (t := i32) h_l.flags vs.flags ⋆ array (t := i32) h_l.trail vs.trail ⋆
        array (t := i32) h_l.watch_vec vs.watch_vec ⋆
        array (t := i32) h_l.watch_stk vs.watch_stk ⋆
        ArrSet h_l transLitRestArrs vs ⋆ R_ctx ⋆ R) := by
  have h1 : h.values = h_l.values := by rw [heq]; rfl
  have h2 : h.flags = h_l.flags := by rw [heq]; rfl
  have h3 : h.trail = h_l.trail := by rw [heq]; rfl
  have h4 : h.watch_vec = h_l.watch_vec := by rw [heq]; rfl
  have h5 : h.watch_stk = h_l.watch_stk := by rw [heq]; rfl
  have hr : ArrSet h transLitRestArrs vs = ArrSet h_l transLitRestArrs vs := by
    rw [heq]; cases h_l; rfl
  rw [h1, h2, h3, h4, h5, hr]

private theorem tr_lit_push_bounds {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved ot : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_te : h_pre.trail_end = h0.trail_end)
    (hpre_trl : ∀ i < h0.trail_end.toNat, vs_pre.trail[i]? = vs0.trail[i]?)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hot : ot < 2 * h_pre.cur_vars.toNat) (hzero : vs.values[ot]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [src, ot])) :
    let te := h.trail_end.toNat
    te < h_pre.cur_vars.toNat ∧ te < vs.trail.length ∧ ot < vs.values.length ∧
    (ot ^^^ 1) < vs.values.length ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 ot)).toNat = ot ∧
    (BitVec.setWidth 64 ((BitVec.ofNat 32 ot) ^^^ 1#32)).toNat = ot ^^^ 1 ∧
    (te < 2 ^ 64 ∧ (BitVec.ofNat 64 te + 1#64).toNat = te + 1) ∧
    TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved
      (h.set_trail_end (h.trail_end + 1#64))
      ((vs.set .values ((vs.values.set ot 1#8).set (ot ^^^ 1) 0xFF#8)).set .trail
        (vs.trail.set te (BitVec.ofNat 32 ot))) := by
  obtain ⟨hte_lt, hpush⟩ := hu.push hw0 hpre_vals hpre_te hpre_trl hpre_cv hot hzero hent
  have hcv : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
  have hmv : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
  have hmx : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := hcv ▸ hmv ▸ hu.bounds.cur_vars_le
  have htrl_l : vs.trail.length = h_pre.max_vars.toNat := by
    change (vs.get .trail).length = _; rw [hu.lens .trail (by decide)]; simp [expectedArrLen, hmv]
  have hval_l : vs.values.length = 2 * h_pre.max_vars.toNat := by
    change (vs.get .values).length = _; rw [hu.lens .values (by decide)]
    simp [expectedArrLen, hmv]
  have hmv_lt := hmv ▸ hu.bounds.max_vars_lt
  unfold dimacsBound at hmv_lt
  have hte_bv : h.trail_end.toNat < 2 ^ 64 := by omega
  have hot_bv : (BitVec.ofNat 32 ot).toNat = ot := tr_bv32_ofNat_eq (by omega)
  have hsw : (BitVec.setWidth 64 (BitVec.ofNat 32 ot)).toNat = ot := by
    rw [tr_bv32_setWidth64, hot_bv]
  have hsw_not : (BitVec.setWidth 64 ((BitVec.ofNat 32 ot) ^^^ 1#32)).toNat = ot ^^^ 1 := by
    rw [tr_bv32_setWidth64, tr_bv32_xor1, hot_bv]
  have hnot_lt : ot ^^^ 1 < 2 * h_pre.cur_vars.toNat := litNeg_lt_two_mul hot
  exact ⟨hte_lt, by omega, by omega, by omega, hsw, hsw_not, ⟨hte_bv, by bv_omega⟩, hpush⟩

private theorem tr_lit_push_watch_mono {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {nql wp rem nt : Nat} {vals' : List (BitVec 8)} {trl' : List (BitVec 32)} {te' : BitVec 64}
    (hts : TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      nql wp rem nt) :
    let h' := h.set_trail_end te'
    let vs' := (vs.set .values vals').set .trail trl'
    TombWatchSliceOk F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena vs'.watch_stk
      nql wp rem nt := by
  intro h' vs'
  have hcv : h'.cur_vars = h.cur_vars := rfl
  have hal : h'.arena_len = h.arena_len := rfl
  have har : vs'.arena = vs.arena := rfl
  have hws : vs'.watch_stk = vs.watch_stk := rfl
  rw [hcv, hal, har, hws]
  exact hts

private theorem tr_lit_bfs_falsified {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved ql ot : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars) (hcl0 : h0.cur_level = 0#64)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hot : ot < 2 * h_pre.cur_vars.toNat) (hot_len : ot < vs.values.length)
    (hslt : (vs.values[ot]'hot_len |>.signExtend 32).slt 0#32 = true)
    (h_src_ql : (cnfOfClauses F_cur).EntailsClause (cnfClause [src, ql]))
    (h_nql_ot : (cnfOfClauses F_cur).EntailsClause (cnfClause [ql ^^^ 1, ot])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [src]) := by
  have hdom := hu.vals_domain hw0 hpre_vals hpre_cv hot
  have hget : vs.values[ot]?.getD 0#8 = vs.values[ot]'hot_len := by
    simp [List.getElem?_eq_getElem hot_len]
  have hff : vs.values[ot]?.getD 0#8 = 0xFF#8 := by
    rw [hget]; exact tr_vals_ff_of_domain (hget ▸ hdom) rfl hslt
  exact hu.entails_src_of_falsified hw0 hcl0 hpre_vals hpre_cv hot hff
    (entails_pair_trans h_src_ql h_nql_ot)

private theorem tr_lit_bfs_watch_end {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src off p end_v red saved nql : Nat}
    (ho : TransOuterInv F0 F_cur h0 vs0 src off p end_v red h_pre vs_pre)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hnql : nql < 2 * h.cur_vars.toNat) :
    let woff := watchOff vs.watch_vec nql
    let wsz := watchSize vs.watch_vec nql
    woff + wsz ≤ h.wlen.toNat ∧
    ∃ (h2n : 2 * nql < vs.watch_vec.length) (h2n1 : 2 * nql + 1 < vs.watch_vec.length),
      (BitVec.setWidth 64 (vs.watch_vec[2 * nql]'h2n)).toNat = woff ∧
      (BitVec.setWidth 64 (vs.watch_vec[2 * nql + 1]'h2n1)).toNat = wsz ∧
      ∃ nt, TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        nql woff wsz nt := by
  have ⟨hb, nt, hts⟩ := hu.watch_slice ho hnql
  have hcv : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
  have hmv : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
  have hvw : vs.watch_vec.length = 4 * h.max_vars.toNat := by
    change (vs.get .watch_vec).length = _
    rw [hu.lens .watch_vec (by decide)]; simp [expectedArrLen]
  have hmx := hu.bounds.cur_vars_le
  have h2n : 2 * nql < vs.watch_vec.length := by omega
  have h2n1 : 2 * nql + 1 < vs.watch_vec.length := by omega
  refine ⟨hb, h2n, h2n1, ?_, ?_, nt, hts⟩
  · rw [tr_bv32_setWidth64]
    simp only [watchOff, List.getElem?_eq_getElem h2n, Option.getD_some]
  · rw [tr_bv32_setWidth64]
    simp only [watchSize, List.getElem?_eq_getElem h2n1, Option.getD_some]

public abbrev trLitBfsBinExpr (V : Ty → Type) (L : List Ty → Type)
    (Js : Tup L [[.bool, i64, .bool, i64]]) (Js_3 : Tup L [[i64, i64]])
    (p : Tup V [i64, i32, .bool]) (ld ld_4 : V i64) (p_13 : Tup V [i64])
    (p_30 : Tup V [.bool, i64, i64]) (p_38 : Tup V [i32])
    (p_62 : Tup V [.bool, i64, i64, .bool]) (p_69 : Tup V [i32])
    (p_75 : Tup V [i64]) (p_85 : Tup V [i64, i64]) (ld_17 : V i32) :
    Expr V L [.bool] :=
  Expr.group (fun (_Js_4 : Tup L [[]]) =>
    Blocks.cons (fun (_p_92 : Tup V []) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_85.snd.fst, Arg.imm 1, ()) }
    fun p_93 => Expr.group (fun (_Js_5 : Tup L [[i64]]) => Blocks.cons (fun (p_94 : Tup V [i64])
    => Expr.let_
    { sig := [i32, i32],
      code := OpCode.and i32,
      args := (Arg.var ld_17, Arg.imm 2147483647, ()) }
    fun p_95 => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.eq i32 .bool rfl,
      args := (Arg.var p_95.fst, Arg.var p_38.fst, ()) }
    fun p_96 => Expr.jnz (Arg.var p_96.fst) (Expr.jump Js.fst (Arg.var p_62.fst, Arg.var
    p_94.fst, Arg.imm true, Arg.var p_93.fst, ())) (Expr.group (fun (_Js : Tup L [[.bool]]) =>
    Blocks.cons (fun (_p : Tup V [.bool]) => Expr.jump Js_3.fst (Arg.var p_94.fst, Arg.var
    p_93.fst, ())) Blocks.nil) fun (Js_6 : Tup L [[.bool]]) => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_95.fst, ()) } fun p_97 =>
    Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var p_97.fst, Arg.var p_13.fst, ()) }
    fun p_98 => Expr.jnz (Arg.var p_98.fst) (Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_95.fst, ()) } fun p_99 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_99.fst, ()) }
    fun p_100 => Expr.load i8 (Arg.var p_100.fst) fun ld_18 => Expr.let_
    { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_101 => Expr.let_
    { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_18, ()) } fun p_102 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_101.fst, ()) } fun
    p_103 => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.slt i32 .bool rfl,
      args := (Arg.var p_102.fst, Arg.var p_103.fst, ()) }
    fun p_104 => Expr.jnz (Arg.var p_104.fst) (Expr.jump Js.fst (Arg.imm true, Arg.var p_94.fst,
    Arg.var p_62.snd.snd.snd.fst, Arg.var p_93.fst, ())) (Expr.group (fun (_Js : Tup L [[]]) =>
    Blocks.cons (fun (_p : Tup V []) => Expr.jump Js_6.fst (Arg.var p_62.fst, ())) Blocks.nil)
    fun (Js : Tup L [[]]) => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_95.fst, ()) } fun p_105 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_105.fst, ()) }
    fun p_106 => Expr.load i8 (Arg.var p_106.fst) fun ld_19 => Expr.let_
    { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_107 => Expr.let_
    { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_19, ()) } fun p_108 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_107.fst, ()) } fun
    p_109 => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.eq i32 .bool rfl,
      args := (Arg.var p_108.fst, Arg.var p_109.fst, ()) }
    fun p_110 => Expr.jnz (Arg.var p_110.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 144, ()) } fun
    p_111 => Expr.load i64 (Arg.var p_111.fst) fun ld_20 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 768, ()) } fun
    p_112 => Expr.load i64 (Arg.var p_112.fst) fun ld_21 => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var ld_20, Arg.var ld_21, ()) }
    fun p_113 => Expr.jnz (Arg.var p_113.fst) (Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_95.fst, ()) } fun p_114 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_114.fst, ()) }
    fun p_115 => Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) }
    fun p_116 => Expr.store (Arg.var p_116.fst) (Arg.var p_115.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var p_95.fst, Arg.imm 1, ()) } fun
    p_117 => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_117.fst, ()) } fun p_118 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_118.fst, ()) }
    fun p_119 => Expr.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 1, ()) } fun
    p_120 => Expr.let_
    { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.var p_120.fst, ()) } fun p_121 =>
    Expr.store (Arg.var p_121.fst) (Arg.var p_119.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 144, ()) } fun
    p_122 => Expr.load i64 (Arg.var p_122.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ld, Arg.imm 4, ()) } fun p_123
    => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_4, Arg.var p_123.fst, ()) }
    fun p_124 => Expr.store (Arg.var p_95.fst) (Arg.var p_124.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 144, ()) } fun
    p_125 => Expr.load i64 (Arg.var p_125.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 1, ()) } fun p_126
    => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 144, ()) } fun
    p => Expr.store (Arg.var p_126.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))))) (Expr.jump
    Js.fst ())) (Expr.jump Js.fst ()))) (Expr.jump Js_6.fst (Arg.var p_62.fst, ()))))
    Blocks.nil) fun (Js : Tup L [[i64]]) => Expr.let_
    { sig := [i64, i64],
      code := OpCode.sub i64,
      args := (Arg.var p_93.fst, Arg.var p_75.fst, ()) }
    fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.and i64, args := (Arg.var p.fst, Arg.imm 31, ()) } fun p
    => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.eq i64 .bool rfl,
      args := (Arg.var p.fst, Arg.imm 0, ()) }
    fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
      args := (Arg.var p_85.fst, Arg.imm 0, ()) }
    fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p_85.fst, Arg.imm 1, ()) } fun
    p => Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.jump Js.fst (Arg.var p_85.fst, ())))
    (Expr.jump Js.fst (Arg.var p_85.fst, ()))) Blocks.nil) fun (Js : Tup L [[]]) => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.eq i32 .bool rfl,
      args := (Arg.var p_69.fst, Arg.var p.snd.fst, ()) }
    fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.eq i64 .bool rfl,
      args := (Arg.var p_85.snd.fst, Arg.var p_30.snd.snd.fst, ()) }
    fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_85.snd.fst, Arg.imm 1, ()) }
    fun p => Expr.jump Js_3.fst (Arg.var p_85.fst, Arg.var p.fst, ())) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())

/-- BFS watch-scan step subexpression of `kissat_transitive_reduce_literal_body`. -/
public abbrev trLitBfsExpr (V : Ty → Type) (L : List Ty → Type)
    (Js : Tup L [[.bool, i64, i64, .bool]]) (Js_2 : Tup L [[]])
    (p : Tup V [i64, i32, .bool]) (ld ld_2 ld_3 ld_4 : V i64)
    (p_13 : Tup V [i64]) (p_30 : Tup V [.bool, i64, i64])
    (p_38 : Tup V [i32]) (p_62 : Tup V [.bool, i64, i64, .bool]) :
    Expr V L [.bool] :=
  Expr.jnz (Arg.var p_62.snd.snd.snd.fst) (Expr.jump Js_2.fst ()) (Expr.jnz (Arg.var p_62.fst)
    (Expr.jump Js_2.fst ()) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 144, ()) } fun
    p_63 => Expr.load i64 (Arg.var p_63.fst) fun ld_13 => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var p_62.snd.snd.fst, Arg.var ld_13, ()) }
    fun p_64 => Expr.jnz (Arg.var p_64.fst) (Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
      args := (Arg.var p_62.snd.fst, Arg.imm 0, ()) }
    fun p_65 => Expr.jnz (Arg.var p_65.fst) (Expr.let_
    { sig := [i64, i64],
      code := OpCode.mul i64,
      args := (Arg.var p_62.snd.snd.fst, Arg.imm 4, ()) }
    fun p_66 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_4, Arg.var p_66.fst, ()) }
    fun p_67 => Expr.load i32 (Arg.var p_67.fst) fun ld_14 => Expr.let_
    { sig := [i64, i64],
      code := OpCode.add i64,
      args := (Arg.var p_62.snd.snd.fst, Arg.imm 1, ()) }
    fun p_68 => Expr.let_
    { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var ld_14, Arg.imm 1, ()) } fun
    p_69 => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_69.fst, ()) } fun p_70 =>
    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_71 =>
    Expr.let_
    { sig := [i64, i64],
      code := OpCode.shl i64,
      args := (Arg.var p_70.fst, Arg.var p_71.fst, ()) }
    fun p_72 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_72.fst, Arg.imm 4, ()) } fun
    p_73 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_2, Arg.var p_73.fst, ()) }
    fun p_74 => Expr.load i32 (Arg.var p_74.fst) fun ld_15 => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_15, ()) } fun p_75 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_69.fst, ()) } fun
    p_76 => Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun
    p_77 => Expr.let_
    { sig := [i64, i64],
      code := OpCode.shl i64,
      args := (Arg.var p_76.fst, Arg.var p_77.fst, ()) }
    fun p_78 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_78.fst, Arg.imm 1, ()) } fun
    p_79 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_79.fst, Arg.imm 4, ()) } fun
    p_80 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_2, Arg.var p_80.fst, ()) }
    fun p_81 => Expr.load i32 (Arg.var p_81.fst) fun ld_16 => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_16, ()) } fun p_82 =>
    Expr.let_
    { sig := [i64, i64],
      code := OpCode.add i64,
      args := (Arg.var p_75.fst, Arg.var p_82.fst, ()) }
    fun p_83 => Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p_62.snd.fst, Arg.imm 1, ()) }
    fun p_84 => Expr.group (fun (_Js_3 : Tup L [[.bool, i64, .bool, i64]]) => Blocks.cons
    (fun (p : Tup V [.bool, i64, .bool, i64]) => Expr.jump Js.fst (Arg.var p.fst, Arg.var
    p.snd.fst, Arg.var p_68.fst, Arg.var p.snd.snd.fst, ())) Blocks.nil) fun (Js : Tup L
    [[.bool, i64, .bool, i64]]) => Expr.group (fun (Js_3 : Tup L [[i64, i64]]) =>
    Blocks.cons (fun (p_85 : Tup V [i64, i64]) => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var p_85.snd.fst, Arg.var p_83.fst, ()) }
    fun p_86 => Expr.jnz (Arg.var p_86.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_85.snd.fst, Arg.imm 4, ()) }
    fun p_87 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_3, Arg.var p_87.fst, ()) }
    fun p_88 => Expr.load i32 (Arg.var p_88.fst) fun ld_17 => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.eq i32 .bool rfl,
      args := (Arg.var ld_17, Arg.imm 4294967295, ()) }
    fun p_89 => Expr.jnz (Arg.var p_89.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_85.snd.fst, Arg.imm 1, ()) }
    fun p => Expr.jump Js_3.fst (Arg.var p_85.fst, Arg.var p.fst, ())) (Expr.let_
    { sig := [i32, i32],
      code := OpCode.and i32,
      args := (Arg.var ld_17, Arg.imm 2147483648, ()) }
    fun p_90 => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.eq i32 .bool rfl,
      args := (Arg.var p_90.fst, Arg.imm 0, ()) }
    fun p_91 => Expr.jnz (Arg.var p_91.fst) (Expr.jnz (Arg.var p.snd.snd.fst) (Expr.jump Js.fst
    (Arg.var p_62.fst, Arg.var p_85.fst, Arg.var p_62.snd.snd.snd.fst, Arg.var p_85.snd.fst,
    ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_85.snd.fst, Arg.imm 2, ()) }
    fun p => Expr.group (fun (_Js : Tup L [[i64]]) => Blocks.cons (fun (p_92 : Tup V [i64]) =>
    Expr.jump Js_3.fst (Arg.var p_92.fst, Arg.var p.fst, ())) Blocks.nil) fun (Js : Tup L
    [[i64]]) => Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p.fst, Arg.var p_75.fst, ()) }
    fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.and i64, args := (Arg.var p.fst, Arg.imm 31, ()) } fun p
    => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.eq i64 .bool rfl,
      args := (Arg.var p.fst, Arg.imm 0, ()) }
    fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
      args := (Arg.var p_85.fst, Arg.imm 0, ()) }
    fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p_85.fst, Arg.imm 1, ()) } fun
    p => Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.jump Js.fst (Arg.var p_85.fst, ())))
    (Expr.jump Js.fst (Arg.var p_85.fst, ())))) (trLitBfsBinExpr V L Js Js_3 p ld ld_4 p_13
    p_30 p_38 p_62 p_69 p_75 p_85 ld_17))) (Expr.jump Js.fst (Arg.var p_62.fst, Arg.var p_85.fst,
    Arg.var p_62.snd.snd.snd.fst, Arg.var p_85.snd.fst, ()))) Blocks.nil) fun (Js : Tup L
    [[i64, i64]])
    => Expr.jump Js.fst (Arg.var p_84.fst, Arg.var p_75.fst, ())) (Expr.jump Js_2.fst ()))
    (Expr.jump Js_2.fst ())))

private theorem tr_lit_bfs_bin_wp {Γ : Env} {hp : BitVec 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h_l h_b h_w : FullHdr}
    {vs0 vs_l vs_b vs_w : ArrVals} {src nql ww : BitVec 32} {stop_early : Bool}
    {off end_v saved woff wsz wend nt_w : Nat}
    {B : Cont [.bool, i64, .bool, i64]} {L : Cont [i64, i64]}
    {p_13_v : Val i64} {p_30 : Tup Val [.bool, i64, i64]} {p_38 : Tup Val [i32]}
    {fail_b hit_b : Bool} {ticks_b qhead_b tw wp p_75_v : Val i64}
    {R_ctx R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {mw : Mem 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hcl0 : h0.cur_level = 0#64)
    (hb_l : TransOuterBase F0 F_cur h0 vs0 src.toNat off end_v h_l vs_l)
    (hp13 : p_13_v.toNat = 2 * h0.cur_vars.toNat)
    (hu_b : TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_b vs_b)
    (hw_bnd : wend ≤ h_b.wcap.toNat)
    (hfail_b : fail_b = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (h_src_ql : (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat, nql.toNat ^^^ 1]))
    (_hp75 : p_75_v.toNat = woff) (hwend_def : wend = woff + wsz)
    (hwp_ge : woff ≤ wp.toNat) (hwp_lt : wp.toNat < wend)
    (hu_w : TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_w vs_w)
    (hte_w : saved < h_w.trail_end.toNat) (hte_mono : h_b.trail_end.toNat ≤ h_w.trail_end.toNat)
    (h_ot_lt : (ww &&& 0x7FFFFFFF#32).toNat < 2 * h_w.cur_vars.toNat)
    (h_nql_ot : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [nql.toNat, (ww &&& 0x7FFFFFFF#32).toNat]))
    (hts_bin : TombWatchSliceOk F_cur h_w.cur_vars.toNat h_w.arena_len.toNat vs_w.arena
      vs_w.watch_stk nql.toNat (wp.toNat + 1) (wend - wp.toNat - 1) nt_w)
    (hm_w : LitMem hp h_w vs_w R_ctx R mw)
    (hB : ∀ (bst : Bool × BitVec 64 × Bool × BitVec 64 × FullHdr × ArrVals) (m'' : Mem 64),
      (match bst with
        | (fb', _, _, _, h_w, vs_w) =>
          TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_w vs_w ∧
          saved < h_w.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_w.trail_end.toNat ∧
          (fb' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
          LitMem hp h_w vs_w R_ctx R m'') →
      B (match bst with | (fb', tb', hb', wp', _, _) => (fb', tb', hb', wp', ())) m'')
    (hL : ∀ (st' : BitVec 64 × BitVec 64 × Nat × FullHdr × ArrVals) (m'' : Mem 64),
      wend - st'.2.1.toNat < wend - wp.toNat →
      (match st' with
        | (_tw, wp, nt_w, h_w, vs_w) =>
          woff ≤ wp.toNat ∧ wp.toNat ≤ wend ∧
          TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_w vs_w ∧
          saved < h_w.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_w.trail_end.toNat ∧
          TombWatchSliceOk F_cur h_w.cur_vars.toNat h_w.arena_len.toNat vs_w.arena
            vs_w.watch_stk nql.toNat wp.toNat (wend - wp.toNat) nt_w ∧
          LitMem hp h_w vs_w R_ctx R m'') →
      L (match st' with | (tw, wp, _, _, _) => (tw, wp, ())) m'') :
    T.wp Γ Q X (trLitBfsBinExpr Val Cont (B, ()) (L, ()) (hp, src, stop_early, ())
      h_l.values h_l.trail (p_13_v, ()) p_30 p_38 (fail_b, ticks_b, qhead_b, hit_b, ())
      (nql, ()) (p_75_v, ()) (tw, wp, ()) ww) mw := by
  have hcv_w : h_w.cur_vars = h_l.cur_vars := by rw [hu_w.hdr_eq]; rfl
  have hmv_w : h_w.max_vars = h_l.max_vars := by rw [hu_w.hdr_eq]; rfl
  have hte_bv_w : h_w.trail_end.toNat < 2 ^ 64 := by
    have := hu_w.bounds.max_vars_lt; unfold dimacsBound at this
    have := hu_w.bounds.trail_end_le; have := hu_w.bounds.cur_vars_le; omega
  have hwp1 : (wp + 1#64).toNat = wp.toNat + 1 := by
    have := hu_b.bounds.wcap_lt; unfold dimacsBound at this; bv_omega
  refine wp_join0 (fun mk => mk = mw) ?_ ?_
  · intro _ mk rfl
    rw [Blocks.get_here]
    c0_hsteps_nogrp
    refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ mt => mt = mk) ?_ ?_
    · intro _ tw' mt rfl
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hB (fail_b, tw', true, wp + 1#64, h_w, vs_w) mt
              ⟨hu_w, hte_w, hte_mono, hfail_b, hm_w⟩
        · ftactic =>
            refine wp_join_state1 (t := .bool) (α := Bool × FullHdr × ArrVals)
              (fun (fb'', _, _) => fb'')
              (fun (fb'', h_p, vs_p) mk =>
                TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_p vs_p ∧
                saved < h_p.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_p.trail_end.toNat ∧
                (fb'' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
                TombWatchSliceOk F_cur h_p.cur_vars.toNat h_p.arena_len.toNat vs_p.arena
                  vs_p.watch_stk nql.toNat (wp.toNat + 1) (wend - (wp.toNat + 1)) nt_w ∧
                LitMem hp h_p vs_p R_ctx R mk) ?_ ?_
            · intro _ ⟨fb'', h_p, vs_p⟩ mk ⟨hu_p, hte_p, hte_mp, hf_p, hts_p, hm_p⟩
              rw [Blocks.get_here]
              exact hL (tw', wp + 1#64, nt_w, h_p, vs_p) mk
                (by dsimp only; rw [hwp1]; have := hwp_lt; omega)
                ⟨by rw [hwp1]; omega, by rw [hwp1]; omega, hu_p, hte_p, hte_mp,
                  by simpa only [hwp1] using hts_p, hm_p⟩
            · intro Jbl hJbl
              let other := ww &&& 0x7FFFFFFF#32
              have hot_lt_w : other.toNat < 2 * h_l.cur_vars.toNat := hcv_w ▸ h_ot_lt
              have hot_vlen : other.toNat < vs_w.values.length := by
                change other.toNat < (vs_w.get .values).length
                rw [hu_w.lens .values (by decide)]; simp only [expectedArrLen]
                have := congrArg BitVec.toNat hcv_w
                have := hu_w.bounds.cur_vars_le; omega
              have hot1_vlen : (other ^^^ 1#32).toNat < vs_w.values.length := by
                rw [tr_bv32_xor1]
                have h_neg := litNeg_lt_two_mul h_ot_lt
                change _ < (vs_w.get .values).length
                rw [hu_w.lens .values (by decide)]; simp only [expectedArrLen]
                have := hu_w.bounds.cur_vars_le; dsimp only [other] at h_neg ⊢; omega
              have htrl_w : vs_w.trail.length = h_l.max_vars.toNat := by
                change (vs_w.get .trail).length = _
                rw [hu_w.lens .trail (by decide)]; simp only [expectedArrLen, hmv_w]
              have h_ot_bv64 : (BitVec.setWidth 64 other).toNat = other.toNat :=
                tr_bv32_setWidth64 other
              have h_not_bv64 : (BitVec.setWidth 64 (other ^^^ 1#32)).toNat =
                  (other ^^^ 1#32).toNat := tr_bv32_setWidth64 _
              have h_nql_ql : (cnfOfClauses F_cur).EntailsClause
                  (cnfClause [(nql.toNat ^^^ 1) ^^^ 1, other.toNat]) := by
                have hxx : (nql.toNat ^^^ 1) ^^^ 1 = nql.toNat := by
                  simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                rw [hxx]; exact h_nql_ot
              rw [litMem_hdr_swap hp hu_w.hdr_eq] at hm_w
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rw [← litMem_hdr_swap hp hu_w.hdr_eq] at hm_w
                    exact hB (true, tw', hit_b, wp + 1#64, h_w, vs_w) mt
                      ⟨hu_w, hte_w, hte_mono, fun _ =>
                        tr_lit_bfs_falsified hw0 hb_l.values_eq hb_l.cur_vars_eq hcl0 hu_w
                          hot_lt_w hot_vlen (by assumption) h_src_ql h_nql_ql, hm_w⟩
                · ftactic =>
                    rw [← litMem_hdr_swap hp hu_w.hdr_eq] at hm_w
                    refine wp_join_state0 (α := FullHdr × ArrVals) (fun (h_p, vs_p) mp =>
                      TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_p vs_p ∧
                      saved < h_p.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_p.trail_end.toNat ∧
                      TombWatchSliceOk F_cur h_p.cur_vars.toNat h_p.arena_len.toNat vs_p.arena
                        vs_p.watch_stk nql.toNat (wp.toNat + 1) (wend - (wp.toNat + 1)) nt_w ∧
                      LitMem hp h_p vs_p R_ctx R mp) ?_ ?_
                    · intro _ ⟨h_p, vs_p⟩ mp ⟨hu_p, hte_p, hte_mp, hts_p, hm_p⟩
                      rw [Blocks.get_here]
                      c0_hsteps
                      exact hJbl (fail_b, h_p, vs_p) mp
                        ⟨hu_p, hte_p, hte_mp, hfail_b, hts_p, hm_p⟩
                    · intro Jp hJp
                      have hts_bin' : TombWatchSliceOk F_cur h_w.cur_vars.toNat h_w.arena_len.toNat
                          vs_w.arena vs_w.watch_stk nql.toNat (wp.toNat + 1)
                          (wend - (wp.toNat + 1)) nt_w := by
                        simpa only [show wend - wp.toNat - 1 = wend - (wp.toNat + 1) by omega]
                          using hts_bin
                      have hJp_noop : Jp () mt :=
                        hJp (h_w, vs_w) mt ⟨hu_w, hte_w, hte_mono, hts_bin', hm_w⟩
                      rw [litMem_hdr_swap hp hu_w.hdr_eq] at hm_w
                      c0_hsteps_nogrp
                      · rw [← litMem_hdr_swap hp hu_w.hdr_eq] at hm_w
                        have h_mod : (ww &&& 2147483647).toNat % 2 ^ 64 = other.toNat := by
                          dsimp only [other]; bv_omega
                        have hot_z_sxt :
                            (vs_w.values[other.toNat]'hot_vlen |>.signExtend 32) = 0#32 := by
                          simpa only [h_mod] using
                            (by assumption :
                              BitVec.signExtend 32
                                vs_w.values[(ww &&& 2147483647).toNat % 2 ^ 64] = _)
                        have hdom_o := hu_w.vals_domain hw0 hb_l.values_eq hb_l.cur_vars_eq hot_lt_w
                        have hg_o : vs_w.values[other.toNat]?.getD 0#8 =
                            vs_w.values[other.toNat]'hot_vlen := by
                          simp [List.getElem?_eq_getElem hot_vlen]
                        have hot_z := hg_o ▸
                          tr_vals_zero_of_domain (hg_o ▸ hdom_o) rfl hot_z_sxt
                        have hpb := tr_lit_push_bounds hw0 hb_l.values_eq hb_l.trail_end_eq
                          hb_l.trail_pref hb_l.cur_vars_eq hu_w hot_lt_w hot_z
                          (entails_pair_trans h_src_ql h_nql_ql)
                        obtain ⟨hte_lt_w, _, _, _, _, _, ⟨_, _⟩, hpush⟩ := hpb
                        have hte_lt_bv : h_w.trail_end.toNat < h_l.cur_vars.toNat := hte_lt_w
                        have hpush_te :
                            (h_w.set_trail_end (h_w.trail_end + 1#64)).trail_end.toNat =
                              h_w.trail_end.toNat + 1 := by
                          change (h_w.trail_end + 1#64).toNat = _; bv_omega
                        rw [litMem_hdr_swap hp hu_w.hdr_eq] at hm_w
                        dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ hm_cur
                            have hpk2_eq : pk2 = (vs_w.values.set other.toNat 1#8).set
                                (other.toNat ^^^ 1) 0xFF#8 := by
                              rw [hpk2, hpk1]; rfl
                            have hpk3_eq : pk3 = vs_w.trail.set h_w.trail_end.toNat
                                (BitVec.ofNat 32 other.toNat) := by
                              rw [hpk3]
                              congr 1
                              · have hmv_lt := hb_l.bounds.max_vars_lt
                                unfold dimacsBound at hmv_lt
                                have := hb_l.bounds.cur_vars_le; bv_omega
                              · exact BitVec.eq_of_toNat_eq (by
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                            rw [hpk2_eq, hpk3_eq] at hm_cur
                            exact hJp (_, _) _ ⟨hpush, by rw [hpush_te]; omega,
                              Nat.le_trans hte_mono (by rw [hpush_te]; omega),
                              tr_lit_push_watch_mono hts_bin', by
                                rw [litMem_hdr_swap hp hpush.hdr_eq]
                                erw [ArrSet.set_of_not_mem (h := h_l) (as := transLitRestArrs)
                                  (a := .trail) (by decide),
                                  ArrSet.set_of_not_mem (h := h_l) (as := transLitRestArrs)
                                    (vs := vs_w) (a := .values) (by decide)]
                                dsimp only [ArrVals.set]
                                framecalc⟩
                      · exact hJp_noop
                · ftactic =>
                    exfalso
                    have hlt_p13 : (ww &&& 2147483647).toNat % 2 ^ 64 < p_13_v.toNat := by
                      have h_mod : (ww &&& 2147483647).toNat % 2 ^ 64 = other.toNat := by
                        dsimp only [other]; bv_omega
                      rw [h_mod]; exact hp13.symm ▸ (hb_l.cur_vars_eq ▸ hot_lt_w)
                    exact absurd hlt_p13 (by assumption)
    · intro Jtk hJtk
      dsimp only
      sym => fsteps_nogrp <;> (try ftactic => rfl)
  · intro Jsk hJsk
    dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hL (tw, wp + 1#64, nt_w, h_w, vs_w) mw
            (by dsimp only; rw [hwp1]; have := hwp_lt; omega)
            ⟨by rw [hwp1]; omega, by rw [hwp1]; omega, hu_w, hte_w, hte_mono, by
              rw [hwp1, show wend - (wp.toNat + 1) = wend - wp.toNat - 1 by omega]; exact hts_bin,
              hm_w⟩
      · ftactic => rfl
      · ftactic => rfl

/-- FrameCalc WP lemma for `trLitBfsExpr` (one queue iteration scanning negated binary watches). -/
public theorem tr_lit_bfs_wp {Γ : Env} {hp : BitVec 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h_l h_b : FullHdr}
    {vs0 vs_l vs_b : ArrVals} {src : BitVec 32} {stop_early : Bool}
    {off p_v end_v red saved : Nat}
    {Jbfs : Cont [.bool, i64, i64, .bool]} {Jex : Cont []}
    {p_13_v : Val i64} {p_30 : Tup Val [.bool, i64, i64]} {p_38 : Tup Val [i32]}
    {fail_b hit_b : Bool} {ticks_b qhead_b : Val i64}
    {R_ctx R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m_b : Mem 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hcl0 : h0.cur_level = 0#64)
    (_hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat)
    (hto_l : TransOuterInv F0 F_cur h0 vs0 src.toNat off p_v end_v red h_l vs_l)
    (hp13 : p_13_v.toNat = 2 * h0.cur_vars.toNat)
    (hu_b : TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_b vs_b)
    (hqh_ge : saved ≤ qhead_b.toNat) (_hqh_le : qhead_b.toNat ≤ h_b.trail_end.toNat)
    (hte_gt : saved < h_b.trail_end.toNat)
    (hfail_b : fail_b = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (hm_b : LitMem hp h_b vs_b R_ctx R m_b)
    (hJex : ∀ u m, LitMem hp h_b vs_b R_ctx R m → Jex u m)
    (hJbfs : ∀ fb tb qhb hb m,
      h_l.cur_vars.toNat - qhb.toNat < h_l.cur_vars.toNat - qhead_b.toNat →
      (∃ h' vs', TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h' vs' ∧
        saved ≤ qhb.toNat ∧ qhb.toNat ≤ h'.trail_end.toNat ∧
        saved < h'.trail_end.toNat ∧
        (fb = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
        LitMem hp h' vs' R_ctx R m) →
      Jbfs (fb, tb, qhb, hb, ()) m) :
    wp Γ Q X (trLitBfsExpr Val Cont (Jbfs, ()) (Jex, ()) (hp, src, stop_early, ())
      h_l.values h_l.watch_vec h_l.watch_stk h_l.trail (p_13_v, ()) p_30 p_38
      (fail_b, ticks_b, qhead_b, hit_b, ())) m_b := by
  have hb_l := hto_l.base
  rw [litMem_eq_unroll hp hu_b.hdr_eq] at hm_b
  sym =>
    fsteps_nogrp
    · ftactic => rw [litMem_hdr_swap hp hu_b.hdr_eq]; exact hm_b
    · ftactic => rw [litMem_hdr_swap hp hu_b.hdr_eq]; exact hm_b
    · ftactic =>
        have hqh_lt : qhead_b.toNat < h_b.trail_end.toNat := by assumption
        have htk_pos : 0 < ticks_b.toNat := by assumption
        have hcv_b : h_b.cur_vars = h_l.cur_vars := by rw [hu_b.hdr_eq]; rfl
        have hmv_b : h_b.max_vars = h_l.max_vars := by rw [hu_b.hdr_eq]; rfl
        have hqh_trl : qhead_b.toNat < vs_b.trail.length := by
          change qhead_b.toNat < (vs_b.get .trail).length
          rw [hu_b.lens .trail (by decide)]; simp only [expectedArrLen]
          have := hu_b.bounds.trail_end_le; have := hu_b.bounds.cur_vars_le; omega
        have hqh_idx : (qhead_b * 4#64).toNat / 4 = qhead_b.toNat := by
          have := hu_b.bounds.max_vars_lt; unfold dimacsBound at this
          have := hu_b.bounds.trail_end_le; have := hu_b.bounds.cur_vars_le; bv_omega
        obtain ⟨ql, hql_get, hql_lt, _, _, _, h_src_ql⟩ :=
          hu_b.bfs_trl_inv qhead_b.toNat hqh_ge hqh_lt
        have hql_eq : vs_b.trail[qhead_b.toNat]'hqh_trl = ql :=
          Option.some.inj ((List.getElem?_eq_getElem hqh_trl).symm.trans hql_get)
        let nql := ql ^^^ 1#32
        have hnql_lt : nql.toNat < 2 * h_b.cur_vars.toNat := by
          rw [hcv_b, show nql = ql ^^^ 1#32 from rfl, tr_bv32_xor1]
          exact litNeg_lt_two_mul hql_lt
        obtain ⟨hwend_le, h2n_len, h2n1_len, hwoff_nat, hwsz_nat, nt0, hts0⟩ :=
          tr_lit_bfs_watch_end hto_l hu_b hnql_lt
        let woff := watchOff vs_b.watch_vec nql.toNat
        let wsz := watchSize vs_b.watch_vec nql.toNat
        let wend := woff + wsz
        have hnql_shl : (BitVec.setWidth 64 nql <<< (1 : Nat)).toNat = 2 * nql.toNat := by bv_omega
        have hmv_lt_b := hu_b.bounds.max_vars_lt
        unfold dimacsBound at hmv_lt_b
        have hmx_b := hu_b.bounds.cur_vars_le
        have hnql_idx : (BitVec.setWidth 64 nql <<< (1 : Nat) * 4#64).toNat / 4 =
            2 * nql.toNat := by bv_omega
        have hnql1_idx : ((BitVec.setWidth 64 nql <<< (1 : Nat) + 1#64) * 4#64).toNat / 4 =
            2 * nql.toNat + 1 := by bv_omega
        have hwv_b_len : vs_b.watch_vec.length = 4 * h_b.max_vars.toNat := by
          change (vs_b.get .watch_vec).length = _
          rw [hu_b.lens .watch_vec (by decide)]; simp [expectedArrLen]
        have hld14_eq : ∀ pf, (vs_b.trail[(qhead_b * 4#64).toNat / 4]'pf) ^^^ 1#32 = nql :=
          fun pf => by
            dsimp only [nql]; congr 1
            exact Option.some.inj ((List.getElem?_eq_getElem pf).symm.trans (hqh_idx ▸ hql_get))
        have h_shl_eq : ∀ pf,
            BitVec.setWidth 64 (vs_b.trail[(qhead_b * 4#64).toNat / 4]'pf ^^^ 1#32) <<< (1 : Nat) =
              BitVec.setWidth 64 nql <<< (1 : Nat) := fun pf => by rw [hld14_eq pf]
        have h_idx0_ok : ∀ pf,
            (BitVec.setWidth 64 (vs_b.trail[(qhead_b * 4#64).toNat / 4]'pf ^^^ 1#32) <<< (1 : Nat)
              * 4#64).toNat / 4 < vs_b.watch_vec.length := fun pf => by
          rw [h_shl_eq pf, hnql_idx]; omega
        have h_idx1_ok : ∀ pf,
            ((BitVec.setWidth 64 (vs_b.trail[(qhead_b * 4#64).toNat / 4]'pf ^^^ 1#32) <<< (1 : Nat)
              + 1#64) * 4#64).toNat / 4 < vs_b.watch_vec.length := fun pf => by
          rw [h_shl_eq pf, hnql1_idx]; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_break_state
              (α := BitVec 64 × BitVec 64 × Nat × FullHdr × ArrVals)
              (β := Bool × BitVec 64 × Bool × BitVec 64 × FullHdr × ArrVals)
              (fun (fb', tb', hb', wp', _, _) => (fb', tb', hb', wp', ()))
              (fun (fb', tb', hb', _, h_w, vs_w) mw =>
                TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_w vs_w ∧
                saved < h_w.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_w.trail_end.toNat ∧
                (fb' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
                LitMem hp h_w vs_w R_ctx R mw)
              (fun (tw, wp, _, _, _) => (tw, wp, ()))
              (fun st => wend - st.2.1.toNat)
              (fun (tw, wp, nt_w, h_w, vs_w) mw =>
                woff ≤ wp.toNat ∧ wp.toNat ≤ wend ∧
                TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_w vs_w ∧
                saved < h_w.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_w.trail_end.toNat ∧
                TombWatchSliceOk F_cur h_w.cur_vars.toNat h_w.arena_len.toNat vs_w.arena
                  vs_w.watch_stk nql.toNat wp.toNat (wend - wp.toNat) nt_w ∧
                LitMem hp h_w vs_w R_ctx R mw)
              ?_ ?_ ?_
            · rintro B ⟨fb', tb', hb', wp', h_w, vs_w⟩ mw
                ⟨hu_w, hte_w, hte_mono, hf_w, hm_w⟩
              rw [Blocks.get_here]
              have hte_le_b := hu_b.bounds.trail_end_le
              have hcv_b : h_b.cur_vars = h_l.cur_vars := by rw [hu_b.hdr_eq]; rfl
              rw [hcv_b] at hte_le_b
              have hqh1_eq : (qhead_b + (1 : BitVec 64)).toNat = qhead_b.toNat + 1 := by bv_omega
              sym =>
                fsteps
                · ftactic => rw [hqh1_eq]; omega
                · ftactic =>
                    exact ⟨h_w, vs_w, hu_w, by rw [hqh1_eq]; omega,
                      by rw [hqh1_eq]; exact Nat.le_trans (by omega) hte_mono,
                      hte_w, hf_w, hm_w⟩
            · rintro B L ⟨tw, wp, nt_w, h_w, vs_w⟩ mw hB hL
                ⟨hwp_ge, hwp_le, hu_w, hte_w, hte_mono, hts_w, hm_w⟩
              rw [Blocks.get_here]
              have hcv_w : h_w.cur_vars = h_l.cur_vars := by rw [hu_w.hdr_eq]; rfl
              have hmv_w : h_w.max_vars = h_l.max_vars := by rw [hu_w.hdr_eq]; rfl
              have hte_bv_w : h_w.trail_end.toNat < 2 ^ 64 := by
                have := hu_w.bounds.max_vars_lt; unfold dimacsBound at this
                have := hu_w.bounds.trail_end_le; have := hu_w.bounds.cur_vars_le; omega
              have hw_bnd : wend ≤ h_b.wcap.toNat :=
                Nat.le_trans hwend_le hu_b.bounds.wlen_le
              have hwc_b := hu_b.bounds.wcap_lt
              unfold dimacsBound at hwc_b
              have := hu_b.bounds.wlen_le
              have h_wend_bv :
                  (BitVec.setWidth 64 (vs_b.watch_vec[2 * nql.toNat]'h2n_len) +
                    BitVec.setWidth 64 (vs_b.watch_vec[2 * nql.toNat + 1]'h2n1_len)).toNat =
                  wend := by
                rw [BitVec.toNat_add, hwoff_nat, hwsz_nat,
                  Nat.mod_eq_of_lt (by omega)]
              rw [litMem_eq_unroll hp hu_w.hdr_eq] at hm_w
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rw [← litMem_eq_unroll hp hu_w.hdr_eq] at hm_w
                    have hq_idx' : qhead_b.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = qhead_b.toNat := by
                      bv_omega
                    have hi0' : (BitVec.setWidth 64 (vs_b.trail[qhead_b.toNat * (4 % 2 ^ 64) %
                        2 ^ 64 / 4]'(by rw [hq_idx']; exact hqh_trl) ^^^ 1#32) <<< (1 : Nat)).toNat
                        * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 2 * nql.toNat := by
                      simp only [hq_idx', hql_eq]; rw [show ql ^^^ 1#32 = nql from rfl]; bv_omega
                    have hi1' : ((BitVec.setWidth 64 (vs_b.trail[qhead_b.toNat * (4 % 2 ^ 64) %
                        2 ^ 64 / 4]'(by rw [hq_idx']; exact hqh_trl) ^^^ 1#32) <<< (1 : Nat)).toNat
                        + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 2 * nql.toNat + 1 := by
                      simp only [hq_idx', hql_eq]; rw [show ql ^^^ 1#32 = nql from rfl]; bv_omega
                    have hwp_lt : wp.toNat < wend := by
                      have hc' := hc; simp only [hi0', hi1'] at hc'
                      rw [← tr_bv32_setWidth64 (vs_b.watch_vec[2 * nql.toNat]'h2n_len),
                        ← tr_bv32_setWidth64 (vs_b.watch_vec[2 * nql.toNat + 1]'h2n1_len),
                        hwoff_nat, hwsz_nat, Nat.mod_eq_of_lt (by omega)] at hc'
                      exact hc'
                    have hwp_wlen : wp.toNat < vs_w.watch_stk.length := by
                      change wp.toNat < (vs_w.get .watch_stk).length
                      rw [hu_w.lens .watch_stk (by decide)]; simp only [expectedArrLen]
                      have : h_w.wcap.toNat = h_b.wcap.toNat := by
                        rw [hu_w.hdr_eq, hu_b.hdr_eq]; rfl
                      omega
                    have hwp_idx : (wp * 4#64).toNat / 4 = wp.toNat := by bv_omega
                    let ww := vs_w.watch_stk[wp.toNat]'hwp_wlen
                    have hww_get : vs_w.watch_stk[wp.toNat]? = some ww :=
                      List.getElem?_eq_getElem hwp_wlen
                    have hww_is_ld : ∀ pf, vs_w.watch_stk[(wp * 4#64).toNat / 4]'pf = ww :=
                      fun pf => Option.some.inj
                        ((List.getElem?_eq_getElem pf).symm.trans (by rw [hwp_idx]; exact hww_get))
                    have hstep_ts := hts_w.inv_step (by omega) hww_get
                    rw [litMem_eq_unroll hp hu_w.hdr_eq] at hm_w
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rw [← litMem_eq_unroll hp hu_w.hdr_eq] at hm_w
                          have hwt : ww = 0xFFFFFFFF#32 := (hww_is_ld _).symm.trans (by assumption)
                          rw [hwt] at hstep_ts
                          simp only [tr_tomb_bin_flag, ↓reduceIte] at hstep_ts
                          have hwp1 : (wp + 1#64).toNat = wp.toNat + 1 := by bv_omega
                          exact hL (tw, wp + 1#64, nt_w - 1, h_w, vs_w) mw
                            (by dsimp only; rw [hwp1]; have := hwp_lt; omega)
                            ⟨by rw [hwp1]; omega, by rw [hwp1]; omega, hu_w, hte_w, hte_mono, by
                              rw [hwp1, show wend - (wp.toNat + 1) = wend - wp.toNat - 1 by omega]
                              exact hstep_ts.2, hm_w⟩
                      · ftactic =>
                          rw [← litMem_eq_unroll hp hu_w.hdr_eq] at hm_w
                          exact hB (fail_b, tw, hit_b, wp, h_w, vs_w) mw
                            ⟨hu_w, hte_w, hte_mono, hfail_b, hm_w⟩
                      · ftactic =>
                          rw [← litMem_eq_unroll hp hu_w.hdr_eq] at hm_w
                          have hww_ne : ww ≠ 0xFFFFFFFF#32 := by
                            intro h
                            have h1 := (hww_is_ld (by rw [hwp_idx]; exact hwp_wlen)).trans h
                            exact absurd h1 (by assumption)
                          have hfl0 : (ww &&& 0x80000000#32) = 0#32 := by
                            rw [← hww_is_ld _]; assumption
                          simp only [hfl0, ↓reduceIte] at hstep_ts
                          obtain ⟨h_len2, cref, _, _, _, hts2⟩ := hstep_ts
                          have hwp2 : (wp + 2#64).toNat = wp.toNat + 2 := by bv_omega
                          refine wp_join_state1 (t := i64) (α := BitVec 64) id
                            (fun _ mk => mk = mw) ?_ ?_
                          · intro _ tw' mk rfl
                            rw [Blocks.get_here]
                            sym =>
                              fsteps
                              ftactic =>
                                exact hL (tw', wp + 2#64, nt_w, h_w, vs_w) mk
                                  (by dsimp only; rw [hwp2]; have := h_len2; omega)
                                  ⟨by rw [hwp2]; omega, by rw [hwp2]; omega, hu_w, hte_w, hte_mono,
                                    by rw [hwp2, show wend - (wp.toNat + 2) =
                                        wend - wp.toNat - 2 by omega]; exact hts2, hm_w⟩
                          · intro Jtk hJtk
                            dsimp only
                            sym =>
                              fsteps_nogrp <;> (try ftactic => rfl)
                      · ftactic =>
                          rw [← litMem_eq_unroll hp hu_w.hdr_eq] at hm_w
                          have hww_ne : ww ≠ 0xFFFFFFFF#32 := by
                            intro h
                            have h1 := (hww_is_ld (by rw [hwp_idx]; exact hwp_wlen)).trans h
                            exact absurd h1 (by assumption)
                          have hfl_bw : (ww &&& 0x80000000#32) ≠ 0#32 := by
                            intro h
                            have h1 : vs_w.watch_stk[(wp * 4#64).toNat / 4]'(by
                                rw [hwp_idx]; exact hwp_wlen) &&& 0x80000000#32 = 0#32 := by
                              rw [hww_is_ld _]; exact h
                            exact absurd h1 (by assumption)
                          simp only [hfl_bw, ↓reduceIte, hww_ne] at hstep_ts
                          obtain ⟨h_ot_lt, h_nql_ot, hts_bin⟩ := hstep_ts
                          have hld14_cur : (vs_b.trail[(qhead_b * 4#64).toNat / 4]'(by
                              rw [hqh_idx]; exact hqh_trl)) ^^^ (1 : BitVec 32) = nql :=
                            hld14_eq _
                          have hwoff_ld : BitVec.setWidth 64 (vs_b.watch_vec[(BitVec.setWidth 64
                              ((vs_b.trail[(qhead_b * 4#64).toNat / 4]'(by
                                rw [hqh_idx]; exact hqh_trl)) ^^^ 1#32) <<< (1 : Nat) * 4#64).toNat
                              / 4]'(h_idx0_ok (by rw [hqh_idx]; exact hqh_trl))) =
                              BitVec.setWidth 64 (vs_b.watch_vec[2 * nql.toNat]'h2n_len) := by
                            congr 1
                            exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (by
                              rw [h_shl_eq, hnql_idx]; exact List.getElem?_eq_getElem h2n_len))
                          dsimp only
                          rw [hwoff_ld, hld14_cur]
                          rw [hww_is_ld]
                          exact tr_lit_bfs_bin_wp (stop_early := stop_early)
                            (ticks_b := ticks_b) (qhead_b := qhead_b)
                            hw0 hcl0 hb_l hp13 hu_b hw_bnd hfail_b
                            (by simpa [nql, tr_bv32_xor1, Nat.xor_assoc] using h_src_ql)
                            hwoff_nat rfl hwp_ge hwp_lt hu_w hte_w hte_mono h_ot_lt h_nql_ot
                            hts_bin hm_w hB hL
                · ftactic =>
                    rw [← litMem_eq_unroll hp hu_w.hdr_eq] at hm_w
                    exact hB (fail_b, tw, hit_b, wp, h_w, vs_w) mw
                      ⟨hu_w, hte_w, hte_mono, hfail_b, hm_w⟩
            · intro B L hB hL
              sym =>
                fsteps
                ftactic =>
                  have hwoff_ld_eq :
                      BitVec.setWidth 64 (vs_b.watch_vec[(BitVec.setWidth 64
                        ((vs_b.trail[(qhead_b * 4#64).toNat / 4]'(by
                          rw [hqh_idx]; exact hqh_trl)) ^^^ 1#32) <<< (1 : Nat) * 4#64).toNat
                        / 4]'(h_idx0_ok (by rw [hqh_idx]; exact hqh_trl))) =
                        BitVec.setWidth 64 (vs_b.watch_vec[2 * nql.toNat]'h2n_len) := by
                    congr 1
                    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (by
                      rw [h_shl_eq, hnql_idx]; exact List.getElem?_eq_getElem h2n_len))
                  rw [hwoff_ld_eq]
                  refine hL (ticks_b - 1#64,
                    BitVec.setWidth 64 (vs_b.watch_vec[2 * nql.toNat]'h2n_len),
                    nt0, h_b, vs_b) m_b ⟨?_, ?_, hu_b, hte_gt, Nat.le_refl _, ?_, ?_⟩
                  · rw [hwoff_nat]; exact Nat.le_refl _
                  · rw [hwoff_nat]; dsimp only [wend]; omega
                  · rw [hwoff_nat]
                    change TombWatchSliceOk F_cur h_b.cur_vars.toNat h_b.arena_len.toNat vs_b.arena
                      vs_b.watch_stk nql.toNat woff (wend - woff) nt0
                    rw [show wend - woff = wsz by dsimp only [wend]; omega]; exact hts0
                  · rw [litMem_hdr_swap hp hu_b.hdr_eq]; exact hm_b
    · ftactic => rw [litMem_hdr_swap hp hu_b.hdr_eq]; exact hm_b
    · ftactic => rw [litMem_hdr_swap hp hu_b.hdr_eq]; exact hm_b

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
