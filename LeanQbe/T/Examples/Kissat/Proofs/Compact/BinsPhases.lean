/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_binaries
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsInv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Binary-Watch Compaction Phase Helpers (`Proofs.Compact.BinsPhases`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

public theorem bv64_mul4_eq {x : BitVec 64} (h : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat / 4 = x.toNat :=
  bv64_mul4_div4 (by omega)

public theorem bv64_shl1_add1_nat {x : BitVec 64} (h : 2 * x.toNat + 1 < 2 ^ 64) :
    (x <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 :=
  bv64_shl1_add1_toNat h

private def BinsPLoopBox (hp : BitVec 64) (h : FullHdr) (wuL : BitVec 64)
    (wvecL : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i32) h.watch_vec wvecL ⋆ R

@[expose] public noncomputable def binsPostPExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (h l off64 end64 keptP q wvecP wstkP : Val i64) (J1 : Cont [i64, i64]) :
    Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js_3 =>
  Blocks.cons (fun p_25 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_25.fst, Arg.var end64, ())⟩
    fun p_26 =>
  Expr.jnz (Arg.var p_26.fst)
  (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_25.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wstkP, Arg.var p.fst, ())⟩ fun p =>
  Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.add i64, (Arg.var p_25.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.jump Js_3.fst (Arg.var p.fst, ())))
  (Expr.group (sig := [[]]) (fun _Js_4 =>
  Blocks.cons (fun _ =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 464, ())⟩ fun p_28 =>
  Expr.load i64 (Arg.var p_28.fst) fun ld =>
  Expr.let_ ⟨OpCode.sub i64, (Arg.var end64, Arg.var q, ())⟩ fun p_29 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var ld, Arg.var p_29.fst, ())⟩ fun p_30 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 464, ())⟩ fun p =>
  Expr.store (Arg.var p_30.fst) (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.add i64, (Arg.var l, Arg.imm 1, ())⟩ fun p =>
  Expr.jump J1 (Arg.var keptP, Arg.var p.fst, ()))) Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var q, Arg.var off64, ())⟩ fun p =>
  Expr.jnz (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var l, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p.fst, ())⟩ fun p =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var l, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p.fst, ())⟩ fun p =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
  (Expr.jump Js.fst ())))
  (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var l, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.sub i64, (Arg.var q, Arg.var off64, ())⟩ fun p_27 =>
  Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p_27.fst, ())⟩ fun p_28 =>
  Expr.store (Arg.var p_28.fst) (Arg.var p.fst)
  (Expr.jump Js.fst ())))) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.var q, ())

@[expose] public noncomputable def binsPLoopExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (h kept l off64 end64 wvecP wstkP lvlP mapP valsP nlits : Val i64)
    (keep_l : Val .bool) (J1 : Cont [i64, i64]) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, i64, i64]]) (fun Js_2 =>
  Blocks.cons (fun p_23 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_23.snd.fst, Arg.var end64, ())⟩
    fun p_24 =>
  Expr.jnz (Arg.var p_24.fst)
  (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_23.snd.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wstkP, Arg.var p.fst, ())⟩ fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_6 =>
  Expr.group (sig := [[i64, i64, i64]]) (fun _Js =>
  Blocks.cons (fun p =>
  Expr.jump Js_2.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))
    Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.imm 2147483648, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
  Expr.jnz (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.imm 2147483647, ())⟩ fun p =>
  Expr.group (sig := [[i64, i64]]) (fun _Js_3 =>
  Blocks.cons (fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p_23.snd.fst, Arg.imm 1, ())⟩ fun p_25 =>
  Expr.jump Js.fst (Arg.var p.fst, Arg.var p_25.fst, Arg.var p.snd.fst, ())) Blocks.nil)
    fun Js =>
  Expr.jnz (Arg.var keep_l)
  (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_25 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_25.fst, Arg.var nlits, ())⟩
    fun p_26 =>
  Expr.jnz (Arg.var p_26.fst)
  (Expr.let_ ⟨OpCode.lshr i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_27 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_27.fst, ())⟩ fun p_28 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_28.fst, Arg.imm 4, ())⟩ fun p_29 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var mapP, Arg.var p_29.fst, ())⟩ fun p_30 =>
  Expr.load i32 (Arg.var p_30.fst) fun ld_7 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var ld_7, Arg.imm 4294967295, ())⟩
    fun p_31 =>
  Expr.jnz (Arg.var p_31.fst)
  (Expr.group (sig := [[]]) (fun _Js_4 =>
  Blocks.cons (fun _ =>
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_38 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_38.fst, ())⟩ fun p_39 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_39.fst, Arg.imm 4, ())⟩ fun p_40 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var mapP, Arg.var p_40.fst, ())⟩ fun p_41 =>
  Expr.load i32 (Arg.var p_41.fst) fun ld =>
  Expr.let_ ⟨OpCode.shl i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p_42 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var p_42.fst, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_23.snd.snd.fst, Arg.imm 4, ())⟩ fun p_43 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wstkP, Arg.var p_43.fst, ())⟩ fun p_44 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var p.fst, Arg.imm 2147483647, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var p.fst, Arg.imm 2147483648, ())⟩ fun p =>
  Expr.store (Arg.var p.fst) (Arg.var p_44.fst)
  (Expr.let_ ⟨OpCode.add i64, (Arg.var p_23.snd.snd.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p_23.fst, Arg.imm 1, ())⟩ fun p_45 =>
  Expr.jump Js.fst (Arg.var p_45.fst, Arg.var p.fst, ()))) Blocks.nil) fun Js_3 =>
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_33 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_33.fst, ())⟩ fun p_34 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_34.fst, Arg.imm 4, ())⟩ fun p_35 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var lvlP, Arg.var p_35.fst, ())⟩ fun p_36 =>
  Expr.load i32 (Arg.var p_36.fst) fun ld_9 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var ld_9, Arg.imm 0, ())⟩ fun p_37 =>
  Expr.jnz (Arg.var p_37.fst)
  (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_32 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p_32.fst, ())⟩ fun p_33 =>
  Expr.load i8 (Arg.var p_33.fst) fun ld =>
  Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_34 =>
  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld, ())⟩ fun p_35 =>
  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_34.fst, ())⟩ fun p_36 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p_35.fst, Arg.var p_36.fst, ())⟩
    fun p_37 =>
  Expr.jnz (Arg.var p_37.fst)
  (Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p_23.snd.snd.fst, ()))
  (Expr.jump Js_3.fst ()))
  (Expr.jump Js_3.fst ()))
  (Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p_23.snd.snd.fst, ())))
  (Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p_23.snd.snd.fst, ())))
  (Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p_23.snd.snd.fst, ())))
  (Expr.let_ ⟨OpCode.add i64, (Arg.var p_23.snd.fst, Arg.imm 2, ())⟩ fun p =>
  Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p.fst, Arg.var p_23.snd.snd.fst, ())))
  (binsPostPExpr Val Cont h l off64 end64 p_23.fst p_23.snd.snd.fst wvecP wstkP J1)) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.var kept, Arg.var off64, Arg.var off64, ())


/-! ## 1. Arithmetic, BitVec & Separation-Logic Micro-Helpers -/

private theorem bins_sep7_to_kbox {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) m) :
    (P5 ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P6)) m :=
  sep_cast hm (by ac_rfl)

private theorem bins_sep7_from_kbox {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P5 ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P6)) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) m :=
  sep_cast hm (by ac_rfl)

private theorem bins_sep7_to_wvec {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) m) :
    (P4 ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P5 ⋆ P6)) m :=
  sep_cast hm (by ac_rfl)

private theorem bins_sep7_from_wvec {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P4 ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P5 ⋆ P6)) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) m :=
  sep_cast hm (by ac_rfl)

private theorem bins_sep7_to_hdr {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) m) :
    (P0 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6)) m :=
  sep_cast hm (by ac_rfl)

private theorem bins_sep7_from_hdr {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6)) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) m :=
  sep_cast hm (by ac_rfl)

private theorem bins_sep7_to_pbox {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) m) :
    (P1 ⋆ P2 ⋆ P3 ⋆ P5 ⋆ (P0 ⋆ P4 ⋆ P6)) m :=
  sep_cast hm (by ac_rfl)

private theorem bins_sep7_from_pbox {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P1 ⋆ P2 ⋆ P3 ⋆ P5 ⋆ (P0 ⋆ P4 ⋆ P6)) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) m :=
  sep_cast hm (by ac_rfl)

private theorem bins_sep5_assoc {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ P4)))) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) m :=
  sep_cast hm (by ac_rfl)

private theorem bins_sub32_ofNat {q off64 : BitVec 64} {off0 sz0 wcap : Nat}
    (hwc : wcap < 2 * dimacsBound) (hbd : off0 + sz0 ≤ wcap)
    (hoff64 : off64.toNat = off0) (hq_ge : off0 ≤ q.toNat) (hq_le : q.toNat ≤ off0 + sz0) :
    (q - off64).setWidth 32 = BitVec.ofNat 32 (q.toNat - off0) := by
  unfold dimacsBound at hwc; grind (instances := 0)

private theorem bins_p_idx_facts {p : BitVec 64} {off0 sz0 wcap : Nat}
    (hwc : wcap < 2 * dimacsBound) (hbd : off0 + sz0 ≤ wcap) (hp_lt : p.toNat < off0 + sz0) :
    (p * 4#64).toNat / 4 = p.toNat ∧
    (p + 1#64).toNat = p.toNat + 1 ∧
    (p + 2#64).toNat = p.toNat + 2 := by
  unfold dimacsBound at hwc
  exact ⟨bv64_mul4_eq (by omega), bv64_add1_toNat (by omega), by grind (instances := 0)⟩

private theorem bins_q_kept_facts {q kept1 : BitVec 64} {l_nat cmax wcap off0 sz0 : Nat}
    (hwc : wcap < 2 * dimacsBound) (hbd : off0 + sz0 ≤ wcap)
    (hl_lt : l_nat < 2 * cmax)
    (hkl_mul_lt : 2 * cmax * wcap < 2 ^ 60)
    (hq_lt : q.toNat < off0 + sz0)
    (hkp_bd : kept1.toNat ≤ (l_nat + 1) * wcap) :
    (q * 4#64).toNat / 4 = q.toNat ∧
    (q + 1#64).toNat = q.toNat + 1 ∧
    (kept1 + 1#64).toNat = kept1.toNat + 1 := by
  unfold dimacsBound at hwc
  have hle : (l_nat + 1) * wcap ≤ 2 * cmax * wcap := Nat.mul_le_mul_right _ (by omega)
  exact ⟨bv64_mul4_eq (by omega), bv64_add1_toNat (by omega), bv64_add1_toNat (by omega)⟩

private theorem bins_ot_idx_facts {ot : BitVec 32} {nlits : BitVec 64} {old_cv cmax : Nat}
    (hmx : cmax < 2 * dimacsBound) (hov_le : old_cv ≤ cmax)
    (hnlits : nlits.toNat = 2 * old_cv)
    (hc_ot : (ot.setWidth 64).toNat < nlits.toNat) :
    ot.toNat < 2 * old_cv ∧
    ((ot >>> (1 : BitVec 32)).setWidth 64).toNat = ot.toNat / 2 ∧
    ot.toNat / 2 < 2 * cmax ∧
    (((ot >>> (1 : BitVec 32)).setWidth 64) * 4#64).toNat / 4 = ot.toNat / 2 ∧
    ot.toNat / 2 < cmax ∧
    (ot.setWidth 64).toNat = ot.toNat ∧
    ot.toNat < 2 * cmax := by
  unfold dimacsBound at hmx
  have hot64 : (ot.setWidth 64).toNat = ot.toNat := by grind (instances := 0)
  have hot_lt : ot.toNat < 2 * old_cv := by omega
  have hsh : ((ot >>> (1 : BitVec 32)).setWidth 64).toNat = ot.toNat / 2 := by
    grind (instances := 0)
  have hm4 : (((ot >>> (1 : BitVec 32)).setWidth 64) * 4#64).toNat / 4 = ot.toNat / 2 := by
    rw [bv64_mul4_eq (by rw [hsh]; omega), hsh]
  exact ⟨hot_lt, hsh, by omega, hm4, by omega, hot64, by omega⟩

private theorem bins_kept_le_next {k l w q off sz : Nat}
    (hk : k ≤ l * w + (q - off)) (hqp : q ≤ off + sz) (hbd : off + sz ≤ w) :
    k ≤ (l + 1) * w := by
  rw [Nat.add_mul, Nat.one_mul]; omega

private theorem bins_not_lt_7fffffff {nv' : Nat} (hnv : nv' < 2 ^ 29) (ot : BitVec 32) :
    ((BitVec.ofNat 32 nv' <<< 1#32) ||| (ot &&& 1#32)).toNat < 0x7FFFFFFF := by
  have hp := bv32_lit_pack (Nat.lt_trans hnv (by decide)) ot
  have : ot.toNat % 2 ≤ 1 := by omega
  omega

private theorem bins_wnew_lt_2ncv {nv' ncv : Nat} (hnv_ncv : nv' < ncv) (hncv : ncv < 2 ^ 29)
    (ot : BitVec 32) :
    (((((BitVec.ofNat 32 nv' <<< 1#32) ||| (ot &&& 1#32)) &&& 0x7FFFFFFF#32) |||
      0x80000000#32) &&& 0x7FFFFFFF#32).toNat < 2 * ncv := by
  have hnv : nv' < 2 ^ 29 := Nat.lt_trans hnv_ncv hncv
  have hbw := bv32_bin_word_props (bins_not_lt_7fffffff hnv ot)
  rw [hbw.2.2, bv32_lit_pack (Nat.lt_trans hnv (by decide)) ot]
  omega

private theorem bins_ot_mod31_eq (w0 : BitVec 32) :
    (w0 &&& 0x7FFFFFFF#32).toNat = w0.toNat % 2147483648 := by
  grind (instances := 0)

/-! ## 2. Extracted `post_p` Helpers -/

private noncomputable def binsPostKLoopExpr
    (wstkP q end64 : BitVec 64) (K_exit : Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js_3 =>
  Blocks.cons (fun p_25 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_25.fst, Arg.var end64, ())⟩
    fun p_26 =>
  Expr.jnz (Arg.var p_26.fst)
  (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_25.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wstkP, Arg.var p.fst, ())⟩ fun p =>
  Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.add i64, (Arg.var p_25.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.jump Js_3.fst (Arg.var p.fst, ())))
  K_exit) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.var q, ())

private theorem bins_post_k_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {wstkPtr q end64 : BitVec 64} {off0 sz0 wcap : Nat}
    {wstkL wstkP : List (BitVec 32)} {R_kbox : Mem 64 → Prop}
    {K_exit : Expr Val Cont []} {mP : Mem 64}
    (hwc : wcap < 2 * dimacsBound) (hbd_cap : off0 + sz0 ≤ wcap)
    (hend64 : end64.toNat = off0 + sz0)
    (hq_ge : off0 ≤ q.toNat) (hq_le : q.toNat ≤ off0 + sz0) (hwsP : wstkP.length = wcap)
    (houtP : ∀ i, i < off0 ∨ off0 + sz0 ≤ i → wstkP[i]? = wstkL[i]?)
    (hmP_k : (array (t := i32) wstkPtr wstkP ⋆ R_kbox) mP)
    (hExit : ∀ (wstkK : List (BitVec 32)) (mK : Mem 64),
      wstkK.length = wcap →
      (∀ i, i < off0 ∨ off0 + sz0 ≤ i → wstkK[i]? = wstkL[i]?) →
      (∀ i, off0 ≤ i → i < q.toNat → wstkK[i]? = wstkP[i]?) →
      (array (t := i32) wstkPtr wstkK ⋆ R_kbox) mK →
      wp Γ Q X K_exit mK) :
    wp Γ Q X (binsPostKLoopExpr wstkPtr q end64 K_exit) mP := by
  unfold dimacsBound at hwc
  unfold binsPostKLoopExpr
  sym =>
    floop_inv
      (inv := fun (k, ()) mK =>
        q.toNat ≤ k.toNat ∧ k.toNat ≤ off0 + sz0 ∧
        ∃ wstkK : List (BitVec 32), wstkK.length = wcap ∧
          (∀ i, i < off0 ∨ off0 + sz0 ≤ i → wstkK[i]? = wstkL[i]?) ∧
          (∀ i, off0 ≤ i → i < q.toNat → wstkK[i]? = wstkP[i]?) ∧
          (array (t := i32) wstkPtr wstkK ⋆ R_kbox) mK)
      (μ := fun (k, ()) => off0 + sz0 - k.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨Nat.le_refl _, hq_le, wstkP, hwsP, houtP, fun _ _ _ => rfl, hmP_k⟩
    · ftactic => rename_i _Jk _mK _hstepk _hk_ge _hk_le wstkK hwsK houtK hpreK _hmK
      fstep; fstep
      · ftactic =>
          have _h1 : k.toNat < end64.toNat := hc
          have hk_lt : k.toNat < off0 + sz0 := by omega
          clear hc
          have _hk_ws : k.toNat < wstkK.length := by omega
          have hk1_eq : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_toNat (by omega)
        fsteps_nogrp
        · ftactic => erw [hk1_eq]; omega
        · ftactic =>
            rename_i _mK' wstkK' heqK' hlenK' hmK'
            refine ⟨by erw [hk1_eq]; omega, by erw [hk1_eq]; omega,
              wstkK', hlenK'.trans hwsK, fun i hi => ?_, fun i h1 h2 => ?_, hmK'⟩
            · rw [heqK', List.getElem?_set_ne (by omega)]
              exact houtK i hi
            · rw [heqK', List.getElem?_set_ne (by omega)]
              exact hpreK i h1 h2
      · ftactic =>
          clear hc
          exact hExit wstkK _mK hwsK houtK hpreK _hmK

private noncomputable def binsPostWvecBranchExpr
    (l off64 q wvecP : BitVec 64) (Jg : Cont []) : Expr Val Cont [] :=
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var q, Arg.var off64, ())⟩ fun p =>
  Expr.jnz (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var l, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p.fst, ())⟩ fun p =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var l, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p.fst, ())⟩ fun p =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
  (Expr.jump Jg ())))
  (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var l, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.sub i64, (Arg.var q, Arg.var off64, ())⟩ fun p_27 =>
  Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p_27.fst, ())⟩ fun p_28 =>
  Expr.store (Arg.var p_28.fst) (Arg.var p.fst)
  (Expr.jump Jg ()))

private theorem bins_post_wvec_branch_wp {Γ : Env} {Q : Post []} {X : XPost}
    {l off64 q wvecPtr : BitVec 64} {off0 sz0 cmax wcap : Nat}
    {wvecL : List (BitVec 32)} {R_wvec : Mem 64 → Prop}
    {Jg : Cont []} {mK : Mem 64}
    (hmx : cmax < 2 * dimacsBound) (hwc : wcap < 2 * dimacsBound)
    (hbd_cap : off0 + sz0 ≤ wcap)
    (hwvL : wvecL.length = 4 * cmax) (hl_lt : l.toNat < 2 * cmax)
    (hoff64 : off64.toNat = off0) (hq_ge : off0 ≤ q.toNat) (hq_le : q.toNat ≤ off0 + sz0)
    (hmK_wv : (array (t := i32) wvecPtr wvecL ⋆ R_wvec) mK)
    (hJg : ∀ mG,
      (array (t := i32) wvecPtr
        (if q.toNat = off0 then (wvecL.set (2 * l.toNat) 0#32).set (2 * l.toNat + 1) 0#32
         else wvecL.set (2 * l.toNat + 1) (BitVec.ofNat 32 (q.toNat - off0))) ⋆ R_wvec) mG →
      Jg () mG) :
    wp Γ Q X (binsPostWvecBranchExpr l off64 q wvecPtr Jg) mK := by
  have hmx' := hmx; unfold dimacsBound at hmx'
  have h2l_eq : (l <<< (1 : Nat)).toNat = 2 * l.toNat := bv64_shl1_bv_toNat (by omega)
  have h2l1_eq : (l <<< (1 : Nat) + 1#64).toNat = 2 * l.toNat + 1 :=
    bv64_shl1_add1_nat (by omega)
  have h2l_st : (l <<< (1 : Nat)).toNat < wvecL.length := by rw [h2l_eq]; omega
  have h2l1_st : (l <<< (1 : Nat) + 1#64).toNat < wvecL.length := by rw [h2l1_eq]; omega
  have h2l1_set : (l <<< (1 : Nat) + 1#64).toNat <
      (wvecL.set (l <<< (1 : Nat)).toNat 0#32).length := by
    rw [List.length_set]; exact h2l1_st
  let wvecG : List (BitVec 32) :=
    if q.toNat = off0 then (wvecL.set (2 * l.toNat) 0#32).set (2 * l.toNat + 1) 0#32
    else wvecL.set (2 * l.toNat + 1) (BitVec.ofNat 32 (q.toNat - off0))
  unfold binsPostWvecBranchExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hq_off : q.toNat = off0 := by
          have hbv : q = off64 := hc
          rw [hbv, hoff64]
        rename_i _mG1 _w1 h1 _ _hm1 _mG2 w2 h2 _ hm2
        have hweq : w2 = wvecG := by
          rw [h2, h1]; dsimp only [wvecG]
          rw [ite_eq_left hq_off]
        dsimp only [wvecG] at hweq
        rwa [← hweq]
    · ftactic =>
        have hq_ne : q.toNat ≠ off0 := by
          intro heq; apply hc; apply BitVec.eq_of_toNat_eq; rw [hoff64, heq]
        have hsub32 := bins_sub32_ofNat hwc hbd_cap hoff64 hq_ge hq_le
        rename_i _mG1 w1 h1 _ hm1
        have hweq : w1 = wvecG := by
          rw [h1]; dsimp only [wvecG]
          rw [ite_eq_right hq_ne, hsub32]
        dsimp only [wvecG] at hweq
        rwa [← hweq]

private theorem kissat_compact_binaries_post_p {Γ : Env} {Q : Post []} {X : XPost}
    {J1 : Cont [i64, i64]} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {inv ar : List (BitVec 32)} {vals : List (BitVec 8)} {lvl ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {hp old_cv ncv l off64 end64 keptP q : BitVec 64} {off0 sz0 : Nat}
    {wvecL wstkL wstkP : List (BitVec 32)} {wuL : BitVec 64} {mP : Mem 64}
    (hoff_def : off0 = watchOff wvecL l.toNat) (hsz_def : sz0 = watchSize wvecL l.toNat)
    (hcv_eq : h.cur_vars = old_cv) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hwc : h.wcap.toNat < 2 * dimacsBound)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat) (hwvL : wvecL.length = 4 * h.max_vars.toNat)
    (hlayL : WatchStackLayout old_cv.toNat h.wlen.toNat wvecL wstkL)
    (hl_lt : l.toNat < 2 * old_cv.toNat) (hoff64 : off64.toNat = off0)
    (hend64 : end64.toNat = off0 + sz0) (hbd_l : off0 + sz0 ≤ h.wlen.toNat)
    (hq_ge : off0 ≤ q.toNat) (hq_le : q.toNat ≤ off0 + sz0)
    (hkept_end : keptP.toNat ≤ (l.toNat + 1) * h.wcap.toNat) (hwsP : wstkP.length = h.wcap.toNat)
    (houtP : ∀ i, i < off0 ∨ off0 + sz0 ≤ i → wstkP[i]? = wstkL[i]?)
    (hpreP : CompactPreBinSliceOk ncv.toNat inv F_cur wstkP l.toNat off0 (q.toNat - off0))
    (hpreL : ∀ ol < l.toNat,
      CompactPreBinSliceOk ncv.toNat inv F_cur wstkL ol (watchOff wvecL ol) (watchSize wvecL ol))
    (hwatL : ∀ ol, l.toNat ≤ ol → ol < 2 * old_cv.toNat →
      WatchSliceOk F_cur old_cv.toNat alen ar wstkL ol (watchOff wvecL ol) (watchSize wvecL ol))
    (hmP : (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkP ⋆ R) mP)
    (hLoop1 : ∀ (ys : Tup Val [i64, i64]) (m' : Mem 64),
      2 * old_cv.toNat - ys.2.1.toNat < 2 * old_cv.toNat - l.toNat →
      (ys.2.1.toNat ≤ 2 * old_cv.toNat ∧ ys.1.toNat ≤ ys.2.1.toNat * h.wcap.toNat ∧
        ∃ (wvecL wstkL : List (BitVec 32)) (wuL : BitVec 64),
          wvecL.length = 4 * h.max_vars.toNat ∧ wstkL.length = h.wcap.toNat ∧
          WatchStackLayout old_cv.toNat h.wlen.toNat wvecL wstkL ∧
          (∀ ol < ys.2.1.toNat, CompactPreBinSliceOk ncv.toNat inv F_cur wstkL ol
            (watchOff wvecL ol) (watchSize wvecL ol)) ∧
          (∀ ol, ys.2.1.toNat ≤ ol → ol < 2 * old_cv.toNat →
            WatchSliceOk F_cur old_cv.toNat alen ar wstkL ol
              (watchOff wvecL ol) (watchSize wvecL ol)) ∧
          (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
            array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkL ⋆ R) m') →
      J1 ys m') :
    wp Γ Q X (binsPostPExpr Val Cont hp l off64 end64 keptP q h.watch_vec h.watch_stk J1) mP := by
  subst hoff_def; subst hsz_def
  let off0 := watchOff wvecL l.toNat
  let sz0 := watchSize wvecL l.toNat
  have hov_le : old_cv.toNat ≤ h.max_vars.toNat := hcv_eq ▸ hcv_le
  have hl_lt_mx : l.toNat < 2 * h.max_vars.toNat :=
    Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hov_le)
  have hl1_eq : (l + 1#64).toNat = l.toNat + 1 := by
    have hmx' := hmx; unfold dimacsBound at hmx'; exact bv64_add1_toNat (by omega)
  have hbd_cap : off0 + sz0 ≤ h.wcap.toNat := Nat.le_trans hbd_l hwl_le
  unfold binsPostPExpr
  refine bins_post_k_loop_wp hwc hbd_cap hend64 hq_ge hq_le hwsP houtP (bins_sep7_to_kbox hmP) ?_
  intro wstkK mK hwsK houtK hpreK hmK_box
  have hmK := bins_sep7_from_kbox hmK_box
  clear hmK_box hmP
  have hpreK_ok : CompactPreBinSliceOk ncv.toNat inv F_cur wstkK
      l.toNat off0 (q.toNat - off0) :=
    compactPreBinSliceOk_relocate
      (fun idx hi => hpreK (off0 + idx) (Nat.le_add_right _ _)
        (by have := hq_ge; omega)) hpreP
  obtain ⟨hfin1, hfin2, hfin3, hfin4⟩ := compactBins_finish_lit (cmax := h.max_vars.toNat)
    (wcap := h.wcap.toNat) (cv := old_cv.toNat) (wlen := h.wlen.toNat)
    (ncv := ncv.toNat) (inv := inv) (F_cur := F_cur)
    hwc hov_le hwvL hwl_le hlayL hl_lt hq_ge hq_le hwsK houtK hpreK_ok
  let wvecG : List (BitVec 32) :=
    if q.toNat = off0 then (wvecL.set (2 * l.toNat) 0#32).set (2 * l.toNat + 1) 0#32
    else wvecL.set (2 * l.toNat + 1) (BitVec.ofNat 32 (q.toNat - off0))
  let wuG : BitVec 64 := wuL + (end64 - q)
  refine wp_join_group (ts := [])
    (fun _ mG =>
      (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array (t := i32) h.watch_vec wvecG ⋆ array (t := i32) h.watch_stk wstkK ⋆ R) mG) ?_ ?_
  · rintro _ ⟨⟩ mG hmG
    rw [Blocks.get_here]
    let WuBox := array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecG ⋆
      array (t := i32) h.watch_stk wstkK ⋆ R
    have hmG_hdr : (Eq ((h.set_wusable wuL).At hp) ⋆ WuBox) mG := bins_sep7_to_hdr hmG
    generalize hwu_eq : WuBox = R_wu at hmG_hdr
    clear hmG
    sym =>
      fsteps_nogrp
      · ftactic => erw [hl1_eq]; exact Nat.sub_lt_sub_left hl_lt (Nat.lt_succ_self _)
      · ftactic =>
          rename_i _mG' hmG'
          subst hwu_eq
          have hpreG : ∀ ol < (l + 1).toNat, CompactPreBinSliceOk ncv.toNat inv F_cur
              wstkK ol (watchOff wvecG ol) (watchSize wvecG ol) := by
            intro ol hol
            erw [hl1_eq] at hol
            by_cases hol_eq : ol = l.toNat
            · subst hol_eq; exact hfin4
            · obtain ⟨hs_eq, hws_eq⟩ := hfin3 ol
                (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hol) hl_lt) hol_eq
              rw [hs_eq.1, hs_eq.2]
              exact compactPreBinSliceOk_relocate hws_eq
                (hpreL ol (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hol) hol_eq))
          have hwatG : ∀ ol, (l + 1).toNat ≤ ol → ol < 2 * old_cv.toNat →
              WatchSliceOk F_cur old_cv.toNat alen ar wstkK ol
                (watchOff wvecG ol) (watchSize wvecG ol) := by
            intro ol hlo hol
            erw [hl1_eq] at hlo
            obtain ⟨hs_eq, hws_eq⟩ := hfin3 ol hol (Nat.ne_of_gt hlo)
            rw [hs_eq.1, hs_eq.2]
            exact compact_watchSliceOk_relocate hws_eq (hwatL ol (Nat.le_of_lt hlo) hol)
          have hmG_fin : (Eq ((h.set_wusable wuG).At hp) ⋆ array (t := i8) h.values vals ⋆
              array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
              array (t := i32) h.watch_vec wvecG ⋆ array (t := i32) h.watch_stk wstkK ⋆ R) _mG' :=
            bins_sep7_from_hdr (by simpa only [FullHdr.set_wusable, wuG] using hmG')
          exact ⟨by erw [hl1_eq]; exact hl_lt, by erw [hl1_eq]; exact hkept_end,
            wvecG, wstkK, wuG, hfin1, hwsK, hfin2, hpreG, hwatG, hmG_fin⟩
  · intro Jg hJg
    exact bins_post_wvec_branch_wp hmx hwc hbd_cap hwvL hl_lt_mx hoff64 hq_ge hq_le
      (bins_sep7_to_wvec hmK) fun mG hmG => hJg () mG (bins_sep7_from_wvec hmG)

/-! ## 3. Extracted Binary-Watch Retention Branch & `ploop` -/

private noncomputable def binsPBinStepExpr
    (wstkP lvlP mapP valsP nlits kept1 p q : BitVec 64)
    (ld_6 : BitVec 32) (keep_l : Bool)
    (Jstep : Cont [i64, i64, i64]) : Expr Val Cont [] :=
  Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.imm 2147483647, ())⟩ fun p_ot =>
  Expr.group (sig := [[i64, i64]]) (fun _Js_3 =>
  Blocks.cons (fun p_k =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p, Arg.imm 1, ())⟩ fun p_25 =>
  Expr.jump Jstep (Arg.var p_k.fst, Arg.var p_25.fst, Arg.var p_k.snd.fst, ())) Blocks.nil)
    fun Js =>
  Expr.jnz (Arg.var keep_l)
  (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_ot.fst, ())⟩ fun p_25 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_25.fst, Arg.var nlits, ())⟩
    fun p_26 =>
  Expr.jnz (Arg.var p_26.fst)
  (Expr.let_ ⟨OpCode.lshr i32, (Arg.var p_ot.fst, Arg.imm 1, ())⟩ fun p_27 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_27.fst, ())⟩ fun p_28 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_28.fst, Arg.imm 4, ())⟩ fun p_29 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var mapP, Arg.var p_29.fst, ())⟩ fun p_30 =>
  Expr.load i32 (Arg.var p_30.fst) fun ld_7 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var ld_7, Arg.imm 4294967295, ())⟩
    fun p_31 =>
  Expr.jnz (Arg.var p_31.fst)
  (Expr.group (sig := [[]]) (fun _Js_4 =>
  Blocks.cons (fun _ =>
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var p_ot.fst, Arg.imm 1, ())⟩ fun p_38 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_38.fst, ())⟩ fun p_39 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_39.fst, Arg.imm 4, ())⟩ fun p_40 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var mapP, Arg.var p_40.fst, ())⟩ fun p_41 =>
  Expr.load i32 (Arg.var p_41.fst) fun ld =>
  Expr.let_ ⟨OpCode.shl i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p_42 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var p_ot.fst, Arg.imm 1, ())⟩ fun p_b =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var p_42.fst, Arg.var p_b.fst, ())⟩ fun p_o =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var q, Arg.imm 4, ())⟩ fun p_43 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wstkP, Arg.var p_43.fst, ())⟩ fun p_44 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var p_o.fst, Arg.imm 2147483647, ())⟩ fun p_m =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var p_m.fst, Arg.imm 2147483648, ())⟩ fun p_w =>
  Expr.store (Arg.var p_w.fst) (Arg.var p_44.fst)
  (Expr.let_ ⟨OpCode.add i64, (Arg.var q, Arg.imm 1, ())⟩ fun p_q1 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var kept1, Arg.imm 1, ())⟩ fun p_45 =>
  Expr.jump Js.fst (Arg.var p_45.fst, Arg.var p_q1.fst, ()))) Blocks.nil) fun Js_3 =>
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var p_ot.fst, Arg.imm 1, ())⟩ fun p_33 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_33.fst, ())⟩ fun p_34 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_34.fst, Arg.imm 4, ())⟩ fun p_35 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var lvlP, Arg.var p_35.fst, ())⟩ fun p_36 =>
  Expr.load i32 (Arg.var p_36.fst) fun ld_9 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var ld_9, Arg.imm 0, ())⟩ fun p_37 =>
  Expr.jnz (Arg.var p_37.fst)
  (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_ot.fst, ())⟩ fun p_32 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p_32.fst, ())⟩ fun p_33 =>
  Expr.load i8 (Arg.var p_33.fst) fun ld =>
  Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_34 =>
  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld, ())⟩ fun p_35 =>
  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_34.fst, ())⟩ fun p_36 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p_35.fst, Arg.var p_36.fst, ())⟩
    fun p_37 =>
  Expr.jnz (Arg.var p_37.fst)
  (Expr.jump Js.fst (Arg.var kept1, Arg.var q, ()))
  (Expr.jump Js_3.fst ()))
  (Expr.jump Js_3.fst ()))
  (Expr.jump Js.fst (Arg.var kept1, Arg.var q, ())))
  (Expr.jump Js.fst (Arg.var kept1, Arg.var q, ())))
  (Expr.jump Js.fst (Arg.var kept1, Arg.var q, ()))

private theorem bins_p_bin_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {alen old_cv cmax wcap ncv l_nat off0 sz0 : Nat}
    {inv ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl ws1 wstkL wstkP : List (BitVec 32)} {R_bin : Mem 64 → Prop}
    {wstkPtr lvlPtr mapPtr valsPtr nlits kept1 p q : BitVec 64}
    {w0 : BitVec 32} {keep_l : Bool} {Jstep : Cont [i64, i64, i64]} {mP : Mem 64}
    (hmx : cmax < 2 * dimacsBound) (hwc : wcap < 2 * dimacsBound)
    (hov_le : old_cv ≤ cmax) (hbd_cap : off0 + sz0 ≤ wcap)
    (hv_len : vals.length = 2 * cmax) (hlvl_len : lvl.length = cmax)
    (hws1_len : ws1.length = 2 * cmax) (hwsP : wstkP.length = wcap)
    (hkl_mul_lt : 2 * cmax * wcap < 2 ^ 60)
    (hbij : CompactBijOk old_cv ncv vals ws1 inv)
    (hl_lt : l_nat < 2 * old_cv) (hnlits : nlits.toNat = 2 * old_cv)
    (hq_ge : off0 ≤ q.toNat) (hqp : q.toNat ≤ p.toNat) (hp_lt : p.toNat < off0 + sz0)
    (hkp_le : kept1.toNat ≤ l_nat * wcap + (q.toNat - off0))
    (hkp_bd : kept1.toNat ≤ (l_nat + 1) * wcap)
    (hp1_eq : (p + 1#64).toNat = p.toNat + 1)
    (houtP : ∀ i, (i < off0 ∨ p.toNat ≤ i) → wstkP[i]? = wstkL[i]?)
    (hpreP : CompactPreBinSliceOk ncv inv F_cur wstkP l_nat off0 (q.toNat - off0))
    (hrem' : WatchSliceOk F_cur old_cv alen ar wstkP l_nat
      (p.toNat + 1) (off0 + sz0 - (p.toNat + 1)))
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l_nat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hmP : (array (t := i8) valsPtr vals ⋆ array (t := i32) lvlPtr lvl ⋆
      array (t := i32) mapPtr ws1 ⋆ array (t := i32) wstkPtr wstkP ⋆ R_bin) mP)
    (hJstep : ∀ (xs : Tup Val [i64, i64, i64]) (mP' : Mem 64),
      (off0 ≤ xs.2.2.1.toNat ∧ xs.2.2.1.toNat ≤ xs.2.1.toNat ∧ xs.2.1.toNat ≤ off0 + sz0 ∧
        p.toNat < xs.2.1.toNat ∧
        xs.1.toNat ≤ l_nat * wcap + (xs.2.2.1.toNat - off0) ∧
        ∃ wstkP' : List (BitVec 32), wstkP'.length = wcap ∧
          (∀ i, (i < off0 ∨ xs.2.1.toNat ≤ i) → wstkP'[i]? = wstkL[i]?) ∧
          CompactPreBinSliceOk ncv inv F_cur wstkP' l_nat off0 (xs.2.2.1.toNat - off0) ∧
          WatchSliceOk F_cur old_cv alen ar wstkP' l_nat xs.2.1.toNat
            (off0 + sz0 - xs.2.1.toNat) ∧
          (array (t := i8) valsPtr vals ⋆ array (t := i32) lvlPtr lvl ⋆
            array (t := i32) mapPtr ws1 ⋆ array (t := i32) wstkPtr wstkP' ⋆ R_bin) mP') →
      Jstep xs mP') :
    wp Γ Q X (binsPBinStepExpr wstkPtr lvlPtr mapPtr valsPtr nlits kept1 p q w0 keep_l Jstep)
      mP := by
  let ot := w0 &&& 0x7FFFFFFF#32
  have hot_mod := bins_ot_mod31_eq w0
  have hskip_post :
      off0 ≤ q.toNat ∧ q.toNat ≤ p.toNat + 1 ∧
      kept1.toNat ≤ l_nat * wcap + (q.toNat - off0) ∧
      ∃ wstkP' : List (BitVec 32), wstkP'.length = wcap ∧
        (∀ i, (i < off0 ∨ p.toNat + 1 ≤ i) → wstkP'[i]? = wstkL[i]?) ∧
        CompactPreBinSliceOk ncv inv F_cur wstkP' l_nat off0 (q.toNat - off0) ∧
        WatchSliceOk F_cur old_cv alen ar wstkP' l_nat
          (p.toNat + 1) (off0 + sz0 - (p.toNat + 1)) ∧
        (array (t := i8) valsPtr vals ⋆ array (t := i32) lvlPtr lvl ⋆
          array (t := i32) mapPtr ws1 ⋆ array (t := i32) wstkPtr wstkP' ⋆ R_bin) mP :=
    ⟨hq_ge, Nat.le_trans hqp (Nat.le_succ _), hkp_le, wstkP, hwsP,
      fun i hi => houtP i (hi.elim Or.inl fun h2 => Or.inr (Nat.le_of_succ_le h2)),
      hpreP, hrem', hmP⟩
  unfold binsPBinStepExpr
  sym =>
    fsteps_nogrp
    fjoin (fun (kept', q', ()) mP' =>
      off0 ≤ q'.toNat ∧ q'.toNat ≤ p.toNat + 1 ∧
      kept'.toNat ≤ l_nat * wcap + (q'.toNat - off0) ∧
      ∃ wstkP' : List (BitVec 32), wstkP'.length = wcap ∧
        (∀ i, (i < off0 ∨ p.toNat + 1 ≤ i) → wstkP'[i]? = wstkL[i]?) ∧
        CompactPreBinSliceOk ncv inv F_cur wstkP' l_nat off0 (q'.toNat - off0) ∧
        WatchSliceOk F_cur old_cv alen ar wstkP' l_nat
          (p.toNat + 1) (off0 + sz0 - (p.toNat + 1)) ∧
        (array (t := i8) valsPtr vals ⋆ array (t := i32) lvlPtr lvl ⋆
          array (t := i32) mapPtr ws1 ⋆ array (t := i32) wstkPtr wstkP' ⋆ R_bin) mP')
    · ftactic =>
        rename_i _Jkeep _mP' hq' hqp' hkp' wstkP' hwsP' houtP' hpreP' hremP' hmP'
      fsteps_nogrp
      ftactic =>
        exact ⟨hq', by erw [hp1_eq]; exact hqp', by erw [hp1_eq]; exact hp_lt,
          by erw [hp1_eq]; exact Nat.lt_succ_self _, hkp', wstkP', hwsP',
          fun i hi => houtP' i (hi.elim Or.inl fun h2 => Or.inr (by erw [hp1_eq] at h2; exact h2)),
          hpreP', by erw [hp1_eq]; exact hremP', hmP'⟩
    · ftactic => rename_i _Jkeep _hJkeep
      fsteps_nogrp
      · ftactic =>
          have hc_ot : (ot.setWidth 64).toNat < nlits.toNat := by
            dsimp only [ot]; rw [BitVec.toNat_setWidth]; assumption
          obtain ⟨h_ot_lt, hot_sh, hot_2mx, hot_m4, hot_mx, hot_64, hot_vmx⟩ :=
            bins_ot_idx_facts hmx hov_le hnlits hc_ot
          have hot_ws1 : ((ot >>> (1 : BitVec 32)).setWidth 64).toNat < ws1.length := by
            rw [hot_sh, hws1_len]; exact hot_2mx
          have hot_lvl : (((ot >>> (1 : BitVec 32)).setWidth 64) * 4#64).toNat / 4 <
              lvl.length := by rw [hot_m4, hlvl_len]; exact hot_mx
          have hot_vals : (ot.setWidth 64).toNat < vals.length := by
            rw [hot_64, hv_len]; exact hot_vmx
          have hne_ws1 : ws1[w0.toNat % 2147483648 / 2]'(by
              rw [← hot_mod]; exact hws1_len.symm ▸ hot_2mx) ≠ 0xFFFFFFFF#32 := hc
        fjoin0_same
        · ftactic =>
            rename_i _Js_3
            have hq_lt : q.toNat < off0 + sz0 := Nat.lt_of_le_of_lt hqp hp_lt
            have hq_wstk : q.toNat < wstkP.length := hwsP.symm ▸ Nat.lt_of_lt_of_le hq_lt hbd_cap
            obtain ⟨hq_mul, hq1_eq, hkp1_eq⟩ := bins_q_kept_facts hwc hbd_cap
              (Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hov_le))
              hkl_mul_lt hq_lt hkp_bd
          fsteps_nogrp
          ftactic =>
            rename_i _mP' wstkP_raw heq_w _hlenP' hmP'
            have hot_half_lt : ot.toNat / 2 < ws1.length := hws1_len.symm ▸ hot_2mx
            have hmap_ot : ws1[ot.toNat / 2]? ≠ some 0xFFFFFFFF#32 := by
              intro heq
              rw [List.getElem?_eq_getElem hot_half_lt] at heq
              have hidx_eq :
                  ws1[w0.toNat % 2147483648 / 2]'(by rw [← hot_mod]; exact hot_half_lt) =
                  ws1[ot.toNat / 2]'hot_half_lt := by congr 1; rw [hot_mod]
              exact hne_ws1 (hidx_eq.trans (Option.some.inj heq))
            rcases hbij.map_ok (ot.toNat / 2) (Nat.div_lt_of_lt_mul h_ot_lt) with
                hff | ⟨nv', hnv', _hle_ot, hm_ot, hi_ot⟩
            · exact absurd hff hmap_ot
            · have hmx' := hmx; unfold dimacsBound at hmx'
              have hncv_29 : ncv < 2 ^ 29 := Nat.lt_of_le_of_lt
                (Nat.le_trans hbij.ncv_le hov_le) hmx'
              have hnv'_29 : nv' < 2 ^ 29 := Nat.lt_trans hnv' hncv_29
              have hnv'_30 : nv' < 2 ^ 30 := Nat.lt_trans hnv'_29 (by decide)
              have hpack := bv32_lit_pack hnv'_30 ot
              have hbw := bv32_bin_word_props (bins_not_lt_7fffffff hnv'_29 ot)
              let wnew :=
                (((BitVec.ofNat 32 nv' <<< 1#32) ||| (ot &&& 1#32)) &&& 0x7FFFFFFF#32) |||
                0x80000000#32
              let wstkP' := wstkP.set q.toNat wnew
              have hi_ot_get : (inv[nv']?.getD 0#32).toNat = ot.toNat / 2 := by
                rw [hi_ot, Option.getD_some, bv32_ofNat_toNat (by omega)]
              have hun : compactUnmapLit inv (wnew &&& 0x7FFFFFFF#32).toNat = ot.toNat := by
                rw [hbw.2.2, hpack, compactUnmapLit_pair (ov := ot.toNat / 2) hi_ot_get
                  (Nat.mod_lt _ (by decide))]
                exact Nat.div_add_mod ot.toNat 2
              have hq1_sub : q.toNat + 1 - off0 = (q.toNat - off0) + 1 := by omega
              have hpre' : CompactPreBinSliceOk ncv inv F_cur wstkP' l_nat off0
                  (q.toNat + 1 - off0) := by
                rw [hq1_sub]
                exact compactPreBinSliceOk_append_bin hpreP
                  (fun idx hi => by
                    dsimp only [wstkP']
                    rw [List.getElem?_set_ne (by omega)])
                  (by
                    dsimp only [wstkP']
                    rw [show off0 + (q.toNat - off0) = q.toNat by omega,
                      List.getElem?_set_self hq_wstk])
                  hbw.1 hbw.2.1 (bins_wnew_lt_2ncv hnv' hncv_29 ot) (hun ▸ hent)
              have hrem_set : WatchSliceOk F_cur old_cv alen ar wstkP' l_nat
                  (p.toNat + 1) (off0 + sz0 - (p.toNat + 1)) := by
                refine compact_watchSliceOk_relocate ?_ hrem'
                intro idx _; dsimp only [wstkP']
                rw [List.getElem?_set_ne (by have := hqp; omega)]
              have h_idx_w :
                  ws1[w0.toNat % 2147483648 / 2]'(by rw [← hot_mod]; exact hot_half_lt) =
                  BitVec.ofNat 32 nv' := by
                apply Option.some.inj
                rw [← List.getElem?_eq_getElem (by rw [← hot_mod]; exact hot_half_lt),
                  ← hot_mod, hm_ot]
              have heq_w_raw : wstkP_raw = wstkP' := by
                rw [heq_w]; dsimp only [wstkP', wnew, ot]
                rw [h_idx_w]; rfl
              refine ⟨by erw [hq1_eq]; exact Nat.le_succ_of_le hq_ge,
                by erw [hq1_eq]; exact Nat.succ_le_succ hqp,
                by erw [hkp1_eq, hq1_eq]; rw [hq1_sub]; exact Nat.add_le_add_right hkp_le 1,
                wstkP', (List.length_set).trans hwsP, fun i hi => ?_,
                by erw [hq1_eq]; exact hpre', hrem_set, ?_⟩
              · dsimp only [wstkP']
                rw [List.getElem?_set_ne (hi.elim
                  (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hq_ge))
                  (fun h2 => Nat.ne_of_lt (Nat.lt_of_le_of_lt hqp h2)))]
                exact houtP i (hi.elim Or.inl fun h2 => Or.inr (Nat.le_of_succ_le h2))
              · rw [← heq_w_raw]; exact bins_sep5_assoc hmP'
        · ftactic => rename_i _Js_3 _hJs_3
          fsteps_nogrp
          ftactic => exact hskip_post
      · ftactic => exact hskip_post
      · ftactic => exact hskip_post
      · ftactic => exact hskip_post

private noncomputable def binsPostPWrap
    (h l off64 end64 keptP q wvecP wstkP : BitVec 64) (J1 : Cont [i64, i64]) :
    Expr Val Cont [] :=
  binsPostPExpr Val Cont h l off64 end64 keptP q wvecP wstkP J1

public theorem kissat_compact_binaries_ploop {Γ : Env} {Q : Post []} {X : XPost}
    {J1 : Cont [i64, i64]} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {inv ar : List (BitVec 32)} {vals : List (BitVec 8)} {lvl ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {hp old_cv ncv kept l off64 end64 nlits : BitVec 64}
    {keep_l : Bool} {off0 sz0 : Nat} {wvecL wstkL : List (BitVec 32)}
    {wuL : BitVec 64} {mL : Mem 64}
    (hoff_def : off0 = watchOff wvecL l.toNat) (hsz_def : sz0 = watchSize wvecL l.toNat)
    (hcv_eq : h.cur_vars = old_cv) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hwc : h.wcap.toNat < 2 * dimacsBound)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hv_len : vals.length = 2 * h.max_vars.toNat) (hlvl_len : lvl.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwvL : wvecL.length = 4 * h.max_vars.toNat) (hwsL : wstkL.length = h.wcap.toNat)
    (hkl_mul_lt : 2 * h.max_vars.toNat * h.wcap.toNat < 2 ^ 60)
    (hbij : CompactBijOk old_cv.toNat ncv.toNat vals ws1 inv)
    (hlayL : WatchStackLayout old_cv.toNat h.wlen.toNat wvecL wstkL)
    (hl_lt : l.toNat < 2 * old_cv.toNat) (hkept_le : kept.toNat ≤ l.toNat * h.wcap.toNat)
    (hoff64 : off64.toNat = off0) (hend64 : end64.toNat = off0 + sz0)
    (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hbd_l : off0 + sz0 ≤ h.wlen.toNat) (_hsz_pos : 0 < sz0)
    (hslice_l : WatchSliceOk F_cur old_cv.toNat alen ar wstkL l.toNat off0 sz0)
    (hpreL : ∀ ol < l.toNat,
      CompactPreBinSliceOk ncv.toNat inv F_cur wstkL ol (watchOff wvecL ol) (watchSize wvecL ol))
    (hwatL : ∀ ol, l.toNat ≤ ol → ol < 2 * old_cv.toNat →
      WatchSliceOk F_cur old_cv.toNat alen ar wstkL ol (watchOff wvecL ol) (watchSize wvecL ol))
    (hmL : (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkL ⋆ R) mL)
    (hLoop1 : ∀ (ys : Tup Val [i64, i64]) (m' : Mem 64),
      2 * old_cv.toNat - ys.2.1.toNat < 2 * old_cv.toNat - l.toNat →
      (ys.2.1.toNat ≤ 2 * old_cv.toNat ∧ ys.1.toNat ≤ ys.2.1.toNat * h.wcap.toNat ∧
        ∃ (wvecL wstkL : List (BitVec 32)) (wuL : BitVec 64),
          wvecL.length = 4 * h.max_vars.toNat ∧ wstkL.length = h.wcap.toNat ∧
          WatchStackLayout old_cv.toNat h.wlen.toNat wvecL wstkL ∧
          (∀ ol < ys.2.1.toNat, CompactPreBinSliceOk ncv.toNat inv F_cur wstkL ol
            (watchOff wvecL ol) (watchSize wvecL ol)) ∧
          (∀ ol, ys.2.1.toNat ≤ ol → ol < 2 * old_cv.toNat →
            WatchSliceOk F_cur old_cv.toNat alen ar wstkL ol
              (watchOff wvecL ol) (watchSize wvecL ol)) ∧
          (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
            array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkL ⋆ R) m') →
      J1 ys m') :
    wp Γ Q X (binsPLoopExpr Val Cont hp kept l off64 end64 h.watch_vec h.watch_stk h.level
      h.work_stk1 h.values nlits keep_l J1) mL := by
  have hbd_cap : off0 + sz0 ≤ h.wcap.toNat := Nat.le_trans hbd_l hwl_le
  have hov_le : old_cv.toNat ≤ h.max_vars.toNat := hcv_eq ▸ hcv_le
  have hmL_b : (array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_stk wstkL ⋆
      BinsPLoopBox hp h wuL wvecL R) mL := bins_sep7_to_pbox hmL
  generalize hpbox_eq : BinsPLoopBox hp h wuL wvecL R = R_pbox at hmL_b
  clear hmL
  unfold binsPLoopExpr
  change wp Γ Q X
    (Expr.group (sig := [[i64, i64, i64]]) (fun Js_2 =>
      Blocks.cons (fun p_23 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
          (Arg.var p_23.snd.fst, Arg.var end64, ())⟩ fun p_24 =>
        Expr.jnz (Arg.var p_24.fst)
          (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_23.snd.fst, Arg.imm 4, ())⟩ fun p =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var h.watch_stk, Arg.var p.fst, ())⟩ fun p =>
           Expr.load i32 (Arg.var p.fst) fun ld_6 =>
           Expr.group (sig := [[i64, i64, i64]]) (fun _Js =>
             Blocks.cons (fun p =>
               Expr.jump Js_2.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))
               Blocks.nil) fun Js =>
           Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.imm 2147483648, ())⟩ fun p =>
           Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
           Expr.jnz (Arg.var p.fst)
             (binsPBinStepExpr h.watch_stk h.level h.work_stk1 h.values nlits
               p_23.fst p_23.snd.fst p_23.snd.snd.fst ld_6 keep_l Js.fst)
             (Expr.let_ ⟨OpCode.add i64, (Arg.var p_23.snd.fst, Arg.imm 2, ())⟩ fun p =>
              Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p.fst, Arg.var p_23.snd.snd.fst, ())))
          (binsPostPWrap hp l off64 end64 p_23.fst p_23.snd.snd.fst h.watch_vec h.watch_stk J1))
        Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.var kept, Arg.var off64, Arg.var off64, ())) mL
  sym =>
    floop_inv
      (inv := fun (kept1, p, q, ()) mP =>
        off0 ≤ q.toNat ∧ q.toNat ≤ p.toNat ∧ p.toNat ≤ off0 + sz0 ∧
        kept1.toNat ≤ l.toNat * h.wcap.toNat + (q.toNat - off0) ∧
        ∃ wstkP : List (BitVec 32), wstkP.length = h.wcap.toNat ∧
          (∀ i, (i < off0 ∨ p.toNat ≤ i) → wstkP[i]? = wstkL[i]?) ∧
          CompactPreBinSliceOk ncv.toNat inv F_cur wstkP l.toNat off0 (q.toNat - off0) ∧
          WatchSliceOk F_cur old_cv.toNat alen ar wstkP l.toNat p.toNat (off0 + sz0 - p.toNat) ∧
          (array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
            array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_stk wstkP ⋆
            R_pbox) mP)
      (μ := fun (_, p, _, ()) => off0 + sz0 - p.toNat)
    · fsteps_nogrp
      ftactic =>
        have h0_sub : off64.toNat - off0 = 0 := by rw [hoff64, Nat.sub_self]
        exact ⟨hoff64.symm ▸ Nat.le_refl _, Nat.le_refl _,
          hoff64.symm ▸ Nat.le_add_right off0 sz0,
          by rw [h0_sub, Nat.add_zero]; exact hkept_le,
          wstkL, hwsL, fun _ _ => rfl, by rw [h0_sub]; exact .empty,
          by rw [hoff64, Nat.add_sub_cancel_left]; exact hslice_l, hmL_b⟩
    · ftactic =>
        rename_i _Jp _mP hstepp hq_ge _hqp _hpe hkp_le wstkP hwsP houtP hpreP hremP hmP
        have hkp_bd : kept1.toNat ≤ (l.toNat + 1) * h.wcap.toNat :=
          bins_kept_le_next hkp_le (Nat.le_trans _hqp _hpe) hbd_cap
      fstep; fstep
      · ftactic =>
          have hp_lt : p.toNat < off0 + sz0 := hend64 ▸ hc
          clear hc
          have hp_wstk : p.toNat < wstkP.length :=
            hwsP.symm ▸ Nat.lt_of_lt_of_le hp_lt hbd_cap
          let w0 := wstkP[p.toNat]'hp_wstk
          have hw0_some : wstkP[p.toNat]? = some w0 := List.getElem?_eq_getElem hp_wstk
          obtain ⟨hstep_bin, hstep_lg⟩ := compact_watchSliceOk_step hremP
            (Nat.sub_pos_of_lt hp_lt) hw0_some
          obtain ⟨_hp_mul, hp1_eq, hp2_eq⟩ := bins_p_idx_facts hwc hbd_cap hp_lt
        fsteps_nogrp
        fjoin (fun (kept', p', q', ()) mP' =>
          off0 ≤ q'.toNat ∧ q'.toNat ≤ p'.toNat ∧ p'.toNat ≤ off0 + sz0 ∧
          p.toNat < p'.toNat ∧
          kept'.toNat ≤ l.toNat * h.wcap.toNat + (q'.toNat - off0) ∧
          ∃ wstkP' : List (BitVec 32), wstkP'.length = h.wcap.toNat ∧
            (∀ i, (i < off0 ∨ p'.toNat ≤ i) → wstkP'[i]? = wstkL[i]?) ∧
            CompactPreBinSliceOk ncv.toNat inv F_cur wstkP' l.toNat off0 (q'.toNat - off0) ∧
            WatchSliceOk F_cur old_cv.toNat alen ar wstkP' l.toNat
              p'.toNat (off0 + sz0 - p'.toNat) ∧
            (array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
              array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_stk wstkP' ⋆
              R_pbox) mP')
        · ftactic =>
            rename_i _Jstep mP' hq' hqp' hp' hp_inc hkp' wstkP' hwsP' houtP' hpreP' hremP' hmP'
            exact (wp_jump _ _).mpr (hstepp (kept', p', q', ()) mP'
              (Nat.sub_lt_sub_left hp_lt hp_inc)
              ⟨hq', hqp', hp', hkp', wstkP', hwsP', houtP', hpreP', hremP', hmP'⟩)
        · ftactic => rename_i Jstep hJstep
          fsteps_nogrp
          · ftactic =>
              have hbin0 : (w0 &&& 0x80000000#32) ≠ 0#32 := hc
              clear hc
              obtain ⟨_, _, hent, htail⟩ := hstep_bin hbin0
              have hrem' : WatchSliceOk F_cur old_cv.toNat alen ar wstkP l.toNat
                  (p.toNat + 1) (off0 + sz0 - (p.toNat + 1)) := by
                simpa only [Nat.sub_sub] using htail
              exact bins_p_bin_step_wp hmx hwc hov_le hbd_cap hv_len hlvl_len hws1_len hwsP
                hkl_mul_lt hbij hl_lt hnlits hq_ge _hqp hp_lt hkp_le hkp_bd hp1_eq houtP hpreP
                hrem' hent hmP hJstep
          · ftactic =>
              have hlg0 : (w0 &&& 0x80000000#32) = 0#32 := by
                first | assumption | exact Classical.byContradiction (by assumption)
              clear hc
              obtain ⟨hp2_le, hrem'⟩ := hstep_lg hlg0
              have hrem_p2 : WatchSliceOk F_cur old_cv.toNat alen ar wstkP l.toNat
                  (p.toNat + 2) (off0 + sz0 - (p.toNat + 2)) := by
                simpa only [Nat.sub_sub] using hrem'
              have hp2_bound : p.toNat + 2 ≤ off0 + sz0 := by omega
              exact ⟨hq_ge, by erw [hp2_eq]; exact Nat.le_trans _hqp (Nat.le_add_right _ 2),
                by erw [hp2_eq]; exact hp2_bound,
                by erw [hp2_eq]; exact Nat.lt_add_of_pos_right (by decide),
                hkp_le, wstkP, hwsP,
                fun i hi => houtP i (hi.elim Or.inl fun h2 =>
                  Or.inr (by erw [hp2_eq] at h2; exact Nat.le_trans (Nat.le_add_right _ 2) h2)),
                hpreP, by erw [hp2_eq]; exact hrem_p2, hmP⟩
      · ftactic =>
          have hp_eq : p.toNat = off0 + sz0 := Nat.le_antisymm _hpe (Nat.not_lt.mp (hend64 ▸ hc))
          clear hc hstepp _Jp
          subst hpbox_eq
          rw [hp_eq] at houtP
          unfold binsPostPWrap
          exact kissat_compact_binaries_post_p hoff_def hsz_def hcv_eq hcv_le
            hmx hwc hwl_le hwvL hlayL hl_lt hoff64 hend64 hbd_l hq_ge
            (hp_eq ▸ _hqp) hkp_bd hwsP houtP hpreP hpreL hwatL
            (bins_sep7_from_pbox hmP) hLoop1


end LeanQbe.T.Examples.Kissat.Proofs.Compact
