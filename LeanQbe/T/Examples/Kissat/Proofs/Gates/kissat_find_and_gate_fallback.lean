/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate_fallback
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_find_and_gate_fallback`
(`Proofs.Gates.kissat_find_and_gate_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

private theorem m7_and_pol_cases (lit : BitVec 32) :
    (((lit &&& 1#32) <<< 9).toNat = 0 ∧ (512#32 - ((lit &&& 1#32) <<< 9)).toNat = 512 ∧
      (1024#32 + ((lit &&& 1#32) <<< 4)).toNat = 1024 ∧
      (2064#32 - (1024#32 + ((lit &&& 1#32) <<< 4))).toNat = 1040) ∨
    (((lit &&& 1#32) <<< 9).toNat = 512 ∧ (512#32 - ((lit &&& 1#32) <<< 9)).toNat = 0 ∧
      (1024#32 + ((lit &&& 1#32) <<< 4)).toNat = 1040 ∧
      (2064#32 - (1024#32 + ((lit &&& 1#32) <<< 4))).toNat = 1024) := by
  have h : lit &&& 1#32 = 0#32 ∨ lit &&& 1#32 = 1#32 := by grind
  rcases h with h0 | h1
  · left; rw [h0]; exact ⟨by decide, by decide, by decide, by decide⟩
  · right; rw [h1]; exact ⟨by decide, by decide, by decide, by decide⟩

private def m7AndClearOppExpr (pScr pLm : Val i64) (oppOff oppN : Val i32)
    (k : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun Js =>
    Blocks.cons (fun p_14 =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.ult i32, args := (Arg.var p_14.fst, Arg.var oppN, ()) }
    fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var oppOff, Arg.var p_14.fst, ()) }
    fun p =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p
    =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) } fun
    p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.var p.fst, ()) }
    fun p =>
    Expr.load i32 (Arg.var p.fst) fun ld =>
    Expr.group (sig := [[]]) (fun _Js_1 =>
    Blocks.cons (fun _p =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var p_14.fst, Arg.imm 1, ()) }
    fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ()))
    Blocks.nil) fun Js =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld, Arg.imm 2147483648, ()) }
    fun p =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.ne i32, args := (Arg.var p.fst, Arg.imm 0, ()) } fun p
    =>
    Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld, Arg.imm 2147483647, ()) }
    fun p =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p
    =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pLm, Arg.var p.fst, ()) }
    fun p =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_15 =>
    Expr.store (Arg.var p_15.fst) (Arg.var p.fst) (Expr.jump Js.fst ())) (Expr.jump Js.fst
    ())) (k))
    Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ())

private def m7AndTailExpr (pScr : Val i64) (litMask foundI : Val i32) :
    Expr Val Cont [.bool] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var foundI, Arg.imm 5, ()) }
    fun p =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var litMask, Arg.var p.fst, ()) }
    fun p =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.var p.fst, ()) }
    fun p =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var foundI, Arg.imm 31, ()) }
    fun p_32 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.imm 1, Arg.var p_32.fst, ()) }
    fun p_33 =>
  Expr.store (Arg.var p_33.fst) (Arg.var p.fst) (Expr.let_
  { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1056, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.var p.fst, ()) }
    fun p =>
  Expr.store (Arg.imm (t := i32) 1) (Arg.var p.fst) (Expr.let_
  { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1057, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.var p.fst, ()) }
    fun p =>
  Expr.store (Arg.imm (t := i32) 0) (Arg.var p.fst) (Expr.ret (Arg.imm true, ()))))

private def m7AndMarkOppExpr (pScr pLm : Val i64)
    (oppOff oppN litMask oppMask foundI : Val i32) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun Js =>
    Blocks.cons (fun p_28 =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.ult i32, args := (Arg.var p_28.fst, Arg.var oppN, ()) }
    fun p_29 =>
    Expr.jnz (Arg.var p_29.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var oppOff, Arg.var p_28.fst, ()) }
    fun p =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.var p.fst, ()) }
    fun p =>
    Expr.load i32 (Arg.var p.fst) fun ld =>
    Expr.group (sig := [[]]) (fun _Js_1 =>
    Blocks.cons (fun _p =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var p_28.fst, Arg.imm 1, ()) }
    fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ()))
    Blocks.nil) fun Js =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld, Arg.imm 2147483648, ()) }
    fun p =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.ne i32, args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld, Arg.imm 2147483647, ()) }
    fun p =>
    Expr.group (sig := [[]]) (fun _Js_1 =>
    Blocks.cons (fun _p => Expr.jump Js.fst ()) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p_30 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pLm, Arg.var p_30.fst, ()) }
    fun p_31 =>
    Expr.load i8 (Arg.var p_31.fst) fun ld =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_32 =>
    Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p_33 =>
    Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_32.fst, ()) } fun p_34 =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.ne i32, args := (Arg.var p_33.fst, Arg.var p_34.fst, ()) }
    fun p_35 =>
    Expr.jnz (Arg.var p_35.fst) (Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pLm, Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_36 =>
    Expr.store (Arg.var p_36.fst) (Arg.var p.fst) (Expr.jump Js.fst ())) (Expr.let_
    { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var p_28.fst, Arg.imm 5, ()) }
    fun p =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var oppMask, Arg.var p.fst, ()) }
    fun p =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p_37 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_37.fst, Arg.imm 4, ()) }
    fun p_38 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.var p_38.fst, ()) }
    fun p_39 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.var p.fst, ()) }
    fun p =>
    Expr.load i32 (Arg.var p.fst) fun ld =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var p_28.fst, Arg.imm 31, ()) }
    fun p =>
    Expr.let_ { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.imm 1, Arg.var p.fst, ()) }
    fun p =>
    Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var ld, Arg.var p.fst, ()) }
    fun p =>
    Expr.store (Arg.var p.fst) (Arg.var p_39.fst) (Expr.jump Js.fst ())))
    (Expr.jump Js.fst ()))
    (m7AndTailExpr pScr litMask foundI))
    Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ())

private def m7AndCandExpr (pAr pScr pLm pVals : Val i64)
    (oppOff oppN litMask oppMask foundI wf fsz lit : Val i32) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun Js =>
    Blocks.cons (fun p_26 =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.ult i32, args := (Arg.var p_26.fst, Arg.var fsz, ()) }
    fun p_27 =>
    Expr.jnz (Arg.var p_27.fst) (Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var wf, ()) } fun p_28 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_28.fst, Arg.imm 3, ()) }
    fun p_29 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_26.fst, ()) }
      fun p_30 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_29.fst, Arg.var p_30.fst, ()) }
    fun p_31 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_31.fst, Arg.imm 4, ()) }
    fun p_32 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pAr, Arg.var p_32.fst, ()) }
    fun p_33 =>
    Expr.load i32 (Arg.var p_33.fst) fun ld =>
    Expr.group (sig := [[]]) (fun _Js_1 =>
    Blocks.cons (fun _p =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var p_26.fst, Arg.imm 1, ()) }
    fun p_34 =>
    Expr.jump Js.fst (Arg.var p_34.fst, ()))
    Blocks.nil) fun Js =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.ne i32, args := (Arg.var ld, Arg.var lit, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pVals, Arg.var p.fst, ()) }
    fun p =>
    Expr.load i8 (Arg.var p.fst) fun ld_6 =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_6, ()) } fun p_34 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ()) } fun p =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.eq i32, args := (Arg.var p_34.fst, Arg.var p.fst, ()) }
    fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pLm, Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_36 =>
    Expr.store (Arg.var p_36.fst) (Arg.var p.fst) (Expr.jump Js.fst ())) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ()))
    (m7AndMarkOppExpr pScr pLm oppOff oppN litMask oppMask foundI))
    Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ())

private theorem m7_and_clear_opp_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals lm0 : List (BitVec 8)) (scr : List (BitVec 32))
    (nv : Nat) (R : Mem 64 → Prop) (opp_off opp_n : BitVec 32) (lm1 : List (BitVec 8))
    (m1 : Mem 64) (Q : Post [.bool]) (X : XPost) (k : Expr Val Cont [.bool])
    (hlm0 : 2 * nv ≤ lm0.length) (hscr : 1058 ≤ scr.length)
    (hlm1 : lm1.length = lm0.length) (hoo : opp_off.toNat + opp_n.toNat ≤ 1024)
    (hon : opp_n.toNat ≤ 512)
    (hn_ok : ∀ j < opp_n.toNat, GateEntryOk ar nv (scr[opp_off.toNat + j]?.getD 0#32))
    (hmk1 : ∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ u < opp_n.toNat, let w := scr[opp_off.toNat + u]?.getD 0#32;
        (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat)
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm1 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m1)
    (hk : ∀ (lm2 : List (BitVec 8)) (m2 : Mem 64),
      lm2.length = lm0.length → LitMarkClear lm2 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm2 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m2 →
      wp Γ Q X k m2) :
    wp Γ Q X (m7AndClearOppExpr h.scratch_buf h.lit_mark opp_off opp_n k) m1 := by
  unfold m7AndClearOppExpr
  refine wp_loop_group (ts := [i32])
    (fun rem (jc, ()) m2 => ∃ lm2 : List (BitVec 8),
      lm2.length = lm0.length ∧ jc.toNat ≤ opp_n.toNat ∧ rem = opp_n.toNat - jc.toNat ∧
      (∀ x < lm2.length, lm2[x]?.getD 0#8 ≠ 0#8 →
        ∃ u, jc.toNat ≤ u ∧ u < opp_n.toNat ∧
          let w := scr[opp_off.toNat + u]?.getD 0#32;
          (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm2 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m2)
    ?_ ?_
  · rintro L rem ⟨jc, ⟨⟩⟩ m2 hL ⟨lm2, hlm2, hjc_le, rfl, hrem2, hm2⟩
    sym =>
      fsteps_nogrp
      · ftactic => (
          have hjc_lt : jc.toNat < opp_n.toNat := by assumption
          have hjc1 : (jc + 1#32).toNat = jc.toNat + 1 := by grind
          have hoj_eq : (opp_off + jc).toNat = opp_off.toNat + jc.toNat := by grind
          have hoj_sc : (opp_off + jc).toNat < scr.length := by omega
          let wc := scr[(opp_off + jc).toNat]'hoj_sc
          have hwc_get : scr[opp_off.toNat + jc.toNat]?.getD 0#32 = wc := by
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact getElem_congr hoj_eq.symm _ _
          refine wp_join_group (ts := [])
            (fun _ m2' => ∃ lm2' : List (BitVec 8),
              lm2'.length = lm0.length ∧
              (∀ x < lm2'.length, lm2'[x]?.getD 0#8 ≠ 0#8 →
                ∃ u, jc.toNat + 1 ≤ u ∧ u < opp_n.toNat ∧
                  let w := scr[opp_off.toNat + u]?.getD 0#32;
                  (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                array (t := i8) h.lit_mark lm2' ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m2')
            ?_ ?_
          · rintro _ ⟨⟩ m2' ⟨lm2', hlm2', hrem2', hm2'⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps
              ftactic => (
                exact hL (opp_n.toNat - (jc + 1#32).toNat) (jc + 1#32, ()) m2' (by omega)
                  ⟨lm2', hlm2', by omega, rfl, fun y hy hnz => by
                    obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem2' y hy hnz
                    exact ⟨u, by omega, hu2, hwu, hyeq⟩, hm2'⟩)
          · intro _ hJ
            sym =>
              fsteps_nogrp
              · ftactic => (
                  have hwc_bin : (wc &&& 0x80000000#32) ≠ 0#32 := by assumption
                  have hot_lt : (wc &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                    have h1 := hn_ok jc.toNat hjc_lt; rw [hwc_get] at h1
                    exact gateEntryOk_bin h1 hwc_bin
                  sym =>
                    fsteps
                    ftactic => (
                      refine ⟨_, ?_, ?_, by simp only [sep_assoc]; assumption⟩
                      · subst_vars; simp [hlm2]
                      · subst_vars
                        refine lm_clear_step (by dsimp only [wc] at hot_lt; omega)
                          (fun y hy hnz => ?_)
                        obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem2 y hy hnz
                        rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                        · left; rw [hyeq, hwc_get]
                        · right; exact ⟨u, by omega, hu2, hwu, hyeq⟩))
              · ftactic => (
                  have hwc_nb : (wc &&& 0x80000000#32) = 0#32 := by assumption
                  refine ⟨lm2, hlm2, fun y hy hnz => ?_, hm2⟩
                  obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem2 y hy hnz
                  rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                  · rw [hwc_get] at hwu; exact absurd hwc_nb hwu
                  · exact ⟨u, by omega, hu2, hwu, hyeq⟩))
      · ftactic => (
          have hjc_eq : jc.toNat = opp_n.toNat := by
            have hge : ¬ jc.toNat < opp_n.toNat := by assumption
            omega
          have hclr2 : LitMarkClear lm2 := fun x hx =>
            Classical.byContradiction fun hnz => by
              obtain ⟨u, hu1, hu2, _⟩ := hrem2 x hx hnz; omega
          exact hk lm2 m2 hlm2 hclr2 hm2)
  · intro L hL
    simp only [wp_jump]
    exact hL opp_n.toNat (0#32, ()) m1
      ⟨lm1, hlm1, Nat.zero_le _, by simp, fun x hx hnz => by
        obtain ⟨u, hu, hw⟩ := hmk1 x hx hnz; exact ⟨u, Nat.zero_le _, hu, hw⟩, hm1⟩

private theorem m7_and_mark_opp_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals lm0 : List (BitVec 8)) (scr0 : List (BitVec 32))
    (nv : Nat) (R : Mem 64 → Prop)
    (opp_off opp_n lit_mask opp_mask found_i : BitVec 32)
    (lm3 : List (BitVec 8)) (m3 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hlm0 : 2 * nv ≤ lm0.length) (hscr0 : 1058 ≤ scr0.length)
    (hoo : opp_off.toNat + opp_n.toNat ≤ 1024) (hon : opp_n.toNat ≤ 512)
    (hfi_lt : found_i.toNat < 512)
    (hlm_bd : lit_mask.toNat = 1024 ∨ lit_mask.toNat = 1040)
    (hom_bd : opp_mask.toNat = 1024 ∨ opp_mask.toNat = 1040)
    (hn_ok : ∀ j < opp_n.toNat, GateEntryOk ar nv (scr0[opp_off.toNat + j]?.getD 0#32))
    (hlm3 : lm3.length = lm0.length)
    (hmk3 : ∀ x < lm3.length, lm3[x]?.getD 0#8 ≠ 0#8 →
      ∃ u < opp_n.toNat, let w := scr0[opp_off.toNat + u]?.getD 0#32;
        (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat)
    (hm3 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm3 ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R) m3)
    (hQ : ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm0.length → LitMarkClear lm' → ScrFrame scr0 scr' 1024 1058 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (m7AndMarkOppExpr h.scratch_buf h.lit_mark opp_off opp_n lit_mask opp_mask found_i)
      m3 := by
  have hQw : False ∨
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        lm'.length = lm0.length → LitMarkClear lm' → ScrFrame scr0 scr' 1024 1058 →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m' := Or.inr hQ
  clear hQ
  unfold m7AndMarkOppExpr
  refine wp_loop_group (ts := [i32])
    (fun rem4 (j, ()) m4 => ∃ (lm4 : List (BitVec 8)) (scr4 : List (BitVec 32)),
      lm4.length = lm0.length ∧ ScrFrame scr0 scr4 1024 1058 ∧
      j.toNat ≤ opp_n.toNat ∧ rem4 = opp_n.toNat - j.toNat ∧
      (∀ x < lm4.length, lm4[x]?.getD 0#8 ≠ 0#8 →
        ∃ u, j.toNat ≤ u ∧ u < opp_n.toNat ∧ let w := scr0[opp_off.toNat + u]?.getD 0#32;
          (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm4 ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m4)
    ?_ ?_
  · rintro L4 rem4 ⟨j, ⟨⟩⟩ m4 hL4 ⟨lm4, scr4, hlm4, hf4, hj_le, rfl, hmk4, hm4⟩
    have hscr4_len : 1058 ≤ scr4.length := by rw [hf4.1]; exact hscr0
    sym =>
      fsteps_nogrp
      · ftactic => (
          have hj_lt : j.toNat < opp_n.toNat := by assumption
          have hj1 : (j + 1#32).toNat = j.toNat + 1 := by grind
          have hoj_eq : (opp_off + j).toNat = opp_off.toNat + j.toNat := by grind
          have hoj_sc : (opp_off + j).toNat < scr4.length := by rw [hf4.1]; omega
          let wj := scr4[(opp_off + j).toNat]'hoj_sc
          have hwj_orig : wj = scr0[opp_off.toNat + j.toNat]?.getD 0#32 := by
            have hg := hf4.2 (opp_off.toNat + j.toNat) (by omega) (Or.inl (by omega))
            rw [List.getElem?_eq_getElem (by rw [hf4.1]; omega)] at hg
            rw [← hg, Option.getD_some]
            exact getElem_congr hoj_eq _ _
          refine wp_join_group (ts := [])
            (fun _ mj => ∃ (lm' : List (BitVec 8)) (scr' : List (BitVec 32)),
              lm'.length = lm0.length ∧ ScrFrame scr0 scr' 1024 1058 ∧
              (∀ z < lm'.length, lm'[z]?.getD 0#8 ≠ 0#8 →
                ∃ u, j.toNat + 1 ≤ u ∧ u < opp_n.toNat ∧
                  let w := scr0[opp_off.toNat + u]?.getD 0#32;
                  (w &&& 0x80000000#32) ≠ 0#32 ∧ z = (w &&& 0x7FFFFFFF#32).toNat) ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) mj)
            ?_ ?_
          · rintro _ ⟨⟩ mj ⟨lm', scr', hlm', hf', hmk', hmj⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps
              ftactic => (
                exact hL4 (opp_n.toNat - (j + 1#32).toNat) (j + 1#32, ()) mj (by omega)
                  ⟨lm', scr', hlm', hf', by omega, rfl, fun z hz hnz => by
                    obtain ⟨u, hu1, hu2, hwu⟩ := hmk' z hz hnz
                    exact ⟨u, by omega, hu2, hwu⟩, hmj⟩)
          · intro _ hJ4
            sym =>
              fsteps_nogrp
              · ftactic => (
                  have hwj_bin : (wj &&& 0x80000000#32) ≠ 0#32 := by assumption
                  have hot_lt : (wj &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                    have h1 := hn_ok j.toNat hj_lt; rw [← hwj_orig] at h1
                    exact gateEntryOk_bin h1 hwj_bin
                  have hjm_bd := m7_mask_idx_lo opp_mask j hom_bd (by omega)
                  refine wp_join_group (ts := [])
                    (fun _ mj => ∃ (lm' : List (BitVec 8)) (scr' : List (BitVec 32)),
                      lm'.length = lm0.length ∧ ScrFrame scr0 scr' 1024 1058 ∧
                      (∀ z < lm'.length, lm'[z]?.getD 0#8 ≠ 0#8 →
                        ∃ u, j.toNat + 1 ≤ u ∧ u < opp_n.toNat ∧
                          let w := scr0[opp_off.toNat + u]?.getD 0#32;
                          (w &&& 0x80000000#32) ≠ 0#32 ∧ z = (w &&& 0x7FFFFFFF#32).toNat) ∧
                      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                        array (t := i8) h.lit_mark lm' ⋆
                        array (t := i32) h.scratch_buf scr' ⋆ R) mj)
                    ?_ ?_
                  · rintro _ ⟨⟩ mj hmj
                    rw [Blocks.get_here]
                    simp only [wp_jump]
                    exact hJ4 () mj hmj
                  · intro _ _hJ4_in
                    sym =>
                      fsteps_nogrp
                      · ftactic => (
                          refine ⟨_, scr4, ?_, hf4, ?_, by simp only [sep_assoc]; assumption⟩
                          · subst_vars; simp [hlm4]
                          · subst_vars
                            refine lm_clear_step (by dsimp only [wj] at hot_lt; omega)
                              (fun y hy hnz => ?_)
                            obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hmk4 y hy hnz
                            rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                            · left; rw [hyeq, ← hwj_orig]
                            · right; exact ⟨u, by omega, hu2, hwu, hyeq⟩)
                      · ftactic => (
                          have hlm_ot0 :
                              (lm4[(wj &&& 0x7FFFFFFF#32).toNat]?.getD 0#8) = 0#8 := by
                            have hraw :
                                (lm4[(wj &&& 0x7FFFFFFF#32).toNat]'(by omega)).setWidth 32 =
                                  (0#8).setWidth 32 := by
                              assumption
                            have h8 : lm4[(wj &&& 0x7FFFFFFF#32).toNat]'(by omega) = 0#8 := by
                              have := congrArg (BitVec.truncate 8) hraw; simpa using this
                            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact h8
                          refine ⟨lm4, _, hlm4, ?_, ?_, by simp only [sep_assoc]; assumption⟩
                          · subst_vars; exact scrFrame_set_trans hf4 (by omega) (by omega)
                          · intro y hy hnz
                            obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hmk4 y hy hnz
                            rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                            · rw [← hwj_orig] at hyeq
                              have : lm4[y]?.getD 0#8 = 0#8 := by rw [hyeq]; exact hlm_ot0
                              exact absurd this hnz
                            · exact ⟨u, by omega, hu2, hwu, hyeq⟩))
              · ftactic => (
                  have hwj_nb : (wj &&& 0x80000000#32) = 0#32 := by assumption
                  refine ⟨lm4, scr4, hlm4, hf4, fun y hy hnz => ?_, hm4⟩
                  obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hmk4 y hy hnz
                  rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                  · rw [← hwj_orig] at hwu; exact absurd hwj_nb hwu
                  · exact ⟨u, by omega, hu2, hwu, hyeq⟩))
      · ftactic => (
          have hj_eq : j.toNat = opp_n.toNat := by
            have hge : ¬ j.toNat < opp_n.toNat := by assumption
            omega
          have hclr4 : LitMarkClear lm4 := fun x hx =>
            Classical.byContradiction fun hnz => by
              obtain ⟨u, hu1, hu2, _⟩ := hmk4 x hx hnz; omega
          have hfi_m := m7_mask_idx_lo lit_mask found_i hlm_bd hfi_lt
          unfold m7AndTailExpr
          sym =>
            fsteps_nogrp
            ftactic => (
              rcases hQw with hF | hQ
              · exact hF.elim
              refine hQ true lm4 _ _ hlm4 hclr4 ?_ (by simp only [sep_assoc]; assumption)
              subst_vars
              exact scrFrame_set_trans
                (scrFrame_set_trans
                  (scrFrame_set_trans hf4 (by omega) (by omega))
                  (by omega) (by omega))
                (by omega) (by omega)))
  · intro L4 hL4
    simp only [wp_jump]
    exact hL4 opp_n.toNat (0#32, ()) m3
      ⟨lm3, scr0, hlm3, scrFrame_refl scr0 _ _, Nat.zero_le _, by simp, fun x hx hnz => by
        obtain ⟨u, hu, hw⟩ := hmk3 x hx hnz; exact ⟨u, Nat.zero_le _, hu, hw⟩, hm3⟩

private theorem m7_and_cand_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals lm0 : List (BitVec 8)) (scr0 : List (BitVec 32))
    (nv : Nat) (R : Mem 64 → Prop)
    (opp_off opp_n lit_mask opp_mask found_i wf fsz lit : BitVec 32)
    (lm1 : List (BitVec 8)) (m1 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hvals : 2 * nv ≤ vals.length) (hlm0 : 2 * nv ≤ lm0.length) (hscr0 : 1058 ≤ scr0.length)
    (hoo : opp_off.toNat + opp_n.toNat ≤ 1024) (hon : opp_n.toNat ≤ 512)
    (hlm_bd : lit_mask.toNat = 1024 ∨ lit_mask.toNat = 1040)
    (hom_bd : opp_mask.toNat = 1024 ∨ opp_mask.toNat = 1040)
    (hfi_lt : found_i.toNat < 512)
    (hcl_wf : GateClauseOk ar nv wf.toNat)
    (hfsz_eq : fsz.toNat = (ar[wf.toNat + 2]?.getD 0#32).toNat)
    (hn_ok : ∀ j < opp_n.toNat, GateEntryOk ar nv (scr0[opp_off.toNat + j]?.getD 0#32))
    (hlm1 : lm1.length = lm0.length)
    (hmk1 : ∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ u < opp_n.toNat, let w := scr0[opp_off.toNat + u]?.getD 0#32;
        (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat)
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm1 ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R) m1)
    (hQ : ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm0.length → LitMarkClear lm' → ScrFrame scr0 scr' 1024 1058 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (m7AndCandExpr h.arena h.scratch_buf h.lit_mark h.values opp_off opp_n lit_mask
      opp_mask found_i wf fsz lit) m1 := by
  unfold m7AndCandExpr
  refine wp_loop_group (ts := [i32])
    (fun rem3 (k, ()) m3 => ∃ lm3 : List (BitVec 8),
      lm3.length = lm0.length ∧ k.toNat ≤ fsz.toNat ∧ rem3 = fsz.toNat - k.toNat ∧
      (∀ x < lm3.length, lm3[x]?.getD 0#8 ≠ 0#8 →
        ∃ u < opp_n.toNat, let w := scr0[opp_off.toNat + u]?.getD 0#32;
          (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm3 ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R) m3)
    ?_ ?_
  · rintro L3 rem3 ⟨k, ⟨⟩⟩ m3 hL3 ⟨lm3, hlm3, hk_le, rfl, hmk3, hm3⟩
    sym =>
      fsteps_nogrp
      · ftactic => (
          have hk_lt : k.toNat < fsz.toNat := by assumption
          have ⟨hk_ar, hlf_lt⟩ := gateClauseOk_lit_lt hcl_wf (i := k) (by omega)
          have hk_idx :
              ((wf.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4 =
                wf.toNat + 3 + k.toNat := by grind
          have hk_ar' :
              ((wf.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4 < ar.length := by
            rw [hk_idx]; exact hk_ar
          have hlf_lt' :
              (ar[((wf.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4]'hk_ar').toNat <
                2 * nv := by
            rw [getElem_congr hk_idx hk_ar' hk_ar]; exact hlf_lt
          have hlf_xor_lt :
              ((ar[((wf.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4]'hk_ar') ^^^
                1#32).toNat < 2 * nv := xor1_lt _ hlf_lt'
          have hk1 : (k + 1#32).toNat = k.toNat + 1 := by grind
          sym =>
            fsteps_nogrp
            ftactic => (
              refine wp_join_group (ts := [])
                (fun _ mj => ∃ lm' : List (BitVec 8),
                  lm'.length = lm0.length ∧
                  (∀ z < lm'.length, lm'[z]?.getD 0#8 ≠ 0#8 →
                    ∃ u < opp_n.toNat, let w := scr0[opp_off.toNat + u]?.getD 0#32;
                      (w &&& 0x80000000#32) ≠ 0#32 ∧ z = (w &&& 0x7FFFFFFF#32).toNat) ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                    array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R) mj)
                ?_ ?_
              · rintro _ ⟨⟩ mj ⟨lm', hlm', hmk', hmj⟩
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps
                  ftactic => (
                    exact hL3 (fsz.toNat - (k + 1#32).toNat) (k + 1#32, ()) mj (by omega)
                      ⟨lm', hlm', by omega, rfl, hmk', hmj⟩)
              · intro _ hJ3
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      refine ⟨_, ?_, ?_, by simp only [sep_assoc]; assumption⟩
                      · subst_vars; simp [hlm3]
                      · subst_vars
                        refine lm_clear_step (by omega) (fun y hy hnz => Or.inr (hmk3 y hy hnz)))
                  · ftactic => exact ⟨lm3, hlm3, hmk3, hm3⟩
                  · ftactic => exact ⟨lm3, hlm3, hmk3, hm3⟩))
      · ftactic => (
          exact m7_and_mark_opp_wp Γ hp h ar vals lm0 scr0 nv R opp_off opp_n lit_mask opp_mask
            found_i lm3 m3 Q X hlm0 hscr0 hoo hon hfi_lt hlm_bd hom_bd hn_ok hlm3 hmk3 hm3 hQ)
  · intro L3 hL3
    simp only [wp_jump]
    exact hL3 fsz.toNat (0#32, ()) m1 ⟨lm1, hlm1, Nat.zero_le _, by simp, hmk1, hm1⟩

public theorem kissat_find_and_gate_fallback_wp (Γ : Env) :
    ∀ a m Q X, findAndGateFallbackSpec a m Q X →
      Func.wp Γ kissat_find_and_gate_fallback_body a m Q X := by
  intro (hp, lit, lit_n, opp_n, ()) m0 Q X
    ⟨h, ar, vals, lm, scr, nv, R, hvals, hlm, hlm_clr, hscr, hln, hon, hp_ok, hn_ok, hm0, hQ⟩
  have hcases := m7_and_pol_cases lit
  have hlo : ((lit &&& 1#32) <<< 9).toNat + lit_n.toNat ≤ 1024 := by
    rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hoo : (512#32 - ((lit &&& 1#32) <<< 9)).toNat + opp_n.toNat ≤ 1024 := by
    rcases hcases with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
  have hlm_bd : (1024#32 + ((lit &&& 1#32) <<< 4)).toNat = 1024 ∨
      (1024#32 + ((lit &&& 1#32) <<< 4)).toNat = 1040 := by
    rcases hcases with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ <;> omega
  have hom_bd : (2064#32 - (1024#32 + ((lit &&& 1#32) <<< 4))).toNat = 1024 ∨
      (2064#32 - (1024#32 + ((lit &&& 1#32) <<< 4))).toNat = 1040 := by
    rcases hcases with ⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩ <;> omega
  clear hcases
  unfold Func.wp kissat_find_and_gate_fallback_body
  sym =>
    fsteps_nogrp
    ftactic => (
      generalize (2064#32 - (1024#32 + ((lit &&& 1#32) <<< 4))) = opp_mask at *
      generalize (1024#32 + ((lit &&& 1#32) <<< 4)) = lit_mask at *
      generalize (512#32 - ((lit &&& 1#32) <<< 9)) = opp_off at *
      generalize ((lit &&& 1#32) <<< 9) = lit_off at *
      refine wp_loop_group (ts := [i32, i32])
        (fun rem1 (bin_cnt, j, ()) m1 => ∃ lm1 : List (BitVec 8),
          lm1.length = lm.length ∧ j.toNat ≤ opp_n.toNat ∧ rem1 = opp_n.toNat - j.toNat ∧
          (∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
            ∃ u < j.toNat, let w := scr[opp_off.toNat + u]?.getD 0#32;
              (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
            array (t := i8) h.lit_mark lm1 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m1)
        ?_ ?_
      · rintro L1 rem1 ⟨bin_cnt, j, ⟨⟩⟩ m1 hL1 ⟨lm1, hlm1, hj_le, rfl, hmk1, hm1⟩
        sym =>
          fsteps_nogrp
          · ftactic => (
              have hj_lt : j.toNat < opp_n.toNat := by assumption
              have hj1 : (j + 1#32).toNat = j.toNat + 1 := by grind
              have hoj_eq : (opp_off + j).toNat = opp_off.toNat + j.toNat := by grind
              have hoj_sc : (opp_off + j).toNat < scr.length := by omega
              let wo := scr[(opp_off + j).toNat]'hoj_sc
              have hwo_get : scr[opp_off.toNat + j.toNat]?.getD 0#32 = wo := by
                rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                exact getElem_congr hoj_eq.symm _ _
              refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
                (fun x => (x.1, ()))
                (fun ⟨_, lm_n⟩ mj => lm_n.length = lm.length ∧
                  (∀ z < lm_n.length, lm_n[z]?.getD 0#8 ≠ 0#8 →
                    ∃ u < j.toNat + 1, let w := scr[opp_off.toNat + u]?.getD 0#32;
                      (w &&& 0x80000000#32) ≠ 0#32 ∧ z = (w &&& 0x7FFFFFFF#32).toNat) ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                    array (t := i8) h.lit_mark lm_n ⋆ array (t := i32) h.scratch_buf scr ⋆ R) mj)
                ?_ ?_
              · rintro _ ⟨bc', lm'⟩ mj ⟨hlm', hmk', hmj⟩
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps
                  ftactic => (
                    exact hL1 (opp_n.toNat - (j + 1#32).toNat) (bc', j + 1#32, ()) mj (by omega)
                      ⟨lm', hlm', by omega, rfl, fun z hz hnz => by
                        obtain ⟨u, hu, hw⟩ := hmk' z hz hnz; exact ⟨u, by omega, hw⟩, hmj⟩)
              · intro _ hJ1
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      have hwo_bin : (wo &&& 0x80000000#32) ≠ 0#32 := by assumption
                      have hot_lt : (wo &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                        have h1 := hn_ok j.toNat hj_lt; rw [hwo_get] at h1
                        exact gateEntryOk_bin h1 hwo_bin
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
                            (fun x => (x.1, ()))
                            (fun ⟨_, lm_n⟩ mj => lm_n.length = lm.length ∧
                              (∀ z < lm_n.length, lm_n[z]?.getD 0#8 ≠ 0#8 →
                                ∃ u < j.toNat + 1, let w := scr[opp_off.toNat + u]?.getD 0#32;
                                  (w &&& 0x80000000#32) ≠ 0#32 ∧
                                  z = (w &&& 0x7FFFFFFF#32).toNat) ∧
                              (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                                array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm_n ⋆
                                array (t := i32) h.scratch_buf scr ⋆ R) mj)
                            ?_ ?_
                          · rintro _ ⟨bc', lm'⟩ mj hst
                            rw [Blocks.get_here]; dsimp only
                            simp only [wp_jump]
                            exact hJ1 (bc', lm') mj hst
                          · intro _ hJ1i
                            sym =>
                              fsteps_nogrp
                              · ftactic => (
                                  refine hJ1i (bin_cnt + 1#32, _) _
                                    ⟨?_, ?_, by simp only [sep_assoc]; assumption⟩
                                  · subst_vars; simp [hlm1]
                                  · subst_vars
                                    refine lm_set_at
                                      (fun z hz hnz => by
                                        obtain ⟨u, hu, hw⟩ := hmk1 z hz hnz
                                        exact ⟨u, by omega, hw⟩)
                                      ⟨j.toNat, by omega, by
                                        rw [hwo_get]; exact ⟨hwo_bin, rfl⟩⟩)
                              · ftactic => (
                                  exact hJ1i (bin_cnt, lm1) m1
                                    ⟨hlm1, fun z hz hnz => by
                                      obtain ⟨u, hu, hw⟩ := hmk1 z hz hnz
                                      exact ⟨u, by omega, hw⟩, hm1⟩)
                              · ftactic => (
                                  exact hJ1i (bin_cnt, lm1) m1
                                    ⟨hlm1, fun z hz hnz => by
                                      obtain ⟨u, hu, hw⟩ := hmk1 z hz hnz
                                      exact ⟨u, by omega, hw⟩, hm1⟩)))
                  · ftactic => (
                      exact hJ1 (bin_cnt, lm1) m1 ⟨hlm1, fun z hz hnz => by
                        obtain ⟨u, hu, hw⟩ := hmk1 z hz hnz; exact ⟨u, by omega, hw⟩, hm1⟩))
          · ftactic => (
              have hj_eq : j.toNat = opp_n.toNat := by
                have hge : ¬ j.toNat < opp_n.toNat := by assumption
                omega
              have hmk1' : ∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
                  ∃ u < opp_n.toNat, let w := scr[opp_off.toNat + u]?.getD 0#32;
                    (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat := by
                intro x hx hnz; obtain ⟨u, hu, hw⟩ := hmk1 x hx hnz; exact ⟨u, by omega, hw⟩
              refine m7_and_clear_opp_wp Γ hp h ar vals lm scr nv R opp_off opp_n lm1 m1 Q X _
                hlm hscr hlm1 hoo hon hn_ok hmk1' hm1 ?_
              intro lm2 m2 hlm2 hclr2 hm2
              simp only [wp_ret]
              exact hQ false lm2 scr m2 hlm2 hclr2 (scrFrame_refl scr _ _) hm2)
          · ftactic => (
              have hj_eq : j.toNat = opp_n.toNat := by
                have hge : ¬ j.toNat < opp_n.toNat := by assumption
                omega
              have hmk1' : ∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
                  ∃ u < opp_n.toNat, let w := scr[opp_off.toNat + u]?.getD 0#32;
                    (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat := by
                intro x hx hnz; obtain ⟨u, hu, hw⟩ := hmk1 x hx hnz; exact ⟨u, by omega, hw⟩
              refine wp_loop_break_group (brkTs := [i32, i32]) (lpTs := [i32])
                (fun (found_i, _, ()) mb => mb = m1 ∧
                  (found_i = 0xFFFFFFFF#32 ∨ (found_i.toNat < lit_n.toNat ∧
                    let wf := scr[lit_off.toNat + found_i.toNat]?.getD 0#32;
                    (wf &&& 0x80000000#32) = 0#32)))
                (fun rem_i (i, ()) mi => mi = m1 ∧ i.toNat ≤ lit_n.toNat ∧
                  rem_i = lit_n.toNat - i.toNat)
                ?_ ?_ ?_
              · rintro _ ⟨found_i, _, ⟨⟩⟩ mb ⟨rfl, hfound⟩
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      refine m7_and_clear_opp_wp Γ hp h ar vals lm scr nv R opp_off opp_n lm1 mb Q X
                        _ hlm hscr hlm1 hoo hon hn_ok hmk1' hm1 ?_
                      intro lm2 m2 hlm2 hclr2 hm2
                      simp only [wp_ret]
                      exact hQ false lm2 scr m2 hlm2 hclr2 (scrFrame_refl scr _ _) hm2)
                  · ftactic => (
                      have hfi_ne : found_i ≠ 0xFFFFFFFF#32 := by assumption
                      obtain ⟨hfi_lt, hw_bin0⟩ := hfound.resolve_left hfi_ne
                      have hfi_eq : (lit_off + found_i).toNat = lit_off.toNat + found_i.toNat := by
                        grind
                      have hfi_sc : (lit_off + found_i).toNat < scr.length := by omega
                      let wf := scr[(lit_off + found_i).toNat]'hfi_sc
                      have hwf_get : scr[lit_off.toNat + found_i.toNat]?.getD 0#32 = wf := by
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                        exact getElem_congr hfi_eq.symm _ _
                      have hcl_wf : GateClauseOk ar nv wf.toNat := by
                        have h1 := hp_ok found_i.toNat hfi_lt
                        dsimp only at hw_bin0; rw [hwf_get] at h1 hw_bin0
                        exact gateEntryOk_clause h1 hw_bin0
                      have ⟨hwf2_lt, hfsz_eq⟩ := gateClauseOk_sz_lt hcl_wf
                      have hwf2_mul4 :
                          ((wf.setWidth 64 + 2#64) * 4#64).toNat / 4 = wf.toNat + 2 := by grind
                      have hwf2_ar : ((wf.setWidth 64 + 2#64) * 4#64).toNat / 4 < ar.length := by
                        rw [hwf2_mul4]; exact hwf2_lt
                      let fsz := ar[((wf.setWidth 64 + 2#64) * 4#64).toNat / 4]'hwf2_ar
                      have hfsz_eq' : fsz.toNat = (ar[wf.toNat + 2]?.getD 0#32).toNat := by
                        dsimp only [fsz]
                        rw [getElem_congr hwf2_mul4 hwf2_ar hwf2_lt]; exact hfsz_eq
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          exact m7_and_cand_wp Γ hp h ar vals lm scr nv R opp_off opp_n lit_mask
                            opp_mask found_i wf fsz lit lm1 mb Q X hvals
                            hlm hscr hoo hon hlm_bd hom_bd (by omega) hcl_wf hfsz_eq'
                            hn_ok hlm1 hmk1' hm1 hQ))
              · rintro Bi Li rem_i ⟨i, ⟨⟩⟩ mi hBi hLi ⟨rfl, hi_le, rfl⟩
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      have hi_lt : i.toNat < lit_n.toNat := by assumption
                      have hi1 : (i + 1#32).toNat = i.toNat + 1 := by grind
                      have hli_eq : (lit_off + i).toNat = lit_off.toNat + i.toNat := by grind
                      have hli_sc : (lit_off + i).toNat < scr.length := by omega
                      let wi := scr[(lit_off + i).toNat]'hli_sc
                      have hwi_get : scr[lit_off.toNat + i.toNat]?.getD 0#32 = wi := by
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                        exact getElem_congr hli_eq.symm _ _
                      refine wp_join_group (ts := [i32]) (fun _ mi' => mi' = mi) ?_ ?_
                      · rintro _ _ mi' rfl
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps
                          ftactic => (
                            exact hLi (lit_n.toNat - (i + 1#32).toNat) (i + 1#32, ()) mi'
                              (by omega) ⟨rfl, by omega, rfl⟩)
                      · intro _ hJi
                        sym =>
                          fsteps_nogrp
                          · ftactic => (
                              have hwi_nb : (wi &&& 0x80000000#32) = 0#32 := by assumption
                              have hcl_wi : GateClauseOk ar nv wi.toNat := by
                                have h1 := hp_ok i.toNat hi_lt; rw [hwi_get] at h1
                                exact gateEntryOk_clause h1 hwi_nb
                              have ⟨hwi2_lt, hsz_eq⟩ := gateClauseOk_sz_lt hcl_wi
                              have hwi2_nat :
                                  (wi.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                    wi.toNat + 2 := by have := wi.isLt; omega
                              let sz := ar[wi.toNat + 2]'hwi2_lt
                              have hsz_nat : sz.toNat = (ar[wi.toNat + 2]?.getD 0#32).toNat :=
                                hsz_eq
                              sym =>
                                fsteps_nogrp
                                ftactic => (
                                  refine wp_loop_break_group (brkTs := [.bool, i32])
                                    (lpTs := [i32]) (fun _ mb => mb = mi)
                                    (fun rem_k (k, ()) mk => mk = mi ∧ k.toNat ≤ sz.toNat ∧
                                      rem_k = sz.toNat - k.toNat)
                                    ?_ ?_ ?_
                                  · rintro _ ⟨ok_b, _, ⟨⟩⟩ _ rfl
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fsteps
                                      · ftactic => (
                                          exact ⟨rfl, Or.inr ⟨hi_lt, by
                                            rw [hwi_get]; exact hwi_nb⟩⟩)
                                      · ftactic => exact rfl
                                  · rintro Bk Lk rem_k ⟨k, ⟨⟩⟩ mk0 hBk hLk ⟨hmk, hk_le, rfl⟩
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => (
                                          have hk_lt : k.toNat < sz.toNat := by
                                            have hc' : k.toNat <
                                                ar[(wi.toNat + 2) % 2 ^ 64 *
                                                  (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat := by assumption
                                            simpa only [sz, hwi2_nat] using hc'
                                          have ⟨hwk_lt, hl_lt⟩ :=
                                            gateClauseOk_lit_lt hcl_wi (i := k) (by omega)
                                          have hwk_idx :
                                              ((wi.setWidth 64 + 3#64 + k.setWidth 64) *
                                                4#64).toNat / 4 = wi.toNat + 3 + k.toNat := by
                                            grind
                                          have hwk_ar :
                                              ((wi.setWidth 64 + 3#64 + k.setWidth 64) *
                                                4#64).toNat / 4 < ar.length := by
                                            rw [hwk_idx]; exact hwk_lt
                                          have hl_v :
                                              (ar[((wi.setWidth 64 + 3#64 + k.setWidth 64) *
                                                4#64).toNat / 4]'hwk_ar).toNat < vals.length := by
                                            rw [getElem_congr hwk_idx hwk_ar hwk_lt]; omega
                                          have hl_v64 :
                                              ((ar[((wi.setWidth 64 + 3#64 + k.setWidth 64) *
                                                4#64).toNat / 4]'hwk_ar).setWidth 64).toNat <
                                                vals.length := by
                                            rw [zext32_toNat]; exact hl_v
                                          have hln_lm :
                                              ((ar[((wi.setWidth 64 + 3#64 + k.setWidth 64) *
                                                4#64).toNat / 4]'hwk_ar) ^^^ 1#32).toNat <
                                                lm1.length := by
                                            have h1 : (ar[((wi.setWidth 64 + 3#64 +
                                                k.setWidth 64) * 4#64).toNat / 4]'hwk_ar).toNat <
                                                2 * nv := by
                                              rw [getElem_congr hwk_idx hwk_ar hwk_lt]; exact hl_lt
                                            have := xor1_lt _ h1; omega
                                          have hln_lm64 :
                                              (((ar[((wi.setWidth 64 + 3#64 + k.setWidth 64) *
                                                4#64).toNat / 4]'hwk_ar) ^^^
                                                1#32).setWidth 64).toNat < lm1.length := by
                                            rw [zext32_toNat]; exact hln_lm
                                          dsimp only [wi] at hwk_lt hl_lt hwk_idx hwk_ar hl_v
                                          dsimp only [wi] at hl_v64 hln_lm hln_lm64
                                          have hk1 : (k + 1#32).toNat = k.toNat + 1 := by grind
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => (
                                              refine wp_join_group (ts := [.bool])
                                                (fun _ mk' => mk' = mk0) ?_ ?_
                                              · rintro _ ⟨_, ⟨⟩⟩ mk1 hmk1
                                                rw [Blocks.get_here]; dsimp only
                                                sym =>
                                                  fsteps
                                                  ftactic => (
                                                    exact hLk (sz.toNat - (k + 1#32).toNat)
                                                      (k + 1#32, ()) mk1 (by omega)
                                                      ⟨hmk1.trans hmk, by omega, rfl⟩)
                                              · intro _ hJk
                                                subst hmk
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => exact rfl
                                                  · ftactic => exact rfl
                                                  · ftactic => exact rfl
                                                  · ftactic => exact rfl
                                                  · ftactic => exact rfl))
                                      · ftactic => exact hmk
                                  · intro _ Lk _ hLk
                                    simp only [wp_jump]
                                    exact hLk sz.toNat (0#32, ()) mi
                                      ⟨rfl, Nat.zero_le _, by simp⟩))
                          · ftactic => exact rfl)
                  · ftactic => exact ⟨rfl, Or.inl rfl⟩
              · intro _ Li _ hLi
                simp only [wp_jump]
                exact hLi lit_n.toNat (0#32, ()) m1 ⟨rfl, Nat.zero_le _, by simp⟩)
      · intro L1 hL1
        simp only [wp_jump]
        exact hL1 opp_n.toNat (0#32, 0#32, ()) m0
          ⟨lm, rfl, Nat.zero_le _, by simp, fun x hx hnz => absurd (hlm_clr x hx) hnz, hm0⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Gates
