/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastLoad
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Mode 0 WP Proofs: `lia_ceildiv_fast` & `lia_dvdtight_fast` (`GrindCheckers.Cutsat.ProofsFastDiv`)

Complete FrameCalc WP soundness proofs (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for Mode 0 (`i64`/`i128`) division and divisibility-tightening rules:
- `lia_ceildiv_fast_wp` (`OP_CEIL_DIV`: Chvátal-Gomory ceiling division `LE`, exact `EQ`, `DVD`)
- `lia_dvdtight_fast_wp` (`OP_DVD_TIGHT`: `dvd_le_tight_mod` constant tightening)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Pure Signed-Division & `lia_ceildiv_fast_wp` -/

private theorem bv64_sdiv_exact_toInt (a d : BitVec 64)
    (haNe : a ≠ 0x8000000000000000#64)
    (hrem : ((if (a >>> 63#64) ≠ 0#64 then 0#64 - a else a).toNat % d.toNat) = 0) :
    let aneg := a >>> 63#64
    let amag := if aneg ≠ 0#64 then 0#64 - a else a
    let q := amag / d
    let res := if aneg ≠ 0#64 then 0#64 - q else q
    a.toInt = Int.ofNat d.toNat * res.toInt := by
  dsimp only
  have ⟨hneg, hmagLt, haInt⟩ := bv64_signed_mag a haNe
  let amag := if (a >>> 63#64) ≠ 0#64 then 0#64 - a else a
  have hqVal : (amag / d).toNat = amag.toNat / d.toNat := BitVec.toNat_udiv
  have hqLt : (amag / d).toNat < 2 ^ 63 := by
    rw [hqVal]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self amag.toNat d.toNat) hmagLt
  have hdm : d.toNat * (amag.toNat / d.toNat) = amag.toNat := by
    have h1 := Nat.div_add_mod amag.toNat d.toNat
    have h2 : amag.toNat % d.toNat = 0 := hrem
    omega
  rw [haInt]
  rcases hneg with h0 | h1
  · have h1' : (if (0#64 : BitVec 64) ≠ 0#64 then 0#64 - a else a) = amag := by
      simp only [amag, h0]
    simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
    have hqInt : (amag / d).toInt = Int.ofNat (amag / d).toNat :=
      bv64_toInt_of_lt_pow63 (amag / d) hqLt
    rw [show a = amag by simpa only [ne_eq, not_true_eq_false, ↓reduceIte] using h1', hqInt, hqVal]
    change (amag.toNat : Int) = (d.toNat : Int) * ((amag.toNat / d.toNat : Nat) : Int)
    rw [← Int.natCast_mul, hdm]
  · have hne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    have h1' : 0#64 - a = amag := by
      dsimp only [amag]; simp [h1, hne0]
    have hqInt : (0#64 - amag / d).toInt = -Int.ofNat (amag / d).toNat :=
      bv64_neg_mag_toInt (amag / d) hqLt
    simp only [h1, ne_eq, hne0, not_false_eq_true, ↓reduceIte]
    rw [h1', hqInt, hqVal]
    change -(amag.toNat : Int) = (d.toNat : Int) * -((amag.toNat / d.toNat : Nat) : Int)
    rw [Int.mul_neg, ← Int.natCast_mul, hdm]

private theorem lia_ceildiv_fast_coeff_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts : BitVec 64} {fsV : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {nVars stride srcId nFacts : Nat} {sbaseBv dbaseBv d v : BitVec 64} {Jv : Cont [i64]}
    (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hdPos : 0 < d.toNat)
    (hsbaseEq : sbaseBv.toNat = srcId * stride)
    (hdbaseEq : dbaseBv.toNat = nFacts * stride)
    (hsbaseBnd : srcId * stride + stride ≤ fsV.length)
    (hdbaseBnd : nFacts * stride + stride ≤ fsV.length)
    (hvLt : v.toNat < nVars)
    (hmV : (array64 facts fsV ⋆ R) mV)
    (hFail : Q (0#64, ()) mV)
    (hNext : ∀ (qVal : BitVec 64) (m' : Mem 64),
      (array64 facts (fsV.set (nFacts * stride + 3 + v.toNat) qVal) ⋆ R) m' →
      (fsV.getD (srcId * stride + 3 + v.toNat) 0#64).toInt = Int.ofNat d.toNat * qVal.toInt →
      Jv (v + 1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var sbaseBv, Arg.imm 3, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p1.fst, Arg.var v, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var p2.fst, Arg.imm 8, ()) } fun p3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var facts, Arg.var p3.fst, ()) } fun p4 =>
      Expr.load i64 (Arg.var p4.fst) fun ldA =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
        (Arg.var ldA, Arg.imm (t := i64) 0x8000000000000000#64, ()) } fun pMin =>
      Expr.jnz (Arg.var pMin.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args :=
        (Arg.var ldA, Arg.imm 63, ()) } fun pNeg =>
      Expr.group (sig := [[i64]])
        (fun _ =>
          Blocks.cons
            (fun pMag =>
              Expr.let_ { sig := [i64, i64], code := OpCode.urem 64, args :=
                (Arg.var pMag.fst, Arg.var d, ()) } fun pRem =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                (Arg.var pRem.fst, Arg.imm 0, ()) } fun pRemNe =>
              Expr.jnz (Arg.var pRemNe.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64, args :=
                (Arg.var pMag.fst, Arg.var d, ()) } fun pQ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var dbaseBv, Arg.imm 3, ()) } fun pd1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var pd1.fst, Arg.var v, ()) } fun pd2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.var pd2.fst, Arg.imm 8, ()) } fun pd3 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var facts, Arg.var pd3.fst, ()) } fun pd4 =>
              Expr.group (sig := [[i64]])
                (fun _ =>
                  Blocks.cons
                    (fun pOut =>
                      Expr.store (t := i64) (Arg.var pOut.fst) (Arg.var pd4.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var v, Arg.imm 1, ()) } fun pv1 =>
                      Expr.jump Jv (Arg.var pv1.fst, ())))
                    Blocks.nil)
                fun Jout =>
                  Expr.let_ { sig := [i64, i64], code :=
                    OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                      (Arg.var pNeg.fst, Arg.imm 0, ()) } fun pNn =>
                  Expr.jnz (Arg.var pNn.fst)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
                      (Arg.imm 0, Arg.var pQ.fst, ()) } fun pNq =>
                    Expr.jump Jout.fst (Arg.var pNq.fst, ()))
                    (Expr.jump Jout.fst (Arg.var pQ.fst, ()))))
            Blocks.nil)
        fun Jm =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
            (Arg.var pNeg.fst, Arg.imm 0, ()) } fun pNn =>
          Expr.jnz (Arg.var pNn.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
              (Arg.imm 0, Arg.var ldA, ()) } fun pNa =>
            Expr.jump Jm.fst (Arg.var pNa.fst, ()))
            (Expr.jump Jm.fst (Arg.var ldA, ())))) mV := by
  have hfsMax : fsV.length ≤ 2 ^ 61 := array64_length_le_pow61 hmV
  have hsIdx : ((sbaseBv + 3#64 + v) * 8#64).toNat / 8 = srcId * stride + 3 + v.toNat := by bv_omega
  have hdIdx : ((dbaseBv + 3#64 + v) * 8#64).toNat / 8 = nFacts * stride + 3 + v.toNat := by
    bv_omega
  have hsRaw : (sbaseBv.toNat + 3 + v.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
      srcId * stride + 3 + v.toNat := by bv_omega
  sym =>
    fsteps_nogrp
    · tactic =>
        let a := fsV[srcId * stride + 3 + v.toNat]'(by omega)
        have haMatch : fsV[((sbaseBv + 3#64 + v) * 8#64).toNat / 8]'(by rw [hsIdx]; omega) = a := by
          simp only [hsIdx]; rfl
        have haNe : a ≠ 0x8000000000000000#64 := by
          have h : fsV[(sbaseBv.toNat + 3 + v.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
            rw [hsRaw]; omega) ≠
              0x8000000000000000#64 := by assumption
          simp only [hsRaw] at h; exact h
        simp only [haMatch]
        refine wp_join_tup _ _ (fun ⟨am, ()⟩ m1 => mV = m1 ∧
          am = if (a >>> 63#64) ≠ 0#64 then 0#64 - a else a) ?_ ?_
        · rintro ⟨am, ⟨⟩⟩ m1 ⟨hm1, ham⟩
          rcases hm1 with rfl
          sym =>
            fsteps_nogrp
            · tactic =>
                have hrem0 : am % d = 0#64 := by assumption
                have hremNat : (if (a >>> 63#64) ≠ 0#64 then 0#64 - a else a).toNat % d.toNat = 0 :=
                  by
                  rw [← ham]
                  have := congrArg BitVec.toNat hrem0
                  simpa [BitVec.toNat_umod] using this
                refine wp_join_tup _ _ (fun ⟨ov, ()⟩ m2 => mV = m2 ∧
                  ov = if (a >>> 63#64) ≠ 0#64 then 0#64 - am / d else am / d) ?_ ?_
                · rintro ⟨ov, ⟨⟩⟩ m2 ⟨hm2, hov⟩
                  rcases hm2 with rfl
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        rename_i m' pk pkEq hpk hm'
                        have hpkEq : pk = fsV.set (nFacts * stride + 3 + v.toNat) ov := by
                          rw [pkEq, hdIdx]
                        rw [hpkEq] at hm'
                        refine hNext ov m' hm' ?_
                        have hgetA : fsV.getD (srcId * stride + 3 + v.toNat) 0#64 = a := by
                          simp [a, List.getD_eq_getElem?_getD,
                            show srcId * stride + 3 + v.toNat < fsV.length by omega]
                        rw [hgetA, hov, ham]
                        exact bv64_sdiv_exact_toInt a d haNe hremNat
                · intro Jout hJout
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hne : a >>> 63#64 ≠ 0#64 := by assumption
                        exact hJout (0#64 - am / d, ()) mV ⟨rfl, (ite_eq_left (fun h =>
                          absurd h hne)).symm⟩
                    · tactic =>
                        have heq : a >>> 63#64 = 0#64 := by assumption
                        exact hJout (am / d, ()) mV ⟨rfl, (ite_eq_right (fun h =>
                          absurd heq h)).symm⟩
        · intro Jm hJm
          sym =>
            fsteps_nogrp
            · tactic =>
                have hne : a >>> 63#64 ≠ 0#64 := by assumption
                exact hJm (0#64 - a, ()) mV ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩
            · tactic =>
                have heq : a >>> 63#64 = 0#64 := by assumption
                exact hJm (a, ()) mV ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩

private abbrev eCeilDivFastConstTail (mPtr facts nfBv dbaseBv skind sdiv sc d offNext : BitVec 64) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args :=
    (Arg.var sc, Arg.imm 63, ()) } fun pCneg =>
  Expr.group (sig := [[i64]])
    (fun _ =>
      Blocks.cons
        (fun pCmag =>
          Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64, args :=
            (Arg.var pCmag.fst, Arg.var d, ()) } fun pCq =>
          Expr.let_ { sig := [i64, i64], code := OpCode.urem 64, args :=
            (Arg.var pCmag.fst, Arg.var d, ()) } fun pCr =>
          Expr.group (sig := [[]])
            (fun _ =>
              Blocks.cons
                (fun _ =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                    (Arg.imm 1, Arg.imm 8, ()) } fun pm1a =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                    (Arg.var mPtr, Arg.var pm1a.fst, ()) } fun pm1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                    (Arg.var nfBv, Arg.imm 1, ()) } fun pnf1 =>
                  Expr.store (t := i64) (Arg.var pnf1.fst) (Arg.var pm1.fst)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                    (Arg.imm 6, Arg.imm 8, ()) } fun pm6a =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                    (Arg.var mPtr, Arg.var pm6a.fst, ()) } fun pm6 =>
                  Expr.store (t := i64) (Arg.var offNext) (Arg.var pm6.fst)
                  (Expr.ret (Arg.imm (t := i64) 1, ()))))
                Blocks.nil)
            fun Jend =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                (Arg.var skind, Arg.imm 0, ()) } fun pK0 =>
              Expr.jnz (Arg.var pK0.fst)
                (Expr.group (sig := [[i64]])
                  (fun _ =>
                    Blocks.cons
                      (fun pOc =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var dbaseBv, Arg.imm 8, ()) } fun pd0a =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var facts, Arg.var pd0a.fst, ()) } fun pd0 =>
                        Expr.store (t := i64) (Arg.imm 0) (Arg.var pd0.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var dbaseBv, Arg.imm 1, ()) } fun pd1a =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var pd1a.fst, Arg.imm 8, ()) } fun pd1b =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var facts, Arg.var pd1b.fst, ()) } fun pd1 =>
                        Expr.store (t := i64) (Arg.imm 0) (Arg.var pd1.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var dbaseBv, Arg.imm 2, ()) } fun pd2a =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var pd2a.fst, Arg.imm 8, ()) } fun pd2b =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var facts, Arg.var pd2b.fst, ()) } fun pd2 =>
                        Expr.store (t := i64) (Arg.var pOc.fst) (Arg.var pd2.fst)
                        (Expr.jump Jend.fst ()))))
                      Blocks.nil)
                  fun Joc =>
                    Expr.let_ { sig := [i64, i64], code :=
                      OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                        (Arg.var pCneg.fst, Arg.imm 0, ()) } fun pCn0 =>
                    Expr.jnz (Arg.var pCn0.fst)
                      (Expr.group (sig := [[i64]])
                        (fun _ =>
                          Blocks.cons (fun p => Expr.jump Joc.fst (Arg.var p.fst, ())) Blocks.nil)
                        fun Joc1 =>
                          Expr.let_ { sig := [i64, i64], code :=
                            OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                              (Arg.var pCr.fst, Arg.imm 0, ()) } fun pCrn =>
                          Expr.jnz (Arg.var pCrn.fst)
                            (Expr.let_
                              { sig := [i64, i64],
                                code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                                args := (Arg.var pCq.fst, Arg.imm (t := i64)
                                  0x7fffffffffffffff#64, ()) } fun pCqOvf =>
                            Expr.jnz (Arg.var pCqOvf.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                              (Arg.var pCq.fst, Arg.imm 1, ()) } fun pCq1 =>
                            Expr.jump Joc1.fst (Arg.var pCq1.fst, ())))
                            (Expr.jump Joc1.fst (Arg.var pCq.fst, ())))
                      (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
                        (Arg.imm 0, Arg.var pCq.fst, ()) } fun pNcq =>
                      Expr.jump Joc.fst (Arg.var pNcq.fst, ())))
                (Expr.group (sig := [[]])
                  (fun _ => Blocks.cons (fun _ => Expr.jump Jend.fst ()) Blocks.nil)
                  fun Jend1 =>
                    Expr.let_ { sig := [i64, i64], code :=
                      OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                        (Arg.var skind, Arg.imm 1, ()) } fun pK1 =>
                    Expr.jnz (Arg.var pK1.fst)
                      (Expr.let_
                        { sig := [i64, i64],
                          code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                          args := (Arg.var pCr.fst, Arg.imm 0, ()) } fun pCrn =>
                      Expr.jnz (Arg.var pCrn.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var dbaseBv, Arg.imm 8, ()) } fun pd0a =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var facts, Arg.var pd0a.fst, ()) } fun pd0 =>
                      Expr.store (t := i64) (Arg.imm 1) (Arg.var pd0.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var dbaseBv, Arg.imm 1, ()) } fun pd1a =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var pd1a.fst, Arg.imm 8, ()) } fun pd1b =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var facts, Arg.var pd1b.fst, ()) } fun pd1 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var pd1.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var dbaseBv, Arg.imm 2, ()) } fun pd2a =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var pd2a.fst, Arg.imm 8, ()) } fun pd2b =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var facts, Arg.var pd2b.fst, ()) } fun pd2 =>
                      Expr.group (sig := [[i64]])
                        (fun _ =>
                          Blocks.cons
                            (fun pOc =>
                              Expr.store (t := i64) (Arg.var pOc.fst) (Arg.var pd2.fst)
                              (Expr.jump Jend1.fst ()))
                            Blocks.nil)
                        fun Joc =>
                          Expr.let_ { sig := [i64, i64], code :=
                            OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                              (Arg.var pCneg.fst, Arg.imm 0, ()) } fun pCnn =>
                          Expr.jnz (Arg.var pCnn.fst)
                            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
                              (Arg.imm 0, Arg.var pCq.fst, ()) } fun pNcq =>
                            Expr.jump Joc.fst (Arg.var pNcq.fst, ()))
                            (Expr.jump Joc.fst (Arg.var pCq.fst, ()))))))
                      (Expr.let_
                        { sig := [i64, i64],
                          code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                          args := (Arg.var pCr.fst, Arg.imm 0, ()) } fun pCrn =>
                      Expr.jnz (Arg.var pCrn.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                      (Expr.let_ { sig := [i64, i64], code := OpCode.urem 64, args :=
                        (Arg.var sdiv, Arg.var d, ()) } fun pSdr =>
                      Expr.let_ { sig := [i64, i64], code :=
                        OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                          (Arg.var pSdr.fst, Arg.imm 0, ()) } fun pSdrn =>
                      Expr.jnz (Arg.var pSdrn.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                      (Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64, args :=
                        (Arg.var sdiv, Arg.var d, ()) } fun pNd =>
                      Expr.let_ { sig := [i64, i64], code :=
                        OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                          (Arg.var pNd.fst, Arg.imm 0, ()) } fun pNd0 =>
                      Expr.jnz (Arg.var pNd0.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var dbaseBv, Arg.imm 8, ()) } fun pd0a =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var facts, Arg.var pd0a.fst, ()) } fun pd0 =>
                      Expr.store (t := i64) (Arg.imm 2) (Arg.var pd0.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var dbaseBv, Arg.imm 1, ()) } fun pd1a =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var pd1a.fst, Arg.imm 8, ()) } fun pd1b =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var facts, Arg.var pd1b.fst, ()) } fun pd1 =>
                      Expr.store (t := i64) (Arg.var pNd.fst) (Arg.var pd1.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var dbaseBv, Arg.imm 2, ()) } fun pd2a =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var pd2a.fst, Arg.imm 8, ()) } fun pd2b =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var facts, Arg.var pd2b.fst, ()) } fun pd2 =>
                      Expr.group (sig := [[i64]])
                        (fun _ =>
                          Blocks.cons
                            (fun pOc =>
                              Expr.store (t := i64) (Arg.var pOc.fst) (Arg.var pd2.fst)
                              (Expr.jump Jend1.fst ()))
                            Blocks.nil)
                        fun Joc =>
                          Expr.let_ { sig := [i64, i64], code :=
                            OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
                              (Arg.var pCneg.fst, Arg.imm 0, ()) } fun pCnn =>
                          Expr.jnz (Arg.var pCnn.fst)
                            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
                              (Arg.imm 0, Arg.var pCq.fst, ()) } fun pNcq =>
                            Expr.jump Joc.fst (Arg.var pNcq.fst, ()))
                            (Expr.jump Joc.fst (Arg.var pCq.fst, ()))))))))))
        Blocks.nil)
    fun Jcm =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
        (Arg.var pCneg.fst, Arg.imm 0, ()) } fun pCnn =>
      Expr.jnz (Arg.var pCnn.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
          (Arg.imm 0, Arg.var sc, ()) } fun pNsc =>
        Expr.jump Jcm.fst (Arg.var pNsc.fst, ()))
        (Expr.jump Jcm.fst (Arg.var sc, ()))

private theorem ceildiv_fast_write3 {fsV fs0 : List (BitVec 64)}
    {nVars nFacts stride srcId : Nat} {d kW dW cW : BitVec 64}
    (hstrEq : stride = nVars + 3) (hdstBnd : nFacts * stride + stride ≤ fsV.length)
    (hPres : ∀ idx, idx < nFacts →
      decodeFastFact fsV nVars stride idx = decodeFastFact fs0 nVars stride idx)
    (hCoeffs : ∀ u, u < nVars →
      (fs0.getD (srcId * stride + 3 + u) 0#64).toInt =
        Int.ofNat d.toNat * (fsV.getD (nFacts * stride + 3 + u) 0#64).toInt)
    {fs' : List (BitVec 64)}
    (hEq : fs' = ((fsV.set (nFacts * stride) kW).set (nFacts * stride + 1) dW).set
      (nFacts * stride + 2) cW) :
    fs'.length = fsV.length ∧
    (∀ idx, idx < nFacts →
      decodeFastFact fs' nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
    (decodeFastFact fs' nVars stride nFacts).kind = kW.toNat ∧
    (decodeFastFact fs' nVars stride nFacts).div = Int.ofNat dW.toNat ∧
    (decodeFastFact fs' nVars stride nFacts).const = cW.toInt ∧
    (∀ u, u < nVars →
      (fs0.getD (srcId * stride + 3 + u) 0#64).toInt =
        Int.ofNat d.toNat * (fs'.getD (nFacts * stride + 3 + u) 0#64).toInt) := by
  subst hEq
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx hidx
    have hle : (idx + 1) * stride ≤ nFacts * stride := Nat.mul_le_mul_right stride (by omega)
    rw [decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega)),
      decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega)),
      decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
    exact hPres idx hidx
  · unfold decodeFastFact; dsimp only
    simp [List.getD_eq_getElem?_getD, show nFacts * stride < fsV.length by omega,
      List.getElem_set_ne, List.getElem_set_self]
  · unfold decodeFastFact; dsimp only
    simp [List.getD_eq_getElem?_getD, show nFacts * stride + 1 < fsV.length by omega,
      List.getElem_set_ne, List.getElem_set_self]
  · unfold decodeFastFact; dsimp only
    simp [List.getD_eq_getElem?_getD, show nFacts * stride + 2 < fsV.length by omega,
      List.getElem_set_self]
  · intro u hu
    have hget : (((fsV.set (nFacts * stride) kW).set (nFacts * stride + 1) dW).set
        (nFacts * stride + 2) cW).getD (nFacts * stride + 3 + u) 0#64 =
        fsV.getD (nFacts * stride + 3 + u) 0#64 := by
      simp [List.getD_eq_getElem?_getD, show nFacts * stride + 3 + u < fsV.length by omega,
        List.getElem_set_ne (show nFacts * stride + 2 ≠ nFacts * stride + 3 + u by omega),
        List.getElem_set_ne (show nFacts * stride + 1 ≠ nFacts * stride + 3 + u by omega),
        List.getElem_set_ne (show nFacts * stride ≠ nFacts * stride + 3 + u by omega)]
    rw [hget]; exact hCoeffs u hu

private theorem lia_ceildiv_fast_const_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr facts : BitVec 64} {ms fsV fs0 : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {nVars nFacts maxFacts stride srcId : Nat}
    {nfBv dbaseBv skind sdiv sc d offNext : BitVec 64}
    (hmsLen : ms.length = 8) (hnvLe : nVars ≤ 65536) (hmfLe : maxFacts ≤ 65536)
    (hstrEq : stride = nVars + 3) (hnfLt : nFacts < maxFacts) (hsrcLt : srcId < nFacts)
    (hfsLen : fsV.length = maxFacts * stride)
    (hnfBv : nfBv = ms.getD 1 0#64) (hdbaseEq : dbaseBv.toNat = nFacts * stride)
    (hdPos : 0 < d.toNat) (hskLe : skind.toNat ≤ 2) (hscNe : sc ≠ 0x8000000000000000#64)
    (hsrcKind : (decodeFastFact fs0 nVars stride srcId).kind = skind.toNat)
    (hsrcDiv : (decodeFastFact fs0 nVars stride srcId).div = Int.ofNat sdiv.toNat)
    (hsrcConst : (decodeFastFact fs0 nVars stride srcId).const = sc.toInt)
    (hPres : ∀ idx, idx < nFacts →
      decodeFastFact fsV nVars stride idx = decodeFastFact fs0 nVars stride idx)
    (hCoeffs : ∀ u, u < nVars →
      (fs0.getD (srcId * stride + 3 + u) 0#64).toInt =
        Int.ofNat d.toNat * (fsV.getD (nFacts * stride + 3 + u) 0#64).toInt)
    (hmV : (array64 mPtr ms ⋆ array64 facts fsV ⋆ R) mV)
    (hFail : Q (0#64, ()) mV)
    (hOk : ∀ (ms' fs' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fsV.length →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ R) m' →
      ms' = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offNext →
      (∀ idx, idx < nFacts →
        decodeFastFact fs' nVars stride idx = decodeFastFact fs0 nVars stride idx) →
      (∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs0 nVars stride idx).holds ctx) →
        (decodeFastFact fs' nVars stride nFacts).holds ctx) →
      Q (1#64, ()) m') :
    wp Γ Q X (eCeilDivFastConstTail mPtr facts nfBv dbaseBv skind sdiv sc d offNext) mV := by
  have hdstBnd : nFacts * stride + stride ≤ fsV.length := by
    rw [hfsLen]
    calc nFacts * stride + stride = (nFacts + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
  have hdstLt : nFacts * stride < 2 ^ 60 := by
    have : nFacts * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd0 : (dbaseBv * 8#64).toNat / 8 = nFacts * stride := by bv_omega
  have hd1 : ((dbaseBv + 1#64) * 8#64).toNat / 8 = nFacts * stride + 1 := by bv_omega
  have hd2 : ((dbaseBv + 2#64) * 8#64).toNat / 8 = nFacts * stride + 2 := by bv_omega
  have hWrite3 : ∀ (kW dW cW : BitVec 64) (fs' : List (BitVec 64)),
      fs' = ((fsV.set (nFacts * stride) kW).set (nFacts * stride + 1) dW).set (nFacts * stride +
        2) cW →
      fs'.length = fsV.length ∧
      (∀ idx, idx < nFacts →
        decodeFastFact fs' nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
      (decodeFastFact fs' nVars stride nFacts).kind = kW.toNat ∧
      (decodeFastFact fs' nVars stride nFacts).div = Int.ofNat dW.toNat ∧
      (decodeFastFact fs' nVars stride nFacts).const = cW.toInt ∧
      (∀ u, u < nVars →
        (fs0.getD (srcId * stride + 3 + u) 0#64).toInt =
          Int.ofNat d.toNat * (fs'.getD (nFacts * stride + 3 + u) 0#64).toInt) :=
    fun _ _ _ _ hEq => ceildiv_fast_write3 hstrEq hdstBnd hPres hCoeffs hEq
  have ⟨hcNeg01, hcmagLt, hscInt⟩ := bv64_signed_mag sc hscNe
  sym =>
    fsteps_nogrp
    · tactic =>
        refine wp_join_tup _ _ (fun ⟨cm, ()⟩ m1 => mV = m1 ∧
          cm = if (sc >>> 63#64) ≠ 0#64 then 0#64 - sc else sc) ?_ ?_
        · rintro ⟨cm, ⟨⟩⟩ m1 ⟨hm1, hcm⟩
          rcases hm1 with rfl
          have hcqVal : (cm / d).toNat = cm.toNat / d.toNat := BitVec.toNat_udiv
          have hcrVal : (cm % d).toNat = cm.toNat % d.toNat := BitVec.toNat_umod
          have hcmLt : cm.toNat < 2 ^ 63 := by rw [hcm]; exact hcmagLt
          have hcqLt : (cm / d).toNat < 2 ^ 63 := by
            rw [hcqVal]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcmLt
          sym =>
            fsteps_nogrp
            · tactic =>
                refine wp_join_tup _ _ (fun _ mE => ∃ fs' : List (BitVec 64),
                  fs'.length = fsV.length ∧
                  (array64 mPtr ms ⋆ array64 facts fs' ⋆ R) mE ∧
                  (∀ idx, idx < nFacts →
                    decodeFastFact fs' nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
                  ∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs0 nVars stride idx).holds ctx) →
                    (decodeFastFact fs' nVars stride nFacts).holds ctx) ?_ ?_
                · rintro ⟨⟩ mE ⟨fs', hfs'Len, hmE, hPres', hHolds'⟩
                  sym =>
                    fsteps
                    · tactic =>
                        rename_i m3 mp3 mp3Eq hmp3 hm3 m4 mp4 mp4Eq hmp4 hm4
                        have hmp4Eq : mp4 = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offNext := by
                          rw [mp4Eq, mp3Eq, hnfBv]
                        exact hOk mp4 fs' m4 (by omega) hfs'Len (by framecalc) hmp4Eq hPres' hHolds'
                · intro Jend hJend
                  have hCeilCall : ∀ (fs' : List (BitVec 64)) (m' : Mem 64),
                      fs'.length = fsV.length →
                      (array64 mPtr ms ⋆ array64 facts fs' ⋆ R) m' →
                      (∀ idx, idx < nFacts →
                        decodeFastFact fs' nVars stride idx = decodeFastFact fs0 nVars stride idx) →
                      (decodeFastFact fs' nVars stride nFacts).kind = skind.toNat →
                      (∀ u, u < nVars →
                        (fs0.getD (srcId * stride + 3 + u) 0#64).toInt =
                          Int.ofNat d.toNat * (fs'.getD (nFacts * stride + 3 + u) 0#64).toInt) →
                      ((skind.toNat = 0 ∧ (decodeFastFact fs' nVars stride nFacts).const =
                          ceilDivInt sc.toInt (Int.ofNat d.toNat)) ∨
                       (skind.toNat = 1 ∧ sc.toInt =
                          Int.ofNat d.toNat * (decodeFastFact fs' nVars stride nFacts).const) ∨
                       (skind.toNat = 2 ∧
                          sc.toInt = Int.ofNat d.toNat *
                            (decodeFastFact fs' nVars stride nFacts).const ∧
                          Int.ofNat sdiv.toNat = Int.ofNat d.toNat *
                            (decodeFastFact fs' nVars stride nFacts).div ∧
                          0 < (decodeFastFact fs' nVars stride nFacts).div)) →
                      Jend.fst () m' := by
                    intro fs' m' hfl hm' hp' hk' hc' hbody
                    refine hJend () m' ⟨fs', hfl, hm', hp', fun ctx hAll => ?_⟩
                    refine ceilDiv_sound ctx (decodeFastFact fs0 nVars stride srcId)
                      (decodeFastFact fs' nVars stride nFacts) (Int.ofNat d.toNat)
                      (show (0 : Int) < (d.toNat : Int) by omega)
                      (hAll srcId hsrcLt) (by rw [hk', hsrcKind])
                      (by simp [decodeFastFact_coeffs_length])
                      (fun v hv => by
                        have hvN : v < nVars := by simpa [decodeFastFact_coeffs_length] using hv
                        have h1 : (decodeFastFact fs0 nVars stride srcId).coeffs[v]'hv =
                            (fs0.getD (srcId * stride + 3 + v) 0#64).toInt := by
                          simp [decodeFastFact]
                        have h2 : (decodeFastFact fs' nVars stride nFacts).coeffs[v]'(by
                          simp [decodeFastFact_coeffs_length]; exact hvN) =
                            (fs'.getD (nFacts * stride + 3 + v) 0#64).toInt := by
                          simp [decodeFastFact]
                        rw [h1, h2]; exact hc' v hvN) ?_
                    rw [hsrcKind, hsrcConst, hsrcDiv]
                    exact hbody
                  change (liftCmp (fun {n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 skind 0#64 =
                    true → _) ∧
                         (liftCmp (fun {n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 skind 0#64 =
                           false → _)
                  constructor
                  · intro hk0C
                    have hk0 : skind.toNat = 0 := by
                      have h1 : decide (skind = 0#64) = true := by
                        simpa [liftCmp, CmpOp.evalBits] using hk0C
                      rw [of_decide_eq_true h1]; rfl
                    refine wp_join_tup _ _ (fun ⟨oc, ()⟩ m2 => mV = m2 ∧
                      oc.toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat)) ?_ ?_
                    · rintro ⟨oc, ⟨⟩⟩ m2 ⟨hm2, hoc⟩
                      rcases hm2 with rfl
                      sym =>
                        fsteps
                        · tactic =>
                            rename_i mA pkA pkAEq hpkA hmA mB pkB pkBEq hpkB hmB mC pkC pkCEq hpkC
                              hmC
                            have hpkCEq : pkC = ((fsV.set (nFacts * stride) 0#64).set (nFacts *
                              stride + 1) 0#64).set (nFacts * stride + 2) oc := by
                              rw [pkCEq, pkBEq, pkAEq, hd0, hd1, hd2]
                            have ⟨hfl, hp', hk', _, hco', hc'⟩ := hWrite3 0#64 0#64 oc pkC hpkCEq
                            refine hCeilCall pkC mC hfl (by framecalc) hp' (by
                              rw [hk', hk0]; rfl) hc'
                              (Or.inl ⟨hk0, by rw [hco', hoc]⟩)
                    · intro Joc hJoc
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hcn0 : sc >>> 63#64 = 0#64 := by assumption
                            refine wp_join_tup _ _ (fun ⟨oc, ()⟩ m2 => mV = m2 ∧
                              oc.toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat)) ?_ ?_
                            · rintro ⟨oc, ⟨⟩⟩ m2 ⟨hm2, hoc⟩
                              rcases hm2 with rfl
                              exact hJoc (oc, ()) mV ⟨rfl, hoc⟩
                            · intro Joc1 hJoc1
                              sym =>
                                fsteps_nogrp
                                · tactic => exact hFail
                                · tactic =>
                                    have hcrNe : cm % d ≠ 0#64 := by assumption
                                    have hcqLtMax : (cm / d).toNat < 0x7fffffffffffffff := by
                                      have h : ¬ (0x7fffffffffffffff#64 : BitVec 64).toNat ≤
                                        (cm / d).toNat := by assumption
                                      have hm : (0x7fffffffffffffff#64 : BitVec 64).toNat =
                                        0x7fffffffffffffff := rfl
                                      omega
                                    refine hJoc1 (cm / d + 1#64, ()) mV ⟨rfl, ?_⟩
                                    have haddNat : (cm / d + 1#64).toNat = cm.toNat / d.toNat + 1 :=
                                      by
                                      rw [BitVec.toNat_add, hcqVal]
                                      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
                                      rw [h1, Nat.mod_eq_of_lt (by omega)]
                                    have haddLt : (cm / d + 1#64).toNat < 2 ^ 63 := by
                                      rw [haddNat]; omega
                                    have haddInt : (cm / d + 1#64).toInt =
                                      Int.ofNat (cm.toNat / d.toNat) + 1 := by
                                      rw [bv64_toInt_of_lt_pow63 _ haddLt, haddNat]
                                      rfl
                                    have hscNonneg : sc.toInt = Int.ofNat cm.toNat := by
                                      rw [hscInt, hcm]; simp [hcn0]
                                    have hdm : sc.toInt = Int.ofNat (cm.toNat / d.toNat) *
                                      Int.ofNat d.toNat +
                                        Int.ofNat (cm.toNat % d.toNat) := by
                                      rw [hscNonneg]
                                      have hdiv : cm.toNat / d.toNat * d.toNat +
                                        cm.toNat % d.toNat = cm.toNat := by
                                        rw [Nat.mul_comm]; exact Nat.div_add_mod cm.toNat d.toNat
                                      exact (congrArg Int.ofNat hdiv).symm
                                    have hcrPos : ((cm.toNat % d.toNat : Nat) : Int) ≠ 0 := by
                                      intro h0
                                      apply hcrNe; apply BitVec.eq_of_toNat_eq
                                      rw [hcrVal]
                                      have h0n : cm.toNat % d.toNat = 0 := Int.ofNat.inj h0
                                      simpa using h0n
                                    have hdIntPos : (0 : Int) < Int.ofNat d.toNat :=
                                      Int.ofNat_lt.mpr hdPos
                                    have hrLtD : ((cm.toNat % d.toNat : Nat) : Int) <
                                      Int.ofNat d.toNat :=
                                      Int.ofNat_lt.mpr (Nat.mod_lt cm.toNat hdPos)
                                    rw [ceilDivInt_of_nonneg hdIntPos
                                      (Int.natCast_nonneg _) hrLtD hdm]
                                    simp only [hcrPos, ↓reduceIte, haddInt]
                                · tactic =>
                                    have hcrEq : cm % d = 0#64 := by assumption
                                    refine hJoc1 (cm / d, ()) mV ⟨rfl, ?_⟩
                                    have hqInt : (cm / d).toInt = Int.ofNat (cm.toNat / d.toNat) :=
                                      by
                                      rw [bv64_toInt_of_lt_pow63 _ hcqLt, hcqVal]
                                    have hscNonneg : sc.toInt = Int.ofNat cm.toNat := by
                                      rw [hscInt, hcm]; simp [hcn0]
                                    have hcr0 : cm.toNat % d.toNat = 0 := by
                                      have := congrArg BitVec.toNat hcrEq; simpa [hcrVal] using this
                                    have hdm : sc.toInt = Int.ofNat (cm.toNat / d.toNat) *
                                      Int.ofNat d.toNat + 0 := by
                                      rw [hscNonneg, Int.add_zero]
                                      have hdiv : cm.toNat / d.toNat * d.toNat = cm.toNat := by
                                        have h1 := Nat.div_add_mod cm.toNat d.toNat
                                        rw [hcr0, Nat.add_zero, Nat.mul_comm] at h1; exact h1
                                      exact (congrArg Int.ofNat hdiv).symm
                                    have hdIntPos : (0 : Int) < Int.ofNat d.toNat :=
                                      Int.ofNat_lt.mpr hdPos
                                    rw [ceilDivInt_of_nonneg hdIntPos (le_refl _) hdIntPos hdm]
                                    simp [hqInt]
                        · tactic =>
                            have hcnNe : sc >>> 63#64 ≠ 0#64 := by assumption
                            refine hJoc (0#64 - cm / d, ()) mV ⟨rfl, ?_⟩
                            have hqInt : (0#64 - cm / d).toInt = -Int.ofNat (cm.toNat / d.toNat) :=
                              by
                              rw [bv64_neg_mag_toInt _ hcqLt, hcqVal]
                            have hscNeg : -sc.toInt = Int.ofNat cm.toNat := by
                              rw [hscInt, hcm]
                              simp only [hcnNe, ↓reduceIte, not_false_eq_true, Int.neg_neg]
                            have hdm : -sc.toInt = Int.ofNat (cm.toNat / d.toNat) *
                              Int.ofNat d.toNat +
                                ((cm.toNat % d.toNat : Nat) : Int) := by
                              rw [hscNeg]
                              have hdiv : cm.toNat / d.toNat * d.toNat + cm.toNat % d.toNat =
                                cm.toNat := by
                                rw [Nat.mul_comm]; exact Nat.div_add_mod cm.toNat d.toNat
                              exact (congrArg Int.ofNat hdiv).symm
                            have hdIntPos : (0 : Int) < Int.ofNat d.toNat := Int.ofNat_lt.mpr hdPos
                            have hrLtD : ((cm.toNat % d.toNat : Nat) : Int) < Int.ofNat d.toNat :=
                              Int.ofNat_lt.mpr (Nat.mod_lt cm.toNat hdPos)
                            rw [ceilDivInt_of_neg hdIntPos (Int.natCast_nonneg _) hrLtD hdm, hqInt]
                  · intro hkNe0C
                    have hkNe0 : skind.toNat ≠ 0 := by
                      have h1 : decide (skind = 0#64) = false := by
                        simpa [liftCmp, CmpOp.evalBits] using hkNe0C
                      intro h0; apply of_decide_eq_false h1; apply BitVec.eq_of_toNat_eq;
                        simpa using h0
                    refine wp_join_tup _ _ (fun _ mE => ∃ fs' : List (BitVec 64),
                      fs'.length = fsV.length ∧
                      (array64 mPtr ms ⋆ array64 facts fs' ⋆ R) mE ∧
                      (∀ idx, idx < nFacts →
                        decodeFastFact fs' nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
                      ∀ ctx, (∀ idx, idx < nFacts →
                        (decodeFastFact fs0 nVars stride idx).holds ctx) →
                        (decodeFastFact fs' nVars stride nFacts).holds ctx)
                      (fun _ mE h => hJend () mE h) ?_
                    intro Jend1 hJend1
                    have hCeilCall1 : ∀ (fs' : List (BitVec 64)) (m' : Mem 64),
                        fs'.length = fsV.length →
                        (array64 mPtr ms ⋆ array64 facts fs' ⋆ R) m' →
                        (∀ idx, idx < nFacts →
                          decodeFastFact fs' nVars stride idx =
                            decodeFastFact fs0 nVars stride idx) →
                        (decodeFastFact fs' nVars stride nFacts).kind = skind.toNat →
                        (∀ u, u < nVars →
                          (fs0.getD (srcId * stride + 3 + u) 0#64).toInt =
                            Int.ofNat d.toNat * (fs'.getD (nFacts * stride + 3 + u) 0#64).toInt) →
                        ((skind.toNat = 0 ∧ (decodeFastFact fs' nVars stride nFacts).const =
                            ceilDivInt sc.toInt (Int.ofNat d.toNat)) ∨
                         (skind.toNat = 1 ∧ sc.toInt =
                            Int.ofNat d.toNat * (decodeFastFact fs' nVars stride nFacts).const) ∨
                         (skind.toNat = 2 ∧
                            sc.toInt = Int.ofNat d.toNat *
                              (decodeFastFact fs' nVars stride nFacts).const ∧
                            Int.ofNat sdiv.toNat = Int.ofNat d.toNat *
                              (decodeFastFact fs' nVars stride nFacts).div ∧
                            0 < (decodeFastFact fs' nVars stride nFacts).div)) →
                        Jend1.fst () m' := by
                      intro fs' m' hfl hm' hp' hk' hc' hbody
                      refine hJend1 () m' ⟨fs', hfl, hm', hp', fun ctx hAll => ?_⟩
                      refine ceilDiv_sound ctx (decodeFastFact fs0 nVars stride srcId)
                        (decodeFastFact fs' nVars stride nFacts) (Int.ofNat d.toNat)
                        (show (0 : Int) < (d.toNat : Int) by omega)
                        (hAll srcId hsrcLt) (by rw [hk', hsrcKind])
                        (by simp [decodeFastFact_coeffs_length])
                        (fun v hv => by
                          have hvN : v < nVars := by simpa [decodeFastFact_coeffs_length] using hv
                          have h1 : (decodeFastFact fs0 nVars stride srcId).coeffs[v]'hv =
                              (fs0.getD (srcId * stride + 3 + v) 0#64).toInt := by
                            simp [decodeFastFact]
                          have h2 : (decodeFastFact fs' nVars stride nFacts).coeffs[v]'(by
                            simp [decodeFastFact_coeffs_length]; exact hvN) =
                              (fs'.getD (nFacts * stride + 3 + v) 0#64).toInt := by
                            simp [decodeFastFact]
                          rw [h1, h2]; exact hc' v hvN) ?_
                      rw [hsrcKind, hsrcConst, hsrcDiv]
                      exact hbody
                    change (liftCmp (fun {n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 skind 1#64
                      = true → _) ∧
                           (liftCmp (fun {n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 skind 1#64
                             = false → _)
                    constructor
                    · intro hk1C
                      have hk1 : skind.toNat = 1 := by
                        have h1 : decide (skind = 1#64) = true := by
                          simpa [liftCmp, CmpOp.evalBits] using hk1C
                        rw [of_decide_eq_true h1]; rfl
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hFail
                        · tactic =>
                            rename_i mA pkA pkAEq hpkA hmA mB pkB pkBEq hpkB hmB
                            have hcrEq : cm % d = 0#64 := by assumption
                            have hcr0 : (if (sc >>> 63#64) ≠ 0#64 then 0#64 -
                              sc else sc).toNat % d.toNat = 0 := by
                              rw [← hcm]; have := congrArg BitVec.toNat hcrEq;
                                simpa [hcrVal] using this
                            refine wp_join_tup _ _ (fun ⟨oc, ()⟩ m2 => mB = m2 ∧
                              oc = if (sc >>> 63#64) ≠ 0#64 then 0#64 - cm / d else cm / d) ?_ ?_
                            · rintro ⟨oc, ⟨⟩⟩ m2 ⟨hm2, hoc⟩
                              rcases hm2 with rfl
                              sym =>
                                fsteps
                                · tactic =>
                                    rename_i mC pkC pkCEq hpkC hmC
                                    have hpkCEq : pkC = ((fsV.set (nFacts *
                                      stride) 1#64).set (nFacts * stride + 1) 0#64).set (nFacts *
                                        stride + 2) oc := by
                                      rw [pkCEq, pkBEq, pkAEq, hd0, hd1, hd2]
                                    have ⟨hfl, hp', hk', _, hco', hc'⟩ :=
                                      hWrite3 1#64 0#64 oc pkC hpkCEq
                                    refine hCeilCall1 pkC mC hfl (by framecalc) hp' (by
                                      rw [hk', hk1]; rfl) hc'
                                      (Or.inr (Or.inl ⟨hk1, ?_⟩))
                                    rw [hco', hoc, hcm]
                                    exact bv64_sdiv_exact_toInt sc d hscNe hcr0
                            · intro Joc hJoc
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hne : sc >>> 63#64 ≠ 0#64 := by assumption
                                    exact hJoc (0#64 - cm / d, ()) mB ⟨rfl, (ite_eq_left (fun h =>
                                      absurd h hne)).symm⟩
                                · tactic =>
                                    have heq : sc >>> 63#64 = 0#64 := by assumption
                                    exact hJoc (cm / d, ()) mB ⟨rfl, (ite_eq_right (fun h =>
                                      absurd heq h)).symm⟩
                    · intro hkNe1C
                      have hk2 : skind.toNat = 2 := by
                        have h1 : decide (skind = 1#64) = false := by
                          simpa [liftCmp, CmpOp.evalBits] using hkNe1C
                        have hne1 : skind.toNat ≠ 1 := fun h1' =>
                          of_decide_eq_false h1 (BitVec.eq_of_toNat_eq (by simpa using h1'))
                        omega
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hFail
                        · tactic => exact hFail
                        · tactic => exact hFail
                        · tactic =>
                            rename_i mA pkA pkAEq hpkA hmA mB pkB pkBEq hpkB hmB
                            have hcrEq : cm % d = 0#64 := by assumption
                            have hsdrEq : sdiv % d = 0#64 := by assumption
                            have hndNe : sdiv / d ≠ 0#64 := by assumption
                            have hcr0 : (if (sc >>> 63#64) ≠ 0#64 then 0#64 -
                              sc else sc).toNat % d.toNat = 0 := by
                              rw [← hcm]; have := congrArg BitVec.toNat hcrEq;
                                simpa [hcrVal] using this
                            have hsdr0 : sdiv.toNat % d.toNat = 0 := by
                              have := congrArg BitVec.toNat hsdrEq;
                                simpa [BitVec.toNat_umod] using this
                            have hndPos : 0 < (sdiv / d).toNat := by
                              have hneN : (sdiv / d).toNat ≠ 0 := fun h0 =>
                                hndNe (BitVec.eq_of_toNat_eq (by simpa using h0))
                              omega
                            have hdivEq : Int.ofNat sdiv.toNat = Int.ofNat d.toNat *
                              Int.ofNat (sdiv / d).toNat := by
                              have h1 := Nat.div_add_mod sdiv.toNat d.toNat
                              have h2 : (sdiv / d).toNat = sdiv.toNat / d.toNat := BitVec.toNat_udiv
                              change (sdiv.toNat : Int) = (d.toNat : Int) *
                                (((sdiv / d).toNat : Nat) : Int)
                              rw [← Int.natCast_mul, h2]; omega
                            refine wp_join_tup _ _ (fun ⟨oc, ()⟩ m2 => mB = m2 ∧
                              oc = if (sc >>> 63#64) ≠ 0#64 then 0#64 - cm / d else cm / d) ?_ ?_
                            · rintro ⟨oc, ⟨⟩⟩ m2 ⟨hm2, hoc⟩
                              rcases hm2 with rfl
                              sym =>
                                fsteps
                                · tactic =>
                                    rename_i mC pkC pkCEq hpkC hmC
                                    have hpkCEq : pkC = ((fsV.set (nFacts *
                                      stride) 2#64).set (nFacts * stride +
                                        1) (sdiv / d)).set (nFacts * stride + 2) oc := by
                                      rw [pkCEq, pkBEq, pkAEq, hd0, hd1, hd2]
                                    have ⟨hfl, hp', hk', hd', hco', hc'⟩ :=
                                      hWrite3 2#64 (sdiv / d) oc pkC hpkCEq
                                    refine hCeilCall1 pkC mC hfl (by framecalc) hp' (by
                                      rw [hk', hk2]; rfl) hc'
                                      (Or.inr (Or.inr ⟨hk2, ?_, ?_, ?_⟩))
                                    · rw [hco', hoc, hcm]
                                      exact bv64_sdiv_exact_toInt sc d hscNe hcr0
                                    · rw [hd']; exact hdivEq
                                    · rw [hd']; change (0 : Int) < ((sdiv / d).toNat : Int); omega
                            · intro Joc hJoc
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hne : sc >>> 63#64 ≠ 0#64 := by assumption
                                    exact hJoc (0#64 - cm / d, ()) mB ⟨rfl, (ite_eq_left (fun h =>
                                      absurd h hne)).symm⟩
                                · tactic =>
                                    have heq : sc >>> 63#64 = 0#64 := by assumption
                                    exact hJoc (cm / d, ()) mB ⟨rfl, (ite_eq_right (fun h =>
                                      absurd heq h)).symm⟩
        · intro Jcm hJcm
          sym =>
            fsteps_nogrp
            · tactic =>
                have hne : sc >>> 63#64 ≠ 0#64 := by assumption
                exact hJcm (0#64 - sc, ()) mV ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩
            · tactic =>
                have heq : sc >>> 63#64 = 0#64 := by assumption
                exact hJcm (sc, ()) mV ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩

/-- WP soundness of `lia_ceildiv_fast`. -/
public theorem lia_ceildiv_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaCeilDivFastSpec xs m Q X → Func.wp Γ lia_ceildiv_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, R, hcw, hcsLt, hmsLen, hnvLe, hmfLe, hmfPos, hnfLe, hstrEq, hfsLen, hoffLe, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat
  let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  have hms0 : ms[0]'(by omega) = ms.getD 0 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms1 : ms[8 / 8]'(by omega) = ms.getD 1 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms2 : ms[16 / 8]'(by omega) = ms.getD 2 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms5 : ms[40 / 8]'(by omega) = ms.getD 5 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms6 : ms[48 / 8]'(by omega) = ms.getD 6 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hFail0 : ∀ (fs' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun fs' m' hfl hm' =>
      hQ 0#64 ms fs' m' (Or.inl rfl) hmsLen hfl hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_ceildiv_fast_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 fs m rfl hm
    · tactic => exact hFail0 fs m rfl hm
    · tactic => exact hFail0 fs m rfl hm
    · tactic => exact hFail0 fs m rfl hm
    · tactic =>
        have hnfLt : nFacts < maxFacts := by
          have : (ms[8 / 8]'(by omega)).toNat < (ms[16 / 8]'(by omega)).toNat := by bv_omega
          simpa [hms1, hms2, nFacts, maxFacts] using this
        have hoff2 : off0 + 2 ≤ cs.length := by
          have h2 : BitVec.toNat (OfNat.ofNat 2 : BitVec 64) = 2 := rfl
          have hlt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
          have h258 : 2 ^ 58 + 2 < 2 ^ 64 := by decide
          have hnot : ¬ cwords.toNat < ((ms[48 / 8]'(by omega)).toNat + 2) % 2 ^ 64 := by
            simpa only [h2] using (by assumption :
              ¬ cwords.toNat < ((ms[48 / 8]'(by omega)).toNat +
                BitVec.toNat (OfNat.ofNat 2 : BitVec 64)) % 2 ^ 64)
          rw [hms6] at hnot; omega
        have hcr0 : (ms[48 / 8]'(by omega)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off0 := by
          rw [hms6]; bv_omega
        have hcr1 : ((ms[48 / 8]'(by omega)).toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
            off0 + 1 := by rw [hms6]; bv_omega
        have hc80 : (ms[48 / 8]'(by omega) * 8#64).toNat / 8 = off0 := by rw [hms6]; bv_omega
        have hc81 : ((ms[48 / 8]'(by omega) + 1#64) * 8#64).toNat / 8 = off0 + 1 := by
          rw [hms6]; bv_omega
        let srcIdBv := cs[off0]'(by omega)
        let d := cs[off0 + 1]'(by omega)
        have hsrcLt : srcIdBv.toNat < nFacts := by
          have h : ¬ (ms[8 / 8]'(by omega)).toNat ≤ (cs[off0]'(by omega)).toNat := by
            simpa only [hcr0] using (by assumption :
              ¬ (ms[8 / 8]'(by omega)).toNat ≤
                (cs[(ms[48 / 8]'(by omega)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                  rw [hcr0]; omega)).toNat)
          rw [hms1] at h; dsimp only [srcIdBv, nFacts]; omega
        have hdPos : 0 < d.toNat := by
          have h : cs[off0 + 1]'(by omega) ≠ 0 := by
            simpa only [hcr1] using (by assumption :
              cs[((ms[48 / 8]'(by omega)).toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                rw [hcr1]; omega) ≠ 0)
          dsimp only [d]; bv_omega
        have hsbaseEq : (srcIdBv * ms[40 / 8]'(by omega)).toNat = srcIdBv.toNat * stride := by
          rw [BitVec.toNat_mul, hms5, Nat.mod_eq_of_lt]
          exact Nat.lt_of_le_of_lt
            (Nat.mul_le_mul (show srcIdBv.toNat ≤ 65536 by omega) (show stride ≤ 65539 by
              omega)) (by decide)
        have hdbaseEq : (ms[8 / 8]'(by omega) * ms[40 / 8]'(by omega)).toNat = nFacts * stride := by
          rw [BitVec.toNat_mul, hms1, hms5, Nat.mod_eq_of_lt]
          exact Nat.lt_of_le_of_lt
            (Nat.mul_le_mul (show nFacts ≤ 65536 by omega) (show stride ≤ 65539 by omega)) (by
              decide)
        have hsbaseBnd : srcIdBv.toNat * stride + stride ≤ fs.length := by
          rw [hfsLen]
          calc srcIdBv.toNat * stride + stride = (srcIdBv.toNat + 1) * stride := by
                rw [Nat.add_mul, Nat.one_mul]
            _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
        have hdbaseBnd : nFacts * stride + stride ≤ fs.length := by
          rw [hfsLen]
          calc nFacts * stride + stride = (nFacts + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ maxFacts * stride := Nat.mul_le_mul_right stride (by omega)
        have hsbaseLt : srcIdBv.toNat * stride < 2 ^ 60 := by
          have : srcIdBv.toNat * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hdbaseLt : nFacts * stride < 2 ^ 60 := by
          have : nFacts * stride ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hsrcMatch : cs[(ms[48 / 8]'(by omega) * 8#64).toNat / 8]'(by
          rw [hc80]; omega) = srcIdBv := by
          simp only [hc80]; rfl
        have hdMatch : cs[((ms[48 / 8]'(by omega) + 1#64) * 8#64).toNat / 8]'(by
          rw [hc81]; omega) = d := by
          simp only [hc81]; rfl
        simp only [hsrcMatch, hdMatch]
        generalize hsbaseV : srcIdBv * ms[40 / 8]'(by omega) = sbaseBv at hsbaseEq ⊢
        generalize hdbaseV : ms[8 / 8]'(by omega) * ms[40 / 8]'(by omega) = dbaseBv at hdbaseEq ⊢
        have hsb0 : sbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = srcIdBv.toNat * stride := by
          bv_omega
        have hsb1 : ((sbaseBv + 1#64) * 8#64).toNat / 8 = srcIdBv.toNat * stride + 1 := by bv_omega
        have hsb2 : (sbaseBv.toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = srcIdBv.toNat *
          stride + 2 := by bv_omega
        have hsb0' : (sbaseBv * 8#64).toNat / 8 = srcIdBv.toNat * stride := by bv_omega
        have hsb2' : ((sbaseBv + 2#64) * 8#64).toNat / 8 = srcIdBv.toNat * stride + 2 := by bv_omega
        sym =>
          fsteps_nogrp
          · tactic => exact hFail0 fs m rfl hm
          · tactic => exact hFail0 fs m rfl hm
          · tactic =>
              let skind := fs[srcIdBv.toNat * stride]'(by omega)
              let sdiv := fs[srcIdBv.toNat * stride + 1]'(by omega)
              let sc := fs[srcIdBv.toNat * stride + 2]'(by omega)
              have hskLe : skind.toNat ≤ 2 := by
                have h2 : BitVec.toNat (OfNat.ofNat 2 : BitVec 64) = 2 := rfl
                have h : ¬ BitVec.toNat (OfNat.ofNat 2 : BitVec 64) < (fs[srcIdBv.toNat *
                  stride]'(by omega)).toNat := by
                  simpa only [hsb0] using (by assumption :
                    ¬ BitVec.toNat (OfNat.ofNat 2 : BitVec 64) <
                      (fs[sbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hsb0]; omega)).toNat)
                dsimp only [skind]; omega
              have hscNe : sc ≠ 0x8000000000000000#64 := by
                have h : fs[(sbaseBv.toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                  rw [hsb2]; omega) ≠
                    0x8000000000000000#64 := by assumption
                simpa only [hsb2] using h
              have hskMatch : fs[(sbaseBv * 8#64).toNat / 8]'(by rw [hsb0']; omega) = skind := by
                simp only [hsb0']; rfl
              have hsdMatch : fs[((sbaseBv + 1#64) * 8#64).toNat / 8]'(by
                rw [hsb1]; omega) = sdiv := by
                simp only [hsb1]; rfl
              have hscMatch : fs[((sbaseBv + 2#64) * 8#64).toNat / 8]'(by rw [hsb2']; omega) = sc :=
                by
                simp only [hsb2']; rfl
              simp only [hskMatch, hsdMatch, hscMatch]
              -- Loop: divide all `n_vars` coefficients
              let I_v : BitVec 64 × PUnit → Mem 64 → Prop :=
                fun ⟨v, ()⟩ mV =>
                  ∃ fsV : List (BitVec 64),
                    fsV.length = fs.length ∧
                    (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fsV ⋆ R) mV ∧
                    v.toNat ≤ nVars ∧
                    (∀ idx, idx < nFacts →
                      decodeFastFact fsV nVars stride idx = decodeFastFact fs nVars stride idx) ∧
                    (∀ u, u < nVars →
                      fsV.getD (srcIdBv.toNat * stride + 3 + u) 0#64 =
                        fs.getD (srcIdBv.toNat * stride + 3 + u) 0#64) ∧
                    ∀ u, u < v.toNat →
                      (fs.getD (srcIdBv.toNat * stride + 3 + u) 0#64).toInt =
                        Int.ofNat d.toNat * (fsV.getD (nFacts * stride + 3 + u) 0#64).toInt
              refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
                (fun Jv hJv => hJv (0#64, ()) m
                  ⟨fs, rfl, hm, by bv_omega, fun _ _ => rfl, fun _ _ => rfl, fun _ hu => by
                    bv_omega⟩) ?_
              rintro Jv ⟨v, ⟨⟩⟩ mV ⟨fsV, hfsVLen, hmV, hvLe, hVPres, hSrcPres, hVdiv⟩ hVRec
              simp only [Blocks.get, id_eq]
              change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v (ms[0]'(by
                omega)) = true → _) ∧
                     (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v (ms[0]'(by
                       omega)) = false → _)
              constructor
              · intro hvCond
                have hvLt : v.toNat < nVars := by
                  have h1 : v.toNat < (ms[0]'(by omega)).toNat := by
                    simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hvCond
                  rw [hms0] at h1; exact h1
                refine lia_ceildiv_fast_coeff_step
                  (fsV := fsV) (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
                  hnvLe hstrEq hdPos hsbaseEq hdbaseEq (by rw [hfsVLen]; exact hsbaseBnd)
                  (by rw [hfsVLen]; exact hdbaseBnd) hvLt
                  (by framecalc) (hFail0 fsV mV hfsVLen hmV) ?_
                intro qVal m' hm' hqDiv
                refine hVRec (v + 1#64, ()) m' (by bv_omega)
                  ⟨fsV.set (nFacts * stride + 3 + v.toNat) qVal,
                    by simp [hfsVLen], by framecalc, by bv_omega, ?_, ?_, ?_⟩
                · intro idx hidx
                  have hle : (idx + 1) * stride ≤ nFacts * stride := Nat.mul_le_mul_right stride (by
                    omega)
                  rw [decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
                  exact hVPres idx hidx
                · intro u hu
                  have hne : nFacts * stride + 3 + v.toNat ≠ srcIdBv.toNat * stride + 3 + u := by
                    have hle : (srcIdBv.toNat + 1) * stride ≤ nFacts * stride :=
                      Nat.mul_le_mul_right stride (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at hle; omega
                  simp [List.getD_eq_getElem?_getD,
                    show srcIdBv.toNat * stride + 3 + u < fsV.length by omega,
                    List.getElem_set_ne hne]
                  simpa [List.getD_eq_getElem?_getD,
                    show srcIdBv.toNat * stride + 3 + u < fsV.length by omega] using hSrcPres u hu
                · intro u hu
                  have hu' : u < v.toNat + 1 := by bv_omega
                  by_cases heq : u = v.toNat
                  · rw [heq, ← hSrcPres v.toNat hvLt]
                    simp [List.getD_eq_getElem?_getD,
                      show nFacts * stride + 3 + v.toNat < fsV.length by omega]
                    exact hqDiv
                  · simp [List.getD_eq_getElem?_getD,
                      show nFacts * stride + 3 + u < fsV.length by omega,
                      List.getElem_set_ne (show nFacts * stride + 3 + v.toNat ≠ nFacts * stride +
                        3 + u by omega)]
                    simpa [List.getD_eq_getElem?_getD,
                      show nFacts * stride + 3 + u < fsV.length by omega] using hVdiv u (by omega)
              · intro hvNotCond
                have hvEq : v.toNat = nVars := by
                  have h1 : decide (v.toNat < (ms[0]'(by omega)).toNat) = false := by
                    simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hvNotCond
                  have h2 := of_decide_eq_false h1
                  rw [hms0] at h2; omega
                refine lia_ceildiv_fast_const_tail
                  (fs0 := fs) (nfBv := ms[8 / 8]'(by omega)) (dbaseBv := dbaseBv)
                  (skind := skind) (sdiv := sdiv) (sc := sc) (d := d)
                  (offNext := ms[48 / 8]'(by omega) + 2#64)
                  (R := array64 cert cs ⋆ R)
                  hmsLen hnvLe hmfLe hstrEq hnfLt hsrcLt (by omega)
                  hms1 hdbaseEq hdPos hskLe hscNe
                  (by unfold decodeFastFact; dsimp only; rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (show srcIdBv.toNat * stride <
                      srcIdBv.toNat * stride + stride by omega) hsbaseBnd)]; rfl)
                  (by unfold decodeFastFact; dsimp only; rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (show srcIdBv.toNat * stride + 1 <
                      srcIdBv.toNat * stride + stride by omega) hsbaseBnd)]; rfl)
                  (by unfold decodeFastFact; dsimp only; rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (show srcIdBv.toNat * stride + 2 <
                      srcIdBv.toNat * stride + stride by omega) hsbaseBnd)]; rfl)
                  hVPres (fun u hu => hVdiv u (by omega))
                  (by framecalc) (hFail0 fsV mV hfsVLen hmV) ?_
                intro ms' fs' m' hms'Len hfs'Len hm' hms'Eq hFPres hFholds
                refine hQ 1#64 ms' fs' m' (Or.inr rfl) hms'Len (by omega) (by framecalc) (fun _ =>
                  ?_)
                refine ⟨?_, ?_, ?_, by omega, ?_, ?_, hFPres, hFholds⟩
                · rw [hms'Eq]
                  refine ⟨?_, ?_, ?_, ?_⟩ <;>
                    simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
                · rw [hms'Eq]
                  simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
                · rw [hms'Eq]
                  simp [List.getD_eq_getElem?_getD, hmsLen, List.getElem_set_ne]
                  have h1 : ms[1]'(by omega) = ms.getD 1 0#64 := hms1
                  rw [h1]; change nFacts + 1 < 2 ^ 64; omega
                · rw [hms'Eq]; simp [List.getD_eq_getElem?_getD, hmsLen]
                  rw [hms6]; change off0 ≤ (ms.getD 6 0#64 + 2#64).toNat; bv_omega
                · rw [hms'Eq]; simp [List.getD_eq_getElem?_getD, hmsLen]
                  rw [hms6]; change (ms.getD 6 0#64 + 2#64).toNat ≤ cs.length; bv_omega

end LeanQbe.T.Examples.GrindCheckers.Cutsat
