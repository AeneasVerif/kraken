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
# Mode 0 WP Proof: `lia_ceildiv_fast` (`GrindCheckers.Cutsat.ProofsFastDiv`)

Complete FrameCalc WP soundness proof (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for Mode 0 (`i64`/`i128`) ceiling-division rule (`OP_CEIL_DIV`: `LE`, exact `EQ`, `DVD`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Pure Signed-Division & Shared Neg-Join Combinator -/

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
    rw [hqVal]; exact Nat.lt_of_le_of_lt (Nat.div_le_self amag.toNat d.toNat) hmagLt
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
    have h1' : 0#64 - a = amag := by dsimp only [amag]; simp [h1, hne0]
    have hqInt : (0#64 - amag / d).toInt = -Int.ofNat (amag / d).toNat :=
      bv64_neg_mag_toInt (amag / d) hqLt
    simp only [h1, ne_eq, hne0, not_false_eq_true, ↓reduceIte]
    rw [h1', hqInt, hqVal]
    change -(amag.toNat : Int) = (d.toNat : Int) * -((amag.toNat / d.toNat : Nat) : Int)
    rw [Int.mul_neg, ← Int.natCast_mul, hdm]

private abbrev eNegIfNe0 (flag x : BitVec 64)
    (body : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil) fun J =>
    Expr.let_ (opCmp .ne (.var flag) (.imm 0)) fun pNn =>
    Expr.jnz (.var pNn.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (.imm 0, .var x, ()) }
        fun pN => Expr.jump J.fst (.var pN.fst, ()))
      (Expr.jump J.fst (.var x, ()))

private theorem wp_neg_if_ne0 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {flag x : BitVec 64} {body : Tup Val [i64] → Expr Val Cont [i64]} {m : Mem 64}
    (hBody : wp Γ Q X (body (if flag ≠ 0#64 then 0#64 - x else x, ())) m) :
    wp Γ Q X (eNegIfNe0 flag x body) m :=
  wp_join_tup _ _ (fun ⟨v, ()⟩ m1 => m1 = m ∧ v = if flag ≠ 0#64 then 0#64 - x else x)
    (fun ⟨_, ⟨⟩⟩ _ ⟨rfl, hv⟩ => hv ▸ hBody)
    (fun _ hJ => wp_ne_imm_jnz
      (fun hne => hJ (0#64 - x, ()) m ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩)
      (fun heq => hJ (x, ()) m ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩))

private theorem lia_ceildiv_fast_coeff_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts : BitVec 64} {fsV : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {nVars stride srcId nFacts : Nat} {sbaseBv dbaseBv d v : BitVec 64} {Jv : Cont [i64]}
    (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3) (hdPos : 0 < d.toNat)
    (hsbaseEq : sbaseBv.toNat = srcId * stride) (hdbaseEq : dbaseBv.toNat = nFacts * stride)
    (hsbaseBnd : srcId * stride + stride ≤ fsV.length)
    (hdbaseBnd : nFacts * stride + stride ≤ fsV.length)
    (hsbaseLt : srcId * stride < 2 ^ 58) (hdbaseLt : nFacts * stride < 2 ^ 58)
    (hvLt : v.toNat < nVars) (hmV : (array64 facts fsV ⋆ R) mV) (hFail : Q (0#64, ()) mV)
    (hNext : ∀ (qVal : BitVec 64) (m' : Mem 64),
      (array64 facts (fsV.set (nFacts * stride + 3 + v.toNat) qVal) ⋆ R) m' →
      (fsV.getD (srcId * stride + 3 + v.toNat) 0#64).toInt = Int.ofNat d.toNat * qVal.toInt →
      Jv (v + 1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ (opAdd (.var sbaseBv) (.imm 3)) fun p1 =>
      Expr.let_ (opAdd (.var p1.fst) (.var v)) fun p2 =>
      Expr.let_ (opMul (.var p2.fst) (.imm 8)) fun p3 =>
      Expr.let_ (opAdd (.var facts) (.var p3.fst)) fun p4 =>
      Expr.load i64 (.var p4.fst) fun ldA =>
      Expr.let_ (opCmp .eq (.var ldA) (.imm (t := i64) 0x8000000000000000#64)) fun pMin =>
      Expr.jnz (.var pMin.fst) eDivRet0
      (Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args := (.var ldA, .imm 63, ()) }
        fun pNeg =>
      eNegIfNe0 pNeg.fst ldA fun pMag =>
        Expr.let_ { sig := [i64, i64], code := OpCode.urem 64, args := (.var pMag.fst, .var d, ()) }
          fun pRem =>
        Expr.let_ (opCmp .ne (.var pRem.fst) (.imm 0)) fun pRemNe =>
        Expr.jnz (.var pRemNe.fst) eDivRet0
        (Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64,
                     args := (.var pMag.fst, .var d, ()) }
          fun pQ =>
        Expr.let_ (opAdd (.var dbaseBv) (.imm 3)) fun pd1 =>
        Expr.let_ (opAdd (.var pd1.fst) (.var v)) fun pd2 =>
        Expr.let_ (opMul (.var pd2.fst) (.imm 8)) fun pd3 =>
        Expr.let_ (opAdd (.var facts) (.var pd3.fst)) fun pd4 =>
        eNegIfNe0 pNeg.fst pQ.fst fun pOut =>
          Expr.store (t := i64) (.var pOut.fst) (.var pd4.fst)
          (Expr.let_ (opAdd (.var v) (.imm 1)) fun pv1 =>
          Expr.jump Jv (.var pv1.fst, ()))))) mV := by
  have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
  have hsIdx : ((sbaseBv + 3#64 + v) * 8#64).toNat / 8 = srcId * stride + 3 + v.toNat := by
    have h1 := bv64_add3_mul8_div8 sbaseBv 3#64 v (by rw [hsbaseEq, h3]; omega)
    rw [hsbaseEq, h3] at h1; exact h1
  have hdIdx : ((dbaseBv + 3#64 + v) * 8#64).toNat / 8 = nFacts * stride + 3 + v.toNat := by
    have h1 := bv64_add3_mul8_div8 dbaseBv 3#64 v (by rw [hdbaseEq, h3]; omega)
    rw [hdbaseEq, h3] at h1; exact h1
  have hsRaw : (sbaseBv.toNat + 3 + v.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
      srcId * stride + 3 + v.toNat := by
    rw [hsbaseEq]; omega
  dsimp only [opAdd, opMul, opCmp, eDivRet0]
  sym =>
    fsteps_nogrp
    · tactic =>
        let a := fsV[srcId * stride + 3 + v.toNat]'(by omega)
        have haMatch : fsV[((sbaseBv + 3#64 + v) * 8#64).toNat / 8]'(by rw [hsIdx]; omega) = a :=
          getElem_eq_idx64 fsV _ _ hsIdx
        have haNe : a ≠ 0x8000000000000000#64 := by
          have h : fsV[(sbaseBv.toNat + 3 + v.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
            rw [hsRaw]; omega) ≠ 0x8000000000000000#64 := by assumption
          simpa only [hsRaw] using h
        simp only [haMatch]
        refine wp_neg_if_ne0 ?_
        let am := if (a >>> 63#64) ≠ 0#64 then 0#64 - a else a
        sym =>
          fsteps_nogrp
          · tactic =>
              have hrem0 : am % d = 0#64 := by assumption
              have hremNat : am.toNat % d.toNat = 0 := by
                have := congrArg BitVec.toNat hrem0; simpa [BitVec.toNat_umod] using this
              refine wp_neg_if_ne0 ?_
              sym =>
                fsteps_nogrp
                · tactic =>
                    rename_i m' pk pkEq hpk hm'
                    let ov := if (a >>> 63#64) ≠ 0#64 then 0#64 - am / d else am / d
                    have hpkEq : pk = fsV.set (nFacts * stride + 3 + v.toNat) ov := by
                      rw [pkEq, hdIdx]; rfl
                    rw [hpkEq] at hm'
                    refine hNext ov m' hm' ?_
                    rw [getD0_eq_getElem _ _ (by omega)]
                    exact bv64_sdiv_exact_toInt a d haNe hremNat

private abbrev eCeilDivFastConstTail (mPtr facts nfBv dbaseBv skind sdiv sc d offNext : BitVec 64) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args := (.var sc, .imm 63, ()) }
    fun pCneg =>
  eNegIfNe0 pCneg.fst sc fun pCmag =>
    Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64, args := (.var pCmag.fst, .var d, ()) }
      fun pCq =>
    Expr.let_ { sig := [i64, i64], code := OpCode.urem 64, args := (.var pCmag.fst, .var d, ()) }
      fun pCr =>
    Expr.group (sig := [[]])
      (fun _ =>
        Blocks.cons
          (fun _ =>
            Expr.let_ (opMul (.imm 1) (.imm 8)) fun pm1a =>
            Expr.let_ (opAdd (.var mPtr) (.var pm1a.fst)) fun pm1 =>
            Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun pnf1 =>
            Expr.store (t := i64) (.var pnf1.fst) (.var pm1.fst)
            (Expr.let_ (opMul (.imm 6) (.imm 8)) fun pm6a =>
            Expr.let_ (opAdd (.var mPtr) (.var pm6a.fst)) fun pm6 =>
            Expr.store (t := i64) (.var offNext) (.var pm6.fst)
            (Expr.ret (.imm (t := i64) 1, ()))))
          Blocks.nil)
      fun Jend =>
        Expr.let_ (opCmp .eq (.var skind) (.imm 0)) fun pK0 =>
        Expr.jnz (.var pK0.fst)
          (Expr.group (sig := [[i64]])
            (fun _ =>
              Blocks.cons
                (fun pOc =>
                  Expr.let_ (opMul (.var dbaseBv) (.imm 8)) fun pd0a =>
                  Expr.let_ (opAdd (.var facts) (.var pd0a.fst)) fun pd0 =>
                  Expr.store (t := i64) (.imm 0) (.var pd0.fst)
                  (Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun pd1a =>
                  Expr.let_ (opMul (.var pd1a.fst) (.imm 8)) fun pd1b =>
                  Expr.let_ (opAdd (.var facts) (.var pd1b.fst)) fun pd1 =>
                  Expr.store (t := i64) (.imm 0) (.var pd1.fst)
                  (Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun pd2a =>
                  Expr.let_ (opMul (.var pd2a.fst) (.imm 8)) fun pd2b =>
                  Expr.let_ (opAdd (.var facts) (.var pd2b.fst)) fun pd2 =>
                  Expr.store (t := i64) (.var pOc.fst) (.var pd2.fst)
                  (Expr.jump Jend.fst ()))))
                Blocks.nil)
            fun Joc =>
              Expr.let_ (opCmp .eq (.var pCneg.fst) (.imm 0)) fun pCn0 =>
              Expr.jnz (.var pCn0.fst)
                (Expr.group (sig := [[i64]])
                  (fun _ =>
                    Blocks.cons (fun p => Expr.jump Joc.fst (.var p.fst, ())) Blocks.nil)
                  fun Joc1 =>
                    Expr.let_ (opCmp .ne (.var pCr.fst) (.imm 0)) fun pCrn =>
                    Expr.jnz (.var pCrn.fst)
                      (Expr.let_ (opCmp .uge (.var pCq.fst) (.imm (t := i64) 0x7fffffffffffffff#64))
                        fun pCqOvf =>
                      Expr.jnz (.var pCqOvf.fst) eDivRet0
                      (Expr.let_ (opAdd (.var pCq.fst) (.imm 1)) fun pCq1 =>
                      Expr.jump Joc1.fst (.var pCq1.fst, ())))
                      (Expr.jump Joc1.fst (.var pCq.fst, ())))
                (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
                  (.imm 0, .var pCq.fst, ()) } fun pNcq =>
                Expr.jump Joc.fst (.var pNcq.fst, ())))
          (Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => Expr.jump Jend.fst ()) Blocks.nil)
            fun Jend1 =>
              Expr.let_ (opCmp .eq (.var skind) (.imm 1)) fun pK1 =>
              Expr.jnz (.var pK1.fst)
                (Expr.let_ (opCmp .ne (.var pCr.fst) (.imm 0)) fun pCrn =>
                Expr.jnz (.var pCrn.fst) eDivRet0
                (Expr.let_ (opMul (.var dbaseBv) (.imm 8)) fun pd0a =>
                Expr.let_ (opAdd (.var facts) (.var pd0a.fst)) fun pd0 =>
                Expr.store (t := i64) (.imm 1) (.var pd0.fst)
                (Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun pd1a =>
                Expr.let_ (opMul (.var pd1a.fst) (.imm 8)) fun pd1b =>
                Expr.let_ (opAdd (.var facts) (.var pd1b.fst)) fun pd1 =>
                Expr.store (t := i64) (.imm 0) (.var pd1.fst)
                (Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun pd2a =>
                Expr.let_ (opMul (.var pd2a.fst) (.imm 8)) fun pd2b =>
                Expr.let_ (opAdd (.var facts) (.var pd2b.fst)) fun pd2 =>
                eNegIfNe0 pCneg.fst pCq.fst fun pOc =>
                  Expr.store (t := i64) (.var pOc.fst) (.var pd2.fst)
                  (Expr.jump Jend1.fst ())))))
                (Expr.let_ (opCmp .ne (.var pCr.fst) (.imm 0)) fun pCrn =>
                Expr.jnz (.var pCrn.fst) eDivRet0
                (Expr.let_ { sig := [i64, i64], code := OpCode.urem 64, args :=
                  (.var sdiv, .var d, ()) } fun pSdr =>
                Expr.let_ (opCmp .ne (.var pSdr.fst) (.imm 0)) fun pSdrn =>
                Expr.jnz (.var pSdrn.fst) eDivRet0
                (Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64, args :=
                  (.var sdiv, .var d, ()) } fun pNd =>
                Expr.let_ (opCmp .eq (.var pNd.fst) (.imm 0)) fun pNd0 =>
                Expr.jnz (.var pNd0.fst) eDivRet0
                (Expr.let_ (opMul (.var dbaseBv) (.imm 8)) fun pd0a =>
                Expr.let_ (opAdd (.var facts) (.var pd0a.fst)) fun pd0 =>
                Expr.store (t := i64) (.imm 2) (.var pd0.fst)
                (Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun pd1a =>
                Expr.let_ (opMul (.var pd1a.fst) (.imm 8)) fun pd1b =>
                Expr.let_ (opAdd (.var facts) (.var pd1b.fst)) fun pd1 =>
                Expr.store (t := i64) (.var pNd.fst) (.var pd1.fst)
                (Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun pd2a =>
                Expr.let_ (opMul (.var pd2a.fst) (.imm 8)) fun pd2b =>
                Expr.let_ (opAdd (.var facts) (.var pd2b.fst)) fun pd2 =>
                eNegIfNe0 pCneg.fst pCq.fst fun pOc =>
                  Expr.store (t := i64) (.var pOc.fst) (.var pd2.fst)
                  (Expr.jump Jend1.fst ()))))))))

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
    have hle := Nat.mul_le_mul_right stride (show idx + 1 ≤ nFacts by omega)
    rw [decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega)),
      decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega)),
      decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
    exact hPres idx hidx
  · unfold decodeFastFact; dsimp only
    rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
      getD0_set_self _ _ _ (by omega)]
  · unfold decodeFastFact; dsimp only
    rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_self _ _ _ (by simp; omega)]
  · unfold decodeFastFact; dsimp only
    rw [getD0_set_self _ _ _ (by simp; omega)]
  · intro u hu
    rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
      getD0_set_ne _ _ _ _ (by omega)]
    exact hCoeffs u hu

private theorem ceildiv_fast_sound_post {fsV fs0 fs' : List (BitVec 64)}
    {mPtr facts skind sdiv sc d : BitVec 64} {ms : List (BitVec 64)}
    {nVars nFacts stride srcId : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    (hsrcLt : srcId < nFacts) (hdPos : 0 < d.toNat)
    (hsrcKind : (decodeFastFact fs0 nVars stride srcId).kind = skind.toNat)
    (hsrcDiv : (decodeFastFact fs0 nVars stride srcId).div = Int.ofNat sdiv.toNat)
    (hsrcConst : (decodeFastFact fs0 nVars stride srcId).const = sc.toInt)
    (hfl : fs'.length = fsV.length)
    (hm' : (array64 mPtr ms ⋆ array64 facts fs' ⋆ R) m')
    (hp' : ∀ idx, idx < nFacts →
      decodeFastFact fs' nVars stride idx = decodeFastFact fs0 nVars stride idx)
    (hk' : (decodeFastFact fs' nVars stride nFacts).kind = skind.toNat)
    (hc' : ∀ u, u < nVars →
      (fs0.getD (srcId * stride + 3 + u) 0#64).toInt =
        Int.ofNat d.toNat * (fs'.getD (nFacts * stride + 3 + u) 0#64).toInt)
    (hbody : (skind.toNat = 0 ∧ (decodeFastFact fs' nVars stride nFacts).const =
        ceilDivInt sc.toInt (Int.ofNat d.toNat)) ∨
      (skind.toNat = 1 ∧ sc.toInt =
        Int.ofNat d.toNat * (decodeFastFact fs' nVars stride nFacts).const) ∨
      (skind.toNat = 2 ∧
        sc.toInt = Int.ofNat d.toNat * (decodeFastFact fs' nVars stride nFacts).const ∧
        Int.ofNat sdiv.toNat = Int.ofNat d.toNat *
          (decodeFastFact fs' nVars stride nFacts).div ∧
        0 < (decodeFastFact fs' nVars stride nFacts).div)) :
    ∃ fs'' : List (BitVec 64),
      fs''.length = fsV.length ∧ (array64 mPtr ms ⋆ array64 facts fs'' ⋆ R) m' ∧
      (∀ idx, idx < nFacts →
        decodeFastFact fs'' nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
      ∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs0 nVars stride idx).holds ctx) →
        (decodeFastFact fs'' nVars stride nFacts).holds ctx := by
  refine ⟨fs', hfl, hm', hp', fun ctx hAll => ?_⟩
  refine ceilDiv_sound ctx (decodeFastFact fs0 nVars stride srcId)
    (decodeFastFact fs' nVars stride nFacts) (Int.ofNat d.toNat)
    (show (0 : Int) < (d.toNat : Int) by omega)
    (hAll srcId hsrcLt) (by rw [hk', hsrcKind])
    (by simp [decodeFastFact_coeffs_length])
    (fun v hv => by
      have hvN : v < nVars := by simpa [decodeFastFact_coeffs_length] using hv
      simp only [decodeFastFact, List.getElem_map, List.getElem_range]; exact hc' v hvN) ?_
  rw [hsrcKind, hsrcConst, hsrcDiv]; exact hbody

private theorem ceildiv_fast_kind0_toInt {sc d cm : BitVec 64}
    (hdPos : 0 < d.toNat) (hscNe : sc ≠ 0x8000000000000000#64)
    (hcm : cm = if (sc >>> 63#64) ≠ 0#64 then 0#64 - sc else sc) :
    (sc >>> 63#64 = 0#64 → cm % d ≠ 0#64 →
      ¬ (0x7fffffffffffffff#64 : BitVec 64).toNat ≤ (cm / d).toNat →
      (cm / d + 1#64).toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat)) ∧
    (sc >>> 63#64 = 0#64 → cm % d = 0#64 →
      (cm / d).toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat)) ∧
    (sc >>> 63#64 ≠ 0#64 →
      (0#64 - cm / d).toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat)) := by
  have ⟨_, hcmagLt, hscInt⟩ := bv64_signed_mag sc hscNe
  have hcqVal : (cm / d).toNat = cm.toNat / d.toNat := BitVec.toNat_udiv
  have hcrVal : (cm % d).toNat = cm.toNat % d.toNat := BitVec.toNat_umod
  have hcmLt : cm.toNat < 2 ^ 63 := by rw [hcm]; exact hcmagLt
  have hcqLt : (cm / d).toNat < 2 ^ 63 := by
    rw [hcqVal]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcmLt
  have hdIntPos : (0 : Int) < Int.ofNat d.toNat := Int.ofNat_lt.mpr hdPos
  refine ⟨fun hcn0 hcrNe hNotGe => ?_, fun hcn0 hcrEq => ?_, fun hcnNe => ?_⟩
  · have hcqLtMax : (cm / d).toNat < 0x7fffffffffffffff := by
      have hm : (0x7fffffffffffffff#64 : BitVec 64).toNat = 0x7fffffffffffffff := rfl; omega
    have haddNat : (cm / d + 1#64).toNat = cm.toNat / d.toNat + 1 :=
      (bv64_add1_toNat (cm / d) (by omega)).trans (by rw [hcqVal])
    have haddInt : (cm / d + 1#64).toInt = Int.ofNat (cm.toNat / d.toNat) + 1 := by
      rw [bv64_toInt_of_lt_pow63 _ (by omega), haddNat]; rfl
    have hscNonneg : sc.toInt = Int.ofNat cm.toNat := by rw [hscInt, hcm]; simp [hcn0]
    have hdm : sc.toInt = Int.ofNat (cm.toNat / d.toNat) * Int.ofNat d.toNat +
        Int.ofNat (cm.toNat % d.toNat) := by
      rw [hscNonneg]
      have hdiv : cm.toNat / d.toNat * d.toNat + cm.toNat % d.toNat = cm.toNat := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod cm.toNat d.toNat
      exact (congrArg Int.ofNat hdiv).symm
    have hcrPos : ((cm.toNat % d.toNat : Nat) : Int) ≠ 0 := fun h0 =>
      hcrNe (BitVec.eq_of_toNat_eq (by rw [hcrVal]; exact Int.ofNat.inj h0))
    rw [ceilDivInt_of_nonneg hdIntPos (Int.natCast_nonneg _)
      (Int.ofNat_lt.mpr (Nat.mod_lt cm.toNat hdPos)) hdm]
    simp only [hcrPos, ↓reduceIte, haddInt]
  · have hqInt : (cm / d).toInt = Int.ofNat (cm.toNat / d.toNat) := by
      rw [bv64_toInt_of_lt_pow63 _ hcqLt, hcqVal]
    have hscNonneg : sc.toInt = Int.ofNat cm.toNat := by rw [hscInt, hcm]; simp [hcn0]
    have hcr0 : cm.toNat % d.toNat = 0 := by
      have := congrArg BitVec.toNat hcrEq; simpa [hcrVal] using this
    have hdm : sc.toInt = Int.ofNat (cm.toNat / d.toNat) * Int.ofNat d.toNat + 0 := by
      rw [hscNonneg, Int.add_zero]
      have hdiv : cm.toNat / d.toNat * d.toNat = cm.toNat := by
        have h1 := Nat.div_add_mod cm.toNat d.toNat
        rw [hcr0, Nat.add_zero, Nat.mul_comm] at h1; exact h1
      exact (congrArg Int.ofNat hdiv).symm
    rw [ceilDivInt_of_nonneg hdIntPos (le_refl _) hdIntPos hdm]; simp [hqInt]
  · have hqInt : (0#64 - cm / d).toInt = -Int.ofNat (cm.toNat / d.toNat) := by
      rw [bv64_neg_mag_toInt _ hcqLt, hcqVal]
    have hscNeg : -sc.toInt = Int.ofNat cm.toNat := by
      rw [hscInt, hcm]; simp only [hcnNe, ↓reduceIte, Int.neg_neg]
    have hdm : -sc.toInt = Int.ofNat (cm.toNat / d.toNat) * Int.ofNat d.toNat +
        ((cm.toNat % d.toNat : Nat) : Int) := by
      rw [hscNeg]
      have hdiv : cm.toNat / d.toNat * d.toNat + cm.toNat % d.toNat = cm.toNat := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod cm.toNat d.toNat
      exact (congrArg Int.ofNat hdiv).symm
    rw [ceilDivInt_of_neg hdIntPos (Int.natCast_nonneg _)
      (Int.ofNat_lt.mpr (Nat.mod_lt cm.toNat hdPos)) hdm, hqInt]

private theorem ceildiv_fast_kind2_div {sdiv d : BitVec 64}
    (hsdrEq : sdiv % d = 0#64) (hndNe : sdiv / d ≠ 0#64) :
    Int.ofNat sdiv.toNat = Int.ofNat d.toNat * Int.ofNat (sdiv / d).toNat ∧
    (0 : Int) < Int.ofNat (sdiv / d).toNat := by
  have hsdr0 : sdiv.toNat % d.toNat = 0 := by
    have := congrArg BitVec.toNat hsdrEq; simpa [BitVec.toNat_umod] using this
  have hndPos : 0 < (sdiv / d).toNat :=
    Nat.pos_of_ne_zero fun h0 => hndNe (BitVec.eq_of_toNat_eq h0)
  refine ⟨?_, by change (0 : Int) < ((sdiv / d).toNat : Int); omega⟩
  have h1 := Nat.div_add_mod sdiv.toNat d.toNat
  have h2 : (sdiv / d).toNat = sdiv.toNat / d.toNat := BitVec.toNat_udiv
  change (sdiv.toNat : Int) = (d.toNat : Int) * (((sdiv / d).toNat : Nat) : Int)
  rw [← Int.natCast_mul, h2]; omega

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
    (hmV : (array64 mPtr ms ⋆ array64 facts fsV ⋆ R) mV) (hFail : Q (0#64, ()) mV)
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
  have hdstBnd : nFacts * stride + stride ≤ fsV.length := hfsLen ▸ mul_step_le hnfLt
  have hmaxLt : maxFacts * stride < 2 ^ 35 := by
    have := Nat.mul_le_mul hmfLe (show stride ≤ 65539 by omega); omega
  have ⟨hd0, _, hd1, hd2⟩ := bv_mul8_div8 hdbaseEq (by omega)
  have hWrite3 := fun (kW dW cW : BitVec 64) fs' hEq =>
    ceildiv_fast_write3 hstrEq hdstBnd hPres hCoeffs (kW := kW) (dW := dW) (cW := cW) (fs' := fs')
      hEq
  let P_end : Tup Val [] → Mem 64 → Prop := fun _ mE =>
    ∃ fs' : List (BitVec 64), fs'.length = fsV.length ∧
      (array64 mPtr ms ⋆ array64 facts fs' ⋆ R) mE ∧
      (∀ idx, idx < nFacts →
        decodeFastFact fs' nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
      ∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs0 nVars stride idx).holds ctx) →
        (decodeFastFact fs' nVars stride nFacts).holds ctx
  sym =>
    fsteps_nogrp
    · tactic =>
        refine wp_neg_if_ne0 ?_
        let cm := if (sc >>> 63#64) ≠ 0#64 then 0#64 - sc else sc
        have ⟨hk0PosRem, hk0PosZero, hk0Neg⟩ := ceildiv_fast_kind0_toInt hdPos hscNe (cm := cm) rfl
        sym =>
          fsteps_nogrp
          · tactic =>
              refine wp_join_tup _ _ P_end ?_ ?_
              · rintro ⟨⟩ mE ⟨fs', hfs'Len, hmE, hPres', hHolds'⟩
                sym =>
                  fsteps
                  · tactic =>
                      rename_i m3 mp3 mp3Eq hmp3 hm3 m4 mp4 mp4Eq hmp4 hm4
                      exact hOk mp4 fs' m4 (by omega) hfs'Len (by framecalc)
                        (by rw [mp4Eq, mp3Eq, hnfBv]) hPres' hHolds'
              · intro Jend hJend
                refine wp_eq_imm_jnz (fun hk0Eq => ?_) (fun hkNe0Eq => ?_)
                · have hk0 : skind.toNat = 0 := by rw [hk0Eq]; rfl
                  refine wp_join_tup _ _ (fun ⟨oc, ()⟩ m2 => mV = m2 ∧
                    oc.toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat)) ?_ ?_
                  · rintro ⟨oc, ⟨⟩⟩ m2 ⟨rfl, hoc⟩
                    sym =>
                      fsteps
                      · tactic =>
                          rename_i mA pkA pkAEq hpkA hmA mB pkB pkBEq hpkB hmB mC pkC pkCEq hpkC hmC
                          have hpkCEq : pkC = ((fsV.set (nFacts * stride) 0#64).set (nFacts *
                            stride + 1) 0#64).set (nFacts * stride + 2) oc := by
                            rw [pkCEq, pkBEq, pkAEq, hd0, hd1, hd2]
                          have ⟨hfl, hp', hk', _, hco', hc'⟩ := hWrite3 0#64 0#64 oc pkC hpkCEq
                          exact hJend () mC (ceildiv_fast_sound_post hsrcLt hdPos hsrcKind
                            hsrcDiv hsrcConst hfl (by framecalc) hp' (by rw [hk', hk0]; rfl) hc'
                            (Or.inl ⟨hk0, by rw [hco', hoc]⟩))
                  · intro Joc hJoc
                    refine wp_eq_imm_jnz (fun hcn0 => ?_)
                      (fun hcnNe => hJoc (0#64 - cm / d, ()) mV ⟨rfl, hk0Neg hcnNe⟩)
                    refine wp_join_tup _ _ (fun ⟨oc, ()⟩ m2 => mV = m2 ∧
                      oc.toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat))
                      (fun ⟨oc, ⟨⟩⟩ _ ⟨rfl, hoc⟩ => hJoc (oc, ()) mV ⟨rfl, hoc⟩) ?_
                    intro Joc1 hJoc1
                    sym =>
                      fsteps_nogrp
                      · tactic => exact hFail
                      · tactic =>
                          exact hJoc1 (cm / d + 1#64, ()) mV
                            ⟨rfl, hk0PosRem hcn0 (by assumption) (by assumption)⟩
                      · tactic =>
                          exact hJoc1 (cm / d, ()) mV ⟨rfl, hk0PosZero hcn0 (by assumption)⟩
                · have hkNe0 : skind.toNat ≠ 0 := fun h0 => hkNe0Eq (BitVec.eq_of_toNat_eq h0)
                  refine wp_join_tup _ _ P_end (fun _ mE h => hJend () mE h) ?_
                  intro Jend1 hJend1
                  refine wp_eq_imm_jnz (fun hk1Eq => ?_) (fun hkNe1Eq => ?_)
                  · have hk1 : skind.toNat = 1 := by rw [hk1Eq]; rfl
                    sym =>
                      fsteps_nogrp
                      · tactic => exact hFail
                      · tactic =>
                          rename_i mA pkA pkAEq hpkA hmA mB pkB pkBEq hpkB hmB
                          have hcr0 : cm.toNat % d.toNat = 0 := by
                            have := congrArg BitVec.toNat (by assumption : cm % d = 0#64)
                            simpa [BitVec.toNat_umod] using this
                          refine wp_neg_if_ne0 ?_
                          sym =>
                            fsteps
                            · tactic =>
                                rename_i mC pkC pkCEq hpkC hmC
                                let ov := if (sc >>> 63#64) ≠ 0#64 then 0#64 - cm / d else cm / d
                                have hpkCEq : pkC = ((fsV.set (nFacts * stride) 1#64).set
                                    (nFacts * stride + 1) 0#64).set (nFacts * stride + 2) ov := by
                                  rw [pkCEq, pkBEq, pkAEq, hd0, hd1, hd2]; rfl
                                have ⟨hfl, hp', hk', _, hco', hc'⟩ :=
                                  hWrite3 1#64 0#64 ov pkC hpkCEq
                                refine hJend1 () mC (ceildiv_fast_sound_post hsrcLt hdPos
                                  hsrcKind hsrcDiv hsrcConst hfl (by framecalc) hp'
                                  (by rw [hk', hk1]; rfl) hc' (Or.inr (Or.inl ⟨hk1, ?_⟩)))
                                rw [hco']; exact bv64_sdiv_exact_toInt sc d hscNe hcr0
                  · have hk2 : skind.toNat = 2 := by
                      have hne1 : skind.toNat ≠ 1 := fun h1 => hkNe1Eq (BitVec.eq_of_toNat_eq h1)
                      omega
                    sym =>
                      fsteps_nogrp
                      · tactic => exact hFail
                      · tactic => exact hFail
                      · tactic => exact hFail
                      · tactic =>
                          rename_i mA pkA pkAEq hpkA hmA mB pkB pkBEq hpkB hmB
                          have hcr0 : cm.toNat % d.toNat = 0 := by
                            have := congrArg BitVec.toNat (by assumption : cm % d = 0#64)
                            simpa [BitVec.toNat_umod] using this
                          have ⟨hdivEq, hndPos⟩ :=
                            ceildiv_fast_kind2_div (sdiv := sdiv) (d := d)
                              (by assumption) (by assumption)
                          refine wp_neg_if_ne0 ?_
                          sym =>
                            fsteps
                            · tactic =>
                                rename_i mC pkC pkCEq hpkC hmC
                                let ov := if (sc >>> 63#64) ≠ 0#64 then 0#64 - cm / d else cm / d
                                have hpkCEq : pkC = ((fsV.set (nFacts * stride) 2#64).set
                                    (nFacts * stride + 1) (sdiv / d)).set
                                    (nFacts * stride + 2) ov := by
                                  rw [pkCEq, pkBEq, pkAEq, hd0, hd1, hd2]; rfl
                                have ⟨hfl, hp', hk', hd', hco', hc'⟩ :=
                                  hWrite3 2#64 (sdiv / d) ov pkC hpkCEq
                                refine hJend1 () mC (ceildiv_fast_sound_post hsrcLt hdPos
                                  hsrcKind hsrcDiv hsrcConst hfl (by framecalc) hp'
                                  (by rw [hk', hk2]; rfl) hc'
                                  (Or.inr (Or.inr ⟨hk2, ?_, hd' ▸ hdivEq, hd' ▸ hndPos⟩)))
                                rw [hco']; exact bv64_sdiv_exact_toInt sc d hscNe hcr0

/-! ## 2. `lia_ceildiv_fast_wp` -/

/-- WP soundness of `lia_ceildiv_fast`. -/
public theorem lia_ceildiv_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaCeilDivFastSpec xs m Q X → Func.wp Γ lia_ceildiv_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, R, hcw, hcsLt, hmsLen, hnvLe, hmfLe, hmfPos, hnfLe, hstrEq, hfsLen, hoffLe, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat; let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  have ⟨hms0, _, hms1, hms2, _, _, hms5, hms6, _⟩ := fast_meta_idx ms hmsLen
  have hFail0 : ∀ (fs' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ R) m' → Q (0#64, ()) m' :=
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
          have h1 : ¬ (ms[16 / 8]'(by omega)).toNat ≤ (ms[8 / 8]'(by omega)).toNat := by assumption
          rw [hms1, hms2] at h1; dsimp only [nFacts, maxFacts]; omega
        have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
        have hoff2 : off0 + 2 ≤ cs.length := by
          have h2 : BitVec.toNat (OfNat.ofNat 2 : BitVec 64) = 2 := rfl
          have hnot : ¬ cwords.toNat < ((ms[48 / 8]'(by omega)).toNat + 2) % 2 ^ 64 := by
            simpa only [h2] using (by assumption :
              ¬ cwords.toNat < ((ms[48 / 8]'(by omega)).toNat +
                BitVec.toNat (OfNat.ofNat 2 : BitVec 64)) % 2 ^ 64)
          rw [hms6] at hnot; omega
        have ⟨hc80, hcr0, hc81, _⟩ := bv_mul8_div8 (x := ms.getD 6 0#64) rfl hoffLt58
        have hcr1 := nat_add_k_mul8_div8 (ms.getD 6 0#64).toNat 1 (by omega)
        let srcIdBv := cs[off0]'(by omega); let d := cs[off0 + 1]'(by omega)
        have hsrcLt : srcIdBv.toNat < nFacts := by
          have h : ¬ (ms[8 / 8]'(by omega)).toNat ≤ (cs[off0]'(by omega)).toNat := by
            simpa only [hms6, hcr0] using (by assumption :
              ¬ (ms[8 / 8]'(by omega)).toNat ≤
                (cs[(ms[48 / 8]'(by omega)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                  rw [hms6, hcr0]; omega)).toNat)
          rw [hms1] at h; dsimp only [srcIdBv, nFacts]; omega
        have hdPos : 0 < d.toNat := by
          have h : cs[off0 + 1]'(by omega) ≠ 0 := by
            simpa only [hms6, hcr1] using (by assumption :
              cs[((ms[48 / 8]'(by omega)).toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                rw [hms6, hcr1]; omega) ≠ 0)
          exact Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
        have ⟨hsbaseEq, hsbaseBnd, _, _, _⟩ := fast_slot_mul_props srcIdBv (ms[40 / 8]'(by omega))
          nVars srcIdBv.toNat maxFacts stride fs.length hnvLe hmfLe hstrEq (by omega) hfsLen rfl
          (by rw [hms5])
        have ⟨hdbaseEq, hdbaseBnd, _, _, _⟩ := fast_slot_mul_props (ms[8 / 8]'(by omega))
          (ms[40 / 8]'(by omega)) nVars nFacts maxFacts stride fs.length hnvLe hmfLe hstrEq hnfLt
          hfsLen (by rw [hms1]) (by rw [hms5])
        have hmaxLt : maxFacts * stride < 2 ^ 35 := by
          have := Nat.mul_le_mul hmfLe (show stride ≤ 65539 by omega)
          dsimp only [maxFacts]; omega
        dsimp only [maxFacts, stride] at hmaxLt
        have hsbLt58 : srcIdBv.toNat * stride < 2 ^ 58 := by
          have := Nat.mul_le_mul_right stride (show srcIdBv.toNat ≤ maxFacts by omega)
          dsimp only [maxFacts, stride] at this; omega
        have hdbLt58 : nFacts * stride < 2 ^ 58 := by
          have := Nat.mul_le_mul_right stride (show nFacts ≤ maxFacts by omega)
          dsimp only [maxFacts, stride] at this; omega
        have hsrcMatch : cs[(ms[48 / 8]'(by omega) * 8#64).toNat / 8]'(by
            rw [hms6, hc80]; omega) = srcIdBv :=
          getElem_eq_idx64 cs _ _ (by rw [hms6]; exact hc80)
        have hdMatch : cs[((ms[48 / 8]'(by omega) + 1#64) * 8#64).toNat / 8]'(by
            rw [hms6, hc81]; omega) = d :=
          getElem_eq_idx64 cs _ _ (by rw [hms6]; exact hc81)
        simp only [hsrcMatch, hdMatch]
        clear hsrcMatch hdMatch
        generalize hsbaseV : srcIdBv * ms[40 / 8]'(by omega) = sbaseBv at hsbaseEq ⊢
        generalize hdbaseV : ms[8 / 8]'(by omega) * ms[40 / 8]'(by omega) = dbaseBv at hdbaseEq ⊢
        have ⟨hsb0', hsb0, hsb1, hsb2'⟩ := bv_mul8_div8 hsbaseEq hsbLt58
        have hsb2 : (sbaseBv.toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
            srcIdBv.toNat * stride + 2 := by
          rw [hsbaseEq]; exact nat_add_k_mul8_div8 (srcIdBv.toNat * stride) 2 (by omega)
        have hlt0 : srcIdBv.toNat * stride < fs.length :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega)) hsbaseBnd
        have hlt1 : srcIdBv.toNat * stride + 1 < fs.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) _) hsbaseBnd
        have hlt2 : srcIdBv.toNat * stride + 2 < fs.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) _) hsbaseBnd
        sym =>
          fsteps_nogrp
          · tactic => exact hFail0 fs m rfl hm
          · tactic => exact hFail0 fs m rfl hm
          · tactic =>
              let skind := fs[srcIdBv.toNat * stride]'hlt0
              let sdiv := fs[srcIdBv.toNat * stride + 1]'hlt1
              let sc := fs[srcIdBv.toNat * stride + 2]'hlt2
              have hskLe : skind.toNat ≤ 2 := by
                have h2 : BitVec.toNat (OfNat.ofNat 2 : BitVec 64) = 2 := rfl
                have h : ¬ BitVec.toNat (OfNat.ofNat 2 : BitVec 64) < (fs[srcIdBv.toNat *
                  stride]'hlt0).toNat := by
                  simpa only [hsb0] using (by assumption :
                    ¬ BitVec.toNat (OfNat.ofNat 2 : BitVec 64) <
                      (fs[sbaseBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(hsb0.symm ▸ hlt0)).toNat)
                dsimp only [skind]; omega
              have hscNe : sc ≠ 0x8000000000000000#64 := by
                have h : fs[(sbaseBv.toNat + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(
                    hsb2.symm ▸ hlt2) ≠ 0x8000000000000000#64 := by assumption
                simpa only [hsb2] using h
              have hskMatch : fs[(sbaseBv * 8#64).toNat / 8]'(hsb0'.symm ▸ hlt0) = skind :=
                getElem_eq_idx64 fs _ _ hsb0'
              have hsdMatch : fs[((sbaseBv + 1#64) * 8#64).toNat / 8]'(hsb1.symm ▸ hlt1) =
                  sdiv := getElem_eq_idx64 fs _ _ hsb1
              have hscMatch : fs[((sbaseBv + 2#64) * 8#64).toNat / 8]'(hsb2'.symm ▸ hlt2) = sc :=
                getElem_eq_idx64 fs _ _ hsb2'
              simp only [hskMatch, hsdMatch, hscMatch]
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
                  ⟨fs, rfl, hm, Nat.zero_le _, fun _ _ => rfl, fun _ _ => rfl,
                    fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
              rintro Jv ⟨v, ⟨⟩⟩ mV ⟨fsV, hfsVLen, hmV, hvLe, hVPres, hSrcPres, hVdiv⟩ hVRec
              dsimp only [Blocks.get, id_eq]
              refine wp_ult_jnz (a := v) (fun hvCond => ?_) (fun hvNot => ?_)
              · have hvLt : v.toNat < nVars := by rw [hms0] at hvCond; exact hvCond
                refine lia_ceildiv_fast_coeff_step
                  (fsV := fsV) (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
                  hnvLe hstrEq hdPos hsbaseEq hdbaseEq (by rw [hfsVLen]; exact hsbaseBnd)
                  (by rw [hfsVLen]; exact hdbaseBnd) hsbLt58 hdbLt58 hvLt
                  (by framecalc) (hFail0 fsV mV hfsVLen hmV) ?_
                intro qVal m' hm' hqDiv
                have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat v (by omega)
                refine hVRec (v + 1#64, ()) m' (by dsimp only; omega)
                  ⟨fsV.set (nFacts * stride + 3 + v.toNat) qVal,
                    by simp [hfsVLen], by framecalc, by omega, ?_, ?_, ?_⟩
                · intro idx hidx
                  have hle := Nat.mul_le_mul_right stride (show idx + 1 ≤ nFacts by omega)
                  rw [decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
                  exact hVPres idx hidx
                · intro u hu
                  have hle : (srcIdBv.toNat + 1) * stride ≤ nFacts * stride :=
                    Nat.mul_le_mul_right stride (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hle
                  rw [getD0_set_ne _ _ _ _ (by omega)]; exact hSrcPres u hu
                · intro u hu
                  by_cases heq : u = v.toNat
                  · rw [heq, ← hSrcPres v.toNat hvLt, getD0_set_self _ _ _ (by omega)]; exact hqDiv
                  · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hVdiv u (by omega)
              · have hvEq : v.toNat = nVars := by rw [hms0] at hvNot; omega
                refine lia_ceildiv_fast_const_tail
                  (fs0 := fs) (nfBv := ms[8 / 8]'(by omega)) (dbaseBv := dbaseBv)
                  (skind := skind) (sdiv := sdiv) (sc := sc) (d := d)
                  (offNext := ms[48 / 8]'(by omega) + 2#64) (R := array64 cert cs ⋆ R)
                  hmsLen hnvLe hmfLe hstrEq hnfLt hsrcLt (by omega) hms1 hdbaseEq hdPos hskLe hscNe
                  (by unfold decodeFastFact; dsimp only; rw [getD0_eq_getElem _ _ (by omega)])
                  (by unfold decodeFastFact; dsimp only; rw [getD0_eq_getElem _ _ (by omega)])
                  (by unfold decodeFastFact; dsimp only; rw [getD0_eq_getElem _ _ (by omega)])
                  hVPres (fun u hu => hVdiv u (by omega))
                  (by framecalc) (hFail0 fsV mV hfsVLen hmV) ?_
                intro ms' fs' m' hms'Len hfs'Len hm' hms'Eq hFPres hFholds
                refine hQ 1#64 ms' fs' m' (Or.inr rfl) hms'Len (by omega) (by framecalc) fun _ => ?_
                have hoffN : (ms[48 / 8]'(by omega) + 2#64).toNat = off0 + 2 := by
                  rw [hms6]; exact bv64_add_k_toNat _ 2 (by omega)
                have ⟨hCfg, h3, h1, h6Ge, h6Le⟩ := fast_meta_set16_post ms ms'
                  (ms[48 / 8]'(by omega) + 2#64) nFacts maxFacts cs.length hmsLen rfl hnfLt hmfLe
                  (hoffN.symm ▸ Nat.le_add_right off0 2) (hoffN.symm ▸ hoff2)
                  (by rw [hms'Eq]; congr 2; rw [← hms1])
                exact ⟨⟨hms'Len, hCfg.1, hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2⟩,
                  h3, h1, hnfLt, h6Ge, h6Le, hFPres, hFholds⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
