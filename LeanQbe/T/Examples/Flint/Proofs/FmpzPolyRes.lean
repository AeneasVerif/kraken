/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyResMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyDiv
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcd
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcdMainHelpers
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proof for FLINT `fmpz_poly_resultant` (`Flint/Proofs/FmpzPolyRes.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for function `31` (`fmpz_poly_resultant`, Cohen Algorithm 3.3.7 subresultant PRS resultant) via
`subresultant_step_inv` and `qRes_eq_zPolyResultant` from `FmpzPolyResMath.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem polyIntPow_ratCast (z : Int) (k : Nat) :
    (polyIntPow z k : Rat) = (z : Rat) ^ k := by
  rw [polyIntPow_eq_pow]; induction k with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, Rat.intCast_mul, ih, Rat.pow_succ]

private theorem rat_pow_ne_zero' {a : Rat} (ha : a ≠ 0) (k : Nat) : a ^ k ≠ 0 := by
  induction k with
  | zero => rw [Rat.pow_zero]; decide
  | succ n ih => rw [Rat.pow_succ]; exact fun h => by grind

private theorem rat_one_pow (k : Nat) : (1 : Rat) ^ k = 1 := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Rat.pow_succ, ih, Rat.one_mul]

private theorem zPolyScale_len_eq {c : Int} {P Q : FmpzPoly} (hc : c ≠ 0)
    (hQn : zPolyIsNormal Q) (hPne : P ≠ []) (hSc : zPolyScale c Q = P) : Q.length = P.length := by
  have hQne : Q ≠ [] := fun h => by
    rw [h] at hSc; simp [zPolyScale, zPolyNormalise] at hSc; exact hPne hSc
  have hml := zPolyMul_lead_length (zPolyIsNormal_of_last_ne_zero (p := [c]) (Or.inr (by simpa)))
    hQn (by simp) hQne
  rw [← zPolyScale_eq_mul_const, hSc] at hml; simp at hml; omega

public section

/-! ## 1. Pure Resultant Base-Case & Exit Algebraic Helpers -/

theorem zPolyResultant_zero_left (B : FmpzPoly) : zPolyResultant [] B = 0 := by
  have h := qRes_eq_zPolyResultant [] B
  unfold qRes at h; simp at h; exact Rat.intCast_inj.mp h.symm

theorem zPolyResultant_zero_right (A : FmpzPoly) : zPolyResultant A [] = 0 := by
  have h := qRes_eq_zPolyResultant A []
  unfold qRes at h; simp only [zPolyNormalise] at h
  generalize zPolyNormalise A = aN at h
  cases aN with
  | nil => exact Rat.intCast_inj.mp h.symm
  | cons _ _ => exact Rat.intCast_inj.mp h.symm

theorem zPolyResultant_const_left {a0 : Int} {B : FmpzPoly} (ha0 : a0 ≠ 0)
    (hBnorm : zPolyIsNormal B) (hBne : B ≠ []) :
    zPolyResultant [a0] B = polyIntPow a0 (B.length - 1) := by
  have h := qRes_eq_zPolyResultant [a0] B
  have hnormA : zPolyNormalise [a0] = [a0] := by simp [zPolyNormalise, ha0]
  unfold qRes at h; rw [hnormA, ← hBnorm] at h
  cases hB : B with
  | nil => exact absurd hB hBne
  | cons b0 tl =>
    cases tl with
    | nil =>
      simp only [hB, List.length_singleton, Nat.sub_self, polyIntPow] at h ⊢
      exact Rat.intCast_inj.mp (by simpa using h.symm)
    | cons b1 rest =>
      simp only [hB, List.length_cons, Nat.add_sub_cancel] at h ⊢
      exact Rat.intCast_inj.mp (by rw [← h, polyIntPow_ratCast])

theorem zPolyResultant_const_right {A : FmpzPoly} {b0 : Int} (hb0 : b0 ≠ 0)
    (hAnorm : zPolyIsNormal A) (hAne : A ≠ []) :
    zPolyResultant A [b0] = polyIntPow b0 (A.length - 1) := by
  have h := qRes_eq_zPolyResultant A [b0]
  have hnormB : zPolyIsNormal [b0] := by simp [zPolyIsNormal, zPolyNormalise, hb0]
  have hsw := qRes_swap hAnorm hnormB
  have hdeg0 : (A.length - 1) * ([b0].length - 1) = 0 := by simp
  rw [hdeg0] at hsw; simp only [Nat.zero_mod, ↓reduceIte, Rat.one_mul] at hsw
  have h1 := zPolyResultant_const_left hb0 hAnorm hAne
  have h2 := qRes_eq_zPolyResultant [b0] A
  exact Rat.intCast_inj.mp (by rw [← h, ← hsw, h2, h1])

theorem qRes_eq_zero_of_pseudoRem_zero {u v : FmpzPoly}
    (hu : zPolyIsNormal u) (hv : zPolyIsNormal v) (hv2 : 2 ≤ v.length) (huv : v.length ≤ u.length)
    (hpr : zPolyPseudoRemSpec [] u v) : qRes u v = 0 := by
  obtain ⟨_, _, _, q, hq⟩ := hpr
  rw [← hu, ← hv] at hq
  have hvne : v ≠ [] := by cases v with | nil => simp at hv2 | cons _ _ => simp
  have hlbNz : zPolyLead v ≠ 0 := zPolyLead_ne_zero (by rwa [← hv])
  have hcNz : polyIntPow (zPolyLead v) (if u.length < v.length then 0 else u.length - v.length + 1)
      ≠ 0 := by rw [polyIntPow_eq_pow]; exact Int.pow_ne_zero hlbNz
  exact (qRes_pseudoRem (r := []) hcNz hu hv rfl hv2 huv (Or.inl rfl) hq).1 rfl

theorem zPolyResultant_init_rel {A B U0 V0 : FmpzPoly} {ca cb : Int} {negSign : BitVec 64}
    (hAnorm : zPolyIsNormal A) (hBnorm : zPolyIsNormal B)
    (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length) (hcaNz : ca ≠ 0) (hcbNz : cb ≠ 0)
    (hU0norm : zPolyIsNormal U0) (hV0norm : zPolyIsNormal V0)
    (hCase : (B.length ≤ A.length ∧ negSign = 0#64 ∧ zPolyScale ca U0 = A ∧ zPolyScale cb V0 = B) ∨
      (A.length < B.length ∧
       negSign = (if (A.length - 1) % 2 = 1 ∧ (B.length - 1) % 2 = 1 then 1#64 else 0#64) ∧
       zPolyScale cb U0 = B ∧ zPolyScale ca V0 = A)) :
    let tZ := polyIntPow ca (B.length - 1) * polyIntPow cb (A.length - 1)
    let sgn0 : Rat := if negSign = 0#64 then 1 else -1
    tZ ≠ 0 ∧ (zPolyResultant A B : Rat) = (tZ : Rat) * (sgn0 * qRes U0 V0) := by
  have hAne : A ≠ [] := by cases A with | nil => simp at hA2 | cons _ _ => simp
  have hBne : B ≠ [] := by cases B with | nil => simp at hB2 | cons _ _ => simp
  have htNz : polyIntPow ca (B.length - 1) * polyIntPow cb (A.length - 1) ≠ 0 := by
    rw [polyIntPow_eq_pow, polyIntPow_eq_pow]
    exact Int.mul_ne_zero (Int.pow_ne_zero hcaNz) (Int.pow_ne_zero hcbNz)
  refine ⟨htNz, ?_⟩
  rw [← qRes_eq_zPolyResultant, Rat.intCast_mul, polyIntPow_ratCast, polyIntPow_ratCast]
  rcases hCase with ⟨_, rfl, hscA, hscB⟩ | ⟨_, rfl, hscB, hscA⟩
  · have hUlen := zPolyScale_len_eq hcaNz hU0norm hAne hscA
    have hVlen := zPolyScale_len_eq hcbNz hV0norm hBne hscB
    have hU0ne : U0 ≠ [] := fun h => by rw [h] at hUlen; simp at hUlen; omega
    have hV0ne : V0 ≠ [] := fun h => by rw [h] at hVlen; simp at hVlen; omega
    simp only [↓reduceIte, Rat.one_mul]
    rw [← hscA, ← hscB,
      qRes_scale_left hcaNz hU0norm (by rw [hscB]; exact hBnorm) hU0ne (by rw [hscB]; exact hBne),
      qRes_scale_right hcbNz hU0norm hV0norm hU0ne hV0ne, hUlen, hscB]; grind
  · have hUlen := zPolyScale_len_eq hcbNz hU0norm hBne hscB
    have hVlen := zPolyScale_len_eq hcaNz hV0norm hAne hscA
    have hU0ne : U0 ≠ [] := fun h => by rw [h] at hUlen; simp at hUlen; omega
    have hV0ne : V0 ≠ [] := fun h => by rw [h] at hVlen; simp at hVlen; omega
    have hsw := qRes_swap hBnorm hAnorm
    have hpar : (if ((B.length - 1) * (A.length - 1)) % 2 = 0 then (1 : Rat) else -1) =
        (if (if (A.length - 1) % 2 = 1 ∧ (B.length - 1) % 2 = 1 then 1#64 else 0#64) = 0#64
          then (1 : Rat) else -1) := by
      have haLt : (A.length - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hbLt : (B.length - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [Nat.mul_mod]
      by_cases ha : (A.length - 1) % 2 = 1 <;> by_cases hb : (B.length - 1) % 2 = 1
      · simp [ha, hb]
      · have hb0 : (B.length - 1) % 2 = 0 := by omega
        simp [ha, hb0]
      · have ha0 : (A.length - 1) % 2 = 0 := by omega
        simp [hb, ha0]
      · have ha0 : (A.length - 1) % 2 = 0 := by omega
        have hb0 : (B.length - 1) % 2 = 0 := by omega
        simp [ha0, hb0]
    rw [hsw, hpar, ← hscB, ← hscA,
      qRes_scale_left hcbNz hU0norm (by rw [hscA]; exact hAnorm) hU0ne (by rw [hscA]; exact hAne),
      qRes_scale_right hcaNz hU0norm hV0norm hU0ne hV0ne, hUlen, hscA]; grind

theorem zPolyResultant_final_eq {A B UL : FmpzPoly} {c0 hZ rvZ tZ : Int}
    {sgn0 sgn : Rat} {resZ : Int}
    (hULnorm : zPolyIsNormal UL) (hUL2 : 2 ≤ UL.length) (hc0Nz : c0 ≠ 0) (hhNz : hZ ≠ 0)
    (hInit : (zPolyResultant A B : Rat) =
      (tZ : Rat) * (sgn0 * qRes UL [c0] / (hZ : Rat) ^ (UL.length - 2)))
    (hInvEq : sgn0 = sgn)
    (hDiv : rvZ * polyIntPow hZ (UL.length - 2) = polyIntPow c0 (UL.length - 1))
    (hRes : (resZ : Rat) = sgn * ((rvZ * tZ : Int) : Rat)) :
    resZ = zPolyResultant A B := by
  have hqResC : qRes UL [c0] = (c0 : Rat) ^ (UL.length - 1) := by
    have h1 := zPolyResultant_const_right hc0Nz hULnorm
      (by cases UL with | nil => simp at hUL2 | cons _ _ => simp)
    rw [qRes_eq_zPolyResultant, h1, polyIntPow_ratCast]
  have hdenNz : (hZ : Rat) ^ (UL.length - 2) ≠ 0 :=
    rat_pow_ne_zero' (fun h0 => hhNz (Rat.intCast_inj.mp h0)) _
  have hd := congrArg (fun z : Int => (z : Rat)) hDiv
  rw [Rat.intCast_mul, polyIntPow_ratCast, polyIntPow_ratCast] at hd
  apply Rat.intCast_inj.mp
  rw [hRes, Rat.intCast_mul, hInit, hInvEq, hqResC]; grind

end

/-! ## 2. Private Modular AST Builders & WP Phase Helpers -/

private abbrev resDivPairExpr (ctx arena uP vP src1 src2 c1 c2 savedTop negSign : BitVec 64)
    (jUV : Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
    .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ()))) .nil) fun jFail =>
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_scalar_divexact_fmpz"
    (Arg.var ctx, Arg.var uP, Arg.var src1, Arg.var c1, ()) fun r1 =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
  .jnz (Arg.var b1.1) (.jump jFail.1 ())
    (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_scalar_divexact_fmpz"
       (Arg.var ctx, Arg.var vP, Arg.var src2, Arg.var c2, ()) fun r2 =>
     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
             args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
     .jnz (Arg.var b2.1) (.jump jFail.1 ()) (.jump jUV (Arg.var negSign, ())))

private abbrev resPowDivExactExpr (pool arena remP base1 base2 exp1 savedTop : BitVec 64)
    (onOk : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_pow_bi"
    (Arg.var pool, Arg.var base1, Arg.var exp1, ()) fun pNum =>
  .let_ { sig := [i64, i64], code := OpCode.sub i64,
          args := (Arg.var exp1, Arg.imm 1, ()) } fun pEm1 =>
  .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_pow_bi"
    (Arg.var pool, Arg.var base2, Arg.var pEm1.1, ()) fun pDen =>
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
    .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ()))) .nil) fun jF1 =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var pNum.1, Arg.imm 0, ()) } fun b1 =>
  .jnz (Arg.var b1.1) (.jump jF1.1 ())
    (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
             args := (Arg.var pDen.1, Arg.imm 0, ()) } fun b2 =>
     .jnz (Arg.var b2.1) (.jump jF1.1 ())
       (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
          (Arg.var pool, Arg.var pNum.1, Arg.var pDen.1, Arg.var remP, ()) fun pQ =>
        .group (sig := [[]]) (fun _ => .cons (fun _ =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
          .store (Arg.var (t := i64) savedTop) (Arg.var pa.1)
            (.ret (Arg.imm 0, ()))) .nil) fun jF2 =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var pQ.1, Arg.imm 0, ()) } fun b3 =>
        .jnz (Arg.var b3.1) (.jump jF2.1 ())
          (.load i64 (Arg.var remP) fun ldRem =>
           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var ldRem, Arg.imm 1, ()) } fun b4 =>
           .jnz (Arg.var b4.1) (.jump jF2.1 ()) (onOk pQ))))

private abbrev resUpdateHExpr (pool arena remP dVal gNew hOld nsNew savedTop loopTop : BitVec 64)
    (jLoop : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _ => .cons (fun pH =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arena, Arg.imm 8, ()) } fun pa2 =>
    .store (Arg.var (t := i64) loopTop) (Arg.var pa2.1)
      (.jump jLoop (Arg.var nsNew, Arg.var gNew, Arg.var pH.1, ()))) .nil) fun jH =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var dVal, Arg.imm 1, ()) } fun bD1 =>
  .jnz (Arg.var bD1.1) (.jump jH.1 (Arg.var gNew, ()))
    (.group (sig := [[i64]]) (fun _ => .cons (fun pH2 =>
       .jump jH.1 (Arg.var pH2.1, ())) .nil) fun jH2 =>
     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
             args := (Arg.var dVal, Arg.imm 1, ()) } fun bDgt1 =>
     .jnz (Arg.var bDgt1.1)
       (resPowDivExactExpr pool arena remP gNew hOld dVal savedTop
         (fun pQ => .jump jH2.1 (Arg.var pQ.1, ())))
       (.jump jH2.1 (Arg.var hOld, ())))

private abbrev resLoopExitExpr (pool arena uP vP remP tH negSign hH savedTop : BitVec 64) :
    Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var uP, Arg.imm 8, ()) } fun puE =>
  .load i64 (Arg.var puE.1) fun ldUe =>
  .let_ { sig := [i64, i64], code := OpCode.sub i64,
          args := (Arg.var ldUe, Arg.imm 1, ()) } fun pDegUe =>
  .load i64 (Arg.var vP) fun ldVc =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.imm 0, Arg.imm 8, ()) } fun q0 =>
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var ldVc, Arg.var q0.1, ()) } fun q1 =>
  .load i64 (Arg.var q1.1) fun ldV0 =>
  resPowDivExactExpr pool arena remP ldV0 hH pDegUe.1 savedTop fun pRv =>
  .call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
    (Arg.var pool, Arg.var pRv.1, Arg.var tH, ()) fun pRv2 =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var pRv2.1, Arg.imm 0, ()) } fun bRv0 =>
  .jnz (Arg.var bRv0.1)
    (.let_ { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
     .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
    (.group (sig := [[i64]]) (fun _ => .cons (fun pFin =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
       .store (Arg.var (t := i64) savedTop) (Arg.var pa.1)
         (.ret (Arg.var pFin.1, ()))) .nil) fun jRet =>
     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
             args := (Arg.var negSign, Arg.imm 0, ()) } fun bNs =>
     .jnz (Arg.var bNs.1)
       (.call (as := [i64, i64]) (bs := [i64]) "bi_neg"
          (Arg.var pool, Arg.var pRv2.1, ()) fun pNeg =>
        .jump jRet.1 (Arg.var pNeg.1, ()))
       (.jump jRet.1 (Arg.var pRv2.1, ())))

private abbrev resPrsLoopExpr (ctx pool arena uP vP rP remP tH savedTop loopTop
    negSign0 : BitVec 64) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun jLoop => .cons (fun ps =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var vP, Arg.imm 8, ()) } fun pv1 =>
    .load i64 (Arg.var pv1.1) fun ldV1 =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
            args := (Arg.var ldV1, Arg.imm 1, ()) } fun bGt1 =>
    .jnz (Arg.var bGt1.1)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var uP, Arg.imm 8, ()) } fun pu1 =>
       .load i64 (Arg.var pu1.1) fun ldU1 =>
       .let_ { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var ldU1, Arg.imm 1, ()) } fun pDegU =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var vP, Arg.imm 8, ()) } fun pv2 =>
       .load i64 (Arg.var pv2.1) fun ldV2 =>
       .let_ { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var ldV2, Arg.imm 1, ()) } fun pDegV =>
       .let_ { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var pDegU.1, Arg.var pDegV.1, ()) } fun pD =>
       .group (sig := [[i64]]) (fun _ => .cons (fun pNs =>
         .call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_pseudo_rem"
           (Arg.var ctx, Arg.var rP, Arg.var uP, Arg.var vP, ()) fun rPrem =>
         .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                 args := (Arg.var rPrem.1, Arg.imm 0, ()) } fun bP0 =>
         .jnz (Arg.var bP0.1)
           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
            .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var rP, Arg.imm 8, ()) } fun pr1 =>
            .load i64 (Arg.var pr1.1) fun ldR =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var ldR, Arg.imm 0, ()) } fun bR0 =>
            .jnz (Arg.var bR0.1)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
               .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 1, ())))
              (.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_set"
                 (Arg.var arena, Arg.var uP, Arg.var vP, ()) fun rSet =>
               .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var rSet.1, Arg.imm 0, ()) } fun bS0 =>
               .jnz (Arg.var bS0.1)
                 (.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
                  .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
                 (.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_pow_bi"
                    (Arg.var pool, Arg.var ps.2.2.1, Arg.var pD.1, ()) fun pHd =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var pHd.1, Arg.imm 0, ()) } fun bHd0 =>
                  .jnz (Arg.var bHd0.1)
                    (.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
                     .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
                    (.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
                       (Arg.var pool, Arg.var ps.2.1, Arg.var pHd.1, ()) fun pDiv =>
                     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                             args := (Arg.var pDiv.1, Arg.imm 0, ()) } fun bDv0 =>
                     .jnz (Arg.var bDv0.1)
                       (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
                        .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
                       (.call (as := [i64, i64, i64, i64]) (bs := [i64])
                          "fmpz_poly_scalar_divexact_fmpz"
                          (Arg.var ctx, Arg.var vP, Arg.var rP, Arg.var pDiv.1, ()) fun rSd =>
                        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                args := (Arg.var rSd.1, Arg.imm 0, ()) } fun bSd0 =>
                        .jnz (Arg.var bSd0.1)
                          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
                           .store (Arg.var (t := i64) savedTop) (Arg.var pa.1)
                             (.ret (Arg.imm 0, ())))
                          (.load i64 (Arg.var uP) fun ldUc =>
                           .let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var uP, Arg.imm 8, ()) } fun pu2 =>
                           .load i64 (Arg.var pu2.1) fun ldUl =>
                           .let_ { sig := [i64, i64], code := OpCode.sub i64,
                                   args := (Arg.var ldUl, Arg.imm 1, ()) } fun puM1 =>
                           .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var puM1.1, Arg.imm 8, ()) } fun puO =>
                           .let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var ldUc, Arg.var puO.1, ()) } fun puA =>
                           .load i64 (Arg.var puA.1) fun ldG =>
                           resUpdateHExpr pool arena remP pD.1 ldG ps.2.2.1 pNs.1
                             savedTop loopTop jLoop.1))))))) .nil) fun jNs =>
       .let_ { sig := [i64, i64], code := OpCode.and i64,
               args := (Arg.var pDegU.1, Arg.imm 1, ()) } fun bU =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
               args := (Arg.var bU.1, Arg.imm 0, ()) } fun bUnz =>
       .jnz (Arg.var bUnz.1)
         (.let_ { sig := [i64, i64], code := OpCode.and i64,
                  args := (Arg.var pDegV.1, Arg.imm 1, ()) } fun bV =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var bV.1, Arg.imm 0, ()) } fun bVnz =>
          .jnz (Arg.var bVnz.1)
            (.let_ { sig := [i64, i64], code := OpCode.xor i64,
                     args := (Arg.var ps.1, Arg.imm 1, ()) } fun pX =>
             .jump jNs.1 (Arg.var pX.1, ()))
            (.jump jNs.1 (Arg.var ps.1, ())))
         (.jump jNs.1 (Arg.var ps.1, ())))
      (resLoopExitExpr pool arena uP vP remP tH ps.1 ps.2.2.1 savedTop)) .nil) fun jLoop =>
  .jump jLoop.1 (Arg.var negSign0, Arg.imm 3, Arg.imm 3, ())

private theorem res_div_pair_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec)
    {ctx pool arena uP vP rP remP src1 src2 c1 c2 negSign remV0 : BitVec 64}
    {st0 : PoolState} {ar0 arF : ArenaState} {P1 P2 : FmpzPoly} {c1Z c2Z : Int}
    {maxN al1 al2 : Nat} {dU dV dR d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    {jUV : Cont [i64]}
    (hwf0 : st0.Wf) (hInvF : ArenaFrameInv ar0 arF (fun k => dU k ∨ dV k ∨ dR k ∨ inRange remP 8 k))
    (_hc1Nz : c1Z ≠ 0) (_hc2Nz : c2Z ≠ 0) (hP1le : P1.length ≤ maxN) (hP2le : P2.length ≤ maxN)
    (hc1Den : BigInt.Denotes st0 c1 c1Z) (hc2Den : BigInt.Denotes st0 c2 c2Z)
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st0 arF ⋆
      WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar0.retired ⋆
      WithDom (FmpzPolyAtCap st0 src1 P1 al1) d1 ⋆
      WithDom (FmpzPolyAtCap st0 src2 P2 al2) d2 ⋆ R) m0)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF ar0 ⋆
       WithDom (FmpzPolyAtCap stF src1 P1 al1) d1 ⋆
       WithDom (FmpzPolyAtCap stF src2 P2 al2) d2 ⋆ R) mF → Q (0#64, ()) mF)
    (hOk : ∀ (stF : PoolState) (U0 V0 : FmpzPoly) (mF : Mem 64), stF.Wf → st0.Extends stF →
      zPolyIsNormal U0 → zPolyIsNormal V0 → zPolyScale c1Z U0 = P1 → zPolyScale c2Z V0 = P2 →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolyAtCap stF uP U0 maxN) dU ⋆ WithDom (FmpzPolyAtCap stF vP V0 maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAtCap stF src1 P1 al1) d1 ⋆
       WithDom (FmpzPolyAtCap stF src2 P2 al2) d2 ⋆ R) mF → jUV (negSign, ()) mF) :
    wp Γ Q X (resDivPairExpr ctx arena uP vP src1 src2 c1 c2 (BitVec.ofNat 64 ar0.top)
      negSign jUV) m0 := by
  unfold resDivPairExpr
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st0.Extends stF ∧
    (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
     WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
     WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar0.retired ⋆
     WithDom (FmpzPolyAtCap stF src1 P1 al1) d1 ⋆
     WithDom (FmpzPolyAtCap stF src2 P2 al2) d2 ⋆ R) mF) ?_ ?_
  · rintro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hstTop, hmRel⟩ := arena_release_3polys_cell (m := mF) hInvF (by framecalc using hmF)
    exact ⟨hstTop, hFail stF _ hwfF hExtF (by framecalc using hmRel)⟩
  · intro jFail hjFail
    have hneU1 : uP ≠ src1 := fmpzPolySlotCap_atCap_ne (m := m0) (by framecalc using hm0)
    refine wp_call_spec hSdiv ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st0, arF, P1, c1Z, maxN, al1, dU, d1, _, hwf0, hInvF.1, hc1Den,
      by unfold FmpzPolyUnaryCapPre; simp only [hneU1, ↓reduceIte]; framecalc using hm0, ?_⟩
    dsimp only; intro rc1 st1 ar1' al1' d1' m1 _ hwf1 hExt01 _ _ _ hNoRe1
    obtain ⟨hare, hde, hale⟩ := hNoRe1 hP1le; subst ar1' d1' al1'
    constructor; rotate_left 1
    · intro _ hmF; fbranch h10 h1Nz; rotate_left 1; · exact absurd rfl h1Nz
      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF; simp only [hneU1, ↓reduceIte] at hmF
      have hmF2 := withDom_mono_pred (P' := FmpzPolyAtCap st1 src2 P2 al2)
        (fun _ h => FmpzPolyAtCap.mono hExt01 h)
        (by framecalc using hmF : (WithDom (FmpzPolyAtCap st0 src2 P2 al2) d2 ⋆ _) m1)
      exact hjFail m1 ⟨st1, hwf1, hExt01, by framecalc using hmF2⟩
    · intro _ _ hSc1 hm1; fbranch h10 h1Nz; · exact absurd h10 (by decide)
      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1; simp only [hneU1, ↓reduceIte] at hm1
      have hm1B := withDom_mono_pred (P' := FmpzPolyAtCap st1 src2 P2 al2)
        (fun _ h => FmpzPolyAtCap.mono hExt01 h)
        (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st0 src2 P2 al2) d2 ⋆ _) m1)
      have hneV2 : vP ≠ src2 := fmpzPolySlotCap_atCap_ne (m := m1) (by framecalc using hm1B)
      refine wp_call_spec hSdiv ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st1, arF, P2, c2Z, maxN, al2, dV, d2, _, hwf1, hInvF.1,
        BigInt.Denotes.mono hExt01 hc2Den,
        by unfold FmpzPolyUnaryCapPre; simp only [hneV2, ↓reduceIte]; framecalc using hm1B, ?_⟩
      dsimp only; intro rc2 st2 ar2' al2' d2' m2 _ hwf2 hExt12 _ _ _ hNoRe2
      obtain ⟨hare, hde, hale⟩ := hNoRe2 hP2le; subst ar2' d2' al2'
      have hExt02 := PoolState.Extends.trans hExt01 hExt12
      constructor; rotate_left 1
      · intro _ hmF; fbranch h20 h2Nz; rotate_left 1; · exact absurd rfl h2Nz
        unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
        simp only [hneV2, ↓reduceIte] at hmF
        have hmF1 := withDom_mono_pred (P' := FmpzPolyAtCap st2 src1 P1 al1)
          (fun _ h => FmpzPolyAtCap.mono hExt12 h)
          (by framecalc using hmF : (WithDom (FmpzPolyAtCap st1 src1 P1 al1) d1 ⋆ _) m2)
        have hmFU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hmF1 : (WithDom (FmpzPolyAtCap st1 uP _ maxN) dU ⋆ _) m2)
        exact hjFail m2 ⟨st2, hwf2, hExt02, by framecalc using hmFU⟩
      · intro _ _ hSc2 hm2; fbranch h20 h2Nz; · exact absurd h20 (by decide)
        unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm2
        simp only [hneV2, ↓reduceIte] at hm2
        have hm2U := withDom_mono_pred (P' := FmpzPolyAtCap st2 uP _ maxN)
          (fun _ h => FmpzPolyAtCap.mono hExt12 h)
          (by framecalc using hm2 : (WithDom (FmpzPolyAtCap st1 uP _ maxN) dU ⋆ _) m2)
        have hm2A := withDom_mono_pred (P' := FmpzPolyAtCap st2 src1 P1 al1)
          (fun _ h => FmpzPolyAtCap.mono hExt12 h)
          (by framecalc using hm2U : (WithDom (FmpzPolyAtCap st1 src1 P1 al1) d1 ⋆ _) m2)
        exact hOk st2 _ _ m2 hwf2 hExt02 (zPolyIsNormal_normalise _) (zPolyIsNormal_normalise _)
          hSc1 hSc2 (by framecalc using hm2A)

private theorem res_pow_div_exact_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    {pool arena remP base1 base2 exp1 savedTop remV0 : BitVec 64}
    {st0 : PoolState} {z1 z2 : Int} {P : PoolState → Mem 64 → Prop} {m0 : Mem 64}
    {onOk : Tup Val [i64] → Expr Val Cont [i64]}
    (hwf0 : st0.Wf) (hremNe : remP ≠ 0#64) (hePos : 1 ≤ exp1.toNat) (_hz2Nz : z2 ≠ 0)
    (hd1 : BigInt.Denotes st0 base1 z1) (hd2 : BigInt.Denotes st0 base2 z2)
    (hPmono : ∀ {s1 s2 m}, s1.Extends s2 → P s1 m → P s2 m)
    (hm0 : (BiPool.At pool st0 ⋆ cell64 remP remV0 ⋆ P st0) m0)
    (hFail : ∀ (stF : PoolState) (remF : BitVec 64) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (BiPool.At pool stF ⋆ cell64 remP remF ⋆ P stF) mF →
      storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop))
    (hOk : ∀ (qH remF : BitVec 64) (qZ : Int) (stF : PoolState) (mF : Mem 64),
      stF.Wf → st0.Extends stF → BigInt.Denotes stF qH qZ →
      qZ * polyIntPow z2 (exp1.toNat - 1) = polyIntPow z1 exp1.toNat →
      (BiPool.At pool stF ⋆ cell64 remP remF ⋆ P stF) mF → wp Γ Q X (onOk (qH, ())) mF) :
    wp Γ Q X (resPowDivExactExpr pool arena remP base1 base2 exp1 savedTop onOk) m0 := by
  have hem1 : (exp1 - 1).toNat = exp1.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ exp1.toNat; omega)]; rfl
  unfold resPowDivExactExpr
  refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, z1, _, hwf0, hd1, by framecalc using hm0, ?_⟩
  dsimp only; intro numH st1 m1 hwf1 hExt01 hnumRes hm1
  have hm1P := sep_mono (P' := P st1) (fun _ => hPmono hExt01)
    (by framecalc using hm1 : (P st0 ⋆ _) m1)
  wp_unfold
  refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, z2, _, hwf1, BigInt.Denotes.mono hExt01 hd2, by framecalc using hm1P, ?_⟩
  dsimp only; intro denH st2 m2 hwf2 hExt12 hdenRes hm2
  have hExt02 := PoolState.Extends.trans hExt01 hExt12
  have hm2P := sep_mono (P' := P st2) (fun _ => hPmono hExt12)
    (by framecalc using hm2 : (P st1 ⋆ _) m2)
  refine wp_join0 (fun mF => (BiPool.At pool st2 ⋆ cell64 remP remV0 ⋆ P st2) mF) ?_ ?_
  · rintro _ mF hmF; dsimp only [Blocks.get_here]; wp_unfold
    exact hFail st2 remV0 mF hwf2 hExt02 hmF
  · intro jF1 hjF1
    fbranch hn0 hnNz; · exact hjF1 m2 (by framecalc using hm2P)
    fbranch hd0 hdNz; · exact hjF1 m2 (by framecalc using hm2P)
    have hnumDen : BigInt.Denotes st2 numH (polyIntPow z1 exp1.toNat) :=
      BigInt.Denotes.mono hExt12 (hnumRes.resolve_left hnNz)
    have hdenDen : BigInt.Denotes st2 denH (polyIntPow z2 (exp1.toNat - 1)) := by
      have := hdenRes.resolve_left hdNz; rwa [hem1] at this
    have hm2Opt : (BiPool.At pool st2 ⋆ optCell64 remP remV0 ⋆ P st2) m2 := by
      unfold optCell64; simp only [hremNe, ↓reduceIte]; framecalc using hm2P
    refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, polyIntPow z1 exp1.toNat, polyIntPow z2 (exp1.toNat - 1), remV0, P st2,
      hwf2, hnumDen, hdenDen, hm2Opt, ?_⟩
    dsimp only; intro qH remF st3 m3 hwf3 hExt23 hdivRes hm3
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    unfold optCell64 at hm3; simp only [hremNe, ↓reduceIte] at hm3
    have hm3P := sep_mono (P' := P st3) (fun _ => hPmono hExt23)
      (by framecalc using hm3 : (P st2 ⋆ _) m3)
    refine wp_join0 (fun mF => (BiPool.At pool st3 ⋆ cell64 remP remF ⋆ P st3) mF) ?_ ?_
    · rintro _ mF hmF; dsimp only [Blocks.get_here]; wp_unfold
      exact hFail st3 remF mF hwf3 hExt03 hmF
    · intro jF2 hjF2
      fbranch hq0 hqNz; · exact hjF2 m3 (by framecalc using hm3P)
      have hldRem : loadVal m3 i64 remP = some remF := loadVal_cell64 (by framecalc using hm3P)
      refine ⟨remF, hldRem, ?_⟩
      fbranch hremBad hrem1; · exact hjF2 m3 (by framecalc using hm3P)
      obtain ⟨_, hqDen, hremImpl⟩ := hdivRes.resolve_left hqNz
      obtain ⟨_, hremDen⟩ := hremImpl hremNe
      have hremZero : (polyIntPow z1 exp1.toNat) % (polyIntPow z2 (exp1.toNat - 1)) = 0 := by
        rw [show remF = 1#64 from hrem1] at hremDen
        exact BigInt.Denotes.eq_unique hremDen (BigInt.Denotes.zero st3)
      have hMulEq : (polyIntPow z1 exp1.toNat).ediv (polyIntPow z2 (exp1.toNat - 1)) *
          polyIntPow z2 (exp1.toNat - 1) = polyIntPow z1 exp1.toNat := by
        have hdm := Int.mul_ediv_add_emod (polyIntPow z1 exp1.toNat)
          (polyIntPow z2 (exp1.toNat - 1))
        rw [hremZero, Int.add_zero, Int.mul_comm] at hdm; exact hdm
      exact hOk qH remF _ st3 m3 hwf3 hExt03 hqDen hMulEq (by framecalc using hm3P)

private theorem res_update_h_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    {ctx pool arena a b uP vP rP remP dVal gNew hOld nsNew remV : BitVec 64}
    {stD : PoolState} {ar0 arF : ArenaState} {A B UL VL RL VL' : FmpzPoly}
    {gZ hZ divZ tZ : Int} {allocA allocB maxN : Nat}
    {dA dB dU dV dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {mD : Mem 64}
    {jLoop : Cont [i64, i64, i64]}
    (hwfD : stD.Wf) (hremNe : remP ≠ 0#64)
    (_hInvF : ArenaFrameInv ar0 arF (fun k => dU k ∨ dV k ∨ dR k ∨ inRange remP 8 k))
    (hULnorm : zPolyIsNormal UL) (hVLnorm : zPolyIsNormal VL) (hVL'norm : zPolyIsNormal VL')
    (hVL2 : 2 ≤ VL.length) (hVLUL : VL.length ≤ UL.length) (hRLne : RL ≠ [])
    (hRLlt : RL.length < VL.length) (hgNz : gZ ≠ 0) (hhNz : hZ ≠ 0)
    (hdivEq : divZ = gZ * polyIntPow hZ (UL.length - VL.length)) (hScR : zPolyScale divZ VL' = RL)
    (hPremSpec : zPolyPseudoRemSpec RL UL VL) (hdNat : dVal.toNat = UL.length - VL.length)
    (hdG' : BigInt.Denotes stD gNew (zPolyLead VL)) (hdH : BigInt.Denotes stD hOld hZ)
    (sgnOld sgnNew : Rat)
    (hsgnEq : sgnNew = (if ((UL.length - 1) * (VL.length - 1)) % 2 = 0 then sgnOld else -sgnOld))
    (hInvRes : (zPolyResultant A B : Rat) = (tZ : Rat) *
      (sgnOld * qRes UL VL / ((gZ : Rat) ^ (VL.length - 1) * (hZ : Rat) ^ (UL.length - 2))))
    (hmD : (FlintPolyCtxPtrs ctx pool arena stD arF ⋆
      WithDom (FmpzPolyAtCap stD uP VL maxN) dU ⋆ WithDom (FmpzPolyAtCap stD vP VL' maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV ⋆ MemDom ar0.retired ⋆
      WithDom (FmpzPolyAtCap stD a A allocA) dA ⋆ WithDom (FmpzPolyAtCap stD b B allocB) dB ⋆ R) mD)
    (hFail : ∀ (stF : PoolState) (remF : BitVec 64) (mF : Mem 64), stF.Wf → stD.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remF ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAtCap stF a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap stF b B allocB) dB ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)))
    (hNext : ∀ (hNew remH : BitVec 64) (hZ' : Int) (stH : PoolState) (mH : Mem 64),
      stH.Wf → stD.Extends stH → zPolyLead VL ≠ 0 → hZ' ≠ 0 →
      BigInt.Denotes stH gNew (zPolyLead VL) → BigInt.Denotes stH hNew hZ' →
      (zPolyResultant A B : Rat) = (tZ : Rat) *
        (sgnNew * qRes VL VL' / ((zPolyLead VL : Rat) ^ (VL'.length - 1) *
          (hZ' : Rat) ^ (VL.length - 2))) →
      (FlintPolyCtxPtrs ctx pool arena stH arF ⋆
       WithDom (FmpzPolyAtCap stH uP VL maxN) dU ⋆ WithDom (FmpzPolyAtCap stH vP VL' maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remH ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAtCap stH a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap stH b B allocB) dB ⋆ R) mH →
      jLoop (nsNew, gNew, hNew, ()) mH) :
    wp Γ Q X (resUpdateHExpr pool arena remP dVal gNew hOld nsNew (BitVec.ofNat 64 ar0.top)
      (BitVec.ofNat 64 arF.top) jLoop) mD := by
  let InvH : BitVec 64 → Mem 64 → Prop := fun hNew mH =>
    ∃ (stH : PoolState) (hZ' : Int) (remH : BitVec 64),
      stH.Wf ∧ stD.Extends stH ∧ BigInt.Denotes stH hNew hZ' ∧
      BigInt.Denotes stH gNew (zPolyLead VL) ∧
      ((UL.length - VL.length = 0 ∧ (hZ' : Rat) = (hZ : Rat)) ∨
       (1 ≤ UL.length - VL.length ∧
        (hZ' : Rat) * (hZ : Rat) ^ (UL.length - VL.length - 1) =
          (zPolyLead VL : Rat) ^ (UL.length - VL.length))) ∧
      (FlintPolyCtxPtrs ctx pool arena stH arF ⋆
       WithDom (FmpzPolyAtCap stH uP VL maxN) dU ⋆ WithDom (FmpzPolyAtCap stH vP VL' maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remH ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAtCap stH a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap stH b B allocB) dB ⋆ R) mH
  unfold resUpdateHExpr
  refine wp_join_vars1 (t1 := i64) InvH ?_ ?_
  · rintro _ hNew mH ⟨stH, hZ', remH, hwfH, hExtDH, hdh', hdg', hh'Rel, hmH⟩
    dsimp only [Blocks.get_here]
    have hStep := subresultant_step_inv (sgn := sgnOld) hULnorm hVLnorm hPremSpec.2.1 hVL'norm
      hVL2 hVLUL hRLne hRLlt (fun h0 => hgNz (Rat.intCast_inj.mp h0))
      (fun h0 => hhNz (Rat.intCast_inj.mp h0))
      ⟨divZ, by rw [hdivEq, Rat.intCast_mul, polyIntPow_ratCast], hScR⟩ hPremSpec hh'Rel
    rcases hStep with ⟨hg'R, hh'R, hStepEq⟩
    have hctxH := flintPolyCtxPtrs_unpack (m := mH) (by framecalc using hmH)
    obtain ⟨hstLoop, hmH1⟩ := store_cell64 (BitVec.ofNat 64 arF.top)
      (by unfold FlintArenaAt at hctxH; framecalc using hctxH :
        (cell64 (arena + 8#64) (BitVec.ofNat 64 arF.top) ⋆ _) mH)
    have hctxH1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
      (st := stH) (ar := arF) (m := storeMem mH i64 (arena + 8#64) (BitVec.ofNat 64 arF.top))
      (by unfold FlintArenaAt; framecalc using hmH1)
    rw [show UL.length - 1 - 1 = UL.length - 2 from by omega,
      show VL.length - 1 - 1 = VL.length - 2 from by omega] at hStepEq
    wp_unfold; refine ⟨hstLoop, ?_⟩
    exact hNext hNew remH hZ' stH _ hwfH hExtDH (fun h0 => hg'R (by rw [h0]; rfl))
      (fun h0 => hh'R (by rw [h0]; rfl)) hdg' hdh'
      (by rw [hInvRes, ← hStepEq, ← hsgnEq]) (by framecalc using hctxH1)
  · intro jH hjH; fbranch hd1 hdNe1
    · have hdEq1 : UL.length - VL.length = 1 := by
        have := congrArg BitVec.toNat hd1; rw [hdNat] at this; exact this
      exact hjH gNew mD ⟨stD, zPolyLead VL, remV, hwfD, PoolState.Extends.refl stD, hdG', hdG',
        Or.inr ⟨by omega, by rw [hdEq1]; simp⟩, hmD⟩
    · refine wp_join_vars1 (t1 := i64) InvH ?_ ?_
      · rintro _ hNew mH hInvH; dsimp only [Blocks.get_here]; exact hjH hNew mH hInvH
      · intro jH2 hjH2; fbranch hdGt1 hd0
        · have hdGe2 : 2 ≤ UL.length - VL.length := by
            rw [hdNat, show (1 : BitVec 64).toNat = 1 from rfl] at hdGt1; omega
          have hctxD := flintPolyCtxPtrs_unpack (m := mD) (by framecalc using hmD)
          let PD : PoolState → Mem 64 → Prop := fun stP =>
            cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena arF ⋆
            WithDom (FmpzPolyAtCap stP uP VL maxN) dU ⋆
            WithDom (FmpzPolyAtCap stP vP VL' maxN) dV ⋆
            WithDom (FmpzPolySlotCap rP maxN) dR ⋆ MemDom ar0.retired ⋆
            WithDom (FmpzPolyAtCap stP a A allocA) dA ⋆
            WithDom (FmpzPolyAtCap stP b B allocB) dB ⋆ R
          refine res_pow_div_exact_wp (P := PD) hPow hDivOom hwfD hremNe (by rw [hdNat]; omega)
            hhNz hdG' hdH
            (fun {s1 s2 m} hE hm => by
              dsimp only [PD] at hm ⊢
              have h1 := withDom_mono_pred (P' := FmpzPolyAtCap s2 uP VL maxN)
                (fun _ h => FmpzPolyAtCap.mono hE h)
                (by framecalc using hm : (WithDom (FmpzPolyAtCap s1 uP VL maxN) dU ⋆ _) m)
              have h2 := withDom_mono_pred (P' := FmpzPolyAtCap s2 vP VL' maxN)
                (fun _ h => FmpzPolyAtCap.mono hE h)
                (by framecalc using h1 : (WithDom (FmpzPolyAtCap s1 vP VL' maxN) dV ⋆ _) m)
              have h3 := withDom_mono_pred (P' := FmpzPolyAtCap s2 a A allocA)
                (fun _ h => FmpzPolyAtCap.mono hE h)
                (by framecalc using h2 : (WithDom (FmpzPolyAtCap s1 a A allocA) dA ⋆ _) m)
              have h4 := withDom_mono_pred (P' := FmpzPolyAtCap s2 b B allocB)
                (fun _ h => FmpzPolyAtCap.mono hE h)
                (by framecalc using h3 : (WithDom (FmpzPolyAtCap s1 b B allocB) dB ⋆ _) m)
              framecalc using h4)
            (by dsimp only [PD]; framecalc using hctxD)
            (fun stF remF mF hwfF hExtDF hmF => by
              dsimp only [PD] at hmF
              have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                (arenaPtr := arena) (st := stF) (ar := arF) (m := mF) (by framecalc using hmF)
              have hmSU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                (fun _ h => fmpzPolyAtCap_to_slotCap h)
                (by framecalc using hctxF : (WithDom (FmpzPolyAtCap stF uP VL maxN) dU ⋆ _) mF)
              have hmSV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                (fun _ h => fmpzPolyAtCap_to_slotCap h)
                (by framecalc using hmSU : (WithDom (FmpzPolyAtCap stF vP VL' maxN) dV ⋆ _) mF)
              exact hFail stF remF mF hwfF hExtDF (by framecalc using hmSV))
            ?_
          intro qH remF qZ stF mF hwfF hExtDF hqDen hMulEq hmF
          dsimp only [PD] at hmF
          have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
            (st := stF) (ar := arF) (m := mF) (by framecalc using hmF)
          exact hjH2 qH mF ⟨stF, qZ, remF, hwfF, hExtDF, hqDen, BigInt.Denotes.mono hExtDF hdG',
            Or.inr ⟨by omega, by
              rw [hdNat] at hMulEq
              have hc := congrArg (fun z : Int => (z : Rat)) hMulEq
              rwa [Rat.intCast_mul, polyIntPow_ratCast, polyIntPow_ratCast] at hc⟩,
            by framecalc using hctxF⟩
        · have hdEq0 : UL.length - VL.length = 0 := by
            have hne1 : UL.length - VL.length ≠ 1 := fun h => hdNe1
              (BitVec.eq_of_toNat_eq (by rw [hdNat]; exact h))
            rw [hdNat, show (1 : BitVec 64).toNat = 1 from rfl] at hd0; omega
          exact hjH2 hOld mD ⟨stD, hZ, remV, hwfD, PoolState.Extends.refl stD, hdH, hdG',
            Or.inl ⟨hdEq0, rfl⟩, hmD⟩

private theorem res_loop_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    {ctx pool arena a b uP vP rP remP tH negSign hH remV : BitVec 64}
    {stL : PoolState} {ar0 arF : ArenaState} {A B UL VL : FmpzPoly} {gZ hZ tZ : Int}
    {allocA allocB maxN : Nat} {dA dB dU dV dR : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mL : Mem 64}
    (hwfL : stL.Wf) (hremNe : remP ≠ 0#64)
    (hnsL01 : negSign = 0#64 ∨ negSign = 1#64) (hULnorm : zPolyIsNormal UL)
    (hVLnorm : zPolyIsNormal VL) (hVL1 : VL.length = 1) (hUL2 : 2 ≤ UL.length)
    (hULmax : UL.length ≤ maxN) (hmaxLt : maxN < 2 ^ 58) (hhNz : hZ ≠ 0)
    (hdh : BigInt.Denotes stL hH hZ) (htDen : BigInt.Denotes stL tH tZ)
    (hInvRes : (zPolyResultant A B : Rat) = (tZ : Rat) *
      ((if negSign = 0#64 then (1 : Rat) else -1) * qRes UL VL /
        ((gZ : Rat) ^ (VL.length - 1) * (hZ : Rat) ^ (UL.length - 2))))
    (hmL : (FlintPolyCtxPtrs ctx pool arena stL arF ⋆
      WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV ⋆ MemDom ar0.retired ⋆
      WithDom (FmpzPolyAtCap stL a A allocA) dA ⋆ WithDom (FmpzPolyAtCap stL b B allocB) dB ⋆ R) mL)
    (hRelRet : ∀ (ret : BitVec 64) (stF : PoolState) (remF : BitVec 64) (mF : Mem 64),
      stF.Wf → stL.Extends stF → (ret = biOom ∨ BigInt.Denotes stF ret (zPolyResultant A B)) →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remF ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAtCap stF a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap stF b B allocB) dB ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (ret, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top))) :
    wp Γ Q X (resLoopExitExpr pool arena uP vP remP tH negSign hH
      (BitVec.ofNat 64 ar0.top)) mL := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLUL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
    (by framecalc using hmL : (WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ _) mL))
  obtain ⟨cVL, hsVL, _, _, hlenVL, _, _, hdenVL, hldCVL, _, _, hallVL⟩ := fmpzPolyAtCap_reads
    (withDom_elim (by framecalc using hmL : (WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆ _) mL))
  have hULNat : (BitVec.ofNat 64 UL.length).toNat = UL.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdegU : (BitVec.ofNat 64 UL.length - 1).toNat = UL.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hULNat]; change 1 ≤ UL.length; omega),
      hULNat]; rfl
  cases hVLc : VL with
  | nil => simp [hVLc] at hVL1
  | cons c0 tlV =>
    cases tlV with
    | cons _ _ => simp [hVLc] at hVL1
    | nil =>
      have hc0Nz : c0 ≠ 0 := by
        have := zPolyIsNormal_last_ne_zero hVLnorm (by simp [hVLc]); simpa [hVLc] using this
      have hldV0 : loadVal mL i64 (cVL + 0 * 8) = some (hsVL[0]'(by omega)) := by
        rw [show (0 : BitVec 64) * 8 = 0#64 * 8#64 from rfl, Ext.bv64_ptr_add_mul8]
        exact hallVL 0 (by omega)
      have hdV0 : BigInt.Denotes stL (hsVL[0]'(by omega)) c0 := by
        simpa [hVLc] using BigIntListDenotes.getElem hdenVL 0 (by omega) (by omega)
      have hctxL := flintPolyCtxPtrs_unpack (m := mL) (by framecalc using hmL)
      unfold resLoopExitExpr; wp_unfold
      refine ⟨BitVec.ofNat 64 UL.length, hldLUL, cVL, hldCVL, hsVL[0]'(by omega), hldV0, ?_⟩
      let PF : PoolState → Mem 64 → Prop := fun stP =>
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena arF ⋆
        WithDom (FmpzPolyAtCap stP uP UL maxN) dU ⋆ WithDom (FmpzPolyAtCap stP vP [c0] maxN) dV ⋆
        WithDom (FmpzPolySlotCap rP maxN) dR ⋆ MemDom ar0.retired ⋆
        WithDom (FmpzPolyAtCap stP a A allocA) dA ⋆ WithDom (FmpzPolyAtCap stP b B allocB) dB ⋆ R
      refine res_pow_div_exact_wp (P := PF) hPow hDivOom hwfL hremNe (by rw [hdegU]; omega) hhNz
        hdV0 hdh
        (fun {s1 s2 m} hE hm => by
          dsimp only [PF] at hm ⊢
          have h1 := withDom_mono_pred (P' := FmpzPolyAtCap s2 uP UL maxN)
            (fun _ h => FmpzPolyAtCap.mono hE h)
            (by framecalc using hm : (WithDom (FmpzPolyAtCap s1 uP UL maxN) dU ⋆ _) m)
          have h2 := withDom_mono_pred (P' := FmpzPolyAtCap s2 vP [c0] maxN)
            (fun _ h => FmpzPolyAtCap.mono hE h)
            (by framecalc using h1 : (WithDom (FmpzPolyAtCap s1 vP [c0] maxN) dV ⋆ _) m)
          have h3 := withDom_mono_pred (P' := FmpzPolyAtCap s2 a A allocA)
            (fun _ h => FmpzPolyAtCap.mono hE h)
            (by framecalc using h2 : (WithDom (FmpzPolyAtCap s1 a A allocA) dA ⋆ _) m)
          have h4 := withDom_mono_pred (P' := FmpzPolyAtCap s2 b B allocB)
            (fun _ h => FmpzPolyAtCap.mono hE h)
            (by framecalc using h3 : (WithDom (FmpzPolyAtCap s1 b B allocB) dB ⋆ _) m)
          framecalc using h4)
        (by dsimp only [PF]; rw [hVLc] at hctxL; framecalc using hctxL)
        (fun stF remF mF hwfF hExtLF hmF => by
          dsimp only [PF] at hmF
          have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
            (st := stF) (ar := arF) (m := mF) (by framecalc using hmF)
          have hmSU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
            (fun _ h => fmpzPolyAtCap_to_slotCap h)
            (by framecalc using hctxF : (WithDom (FmpzPolyAtCap stF uP UL maxN) dU ⋆ _) mF)
          have hmSV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
            (fun _ h => fmpzPolyAtCap_to_slotCap h)
            (by framecalc using hmSU : (WithDom (FmpzPolyAtCap stF vP [c0] maxN) dV ⋆ _) mF)
          exact hRelRet 0#64 stF remF mF hwfF hExtLF (Or.inl rfl) (by framecalc using hmSV))
        ?_
      intro rvH remF3 rvZ stF3 mF3 hwfF3 hExtLF3 hrvDen hDivExact hmF3
      dsimp only [PF] at hmF3; rw [hdegU] at hDivExact
      refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
      refine ⟨stF3, rvZ, tZ, _, hwfF3, hrvDen, BigInt.Denotes.mono hExtLF3 htDen,
        by framecalc using hmF3, ?_⟩
      dsimp only; intro rv2 stF4 mF4 hwfF4 hExt34 hrv2Res hmF4
      have hExtLF4 := PoolState.Extends.trans hExtLF3 hExt34
      have hmF4a := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
        (fun _ h => fmpzPolyAtCap_to_slotCap h)
        (by framecalc using hmF4 : (WithDom (FmpzPolyAtCap stF3 uP UL maxN) dU ⋆ _) mF4)
      have hmF4b := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
        (fun _ h => fmpzPolyAtCap_to_slotCap h)
        (by framecalc using hmF4a : (WithDom (FmpzPolyAtCap stF3 vP [c0] maxN) dV ⋆ _) mF4)
      have hmF4c := withDom_mono_pred (P' := FmpzPolyAtCap stF4 a A allocA)
        (fun _ h => FmpzPolyAtCap.mono hExt34 h)
        (by framecalc using hmF4b : (WithDom (FmpzPolyAtCap stF3 a A allocA) dA ⋆ _) mF4)
      have hmF4d := withDom_mono_pred (P' := FmpzPolyAtCap stF4 b B allocB)
        (fun _ h => FmpzPolyAtCap.mono hExt34 h)
        (by framecalc using hmF4c : (WithDom (FmpzPolyAtCap stF3 b B allocB) dB ⋆ _) mF4)
      fbranch hrv20 hrv2Nz
      · have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
          (st := stF4) (ar := arF) (m := mF4) (by framecalc using hmF4d)
        wp_unfold; exact hRelRet 0#64 stF4 remF3 mF4 hwfF4 hExtLF4 (Or.inl rfl)
          (by framecalc using hctxF)
      · have hrv2Den : BigInt.Denotes stF4 rv2 (rvZ * tZ) := hrv2Res.resolve_left hrv2Nz
        refine wp_join_vars1 (t1 := i64) (fun rvFin mFin =>
          ∃ stFin : PoolState, stFin.Wf ∧ stL.Extends stFin ∧
            (rvFin = biOom ∨ BigInt.Denotes stFin rvFin (zPolyResultant A B)) ∧
            (FlintPolyCtxPtrs ctx pool arena stFin arF ⋆
             WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
             WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remF3 ⋆ MemDom ar0.retired ⋆
             WithDom (FmpzPolyAtCap stFin a A allocA) dA ⋆
             WithDom (FmpzPolyAtCap stFin b B allocB) dB ⋆ R) mFin) ?_ ?_
        · rintro _ rvFin mFin ⟨stFin, hwfFin, hExtLFin, hfinRes, hmFin⟩
          dsimp only [Blocks.get_here]; wp_unfold
          exact hRelRet rvFin stFin remF3 mFin hwfFin hExtLFin hfinRes hmFin
        · intro jRet hjRet; fbranch hnsNz hns0
          · have hns1 : negSign = 1#64 := hnsL01.resolve_left hnsNz
            refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
            refine ⟨stF4, rvZ * tZ, _, hwfF4, hrv2Den, by framecalc using hmF4d, ?_⟩
            dsimp only; intro rv3 stF5 mF5 hwfF5 hExt45 hrv3Res hmF5
            have hmF5a := withDom_mono_pred (P' := FmpzPolyAtCap stF5 a A allocA)
              (fun _ h => FmpzPolyAtCap.mono hExt45 h)
              (by framecalc using hmF5 : (WithDom (FmpzPolyAtCap stF4 a A allocA) dA ⋆ _) mF5)
            have hmF5b := withDom_mono_pred (P' := FmpzPolyAtCap stF5 b B allocB)
              (fun _ h => FmpzPolyAtCap.mono hExt45 h)
              (by framecalc using hmF5a : (WithDom (FmpzPolyAtCap stF4 b B allocB) dB ⋆ _) mF5)
            have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
              (arenaPtr := arena) (st := stF5) (ar := arF) (m := mF5) (by framecalc using hmF5b)
            have hresEq : -(rvZ * tZ) = zPolyResultant A B := by
              refine zPolyResultant_final_eq (sgn0 := -1) (sgn := -1) hULnorm hUL2 hc0Nz hhNz ?_
                rfl (by simpa [show UL.length - 1 - 1 = UL.length - 2 from by omega] using
                  hDivExact) (by rw [Rat.intCast_neg, Rat.neg_mul, Rat.one_mul])
              rw [hVLc, hns1] at hInvRes; simpa [Rat.pow_zero, Rat.one_mul] using hInvRes
            exact hjRet rv3 mF5 ⟨stF5, hwfF5, PoolState.Extends.trans hExtLF4 hExt45,
              hrv3Res.imp_right (fun hd => hresEq ▸ hd), by framecalc using hctxF⟩
          · have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
              (arenaPtr := arena) (st := stF4) (ar := arF) (m := mF4) (by framecalc using hmF4d)
            have hresEq : rvZ * tZ = zPolyResultant A B := by
              refine zPolyResultant_final_eq (sgn0 := 1) (sgn := 1) hULnorm hUL2 hc0Nz hhNz ?_ rfl
                (by simpa [show UL.length - 1 - 1 = UL.length - 2 from by omega] using hDivExact)
                (by rw [Rat.one_mul])
              rw [hVLc, hns0] at hInvRes; simpa [Rat.pow_zero, Rat.one_mul] using hInvRes
            exact hjRet rv2 mF4 ⟨stF4, hwfF4, hExtLF4, Or.inr (hresEq ▸ hrv2Den),
              by framecalc using hctxF⟩

private theorem res_prs_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec)
    (hPrem : Γ.Has "fmpz_poly_pseudo_rem" fmpzPolyPseudoRemCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    {ctx pool arena a b uP vP rP remP tH negSign0 remV0 : BitVec 64}
    {st0 : PoolState} {ar0 arF : ArenaState} {A B U0 V0 : FmpzPoly} {tZ : Int}
    {allocA allocB maxN : Nat} {dA dB dU dV dR : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m0 : Mem 64}
    (hwf0 : st0.Wf) (hremNe : remP ≠ 0#64)
    (hInvF : ArenaFrameInv ar0 arF (fun k => dU k ∨ dV k ∨ dR k ∨ inRange remP 8 k))
    (hns01 : negSign0 = 0#64 ∨ negSign0 = 1#64) (hU0norm : zPolyIsNormal U0)
    (hV0norm : zPolyIsNormal V0) (hV02 : 2 ≤ V0.length) (hV0U0 : V0.length ≤ U0.length)
    (hU0max : U0.length ≤ maxN) (hmaxLt : maxN < 2 ^ 58) (htDen : BigInt.Denotes st0 tH tZ)
    (hResInit : (zPolyResultant A B : Rat) =
      (tZ : Rat) * ((if negSign0 = 0#64 then (1 : Rat) else -1) * qRes U0 V0))
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st0 arF ⋆
      WithDom (FmpzPolyAtCap st0 uP U0 maxN) dU ⋆ WithDom (FmpzPolyAtCap st0 vP V0 maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar0.retired ⋆
      WithDom (FmpzPolyAtCap st0 a A allocA) dA ⋆ WithDom (FmpzPolyAtCap st0 b B allocB) dB ⋆ R) m0)
    (hDone : ∀ (ret : BitVec 64) (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (ret = biOom ∨ BigInt.Denotes stF ret (zPolyResultant A B)) →
      (FlintPolyCtxAt ctx stF ar0 ⋆ WithDom (FmpzPolyAtCap stF a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap stF b B allocB) dB ⋆ R) mF → Q (ret, ()) mF) :
    wp Γ Q X (resPrsLoopExpr ctx pool arena uP vP rP remP tH (BitVec.ofNat 64 ar0.top)
      (BitVec.ofNat 64 arF.top) negSign0) m0 := by
  have hRelRet : ∀ (ret : BitVec 64) (stF : PoolState) (remV : BitVec 64) (mF : Mem 64),
      stF.Wf → st0.Extends stF → (ret = biOom ∨ BigInt.Denotes stF ret (zPolyResultant A B)) →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAtCap stF a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap stF b B allocB) dB ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (ret, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)) := by
    intro ret stF remV mF hwfF hExtF hret hmF
    obtain ⟨hstTop, hmRel⟩ := arena_release_3polys_cell (m := mF) hInvF (by framecalc using hmF)
    exact ⟨hstTop, hDone ret stF _ hwfF hExtF hret
      (by have hAt := flintPolyCtxPtrs_to_at hmRel; framecalc using hAt)⟩
  unfold resPrsLoopExpr
  refine wp_loop_group (fun k xs mL =>
    ∃ (stL : PoolState) (UL VL : FmpzPoly) (gZ hZ : Int) (remV : BitVec 64),
      VL.length = k ∧ stL.Wf ∧ st0.Extends stL ∧
      (xs.1 = 0#64 ∨ xs.1 = 1#64) ∧ zPolyIsNormal UL ∧ zPolyIsNormal VL ∧
      1 ≤ VL.length ∧ 2 ≤ UL.length ∧ VL.length ≤ UL.length ∧ UL.length ≤ maxN ∧
      gZ ≠ 0 ∧ hZ ≠ 0 ∧ BigInt.Denotes stL xs.2.1 gZ ∧ BigInt.Denotes stL xs.2.2.1 hZ ∧
      (zPolyResultant A B : Rat) = (tZ : Rat) *
        ((if xs.1 = 0#64 then (1 : Rat) else -1) * qRes UL VL /
          ((gZ : Rat) ^ (VL.length - 1) * (hZ : Rat) ^ (UL.length - 2))) ∧
      (FlintPolyCtxPtrs ctx pool arena stL arF ⋆
       WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAtCap stL a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap stL b B allocB) dB ⋆ R) mL) ?_ ?_
  · rintro _ k ⟨negSign, gH, hH, ⟨⟩⟩ mL hBack ⟨stL, UL, VL, gZ, hZ, remV, hkV, hwfL, hExt0L,
      hnsL01, hULnorm, hVLnorm, hVLpos, hUL2, hVLUL, hULmax, hgNz, hhNz, hdg, hdh, hInvRes, hmL⟩
    dsimp only [Blocks.get_here]
    obtain ⟨_, _, _, _, _, _, _, _, _, hldLUL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
      (by framecalc using hmL : (WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ _) mL))
    obtain ⟨_, _, _, _, _, _, _, _, _, hldLVL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
      (by framecalc using hmL : (WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆ _) mL))
    have hULNat : (BitVec.ofNat 64 UL.length).toNat = UL.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hVLNat : (BitVec.ofNat 64 VL.length).toNat = VL.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hdegU : (BitVec.ofNat 64 UL.length - 1).toNat = UL.length - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hULNat]; change 1 ≤ UL.length; omega),
        hULNat]; rfl
    wp_unfold; refine ⟨BitVec.ofNat 64 VL.length, hldLVL, ?_⟩
    fbranch hVgt1 hVle1
    · have hVL2 : 2 ≤ VL.length := by
        rw [hVLNat, show (1 : BitVec 64).toNat = 1 from rfl] at hVgt1; omega
      have hdegV : (BitVec.ofNat 64 VL.length - 1).toNat = VL.length - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hVLNat]; change 1 ≤ VL.length; omega),
          hVLNat]; rfl
      have hdNat : ((BitVec.ofNat 64 UL.length - 1) -
          (BitVec.ofNat 64 VL.length - 1)).toNat = UL.length - VL.length := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hdegU, hdegV]; omega), hdegU, hdegV]
        omega
      let ns' := if ((UL.length - 1) % 2 = 1 ∧ (VL.length - 1) % 2 = 1)
        then negSign ^^^ 1#64 else negSign
      have hns'01 : ns' = 0#64 ∨ ns' = 1#64 := by
        dsimp [ns']; split; · rcases hnsL01 with rfl | rfl <;> decide
        · exact hnsL01
      have hsgn'Eq : (if ns' = 0#64 then (1 : Rat) else -1) =
          (if ((UL.length - 1) * (VL.length - 1)) % 2 = 0
            then (if negSign = 0#64 then (1 : Rat) else -1)
            else -(if negSign = 0#64 then (1 : Rat) else -1)) := by
        have h1lt : (UL.length - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
        have h2lt : (VL.length - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [Nat.mul_mod]; dsimp [ns']
        rcases hnsL01 with rfl | rfl <;>
          (by_cases h1 : (UL.length - 1) % 2 = 1 <;> by_cases h2 : (VL.length - 1) % 2 = 1
           · simp [h1, h2]
           · have h20 : (VL.length - 1) % 2 = 0 := by omega
             simp [h1, h20]
           · have h10 : (UL.length - 1) % 2 = 0 := by omega
             simp [h2, h10]
           · have h10 : (UL.length - 1) % 2 = 0 := by omega
             have h20 : (VL.length - 1) % 2 = 0 := by omega
             simp [h10, h20])
      refine ⟨BitVec.ofNat 64 UL.length, hldLUL, BitVec.ofNat 64 VL.length, hldLVL, ?_⟩
      refine wp_join_vars1 (t1 := i64) (fun ns2 m2 => ns2 = ns' ∧ m2 = mL) ?_ ?_
      · rintro _ ns2 m2 ⟨hns2e, hm2e⟩; subst ns2 m2; dsimp only [Blocks.get_here]
        have hneRU : rP ≠ uP := fmpzPolySlotCap_atCap_ne (m := mL) (by framecalc using hmL)
        have hneRV : rP ≠ vP := fmpzPolySlotCap_atCap_ne (m := mL) (by framecalc using hmL)
        have hneUV : uP ≠ vP := fmpzPolyAtCap_atCap_ne (m := mL) (by framecalc using hmL)
        refine wp_call_spec hPrem ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, arena, stL, arF, UL, VL, maxN, maxN, maxN, dR, dU, dV, _, hwfL, hInvF.1,
          by unfold FmpzPolyBinCapPre; simp only [hneRU, hneRV, hneUV, ↓reduceIte]
             framecalc using hmL, ?_⟩
        dsimp only; intro rcR stR arR alR dRR mR _ hwfR hExtLR _ _ _ hNoReR
        obtain ⟨hare, hde, hale⟩ := hNoReR (by omega); subst arR dRR alR
        have hExt0R := PoolState.Extends.trans hExt0L hExtLR
        constructor; rotate_left 1
        · intro _ hmF; fbranch hR0 hRNz; rotate_left 1; · exact absurd rfl hRNz
          unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hmF
          simp only [hneRU, hneRV, hneUV, ↓reduceIte] at hmF
          have hmFA := withDom_mono_pred (P' := FmpzPolyAtCap stR a A allocA)
            (fun _ h => FmpzPolyAtCap.mono hExtLR h)
            (by framecalc using hmF : (WithDom (FmpzPolyAtCap stL a A allocA) dA ⋆ _) mR)
          have hmFB := withDom_mono_pred (P' := FmpzPolyAtCap stR b B allocB)
            (fun _ h => FmpzPolyAtCap.mono hExtLR h)
            (by framecalc using hmFA : (WithDom (FmpzPolyAtCap stL b B allocB) dB ⋆ _) mR)
          have hmFU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
            (fun _ h => fmpzPolyAtCap_to_slotCap h)
            (by framecalc using hmFB : (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ _) mR)
          have hmFV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
            (fun _ h => fmpzPolyAtCap_to_slotCap h)
            (by framecalc using hmFU : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mR)
          wp_unfold
          exact hRelRet 0#64 stR remV mR hwfR hExt0R (Or.inl rfl) (by framecalc using hmFV)
        · intro _ RL hPremSpec hmR; fbranch hR0 hRNz; · exact absurd hR0 (by decide)
          unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hmR
          simp only [hneRU, hneRV, hneUV, ↓reduceIte] at hmR
          have hmRA := withDom_mono_pred (P' := FmpzPolyAtCap stR a A allocA)
            (fun _ h => FmpzPolyAtCap.mono hExtLR h)
            (by framecalc using hmR : (WithDom (FmpzPolyAtCap stL a A allocA) dA ⋆ _) mR)
          have hmRB := withDom_mono_pred (P' := FmpzPolyAtCap stR b B allocB)
            (fun _ h => FmpzPolyAtCap.mono hExtLR h)
            (by framecalc using hmRA : (WithDom (FmpzPolyAtCap stL b B allocB) dB ⋆ _) mR)
          obtain ⟨_, _, _, _, _, _, _, _, _, hldLRL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
            (by framecalc using hmRB : (WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ _) mR))
          have hRLle : RL.length ≤ maxN := by
            rcases hPremSpec.2.2.1 with h0 | hlt
            · simp [h0]
            · rw [← hVLnorm] at hlt; omega
          wp_unfold; refine ⟨BitVec.ofNat 64 RL.length, hldLRL, ?_⟩
          fbranch hRL0 hRLnz
          · have hRLeq : RL = [] := List.eq_nil_of_length_eq_zero (by
              have := congrArg BitVec.toNat hRL0
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this)
            rw [hRLeq] at hPremSpec
            have hq0 := qRes_eq_zero_of_pseudoRem_zero hULnorm hVLnorm hVL2 hVLUL hPremSpec
            have hRes0 : zPolyResultant A B = 0 := by
              apply Rat.intCast_inj.mp; rw [hInvRes, hq0]; grind
            have hmSU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
              (fun _ h => fmpzPolyAtCap_to_slotCap h)
              (by framecalc using hmRB : (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ _) mR)
            have hmSV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
              (fun _ h => fmpzPolyAtCap_to_slotCap h)
              (by framecalc using hmSU : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mR)
            have hmSR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
              (fun _ h => fmpzPolyAtCap_to_slotCap h)
              (by framecalc using hmSV : (WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ _) mR)
            exact hRelRet 1#64 stR remV mR hwfR hExt0R
              (Or.inr (by rw [hRes0]; exact BigInt.Denotes.zero stR)) (by framecalc using hmSR)
          · have hRLne : RL ≠ [] := fun h => hRLnz (by rw [h]; rfl)
            have hRLlt : RL.length < VL.length := by
              have := hPremSpec.2.2.1.resolve_left hRLne; rwa [← hVLnorm] at this
            have hctxR := flintPolyCtxPtrs_unpack (m := mR) (by framecalc using hmRB)
            have hmUS := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
              (fun _ h => fmpzPolyAtCap_to_slotCap h)
              (by framecalc using hctxR : (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ _) mR)
            refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
            refine ⟨stR, arF, VL, maxN, maxN, dU, dV, _, hwfR, hInvF.1,
              by unfold FmpzPolyUnaryCapPre; simp only [hneUV, ↓reduceIte]
                 framecalc using hmUS, ?_⟩
            dsimp only; intro rcS arS alS dS mS _ _ _ _ hNoReS
            obtain ⟨hare, hde, hale⟩ := hNoReS (by omega); subst arS dS alS
            constructor; rotate_left 1
            · intro _ hmF; fbranch hS0 hSNz; rotate_left 1; · exact absurd rfl hSNz
              unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
              simp only [hneUV, ↓reduceIte] at hmF
              have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                (arenaPtr := arena) (st := stR) (ar := arF) (m := mS) (by framecalc using hmF)
              have hmFV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                (fun _ h => fmpzPolyAtCap_to_slotCap h)
                (by framecalc using hctxF : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mS)
              have hmFR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                (fun _ h => fmpzPolyAtCap_to_slotCap h)
                (by framecalc using hmFV : (WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ _) mS)
              wp_unfold; exact hRelRet 0#64 stR remV mS hwfR hExt0R (Or.inl rfl)
                (by framecalc using hmFR)
            · intro _ hmS; fbranch hS0 hSNz; · exact absurd hS0 (by decide)
              unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS
              simp only [hneUV, ↓reduceIte] at hmS
              refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
              refine ⟨stR, hZ, _, hwfR, BigInt.Denotes.mono hExtLR hdh, by framecalc using hmS, ?_⟩
              dsimp only; intro hdH stP1 mP1 hwfP1 hExtRP1 hhdRes hmP1
              have hExt0P1 := PoolState.Extends.trans hExt0R hExtRP1
              have hmP1a := withDom_mono_pred (P' := FmpzPolyAtCap stP1 uP VL maxN)
                (fun _ h => FmpzPolyAtCap.mono hExtRP1 h)
                (by framecalc using hmP1 : (WithDom (FmpzPolyAtCap stR uP VL maxN) dU ⋆ _) mP1)
              have hmP1b := withDom_mono_pred (P' := FmpzPolyAtCap stP1 vP VL maxN)
                (fun _ h => FmpzPolyAtCap.mono hExtRP1 h)
                (by framecalc using hmP1a : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mP1)
              have hmP1c := withDom_mono_pred (P' := FmpzPolyAtCap stP1 rP RL maxN)
                (fun _ h => FmpzPolyAtCap.mono hExtRP1 h)
                (by framecalc using hmP1b : (WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ _) mP1)
              have hmP1d := withDom_mono_pred (P' := FmpzPolyAtCap stP1 a A allocA)
                (fun _ h => FmpzPolyAtCap.mono hExtRP1 h)
                (by framecalc using hmP1c : (WithDom (FmpzPolyAtCap stR a A allocA) dA ⋆ _) mP1)
              have hmP1e := withDom_mono_pred (P' := FmpzPolyAtCap stP1 b B allocB)
                (fun _ h => FmpzPolyAtCap.mono hExtRP1 h)
                (by framecalc using hmP1d : (WithDom (FmpzPolyAtCap stR b B allocB) dB ⋆ _) mP1)
              fbranch hhd0 hhdNz
              · have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stP1) (ar := arF) (m := mP1) (by framecalc using hmP1e)
                have hmFU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hctxF : (WithDom (FmpzPolyAtCap stP1 uP VL maxN) dU ⋆ _) mP1)
                have hmFV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmFU : (WithDom (FmpzPolyAtCap stP1 vP VL maxN) dV ⋆ _) mP1)
                have hmFR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmFV : (WithDom (FmpzPolyAtCap stP1 rP RL maxN) dR ⋆ _) mP1)
                wp_unfold; exact hRelRet 0#64 stP1 remV mP1 hwfP1 hExt0P1 (Or.inl rfl)
                  (by framecalc using hmFR)
              · have hhdDen : BigInt.Denotes stP1 hdH (polyIntPow hZ (UL.length - VL.length)) := by
                  have := hhdRes.resolve_left hhdNz; rwa [hdNat] at this
                refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                refine ⟨stP1, gZ, polyIntPow hZ (UL.length - VL.length), _, hwfP1,
                  BigInt.Denotes.mono (PoolState.Extends.trans hExtLR hExtRP1) hdg, hhdDen,
                  by framecalc using hmP1e, ?_⟩
                dsimp only; intro divH stP2 mP2 hwfP2 hExt12 hdivRes hmP2
                have hExt0P2 := PoolState.Extends.trans hExt0P1 hExt12
                have hExtLP2 := PoolState.Extends.trans hExtLR
                  (PoolState.Extends.trans hExtRP1 hExt12)
                have hmP2a := withDom_mono_pred (P' := FmpzPolyAtCap stP2 uP VL maxN)
                  (fun _ h => FmpzPolyAtCap.mono hExt12 h)
                  (by framecalc using hmP2 : (WithDom (FmpzPolyAtCap stP1 uP VL maxN) dU ⋆ _) mP2)
                have hmP2b := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmP2a : (WithDom (FmpzPolyAtCap stP1 vP VL maxN) dV ⋆ _) mP2)
                have hmP2c := withDom_mono_pred (P' := FmpzPolyAtCap stP2 rP RL maxN)
                  (fun _ h => FmpzPolyAtCap.mono hExt12 h)
                  (by framecalc using hmP2b : (WithDom (FmpzPolyAtCap stP1 rP RL maxN) dR ⋆ _) mP2)
                have hmP2d := withDom_mono_pred (P' := FmpzPolyAtCap stP2 a A allocA)
                  (fun _ h => FmpzPolyAtCap.mono hExt12 h)
                  (by framecalc using hmP2c : (WithDom (FmpzPolyAtCap stP1 a A allocA) dA ⋆ _) mP2)
                have hmP2e := withDom_mono_pred (P' := FmpzPolyAtCap stP2 b B allocB)
                  (fun _ h => FmpzPolyAtCap.mono hExt12 h)
                  (by framecalc using hmP2d : (WithDom (FmpzPolyAtCap stP1 b B allocB) dB ⋆ _) mP2)
                have hctxP2 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stP2) (ar := arF) (m := mP2) (by framecalc using hmP2e)
                fbranch hdv0 hdvNz
                · have hmFU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                    (fun _ h => fmpzPolyAtCap_to_slotCap h)
                    (by framecalc using hctxP2 :
                      (WithDom (FmpzPolyAtCap stP2 uP VL maxN) dU ⋆ _) mP2)
                  have hmFR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                    (fun _ h => fmpzPolyAtCap_to_slotCap h)
                    (by framecalc using hmFU : (WithDom (FmpzPolyAtCap stP2 rP RL maxN) dR ⋆ _) mP2)
                  wp_unfold; exact hRelRet 0#64 stP2 remV mP2 hwfP2 hExt0P2 (Or.inl rfl)
                    (by framecalc using hmFR)
                · let divZ := gZ * polyIntPow hZ (UL.length - VL.length)
                  have hdivNz : divZ ≠ 0 := Int.mul_ne_zero hgNz
                    (by rw [polyIntPow_eq_pow]; exact Int.pow_ne_zero hhNz)
                  have hdivDen : BigInt.Denotes stP2 divH divZ := hdivRes.resolve_left hdvNz
                  refine wp_call_spec hSdiv ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, arena, stP2, arF, RL, divZ, maxN, maxN, dV, dR, _, hwfP2, hInvF.1,
                    hdivDen, by unfold FmpzPolyUnaryCapPre; simp only [hneRV.symm, ↓reduceIte]
                                framecalc using hctxP2, ?_⟩
                  dsimp only; intro rcD stD arD alD dRD mD _ hwfD hExt2D _ _ _ hNoReD
                  obtain ⟨hare, hde, hale⟩ := hNoReD (by omega); subst arD dRD alD
                  have hExt0D := PoolState.Extends.trans hExt0P2 hExt2D
                  have hExtLD := PoolState.Extends.trans hExtLP2 hExt2D
                  constructor; rotate_left 1
                  · intro _ hmF; fbranch hD0 hDNz; rotate_left 1; · exact absurd rfl hDNz
                    unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
                    simp only [hneRV.symm, ↓reduceIte] at hmF
                    have hmFA := withDom_mono_pred (P' := FmpzPolyAtCap stD a A allocA)
                      (fun _ h => FmpzPolyAtCap.mono hExt2D h)
                      (by framecalc using hmF : (WithDom (FmpzPolyAtCap stP2 a A allocA) dA ⋆ _) mD)
                    have hmFB := withDom_mono_pred (P' := FmpzPolyAtCap stD b B allocB)
                      (fun _ h => FmpzPolyAtCap.mono hExt2D h)
                      (by framecalc using hmFA :
                        (WithDom (FmpzPolyAtCap stP2 b B allocB) dB ⋆ _) mD)
                    have hmFU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                      (fun _ h => fmpzPolyAtCap_to_slotCap h)
                      (by framecalc using hmFB :
                        (WithDom (FmpzPolyAtCap stP2 uP VL maxN) dU ⋆ _) mD)
                    have hmFR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                      (fun _ h => fmpzPolyAtCap_to_slotCap h)
                      (by framecalc using hmFU : (WithDom (FmpzPolyAtCap stD rP RL maxN) dR ⋆ _) mD)
                    wp_unfold; exact hRelRet 0#64 stD remV mD hwfD hExt0D (Or.inl rfl)
                      (by framecalc using hmFR)
                  · intro _ _ hScR hmD; fbranch hD0 hDNz; · exact absurd hD0 (by decide)
                    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmD
                    simp only [hneRV.symm, ↓reduceIte] at hmD
                    let VL' := zPolyNormalise (RL.map fun x => x.ediv divZ)
                    have hVL'len : VL'.length = RL.length :=
                      zPolyScale_len_eq hdivNz (zPolyIsNormal_normalise _) hRLne hScR
                    have hVL'pos : 1 ≤ VL'.length := by
                      cases hR : RL with
                      | nil => exact absurd hR hRLne
                      | cons _ _ => rw [hR] at hVL'len; simp at hVL'len; omega
                    have hmDU := withDom_mono_pred (P' := FmpzPolyAtCap stD uP VL maxN)
                      (fun _ h => FmpzPolyAtCap.mono hExt2D h)
                      (by framecalc using hmD : (WithDom (FmpzPolyAtCap stP2 uP VL maxN) dU ⋆ _) mD)
                    have hmDR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                      (fun _ h => fmpzPolyAtCap_to_slotCap h)
                      (by framecalc using hmDU : (WithDom (FmpzPolyAtCap stD rP RL maxN) dR ⋆ _) mD)
                    have hmDA := withDom_mono_pred (P' := FmpzPolyAtCap stD a A allocA)
                      (fun _ h => FmpzPolyAtCap.mono hExt2D h)
                      (by framecalc using hmDR :
                        (WithDom (FmpzPolyAtCap stP2 a A allocA) dA ⋆ _) mD)
                    have hmDB := withDom_mono_pred (P' := FmpzPolyAtCap stD b B allocB)
                      (fun _ h => FmpzPolyAtCap.mono hExt2D h)
                      (by framecalc using hmDA :
                        (WithDom (FmpzPolyAtCap stP2 b B allocB) dB ⋆ _) mD)
                    obtain ⟨cUD, hsUD, _, _, hlenUD, _, _, hdenUD, hldCUD, hldLUD, _, hallUD⟩ :=
                      fmpzPolyAtCap_reads (withDom_elim (by framecalc using hmDB :
                        (WithDom (FmpzPolyAtCap stD uP VL maxN) dU ⋆ _) mD))
                    have hldG' : loadVal mD i64 (cUD + (BitVec.ofNat 64 VL.length - 1) * 8) =
                        some (hsUD[VL.length - 1]'(by omega)) := by
                      rw [show (8 : BitVec 64) = 8#64 from rfl, Ext.bv64_ptr_add_mul8, hdegV]
                      exact hallUD (VL.length - 1) (by omega)
                    have hVLne2 : VL ≠ [] := by
                      cases VL with | nil => simp at hVL2 | cons _ _ => simp
                    have hdG' : BigInt.Denotes stD (hsUD[VL.length - 1]'(by omega))
                        (zPolyLead VL) := by
                      rw [zPolyLead_eq_getD hVLnorm hVLne2, list_getD_lt (by omega)]
                      exact BigIntListDenotes.getElem hdenUD (VL.length - 1) (by omega) (by omega)
                    wp_unfold; refine ⟨cUD, hldCUD, BitVec.ofNat 64 VL.length, hldLUD,
                      hsUD[VL.length - 1]'(by omega), hldG', ?_⟩
                    exact res_update_h_wp hPow hDivOom hwfD hremNe hInvF hULnorm hVLnorm
                      (zPolyIsNormal_normalise _) hVL2 hVLUL hRLne hRLlt hgNz hhNz rfl hScR
                      hPremSpec hdNat hdG' (BigInt.Denotes.mono hExtLD hdh)
                      (if negSign = 0#64 then 1 else -1) (if ns' = 0#64 then 1 else -1) hsgn'Eq
                      hInvRes (by framecalc using hmDB)
                      (fun stF remF mF hwfF hExtDF hmF => hRelRet 0#64 stF remF mF hwfF
                        (PoolState.Extends.trans hExt0D hExtDF) (Or.inl rfl) hmF)
                      (fun hNew remH hZ' stH mH hwfH hExtDH hg'Nz hh'Nz hdg' hdh' hInv' hmH =>
                        hBack VL'.length (ns', hsUD[VL.length - 1]'(by omega), hNew, ()) mH
                          (by omega) ⟨stH, VL, VL', zPolyLead VL, hZ', remH, rfl, hwfH,
                           PoolState.Extends.trans hExt0D hExtDH, hns'01, hVLnorm,
                           zPolyIsNormal_normalise _, hVL'pos, hVL2, by omega, by omega,
                           hg'Nz, hh'Nz, hdg', hdh', hInv', hmH⟩)
      · intro jNs hjNs
        have hbitU : ((BitVec.ofNat 64 UL.length - 1) &&& 1).toNat = (UL.length - 1) % 2 := by
          rw [BitVec.toNat_and, hdegU, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.and_one_is_mod]
        have hbitV : ((BitVec.ofNat 64 VL.length - 1) &&& 1).toNat = (VL.length - 1) % 2 := by
          rw [BitVec.toNat_and, hdegV, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.and_one_is_mod]
        fbranch hUodd hUeven
        · have hoU : (UL.length - 1) % 2 = 1 := by
            have : (UL.length - 1) % 2 ≠ 0 := fun h => hUodd (BitVec.eq_of_toNat_eq
              (by rw [hbitU, show (0 : BitVec 64).toNat = 0 from rfl]; exact h))
            omega
          fbranch hVodd hVeven
          · have hoV : (VL.length - 1) % 2 = 1 := by
              have : (VL.length - 1) % 2 ≠ 0 := fun h => hVodd (BitVec.eq_of_toNat_eq
                (by rw [hbitV, show (0 : BitVec 64).toNat = 0 from rfl]; exact h))
              omega
            exact hjNs (negSign ^^^ 1#64) mL ⟨by simp [ns', hoU, hoV], rfl⟩
          · have heV : (VL.length - 1) % 2 = 0 := by
              have := congrArg BitVec.toNat hVeven
              rwa [hbitV, show (0 : BitVec 64).toNat = 0 from rfl] at this
            exact hjNs negSign mL ⟨by simp [ns', heV], rfl⟩
        · have heU : (UL.length - 1) % 2 = 0 := by
            have := congrArg BitVec.toNat hUeven
            rwa [hbitU, show (0 : BitVec 64).toNat = 0 from rfl] at this
          exact hjNs negSign mL ⟨by simp [ns', heU], rfl⟩
    · have hVL1 : VL.length = 1 := by
        rw [hVLNat, show (1 : BitVec 64).toNat = 1 from rfl] at hVle1; omega
      exact res_loop_exit_wp hPow hMulOom hDivOom hNegOom hwfL hremNe hnsL01 hULnorm hVLnorm hVL1
        hUL2 hULmax hmaxLt hhNz hdh (BigInt.Denotes.mono hExt0L htDen) hInvRes hmL
        (fun ret stF remF mF hwfF hExtLF hret hmF =>
          hRelRet ret stF remF mF hwfF (PoolState.Extends.trans hExt0L hExtLF) hret hmF)
  · intro jL hjL; wp_unfold
    refine hjL V0.length (negSign0, 3#64, 3#64, ()) m0 ⟨st0, U0, V0, 1, 1, remV0, rfl, hwf0,
      PoolState.Extends.refl st0, hns01, hU0norm, hV0norm, by omega, by omega, hV0U0, hU0max,
      by decide, by decide, BigInt.Denotes.one st0, BigInt.Denotes.one st0, ?_, hm0⟩
    dsimp only
    rw [show ((1 : Int) : Rat) = 1 from rfl, rat_one_pow, rat_one_pow, Rat.mul_one,
      show ∀ x : Rat, x / 1 = x from fun x => by grind]
    exact hResInit

public section

/-! ## 3. `fmpz_poly_resultant` (`31`) -/

set_option maxRecDepth 2000 in
/-- `fmpz_poly_resultant(ctx, a, b) -> h`: exact Cohen Alg. 3.3.7 subresultant PRS resultant
(reclaims all scratch via `arena->top = saved_top`, preserving `ar' = ar`). -/
theorem fmpz_poly_resultant_wp (Γ : Env)
    (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentCapSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hSdiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzCapSpec)
    (hPrem : Γ.Has "fmpz_poly_pseudo_rem" fmpzPolyPseudoRemCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, fmpzPolyResultantSpec xs m Q X →
      Func.wp Γ fmpz_poly_resultant.body xs m Q X := by
  rintro ⟨ctx, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack (m := m) (by framecalc using hm)
  rcases sep_iff.mp (by framecalc using hctx : (FmpzPolyAt st a A ⋆ _) m) with
    ⟨ma, mra, hua, hda, hAat, hmra⟩
  obtain ⟨allocA, hAcap⟩ := fmpzPolyAt_to_atCap hAat
  obtain ⟨dA, hAdom⟩ := withDom_intro (sep_iff.mpr ⟨ma, mra, hua, hda, hAcap, hmra⟩)
  rcases sep_iff.mp (by framecalc using hAdom : (FmpzPolyAt st b B ⋆ _) m) with
    ⟨mb, mrb, hub, hdb, hBat, hmrb⟩
  obtain ⟨allocB, hBcap⟩ := fmpzPolyAt_to_atCap hBat
  obtain ⟨dB, hBdom⟩ := withDom_intro (sep_iff.mpr ⟨mb, mrb, hub, hdb, hBcap, hmrb⟩)
  have hFinish : ∀ res st' m', st'.Wf → st.Extends st' →
      (res = biOom ∨ BigInt.Denotes st' res (zPolyResultant A B)) →
      (FlintPolyCtxAt ctx st' ar ⋆ WithDom (FmpzPolyAtCap st' a A allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' b B allocB) dB ⋆ R) m' → Q (res, ()) m' := by
    intro res st' m' hwf' hExt hres hm'
    have h1' := sep_mono (P' := FmpzPolyAt st' a A) (fun _ h => fmpzPolyAtCap_to_at h)
      (withDom_elim (by framecalc using hm' : (WithDom (FmpzPolyAtCap st' a A allocA) dA ⋆ _) m'))
    have h2' := sep_mono (P' := FmpzPolyAt st' b B) (fun _ h => fmpzPolyAtCap_to_at h)
      (withDom_elim (by framecalc using h1' : (WithDom (FmpzPolyAtCap st' b B allocB) dB ⋆ _) m'))
    exact hQ res st' ar m' hwf' hExt harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar _) hres (by framecalc using h2')
  obtain ⟨cA0, hsA0, _, hnormA, hlenA0, hAle0, hltA0, hdenA0, hldCA0, hldLA0, _, hallA0⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (by framecalc using hBdom :
      (WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ _) m))
  obtain ⟨cB0, hsB0, _, hnormB, hlenB0, hBle0, hltB0, hdenB0, hldCB0, hldLB0, _, hallB0⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (by framecalc using hBdom :
      (WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ _) m))
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hBdom)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hBdom)
  dsimp only [Func.wp, fmpz_poly_resultant, fmpz_poly_resultant_body]
  wp_unfold; refine ⟨pool, hldPool, arena, hldAr, BitVec.ofNat 64 A.length, hldLA0, ?_⟩
  fbranch hA0 hAnz
  · have hAeq : A = [] := List.eq_nil_of_length_eq_zero
      (by have := congrArg BitVec.toNat hA0; rwa [hANat] at this)
    exact hQ 1#64 st ar m hwf (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar _)
      (Or.inr (by rw [hAeq, zPolyResultant_zero_left]; exact BigInt.Denotes.zero st)) hm
  · have hAne : A ≠ [] := fun h => hAnz (by rw [h]; rfl)
    have hApos : 1 ≤ A.length := by cases A with | nil => exact absurd rfl hAne | cons _ _ => simp
    refine ⟨BitVec.ofNat 64 B.length, hldLB0, ?_⟩
    fbranch hB0 hBnz
    · have hBeq : B = [] := List.eq_nil_of_length_eq_zero
        (by have := congrArg BitVec.toNat hB0; rwa [hBNat] at this)
      exact hQ 1#64 st ar m hwf (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar _)
        (Or.inr (by rw [hBeq, zPolyResultant_zero_right]; exact BigInt.Denotes.zero st)) hm
    · have hBne : B ≠ [] := fun h => hBnz (by rw [h]; rfl)
      have hBpos : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
      have hBsub : (BitVec.ofNat 64 B.length - 1).toNat = B.length - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hBNat]; change 1 ≤ B.length; omega),
          hBNat]; rfl
      have hAsub : (BitVec.ofNat 64 A.length - 1).toNat = A.length - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hANat]; change 1 ≤ A.length; omega),
          hANat]; rfl
      refine wp_join0 (fun m0 => m0 = m ∧ (A.length ≠ 1 ∨ B.length ≠ 1)) ?_ ?_
      · rintro _ m0 ⟨hm0e, hNotBoth1⟩; subst m0; dsimp only [Blocks.get_here]
        wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA0, ?_⟩
        fbranch hA1 hAge2
        · have hAL1 : A.length = 1 := by have := congrArg BitVec.toNat hA1; rwa [hANat] at this
          have hldA0 : loadVal m i64 (cA0 + 0#64 * 8#64) = some (hsA0[0]'(by omega)) := by
            rw [Ext.bv64_ptr_add_mul8]; exact hallA0 0 (by omega)
          have hAeq1 : A = [A[0]'(by omega)] := by
            cases A with | nil => simp at hAL1 | cons a0 tlA =>
              cases tlA with | cons _ _ => simp at hAL1 | nil => rfl
          have hresA1 : zPolyResultant A B = polyIntPow (A[0]'(by omega)) (B.length - 1) := by
            have ha0 : A[0]'(by omega) ≠ 0 := by
              have := zPolyIsNormal_last_ne_zero hnormA hAne
              rw [hAeq1] at this; simpa using this
            have h1 := zPolyResultant_const_left ha0 hnormB hBne
            rwa [← hAeq1] at h1
          refine ⟨cA0, hldCA0, hsA0[0]'(by omega), hldA0, BitVec.ofNat 64 B.length, hldLB0, ?_⟩
          refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
          refine ⟨st, A[0]'(by omega), _, hwf,
            BigIntListDenotes.getElem hdenA0 0 (by omega) (by omega), by framecalc using hBdom, ?_⟩
          dsimp only; intro res st1 m1 hwf1 hExt1 hres hm1; wp_unfold
          have hm1A := withDom_mono_pred (P' := FmpzPolyAtCap st1 a A allocA)
            (fun _ h => FmpzPolyAtCap.mono hExt1 h)
            (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ _) m1)
          have hm1B := withDom_mono_pred (P' := FmpzPolyAtCap st1 b B allocB)
            (fun _ h => FmpzPolyAtCap.mono hExt1 h)
            (by framecalc using hm1A : (WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ _) m1)
          have hctx1 := flintPolyCtx_repack (ctxPtr := ctx) (st := st1) (ar := ar) (m := m1)
            (by framecalc using hm1B)
          rw [hBsub, ← hresA1] at hres
          exact hFinish res st1 m1 hwf1 hExt1 hres (by framecalc using hctx1)
        · have hA2 : 2 ≤ A.length := by
            have : A.length ≠ 1 := fun h => hAge2 (by rw [h]; rfl); omega
          refine ⟨BitVec.ofNat 64 B.length, hldLB0, ?_⟩
          fbranch hB1 hBge2
          · have hBL1 : B.length = 1 := by have := congrArg BitVec.toNat hB1; rwa [hBNat] at this
            have hldB0 : loadVal m i64 (cB0 + 0#64 * 8#64) = some (hsB0[0]'(by omega)) := by
              rw [Ext.bv64_ptr_add_mul8]; exact hallB0 0 (by omega)
            have hBeq1 : B = [B[0]'(by omega)] := by
              cases B with | nil => simp at hBL1 | cons b0 tlB =>
                cases tlB with | cons _ _ => simp at hBL1 | nil => rfl
            have hresB1 : zPolyResultant A B = polyIntPow (B[0]'(by omega)) (A.length - 1) := by
              have hb0 : B[0]'(by omega) ≠ 0 := by
                have := zPolyIsNormal_last_ne_zero hnormB hBne
                rw [hBeq1] at this; simpa using this
              have h1 := zPolyResultant_const_right hb0 hnormA hAne
              rwa [← hBeq1] at h1
            refine ⟨cB0, hldCB0, hsB0[0]'(by omega), hldB0, BitVec.ofNat 64 A.length, hldLA0, ?_⟩
            refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
            refine ⟨st, B[0]'(by omega), _, hwf,
              BigIntListDenotes.getElem hdenB0 0 (by omega) (by omega),
              by framecalc using hBdom, ?_⟩
            dsimp only; intro res st1 m1 hwf1 hExt1 hres hm1; wp_unfold
            have hm1A := withDom_mono_pred (P' := FmpzPolyAtCap st1 a A allocA)
              (fun _ h => FmpzPolyAtCap.mono hExt1 h)
              (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ _) m1)
            have hm1B := withDom_mono_pred (P' := FmpzPolyAtCap st1 b B allocB)
              (fun _ h => FmpzPolyAtCap.mono hExt1 h)
              (by framecalc using hm1A : (WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ _) m1)
            have hctx1 := flintPolyCtx_repack (ctxPtr := ctx) (st := st1) (ar := ar) (m := m1)
              (by framecalc using hm1B)
            rw [hAsub, ← hresB1] at hres
            exact hFinish res st1 m1 hwf1 hExt1 hres (by framecalc using hctx1)
          · have hB2 : 2 ≤ B.length := by
              have : B.length ≠ 1 := fun h => hBge2 (by rw [h]; rfl); omega
            have hcaPos : 0 < zPolyContent A := zPolyContent_pos (by rwa [← hnormA])
            have hcbPos : 0 < zPolyContent B := zPolyContent_pos (by rwa [← hnormB])
            refine wp_call_spec hCont ?_; dsimp only [vals, Arg.val]
            refine ⟨st, A, allocA, dA, _, hwf, by framecalc using hBdom, ?_⟩
            dsimp only; intro ca st1 m1 hwf1 hExt1 hcaRes hm1
            have hm1B := withDom_mono_pred (P' := FmpzPolyAtCap st1 b B allocB)
              (fun _ h => FmpzPolyAtCap.mono hExt1 h)
              (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ _) m1)
            refine wp_call_spec hCont ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, B, allocB, dB, _, hwf1, by framecalc using hm1B, ?_⟩
            dsimp only; intro cb st2 m2 hwf2 hExt12 hcbRes hm2
            have hExt02 := PoolState.Extends.trans hExt1 hExt12
            have hm2A := withDom_mono_pred (P' := FmpzPolyAtCap st2 a A allocA)
              (fun _ h => FmpzPolyAtCap.mono hExt12 h)
              (by framecalc using hm2 : (WithDom (FmpzPolyAtCap st1 a A allocA) dA ⋆ _) m2)
            fbranch hca0 hcaNz
            · have hctx2 := flintPolyCtx_repack (ctxPtr := ctx) (st := st2) (ar := ar) (m := m2)
                (by framecalc using hm2A)
              exact hFinish 0#64 st2 m2 hwf2 hExt02 (Or.inl rfl) (by framecalc using hctx2)
            fbranch hcb0 hcbNz
            · have hctx2 := flintPolyCtx_repack (ctxPtr := ctx) (st := st2) (ar := ar) (m := m2)
                (by framecalc using hm2A)
              exact hFinish 0#64 st2 m2 hwf2 hExt02 (Or.inl rfl) (by framecalc using hctx2)
            have hcaDen : BigInt.Denotes st2 ca (zPolyContent A : Int) :=
              BigInt.Denotes.mono hExt12 (hcaRes.resolve_left hcaNz)
            have hcbDen : BigInt.Denotes st2 cb (zPolyContent B : Int) := hcbRes.resolve_left hcbNz
            obtain ⟨_, _, _, _, _, _, _, _, _, hldLB2, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
              (by framecalc using hm2A : (WithDom (FmpzPolyAtCap st2 b B allocB) dB ⋆ _) m2))
            refine ⟨BitVec.ofNat 64 B.length, hldLB2, ?_⟩
            refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, (zPolyContent A : Int), _, hwf2, hcaDen, by framecalc using hm2A, ?_⟩
            dsimp only; intro t1 st3 m3 hwf3 hExt23 ht1Res hm3
            have hExt03 := PoolState.Extends.trans hExt02 hExt23
            have hm3A := withDom_mono_pred (P' := FmpzPolyAtCap st3 a A allocA)
              (fun _ h => FmpzPolyAtCap.mono hExt23 h)
              (by framecalc using hm3 : (WithDom (FmpzPolyAtCap st2 a A allocA) dA ⋆ _) m3)
            have hm3B := withDom_mono_pred (P' := FmpzPolyAtCap st3 b B allocB)
              (fun _ h => FmpzPolyAtCap.mono hExt23 h)
              (by framecalc using hm3A : (WithDom (FmpzPolyAtCap st2 b B allocB) dB ⋆ _) m3)
            obtain ⟨_, _, _, _, _, _, _, _, _, hldLA3, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
              (by framecalc using hm3B : (WithDom (FmpzPolyAtCap st3 a A allocA) dA ⋆ _) m3))
            wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA3, ?_⟩
            refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
            refine ⟨st3, (zPolyContent B : Int), _, hwf3, BigInt.Denotes.mono hExt23 hcbDen,
              by framecalc using hm3B, ?_⟩
            dsimp only; intro t2 st4 m4 hwf4 hExt34 ht2Res hm4
            have hExt04 := PoolState.Extends.trans hExt03 hExt34
            have hm4A := withDom_mono_pred (P' := FmpzPolyAtCap st4 a A allocA)
              (fun _ h => FmpzPolyAtCap.mono hExt34 h)
              (by framecalc using hm4 : (WithDom (FmpzPolyAtCap st3 a A allocA) dA ⋆ _) m4)
            have hm4B := withDom_mono_pred (P' := FmpzPolyAtCap st4 b B allocB)
              (fun _ h => FmpzPolyAtCap.mono hExt34 h)
              (by framecalc using hm4A : (WithDom (FmpzPolyAtCap st3 b B allocB) dB ⋆ _) m4)
            fbranch ht10 ht1Nz
            · have hctx4 := flintPolyCtx_repack (ctxPtr := ctx) (st := st4) (ar := ar) (m := m4)
                (by framecalc using hm4B)
              exact hFinish 0#64 st4 m4 hwf4 hExt04 (Or.inl rfl) (by framecalc using hctx4)
            fbranch ht20 ht2Nz
            · have hctx4 := flintPolyCtx_repack (ctxPtr := ctx) (st := st4) (ar := ar) (m := m4)
                (by framecalc using hm4B)
              exact hFinish 0#64 st4 m4 hwf4 hExt04 (Or.inl rfl) (by framecalc using hctx4)
            have ht1Den : BigInt.Denotes st4 t1
                (polyIntPow (zPolyContent A : Int) (B.length - 1)) := by
              have := ht1Res.resolve_left ht1Nz; dsimp only [lift2] at this
              rw [hBsub] at this; exact BigInt.Denotes.mono hExt34 this
            have ht2Den : BigInt.Denotes st4 t2
                (polyIntPow (zPolyContent B : Int) (A.length - 1)) := by
              have := ht2Res.resolve_left ht2Nz; rwa [hAsub] at this
            refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
            refine ⟨st4, _, _, _, hwf4, ht1Den, ht2Den, by framecalc using hm4B, ?_⟩
            dsimp only; intro tH st5 m5 hwf5 hExt45 htRes hm5
            have hExt05 := PoolState.Extends.trans hExt04 hExt45
            have hExt25 := PoolState.Extends.trans hExt23 (PoolState.Extends.trans hExt34 hExt45)
            have hm5A := withDom_mono_pred (P' := FmpzPolyAtCap st5 a A allocA)
              (fun _ h => FmpzPolyAtCap.mono hExt45 h)
              (by framecalc using hm5 : (WithDom (FmpzPolyAtCap st4 a A allocA) dA ⋆ _) m5)
            have hm5B := withDom_mono_pred (P' := FmpzPolyAtCap st5 b B allocB)
              (fun _ h => FmpzPolyAtCap.mono hExt45 h)
              (by framecalc using hm5A : (WithDom (FmpzPolyAtCap st4 b B allocB) dB ⋆ _) m5)
            fbranch htH0 htHNz
            · have hctx5 := flintPolyCtx_repack (ctxPtr := ctx) (st := st5) (ar := ar) (m := m5)
                (by framecalc using hm5B)
              exact hFinish 0#64 st5 m5 hwf5 hExt05 (Or.inl rfl) (by framecalc using hctx5)
            let tZ := polyIntPow (zPolyContent A : Int) (B.length - 1) *
              polyIntPow (zPolyContent B : Int) (A.length - 1)
            have htDen : BigInt.Denotes st5 tH tZ := htRes.resolve_left htHNz
            let maxN := max A.length B.length
            obtain ⟨_, _, _, _, _, _, _, _, _, hldLA5, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
              (by framecalc using hm5B : (WithDom (FmpzPolyAtCap st5 a A allocA) dA ⋆ _) m5))
            obtain ⟨_, _, _, _, _, _, _, _, _, hldLB5, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
              (by framecalc using hm5B : (WithDom (FmpzPolyAtCap st5 b B allocB) dB ⋆ _) m5))
            refine wp_join_vars1 (t1 := i64)
              (fun maxBv mM => maxBv = BitVec.ofNat 64 maxN ∧ mM = m5) ?_ ?_
            · rintro _ maxBv mM ⟨hmaxE, hmMe⟩; subst maxBv mM; dsimp only [Blocks.get_here]
              have hldTop5 : loadVal m5 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
                loadVal_cell64 (by unfold FlintArenaAt at hm5B; framecalc using hm5B)
              wp_unfold; refine ⟨BitVec.ofNat 64 ar.top, hldTop5, ?_⟩
              refine alloc7_poly_scratch_wp (maxN := maxN) hAlloc harWf (by omega) (by omega)
                (by framecalc using hm5B) (fun mF hmF => by
                  have hctxF := flintPolyCtx_repack (ctxPtr := ctx) (st := st5) (ar := ar) (m := mF)
                    (by framecalc using hmF)
                  exact hFinish 0#64 st5 mF hwf5 hExt05 (Or.inl rfl) (by framecalc using hctxF))
                ?_
              intro uP vP rP ubP vbP rbP remP arF m7 dU dV dR hremNe hInvF hm7
              obtain ⟨mInit, hmInitE, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hmInit⟩ :=
                init3_poly_hdrs_m (maxN := maxN) (m0 := m7) (by omega) (by framecalc using hm7)
              rcases sep_iff.mp (by framecalc using hmInit : (region remP 8 ⋆ _) mInit) with
                ⟨mr1, mr2, hur, hdr, hreg, hmr2⟩
              obtain ⟨remV0, hcellRem⟩ := region_to_cell64 hreg
              have hmInitC : (FlintPolyCtxPtrs ctx pool arena st5 arF ⋆
                  WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
                  WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar.retired ⋆
                  WithDom (FmpzPolyAtCap st5 a A allocA) dA ⋆
                  WithDom (FmpzPolyAtCap st5 b B allocB) dB ⋆ R) mInit := by
                have hc := sep_iff.mpr ⟨mr1, mr2, hur, hdr, hcellRem, hmr2⟩
                have hP := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := st5) (ar := arF) (m := mInit) (by framecalc using hc)
                framecalc using hP
              wp_unfold; refine ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, ?_⟩
              rw [← hmInitE]
              refine wp_join_vars1 (t1 := i64) (fun negSign0 mUV =>
                ∃ (stUV : PoolState) (U0 V0 : FmpzPoly),
                  stUV.Wf ∧ st.Extends stUV ∧ st5.Extends stUV ∧
                  (negSign0 = 0#64 ∨ negSign0 = 1#64) ∧ zPolyIsNormal U0 ∧ zPolyIsNormal V0 ∧
                  2 ≤ V0.length ∧ V0.length ≤ U0.length ∧ U0.length ≤ maxN ∧
                  (zPolyResultant A B : Rat) =
                    (tZ : Rat) * ((if negSign0 = 0#64 then (1 : Rat) else -1) * qRes U0 V0) ∧
                  (FlintPolyCtxPtrs ctx pool arena stUV arF ⋆
                   WithDom (FmpzPolyAtCap stUV uP U0 maxN) dU ⋆
                   WithDom (FmpzPolyAtCap stUV vP V0 maxN) dV ⋆
                   WithDom (FmpzPolySlotCap rP maxN) dR ⋆ cell64 remP remV0 ⋆ MemDom ar.retired ⋆
                   WithDom (FmpzPolyAtCap stUV a A allocA) dA ⋆
                   WithDom (FmpzPolyAtCap stUV b B allocB) dB ⋆ R) mUV) ?_ ?_
              · rintro _ negSign0 mUV ⟨stUV, U0, V0, hwfUV, hExt0UV, hExt5UV, hns01, hU0norm,
                  hV0norm, hV02, hV0U0, hU0max, hResInit, hmUV⟩
                dsimp only [Blocks.get_here]
                have hldLT : loadVal mUV i64 (arena + 8#64) = some (BitVec.ofNat 64 arF.top) := by
                  have hcp := flintPolyCtxPtrs_unpack (m := mUV) (by framecalc using hmUV)
                  unfold FlintArenaAt at hcp; exact loadVal_cell64 (by framecalc using hcp)
                wp_unfold; refine ⟨BitVec.ofNat 64 arF.top, hldLT, ?_⟩
                exact res_prs_loop_wp hPow hMulOom hSdiv hPrem hSet hDivOom hNegOom hwfUV hremNe
                  hInvF hns01 hU0norm hV0norm hV02 hV0U0 hU0max (by omega)
                  (BigInt.Denotes.mono hExt5UV htDen) hResInit hmUV
                  (fun ret stF mF hwfF hExtUF hret hmF =>
                    hFinish ret stF mF hwfF (PoolState.Extends.trans hExt0UV hExtUF) hret hmF)
              · intro jUV hjUV
                obtain ⟨_, _, _, _, _, _, _, _, _, hldLAi, _, _⟩ := fmpzPolyAtCap_reads
                  (withDom_elim (by framecalc using hmInitC :
                    (WithDom (FmpzPolyAtCap st5 a A allocA) dA ⋆ _) mInit))
                obtain ⟨_, _, _, _, _, _, _, _, _, hldLBi, _, _⟩ := fmpzPolyAtCap_reads
                  (withDom_elim (by framecalc using hmInitC :
                    (WithDom (FmpzPolyAtCap st5 b B allocB) dB ⋆ _) mInit))
                wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLAi,
                  BitVec.ofNat 64 B.length, hldLBi, ?_⟩
                fbranch hgeAB hltAB
                · rw [hANat, hBNat] at hgeAB
                  refine res_div_pair_wp hSdiv hwf5 hInvF (by omega) (by omega) (by omega)
                    (by omega) (BigInt.Denotes.mono hExt25 hcaDen)
                    (BigInt.Denotes.mono hExt25 hcbDen) hmInitC
                    (fun stF mF hwfF hExt5F hmF => hFinish 0#64 stF mF hwfF
                      (PoolState.Extends.trans hExt05 hExt5F) (Or.inl rfl)
                      (by have hAt := flintPolyCtxPtrs_to_at (m := mF) (by framecalc using hmF)
                          framecalc using hAt))
                    ?_
                  intro stF U0 V0 mF hwfF hExt5F hU0n hV0n hScA hScB hmF
                  have hU0len := zPolyScale_len_eq (by omega) hU0n hAne hScA
                  have hV0len := zPolyScale_len_eq (by omega) hV0n hBne hScB
                  have ⟨_, hRel0⟩ := zPolyResultant_init_rel hnormA hnormB hA2 hB2 (by omega)
                    (by omega) hU0n hV0n (Or.inl ⟨hgeAB, rfl, hScA, hScB⟩)
                  exact hjUV 0#64 mF ⟨stF, U0, V0, hwfF, PoolState.Extends.trans hExt05 hExt5F,
                    hExt5F, Or.inl rfl, hU0n, hV0n, by omega, by omega, by omega, hRel0, hmF⟩
                · rw [hANat, hBNat] at hltAB
                  let nsSw := if (A.length - 1) % 2 = 1 ∧ (B.length - 1) % 2 = 1 then 1#64 else 0#64
                  refine wp_join_vars1 (t1 := i64) (fun ns mSw => ns = nsSw ∧ mSw = mInit) ?_ ?_
                  · rintro _ ns mSw ⟨hnse, hmSwe⟩; subst ns mSw; dsimp only [Blocks.get_here]
                    refine res_div_pair_wp (P1 := B) (P2 := A) (maxN := maxN)
                      hSdiv hwf5 hInvF (by omega) (by omega) (by omega)
                      (by omega) (BigInt.Denotes.mono hExt25 hcbDen)
                      (BigInt.Denotes.mono hExt25 hcaDen) (by framecalc using hmInitC)
                      (fun stF mF hwfF hExt5F hmF => hFinish 0#64 stF mF hwfF
                        (PoolState.Extends.trans hExt05 hExt5F) (Or.inl rfl)
                        (by have hAt := flintPolyCtxPtrs_to_at (m := mF) (by framecalc using hmF)
                            framecalc using hAt))
                      ?_
                    intro stF U0 V0 mF hwfF hExt5F hU0n hV0n hScB hScA hmF
                    have hU0len := zPolyScale_len_eq (by omega) hU0n hBne hScB
                    have hV0len := zPolyScale_len_eq (by omega) hV0n hAne hScA
                    have ⟨_, hRel0⟩ := zPolyResultant_init_rel hnormA hnormB hA2 hB2 (by omega)
                      (by omega) hU0n hV0n (Or.inr ⟨hltAB, rfl, hScB, hScA⟩)
                    have hns01 : nsSw = 0#64 ∨ nsSw = 1#64 := by dsimp [nsSw]; split <;> simp
                    exact hjUV nsSw mF ⟨stF, U0, V0, hwfF, PoolState.Extends.trans hExt05 hExt5F,
                      hExt5F, hns01, hU0n, hV0n, by omega, by omega, by omega, hRel0,
                      by framecalc using hmF⟩
                  · intro jSw hjSw
                    have hbitA : ((BitVec.ofNat 64 A.length - 1) &&& 1).toNat =
                        (A.length - 1) % 2 := by
                      rw [BitVec.toNat_and, hAsub, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.and_one_is_mod]
                    have hbitB : ((BitVec.ofNat 64 B.length - 1) &&& 1).toNat =
                        (B.length - 1) % 2 := by
                      rw [BitVec.toNat_and, hBsub, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.and_one_is_mod]
                    wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLAi, ?_⟩
                    fbranch hAodd hAeven
                    · have hoA : (A.length - 1) % 2 = 1 := by
                        have : (A.length - 1) % 2 ≠ 0 := fun h => hAodd (BitVec.eq_of_toNat_eq
                          (by rw [hbitA, show (0 : BitVec 64).toNat = 0 from rfl]; exact h))
                        omega
                      refine ⟨BitVec.ofNat 64 B.length, hldLBi, ?_⟩
                      fbranch hBodd hBeven
                      · have hoB : (B.length - 1) % 2 = 1 := by
                          have : (B.length - 1) % 2 ≠ 0 := fun h => hBodd (BitVec.eq_of_toNat_eq
                            (by rw [hbitB, show (0 : BitVec 64).toNat = 0 from rfl]; exact h))
                          omega
                        exact hjSw 1#64 mInit ⟨by simp [nsSw, hoA, hoB], rfl⟩
                      · have heB : (B.length - 1) % 2 = 0 := by
                          have := congrArg BitVec.toNat hBeven
                          rwa [hbitB, show (0 : BitVec 64).toNat = 0 from rfl] at this
                        exact hjSw 0#64 mInit ⟨by simp [nsSw, heB], rfl⟩
                    · have heA : (A.length - 1) % 2 = 0 := by
                        have := congrArg BitVec.toNat hAeven
                        rwa [hbitA, show (0 : BitVec 64).toNat = 0 from rfl] at this
                      exact hjSw 0#64 mInit ⟨by simp [nsSw, heA], rfl⟩
            · intro jMax hjMax
              wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA5,
                BitVec.ofNat 64 B.length, hldLB5, ?_⟩
              fbranch hgt hle
              · rw [hANat, hBNat] at hgt
                exact ⟨BitVec.ofNat 64 A.length, hldLA5,
                  hjMax (BitVec.ofNat 64 A.length) m5 ⟨by congr 1; omega, rfl⟩⟩
              · rw [hANat, hBNat] at hle
                exact ⟨BitVec.ofNat 64 B.length, hldLB5,
                  hjMax (BitVec.ofNat 64 B.length) m5 ⟨by congr 1; omega, rfl⟩⟩
      · intro jNB1 hjNB1
        wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA0, ?_⟩
        fbranch hA1 hAn1
        · have hAL1 : A.length = 1 := by have := congrArg BitVec.toNat hA1; rwa [hANat] at this
          refine ⟨BitVec.ofNat 64 B.length, hldLB0, ?_⟩
          fbranch hB1 hBn1
          · have hBL1 : B.length = 1 := by have := congrArg BitVec.toNat hB1; rwa [hBNat] at this
            have hres1 : zPolyResultant A B = 1 := by
              cases hA : A with
              | nil => simp [hA] at hAL1
              | cons a0 tlA =>
                cases tlA with
                | cons _ _ => simp [hA] at hAL1
                | nil =>
                  have ha0 : a0 ≠ 0 := by
                    have := zPolyIsNormal_last_ne_zero hnormA hAne; simpa [hA] using this
                  rw [zPolyResultant_const_left ha0 hnormB hBne, hBL1]; rfl
            exact hQ 3#64 st ar m hwf (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
              (ArenaState.Conserves.refl ar _)
              (Or.inr (by rw [hres1]; exact BigInt.Denotes.one st)) hm
          · exact hjNB1 m ⟨rfl, Or.inr fun h => hBn1 (by rw [h]; rfl)⟩
        · exact hjNB1 m ⟨rfl, Or.inl fun h => hAn1 (by rw [h]; rfl)⟩

end

end LeanQbe.T.Examples.Flint.Proofs
