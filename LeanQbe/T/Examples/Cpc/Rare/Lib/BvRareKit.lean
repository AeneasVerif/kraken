/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
public import LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
import LeanQbe.T.Examples.Cpc.Rare.Tactics
import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# Shared BitVec RARE Pattern Evaluator, Guard Unpackers, & Schemas (`Cpc.Rare.Lib.BvRareKit`)

Shared `<= std3` verification kit for `BvBasic`, `BvBitwise`, `BvArith`, `BvShift`, and
`BvExtract`:
1. Typeclass-driven RPN (`EvalExprEq`) and pattern (`PatVal`) value synthesis (`O(|pat|)`).
2. Typed `PatDenotes` / `SemGuardHolds` unpackers and `kit_bv_prep` tactic macro.
3. Reusable variadic `appv` and bitwise-over-concat pullup soundness schemas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.BvRareKit

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack

/-! ## 1. Register, RPN Expression, and Pattern Value Typeclasses -/

@[expose] public section

class TermRegVal {tm : TheoryModel} (si : SemInst tm) (r : Nat)
    (val : outParam (DynVal tm.R tm.U tm.D)) : Prop where
  eq_some : si.terms r = some val

class NumRegVal (nums : Nat → Option Nat) (rn : Nat) (val : outParam Nat) : Prop where
  eq_some : nums rn = some val

class PosNat (w : Nat) : Prop where
  pos : 0 < w

class EvalExprEq (nums : Nat → Option Nat) (e : List ExprOp) (val : outParam Nat) : Prop where
  pres : ExprPreserves e
  eq_of_some : ∀ {v : Nat}, evalExpr nums e = some v → v = val

class PatVal (tm : TheoryModel) (si : SemInst tm) (p : Pat)
    (val : outParam (DynVal tm.R tm.U tm.D)) : Prop where
  eq_of_den : ∀ {v : DynVal tm.R tm.U tm.D}, PatDenotes tm si p v → v = val

def bvCmpCastSem (op : NodeOp) {w1 w2 : Nat} (x : BitVec w1) (y : BitVec w2) : Prop :=
  ∃ hw : w2 = w1, bvCmpSem op x (y.cast hw)

end

public section

/-! ### 1.1 RPN `EvalExprEq` Instances -/

instance instEvalExprLit0 {nums : Nat → Option Nat} : EvalExprEq nums (eLit 0) 0 where
  pres := exprPreserves_pushi _
  eq_of_some h := Option.some.inj (h.symm.trans (evalExpr_pushi_singleton nums _))

instance instEvalExprLit1 {nums : Nat → Option Nat} : EvalExprEq nums (eLit 1) 1 where
  pres := exprPreserves_pushi _
  eq_of_some h := Option.some.inj (h.symm.trans (evalExpr_pushi_singleton nums _))

instance instEvalExprReg {nums : Nat → Option Nat} {rn val : Nat}
    [h : NumRegVal nums rn val] : EvalExprEq nums (eReg rn) val where
  pres := exprPreserves_pushr rn
  eq_of_some he :=
    Option.some.inj (((evalExpr_pushr_eq_some_iff nums rn _).mp he).2.1.symm.trans h.eq_some)

instance instEvalExprAdd {nums : Nat → Option Nat} {a b : List ExprOp} {va vb : Nat}
    [ha : EvalExprEq nums a va] [hb : EvalExprEq nums b vb] :
    EvalExprEq nums (eAdd a b) (va + vb) where
  pres := exprPreserves_bin ha.pres hb.pres (.inl rfl)
  eq_of_some he := by
    rcases evalExpr_add_mp ha.pres hb.pres he with ⟨v1, v2, h1, h2, _, rfl⟩
    rw [ha.eq_of_some h1, hb.eq_of_some h2]

instance instEvalExprSub {nums : Nat → Option Nat} {a b : List ExprOp} {va vb : Nat}
    [ha : EvalExprEq nums a va] [hb : EvalExprEq nums b vb] :
    EvalExprEq nums (eSub a b) (va - vb) where
  pres := exprPreserves_bin ha.pres hb.pres (.inr (.inl rfl))
  eq_of_some he := by
    rcases evalExpr_sub_mp ha.pres hb.pres he with ⟨v1, v2, h1, h2, _, rfl⟩
    rw [ha.eq_of_some h1, hb.eq_of_some h2]

instance instEvalExprMod {nums : Nat → Option Nat} {a b : List ExprOp} {va vb : Nat}
    [ha : EvalExprEq nums a va] [hb : EvalExprEq nums b vb] :
    EvalExprEq nums (eMod a b) (va % vb) where
  pres := exprPreserves_bin ha.pres hb.pres (.inr (.inr (.inr (.inr rfl))))
  eq_of_some he := by
    rcases evalExpr_mod_mp ha.pres hb.pres he with ⟨v1, v2, h1, h2, _, rfl⟩
    rw [ha.eq_of_some h1, hb.eq_of_some h2]

/-! ### 1.2 `PatVal` Instances (Leaves, Inline Guards, Core, BV, & Conversions) -/

theorem patVal_eq {tm : TheoryModel} {si : SemInst tm} {p : Pat}
    {val v : DynVal tm.R tm.U tm.D} [hp : PatVal tm si p val]
    (h : PatDenotes tm si p v) : v = val :=
  hp.eq_of_den h

instance instPatValVar {tm : TheoryModel} {si : SemInst tm} {r : Nat}
    {dv : DynVal tm.R tm.U tm.D} [h : TermRegVal si r dv] :
    PatVal tm si (pvar r) dv where
  eq_of_den hd := den_var_eq hd h.eq_some

instance instPatValTrue {tm : TheoryModel} {si : SemInst tm} :
    PatVal tm si pTrue ⟨.bool, True⟩ where
  eq_of_den := den_true

instance instPatValFalse {tm : TheoryModel} {si : SemInst tm} :
    PatVal tm si pFalse ⟨.bool, False⟩ where
  eq_of_den := den_false

instance instPatValNumx {tm : TheoryModel} {si : SemInst tm} {e : List ExprOp} {n : Nat}
    [he : EvalExprEq si.nums e n] : PatVal tm si (pnumx e) ⟨.int, Int.ofNat n⟩ where
  eq_of_den hd := by
    rcases den_numx hd with ⟨n', h1, rfl⟩
    rw [he.eq_of_some h1]

instance instPatValBvlit {tm : TheoryModel} {si : SemInst tm} {rv rw : Nat}
    {dv : DynVal tm.R tm.U tm.D} [h : TermRegVal si rv dv] :
    PatVal tm si (pbvlit rv rw) dv where
  eq_of_den hd := by
    rcases den_bvlit hd with ⟨_, _, _, _, _, _, _, ht, _⟩
    exact den_var_eq ht h.eq_some

instance instPatValBvxZero {tm : TheoryModel} {si : SemInst tm} {e : List ExprOp} {w : Nat}
    [he : EvalExprEq si.nums e w] : PatVal tm si (bvxZero e) ⟨.bv w, 0#w⟩ where
  eq_of_den hd := by
    rcases den_bvx_zero hd with ⟨w', h1, _, rfl⟩
    cases he.eq_of_some h1; rfl

instance instPatValBvxOnes {tm : TheoryModel} {si : SemInst tm} {e : List ExprOp} {w : Nat}
    [he : EvalExprEq si.nums e w] : PatVal tm si (bvxOnes e) ⟨.bv w, BitVec.allOnes w⟩ where
  eq_of_den hd := by
    rcases den_bvx_ones hd with ⟨w', h1, _, rfl⟩
    cases he.eq_of_some h1; rfl

instance instPatValBvxVal {tm : TheoryModel} {si : SemInst tm} {e1 e2 : List ExprOp}
    {n w : Nat} [h1 : EvalExprEq si.nums e1 n] [h2 : EvalExprEq si.nums e2 w] :
    PatVal tm si (bvxVal e1 e2) ⟨.bv w, BitVec.ofNat w n⟩ where
  eq_of_den hd := by
    rcases den_bvx_val hd with ⟨w', n', hw, _, hn, _, rfl⟩
    cases h1.eq_of_some hn; cases h2.eq_of_some hw; rfl

instance instPatValBvxPow2 {tm : TheoryModel} {si : SemInst tm} {e1 e2 : List ExprOp}
    {p w : Nat} [h1 : EvalExprEq si.nums e1 p] [h2 : EvalExprEq si.nums e2 w] :
    PatVal tm si (bvxPow2 e1 e2) ⟨.bv w, BitVec.ofNat w (2 ^ p)⟩ where
  eq_of_den hd := by
    rcases den_bvx_pow2 hd with ⟨w', p', hw, _, hp, _, rfl⟩
    cases h1.eq_of_some hp; cases h2.eq_of_some hw; rfl

instance instPatValBvxNegPow2 {tm : TheoryModel} {si : SemInst tm} {e1 e2 : List ExprOp}
    {p w : Nat} [h1 : EvalExprEq si.nums e1 p] [h2 : EvalExprEq si.nums e2 w] :
    PatVal tm si (bvxNegPow2 e1 e2) ⟨.bv w, Ops.Bv.bvneg (BitVec.ofNat w (2 ^ p))⟩ where
  eq_of_den hd := by
    rcases den_bvx_negpow2 hd with ⟨w', p', hw, _, hp, _, rfl⟩
    cases h1.eq_of_some hp; cases h2.eq_of_some hw; rfl

instance (priority := high) instPatValMsbOne {tm : TheoryModel} {si : SemInst tm}
    {rn w : Nat} {p : Pat} {z : BitVec w}
    [hn : NumRegVal si.nums rn w] [hw : PosNat w] [hp : PatVal tm si p ⟨.bv w, z⟩] :
    PatVal tm si
      (pEq (pBvExtract (pnumx (eSub (eReg rn) (eLit 1))) (pnumx (eSub (eReg rn) (eLit 1))) p)
        (bvxVal (eLit 1) (eLit 1)))
      ⟨.bool, z.msb = true⟩ where
  eq_of_den hd := by
    have _ := hn
    rcases den_eq hd with ⟨σ, a, b, ha, hb, rfl⟩
    have hb1 := den_bvx_val11 hb
    have hσ : σ = .bv 1 := (Sigma.mk.inj hb1).1; subst hσ
    have hbV : b = 1#1 := dynVal_bv_inj hb1; subst hbV
    rcases den_bvextract ha with ⟨hi, lo, wz, zv, hhi, hlo, hzp, haEq⟩
    cases Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (patVal_eq hhi)).2)
    cases Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (patVal_eq hlo)).2)
    have hzvEq := hp.eq_of_den hzp
    have hwz : wz = w := SmtSort.bv.inj (Sigma.mk.inj hzvEq).1; subst wz
    have hzv : zv = z := dynVal_bv_inj hzvEq; subst zv
    apply dynVal_eq_of_bool_iff
    have hIff : (a = 1#1) ↔
        (⟨.bv ((w - 1) - (w - 1) + 1), Ops.Bv.bvextract (w - 1) (w - 1) z⟩ :
          DynVal tm.R tm.U tm.D) = ⟨.bv 1, 1#1⟩ := by
      rw [← haEq]; exact ⟨congrArg (Sigma.mk (SmtSort.bv 1)), dynVal_bv_inj⟩
    rw [hIff]
    exact bvextract_msb_eq_one_iff hw.pos z

instance (priority := high) instPatValMsbZero {tm : TheoryModel} {si : SemInst tm}
    {rn w : Nat} {p : Pat} {z : BitVec w}
    [hn : NumRegVal si.nums rn w] [hw : PosNat w] [hp : PatVal tm si p ⟨.bv w, z⟩] :
    PatVal tm si
      (pEq (pBvExtract (pnumx (eSub (eReg rn) (eLit 1))) (pnumx (eSub (eReg rn) (eLit 1))) p)
        (bvxVal (eLit 0) (eLit 1)))
      ⟨.bool, z.msb = false⟩ where
  eq_of_den hd := by
    have _ := hn
    rcases den_eq hd with ⟨σ, a, b, ha, hb, rfl⟩
    have hb0 := den_bvx_val01 hb
    have hσ : σ = .bv 1 := (Sigma.mk.inj hb0).1; subst hσ
    have hbV : b = 0#1 := dynVal_bv_inj hb0; subst hbV
    rcases den_bvextract ha with ⟨hi, lo, wz, zv, hhi, hlo, hzp, haEq⟩
    cases Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (patVal_eq hhi)).2)
    cases Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (patVal_eq hlo)).2)
    have hzvEq := hp.eq_of_den hzp
    have hwz : wz = w := SmtSort.bv.inj (Sigma.mk.inj hzvEq).1; subst wz
    have hzv : zv = z := dynVal_bv_inj hzvEq; subst zv
    have haBit : a = BitVec.ofBool z.msb := by
      have h1 : (⟨.bv 1, a⟩ : DynVal tm.R tm.U tm.D) =
          ⟨.bv 1, (Ops.Bv.bvextract (w - 1) (w - 1) z).cast (by omega)⟩ := by
        rw [haEq, dynVal_bv_cast_eq]
      rw [dynVal_bv_inj h1, bvextract_msb_eq_bv1 hw.pos z]
    rw [haBit]
    exact dynVal_eq_of_bool_iff (by cases z.msb <;> simp)

instance (priority := high) instPatValNotMsbOne {tm : TheoryModel} {si : SemInst tm}
    {rn w : Nat} {p : Pat} {z : BitVec w}
    [hn : NumRegVal si.nums rn w] [hw : PosNat w] [hp : PatVal tm si p ⟨.bv w, z⟩] :
    PatVal tm si
      (pNot (pEq (pBvExtract (pnumx (eSub (eReg rn) (eLit 1)))
        (pnumx (eSub (eReg rn) (eLit 1))) p) (bvxVal (eLit 1) (eLit 1))))
      ⟨.bool, z.msb = false⟩ where
  eq_of_den hd := by
    rcases den_not hd with ⟨P, hP, rfl⟩
    have hP1 := patVal_eq hP
    have hP' : P = (z.msb = true) := eq_of_heq (Sigma.mk.inj hP1).2; subst hP'
    exact dynVal_eq_of_bool_iff (by cases z.msb <;> simp)

instance instPatValNot {tm : TheoryModel} {si : SemInst tm} {p : Pat} {P : Prop}
    [hp : PatVal tm si p ⟨.bool, P⟩] : PatVal tm si (pNot p) ⟨.bool, ¬ P⟩ where
  eq_of_den hd := by
    rcases den_not hd with ⟨Q, hQ, rfl⟩
    cases eq_of_heq (Sigma.mk.inj (hp.eq_of_den hQ)).2; rfl

instance instPatValAnd2 {tm : TheoryModel} {si : SemInst tm} {p q : Pat} {P Q : Prop}
    [hp : PatVal tm si p ⟨.bool, P⟩] [hq : PatVal tm si q ⟨.bool, Q⟩] :
    PatVal tm si (pAnd2 p q) ⟨.bool, P ∧ Q⟩ where
  eq_of_den hd := by
    rcases den_and2 hd with ⟨P', Q', h1, h2, rfl⟩
    cases eq_of_heq (Sigma.mk.inj (hp.eq_of_den h1)).2
    cases eq_of_heq (Sigma.mk.inj (hq.eq_of_den h2)).2; rfl

instance instPatValOr2 {tm : TheoryModel} {si : SemInst tm} {p q : Pat} {P Q : Prop}
    [hp : PatVal tm si p ⟨.bool, P⟩] [hq : PatVal tm si q ⟨.bool, Q⟩] :
    PatVal tm si (pOr2 p q) ⟨.bool, P ∨ Q⟩ where
  eq_of_den hd := by
    rcases den_or2 hd with ⟨P', Q', h1, h2, rfl⟩
    cases eq_of_heq (Sigma.mk.inj (hp.eq_of_den h1)).2
    cases eq_of_heq (Sigma.mk.inj (hq.eq_of_den h2)).2; rfl

instance instPatValEqSame {tm : TheoryModel} {si : SemInst tm} {a b : Pat}
    {σ : SmtSort} {x y : Value tm.R tm.U tm.D σ}
    [ha : PatVal tm si a ⟨σ, x⟩] [hb : PatVal tm si b ⟨σ, y⟩] :
    PatVal tm si (pEq a b) ⟨.bool, x = y⟩ where
  eq_of_den hd := by
    rcases den_eq hd with ⟨σ', xa, xb, h1, h2, rfl⟩
    have ea := ha.eq_of_den h1
    have hσ : σ' = σ := (Sigma.mk.inj ea).1; subst hσ
    cases eq_of_heq (Sigma.mk.inj ea).2
    cases eq_of_heq (Sigma.mk.inj (hb.eq_of_den h2)).2; rfl

instance (priority := low) instPatValEqAny {tm : TheoryModel} {si : SemInst tm} {a b : Pat}
    {va vb : DynVal tm.R tm.U tm.D}
    [ha : PatVal tm si a va] [hb : PatVal tm si b vb] :
    PatVal tm si (pEq a b) ⟨.bool, va = vb⟩ where
  eq_of_den hd := by
    rcases den_eq hd with ⟨σ, xa, xb, h1, h2, rfl⟩
    have ea := ha.eq_of_den h1
    have eb := hb.eq_of_den h2
    exact dynVal_eq_of_bool_iff
      ⟨fun h => ea ▸ eb ▸ congrArg (Sigma.mk σ) h,
       fun h => eq_of_heq (Sigma.mk.inj (ea.trans (h.trans eb.symm))).2⟩

instance instPatValIte {tm : TheoryModel} {si : SemInst tm} {c t e : Pat}
    {P : Prop} {σ : SmtSort} {vt ve : Value tm.R tm.U tm.D σ}
    [hc : PatVal tm si c ⟨.bool, P⟩] [ht : PatVal tm si t ⟨σ, vt⟩]
    [he : PatVal tm si e ⟨σ, ve⟩] :
    PatVal tm si (pIte c t e) ⟨σ, Ops.Core.smtIte P vt ve⟩ where
  eq_of_den hd := by
    rcases den_ite hd with ⟨P', σ', vt', ve', h1, h2, h3, rfl⟩
    cases eq_of_heq (Sigma.mk.inj (hc.eq_of_den h1)).2
    have et := ht.eq_of_den h2
    have hσ : σ' = σ := (Sigma.mk.inj et).1; subst hσ
    cases eq_of_heq (Sigma.mk.inj et).2
    cases eq_of_heq (Sigma.mk.inj (he.eq_of_den h3)).2; rfl

instance instPatValBvNot {tm : TheoryModel} {si : SemInst tm} {p : Pat} {w : Nat}
    {x : BitVec w} [hp : PatVal tm si p ⟨.bv w, x⟩] :
    PatVal tm si (pBvNot p) ⟨.bv w, Ops.Bv.bvnot x⟩ where
  eq_of_den hd := by
    rcases den_bvnot hd with ⟨w', x', h1, rfl⟩
    have e1 := hp.eq_of_den h1
    have hw : w' = w := SmtSort.bv.inj (Sigma.mk.inj e1).1; subst hw
    cases dynVal_bv_inj e1; rfl

instance instPatValBvNeg {tm : TheoryModel} {si : SemInst tm} {p : Pat} {w : Nat}
    {x : BitVec w} [hp : PatVal tm si p ⟨.bv w, x⟩] :
    PatVal tm si (pBvNeg p) ⟨.bv w, Ops.Bv.bvneg x⟩ where
  eq_of_den hd := by
    rcases den_bvneg hd with ⟨w', x', h1, rfl⟩
    have e1 := hp.eq_of_den h1
    have hw : w' = w := SmtSort.bv.inj (Sigma.mk.inj e1).1; subst hw
    cases dynVal_bv_inj e1; rfl

instance instPatValUbvToInt {tm : TheoryModel} {si : SemInst tm} {p : Pat} {w : Nat}
    {x : BitVec w} [hp : PatVal tm si p ⟨.bv w, x⟩] :
    PatVal tm si (pUbvToInt p) ⟨.int, Ops.Bv.ubvToInt x⟩ where
  eq_of_den hd := by
    rcases den_ubvToInt hd with ⟨w', x', h1, rfl⟩
    have e1 := hp.eq_of_den h1
    have hw : w' = w := SmtSort.bv.inj (Sigma.mk.inj e1).1; subst hw
    cases dynVal_bv_inj e1; rfl

private theorem den_bv_nary2_val {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    (hop : isBvVariadicOp op = true) {a b : Pat} {w : Nat} {x y : BitVec w}
    {v : DynVal tm.R tm.U tm.D}
    (ha : PatVal tm si a ⟨.bv w, x⟩) (hb : PatVal tm si b ⟨.bv w, y⟩)
    (hd : PatDenotes tm si (papp op [a, b]) v) :
    v = ⟨.bv w, bvNary2Sem op x y⟩ := by
  rcases den_bv_nary2 hop hd with ⟨w', x', y', h1, h2, rfl⟩
  have e1 := ha.eq_of_den h1
  have hw : w' = w := SmtSort.bv.inj (Sigma.mk.inj e1).1; subst hw
  cases dynVal_bv_inj e1; cases dynVal_bv_inj (hb.eq_of_den h2); rfl

private theorem den_bv_bin_val {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    (hop : isBvBinOp op = true) {a b : Pat} {w : Nat} {x y : BitVec w}
    {v : DynVal tm.R tm.U tm.D}
    (ha : PatVal tm si a ⟨.bv w, x⟩) (hb : PatVal tm si b ⟨.bv w, y⟩)
    (hd : PatDenotes tm si (papp op [a, b]) v) :
    v = ⟨.bv w, bvBinSem op x y⟩ := by
  rcases den_bv_bin hop hd with ⟨w', x', y', h1, h2, rfl⟩
  have e1 := ha.eq_of_den h1
  have hw : w' = w := SmtSort.bv.inj (Sigma.mk.inj e1).1; subst hw
  cases dynVal_bv_inj e1; cases dynVal_bv_inj (hb.eq_of_den h2); rfl

private theorem den_bv_cmp_val {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    (hop : isBvCmpOp op = true) {a b : Pat} {w : Nat} {x y : BitVec w}
    {v : DynVal tm.R tm.U tm.D}
    (ha : PatVal tm si a ⟨.bv w, x⟩) (hb : PatVal tm si b ⟨.bv w, y⟩)
    (hd : PatDenotes tm si (papp op [a, b]) v) :
    v = ⟨.bool, bvCmpSem op x y⟩ := by
  rcases den_bv_cmp hop hd with ⟨w', x', y', h1, h2, rfl⟩
  have e1 := ha.eq_of_den h1
  have hw : w' = w := SmtSort.bv.inj (Sigma.mk.inj e1).1; subst hw
  cases dynVal_bv_inj e1; cases dynVal_bv_inj (hb.eq_of_den h2); rfl

private theorem den_bv_cmp_cast_val {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    (hop : isBvCmpOp op = true) {a b : Pat} {w1 w2 : Nat} {x : BitVec w1} {y : BitVec w2}
    {v : DynVal tm.R tm.U tm.D}
    (ha : PatVal tm si a ⟨.bv w1, x⟩) (hb : PatVal tm si b ⟨.bv w2, y⟩)
    (hd : PatDenotes tm si (papp op [a, b]) v) :
    v = ⟨.bool, bvCmpCastSem op x y⟩ := by
  rcases den_bv_cmp hop hd with ⟨w', x', y', h1, h2, rfl⟩
  have e1 := ha.eq_of_den h1
  have hw1 : w' = w1 := SmtSort.bv.inj (Sigma.mk.inj e1).1; subst hw1
  cases dynVal_bv_inj e1
  have e2 := hb.eq_of_den h2
  have hw2 : w' = w2 := SmtSort.bv.inj (Sigma.mk.inj e2).1; subst hw2
  cases dynVal_bv_inj e2
  exact dynVal_eq_of_bool_iff ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩

instance instPatValBvAnd2 {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvAnd2 a b) ⟨.bv w, Ops.Bv.bvand x y⟩ :=
  ⟨den_bv_nary2_val (op := .bvand) rfl ha hb⟩

instance instPatValBvOr2 {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvOr2 a b) ⟨.bv w, Ops.Bv.bvor x y⟩ :=
  ⟨den_bv_nary2_val (op := .bvor) rfl ha hb⟩

instance instPatValBvXor2 {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvXor2 a b) ⟨.bv w, Ops.Bv.bvxor x y⟩ :=
  ⟨den_bv_nary2_val (op := .bvxor) rfl ha hb⟩

instance instPatValBvAdd2 {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvAdd2 a b) ⟨.bv w, Ops.Bv.bvadd x y⟩ :=
  ⟨den_bv_nary2_val (op := .bvadd) rfl ha hb⟩

instance instPatValBvMul2 {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvMul2 a b) ⟨.bv w, Ops.Bv.bvmul x y⟩ :=
  ⟨den_bv_nary2_val (op := .bvmul) rfl ha hb⟩

instance instPatValBvSub {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvSub a b) ⟨.bv w, Ops.Bv.bvsub x y⟩ :=
  ⟨den_bv_bin_val (op := .bvsub) rfl ha hb⟩

instance instPatValBvUdiv {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvUdiv a b) ⟨.bv w, Ops.Bv.bvudiv x y⟩ :=
  ⟨den_bv_bin_val (op := .bvudiv) rfl ha hb⟩

instance instPatValBvUrem {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvUrem a b) ⟨.bv w, Ops.Bv.bvurem x y⟩ :=
  ⟨den_bv_bin_val (op := .bvurem) rfl ha hb⟩

instance instPatValBvComp {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvComp a b) ⟨.bv 1, Ops.Bv.bvcomp x y⟩ where
  eq_of_den hd := by
    rcases den_bvcomp hd with ⟨w', x', y', h1, h2, rfl⟩
    have e1 := ha.eq_of_den h1
    have hw : w' = w := SmtSort.bv.inj (Sigma.mk.inj e1).1; subst hw
    cases dynVal_bv_inj e1; cases dynVal_bv_inj (hb.eq_of_den h2); rfl

instance instPatValBvConcat {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w1 w2 : Nat}
    {x : BitVec w1} {y : BitVec w2}
    [ha : PatVal tm si a ⟨.bv w1, x⟩] [hb : PatVal tm si b ⟨.bv w2, y⟩] :
    PatVal tm si (pBvConcat a b) ⟨.bv (w1 + w2), Ops.Bv.bvconcat x y⟩ where
  eq_of_den hd := by
    rcases den_bvconcat hd with ⟨w1', w2', x', y', h1, h2, rfl⟩
    have e1 := ha.eq_of_den h1
    have hw1 : w1' = w1 := SmtSort.bv.inj (Sigma.mk.inj e1).1; subst hw1
    cases dynVal_bv_inj e1
    have e2 := hb.eq_of_den h2
    have hw2 : w2' = w2 := SmtSort.bv.inj (Sigma.mk.inj e2).1; subst hw2
    cases dynVal_bv_inj e2; rfl

instance instPatValBvExtract {tm : TheoryModel} {si : SemInst tm} {pHi pLo pX : Pat}
    {hi lo w : Nat} {x : BitVec w}
    [hhi : PatVal tm si pHi ⟨.int, Int.ofNat hi⟩]
    [hlo : PatVal tm si pLo ⟨.int, Int.ofNat lo⟩]
    [hx : PatVal tm si pX ⟨.bv w, x⟩] :
    PatVal tm si (pBvExtract pHi pLo pX) ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩ where
  eq_of_den hd := by
    rcases den_bvextract hd with ⟨hi', lo', w', x', h1, h2, h3, rfl⟩
    cases Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (hhi.eq_of_den h1)).2)
    cases Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (hlo.eq_of_den h2)).2)
    have e3 := hx.eq_of_den h3
    have hw : w' = w := SmtSort.bv.inj (Sigma.mk.inj e3).1; subst hw
    cases dynVal_bv_inj e3; rfl

instance instPatValBvZeroExt {tm : TheoryModel} {si : SemInst tm} {pK pX : Pat}
    {k w : Nat} {x : BitVec w}
    [hk : PatVal tm si pK ⟨.int, Int.ofNat k⟩] [hx : PatVal tm si pX ⟨.bv w, x⟩] :
    PatVal tm si (pBvZeroExt pK pX) ⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩ where
  eq_of_den hd := by
    rcases den_bvZeroExtend hd with ⟨k', w', x', h1, h2, rfl⟩
    cases Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (hk.eq_of_den h1)).2)
    have e2 := hx.eq_of_den h2
    have hw : w' = w := SmtSort.bv.inj (Sigma.mk.inj e2).1; subst hw
    cases dynVal_bv_inj e2; rfl

instance instPatValBvSignExt {tm : TheoryModel} {si : SemInst tm} {pK pX : Pat}
    {k w : Nat} {x : BitVec w}
    [hk : PatVal tm si pK ⟨.int, Int.ofNat k⟩] [hx : PatVal tm si pX ⟨.bv w, x⟩] :
    PatVal tm si (pBvSignExt pK pX) ⟨.bv (w + k), Ops.Bv.bvsignExtend k x⟩ where
  eq_of_den hd := by
    rcases den_bvSignExtend hd with ⟨k', w', x', h1, h2, rfl⟩
    cases Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (hk.eq_of_den h1)).2)
    have e2 := hx.eq_of_den h2
    have hw : w' = w := SmtSort.bv.inj (Sigma.mk.inj e2).1; subst hw
    cases dynVal_bv_inj e2; rfl

instance instPatValBvRepeat {tm : TheoryModel} {si : SemInst tm} {pK pX : Pat}
    {k w : Nat} {x : BitVec w}
    [hk : PatVal tm si pK ⟨.int, Int.ofNat k⟩] [hx : PatVal tm si pX ⟨.bv w, x⟩] :
    PatVal tm si (pBvRepeat pK pX) ⟨.bv (w * k), Ops.Bv.bvrepeat k x⟩ where
  eq_of_den hd := by
    rcases den_bvRepeat hd with ⟨k', w', x', h1, h2, rfl⟩
    cases Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (hk.eq_of_den h1)).2)
    have e2 := hx.eq_of_den h2
    have hw : w' = w := SmtSort.bv.inj (Sigma.mk.inj e2).1; subst hw
    cases dynVal_bv_inj e2; rfl

instance instPatValBvUlt {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvUlt a b) ⟨.bool, Ops.Bv.bvult x y⟩ :=
  ⟨den_bv_cmp_val (op := .bvult) rfl ha hb⟩

instance (priority := low) instPatValBvUltCast {tm : TheoryModel} {si : SemInst tm}
    {a b : Pat} {w1 w2 : Nat} {x : BitVec w1} {y : BitVec w2}
    [ha : PatVal tm si a ⟨.bv w1, x⟩] [hb : PatVal tm si b ⟨.bv w2, y⟩] :
    PatVal tm si (pBvUlt a b) ⟨.bool, bvCmpCastSem .bvult x y⟩ :=
  ⟨den_bv_cmp_cast_val (op := .bvult) rfl ha hb⟩

instance instPatValBvUle {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvUle a b) ⟨.bool, Ops.Bv.bvule x y⟩ :=
  ⟨den_bv_cmp_val (op := .bvule) rfl ha hb⟩

instance instPatValBvUgt {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvUgt a b) ⟨.bool, Ops.Bv.bvugt x y⟩ :=
  ⟨den_bv_cmp_val (op := .bvugt) rfl ha hb⟩

instance instPatValBvUge {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {w : Nat}
    {x y : BitVec w} [ha : PatVal tm si a ⟨.bv w, x⟩] [hb : PatVal tm si b ⟨.bv w, y⟩] :
    PatVal tm si (pBvUge a b) ⟨.bool, Ops.Bv.bvuge x y⟩ :=
  ⟨den_bv_cmp_val (op := .bvuge) rfl ha hb⟩

instance instPatValIntLt {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {x y : Int}
    [ha : PatVal tm si a ⟨.int, x⟩] [hb : PatVal tm si b ⟨.int, y⟩] :
    PatVal tm si (pIntLt a b) ⟨.bool, Ops.Ints.intLt x y⟩ where
  eq_of_den hd := by
    rcases den_int_cmp (op := .intLt) rfl hd with ⟨x', y', h1, h2, rfl⟩
    cases eq_of_heq (Sigma.mk.inj (ha.eq_of_den h1)).2
    cases eq_of_heq (Sigma.mk.inj (hb.eq_of_den h2)).2; rfl

instance instPatValIntLe {tm : TheoryModel} {si : SemInst tm} {a b : Pat} {x y : Int}
    [ha : PatVal tm si a ⟨.int, x⟩] [hb : PatVal tm si b ⟨.int, y⟩] :
    PatVal tm si (pIntLe a b) ⟨.bool, Ops.Ints.intLe x y⟩ where
  eq_of_den hd := by
    rcases den_int_cmp (op := .intLe) rfl hd with ⟨x', y', h1, h2, rfl⟩
    cases eq_of_heq (Sigma.mk.inj (ha.eq_of_den h1)).2
    cases eq_of_heq (Sigma.mk.inj (hb.eq_of_den h2)).2; rfl

/-! ## 2. Guard Extractors, Cast Normalizers, and Unpacking Helpers -/

theorem dyn_bv_eq_cast_iff {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    (hw : w2 = w1) (x : BitVec w1) (y : BitVec w2) :
    ((⟨.bv w1, x⟩ : DynVal R U D) = ⟨.bv w2, y⟩) ↔ x = y.cast hw := by
  subst hw; exact ⟨fun h => dynVal_bv_inj h, fun h => congrArg (Sigma.mk (SmtSort.bv w2)) h⟩

theorem bvCmpCastSem_iff {op : NodeOp} {w1 w2 : Nat} (hw : w2 = w1)
    (x : BitVec w1) (y : BitVec w2) :
    bvCmpCastSem op x y ↔ bvCmpSem op x (y.cast hw) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hw, h⟩⟩

theorem sg_gLitZero_of_reg {tm : TheoryModel} {si : SemInst tm} {rv w : Nat}
    {c : BitVec w} [ht : TermRegVal si rv ⟨.bv w, c⟩]
    (hg : SemGuardHolds tm si (gLitZero rv)) : c = 0#w :=
  sg_gLitZero_bv ht.eq_some hg

theorem sg_gLitOnes_bv {tm : TheoryModel} {si : SemInst tm} {rv w : Nat}
    {c : BitVec w} [ht : TermRegVal si rv ⟨.bv w, c⟩]
    (hg : SemGuardHolds tm si (gLitOnes rv)) : c = BitVec.allOnes w := by
  rcases hg with ⟨dv, w', z, htr, hlit, hpred⟩
  have hdv := den_var_eq htr ht.eq_some
  simp only [evalLitPred, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
  rcases hpred with ⟨hwPos, rfl⟩
  rcases hlit with ⟨hw0, _⟩ | ⟨_, _, _, hbv⟩
  · omega
  · rw [hdv] at hbv
    have hwEq : w = w' := SmtSort.bv.inj (Sigma.mk.inj hbv).1; subst hwEq
    exact (dynVal_bv_inj hbv).trans bvOfNat_ones_eq_allOnes

theorem sg_gLitPow2_bv {tm : TheoryModel} {si : SemInst tm} {rv w k : Nat}
    {e : List ExprOp} {c : BitVec w} [ht : TermRegVal si rv ⟨.bv w, c⟩]
    [he : EvalExprEq si.nums e k]
    (hg : SemGuardHolds tm si (gLitPow2 rv e)) : c = BitVec.ofNat w (2 ^ k) := by
  rcases hg with ⟨dv, w', z, htr, hlit, hpred⟩
  have hdv := den_var_eq htr ht.eq_some
  rcases hlit with ⟨_, h0⟩ | ⟨_, _, _, hbv⟩
  · rw [hdv] at h0; cases (Sigma.mk.inj h0).1
  · rw [hdv] at hbv
    have hwEq : w = w' := SmtSort.bv.inj (Sigma.mk.inj hbv).1; subst hwEq
    dsimp only [evalLitPred] at hpred
    cases hek : evalExpr si.nums e with
    | none => rw [hek] at hpred; cases hpred
    | some k' =>
      rw [hek] at hpred
      cases he.eq_of_some hek
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rw [hpred.2] at hbv
      exact (dynVal_bv_inj hbv).trans bitVec_ofNat_pow2_eq

theorem den_prem_pow2_lt {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    (hop : isBvCmpOp op = true) {a : Pat} {e1 e2 : List ExprOp} {p wm : Nat}
    [h1 : EvalExprEq si.nums e1 p] [h2 : EvalExprEq si.nums e2 wm]
    {vp : DynVal tm.R tm.U tm.D}
    (hd : PatDenotes tm si (papp op [a, bvxPow2 e1 e2]) vp) : p < wm := by
  rcases den_bv_cmp hop hd with ⟨_, _, _, _, hb, _⟩
  rcases den_bvx_pow2 hb with ⟨_, _, hw, _, hp, hlt, _⟩
  cases h1.eq_of_some hp; cases h2.eq_of_some hw; exact hlt

theorem den_withBvWidth_guard {tm : TheoryModel} {si : SemInst tm} {rw rv : Nat}
    {body : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (withBvWidth rw rv body) v) :
    SemGuardHolds tm si (gWidth rw rv) ∧ PatDenotes tm si body v := h

theorem den_withNumv_guard {tm : TheoryModel} {si : SemInst tm} {rn r : Nat}
    {body : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (withNumv rn r body) v) :
    SemGuardHolds tm si (gNumv rn r) ∧ PatDenotes tm si body v := h

theorem sg_gNumLt {tm : TheoryModel} {si : SemInst tm} {e1 e2 : List ExprOp} {a b : Nat}
    [h1 : EvalExprEq si.nums e1 a] [h2 : EvalExprEq si.nums e2 b]
    (hg : SemGuardHolds tm si (gNumLt e1 e2)) : a < b := by
  rcases hg with ⟨v1, v2, he1, he2, hrel⟩
  cases h1.eq_of_some he1; cases h2.eq_of_some he2
  exact of_decide_eq_true hrel

theorem sg_gNumLe {tm : TheoryModel} {si : SemInst tm} {e1 e2 : List ExprOp} {a b : Nat}
    [h1 : EvalExprEq si.nums e1 a] [h2 : EvalExprEq si.nums e2 b]
    (hg : SemGuardHolds tm si (gNumLe e1 e2)) : a ≤ b := by
  rcases hg with ⟨v1, v2, he1, he2, hrel⟩
  cases h1.eq_of_some he1; cases h2.eq_of_some he2
  exact of_decide_eq_true hrel

theorem sg_gNumEq {tm : TheoryModel} {si : SemInst tm} {e1 e2 : List ExprOp} {a b : Nat}
    [h1 : EvalExprEq si.nums e1 a] [h2 : EvalExprEq si.nums e2 b]
    (hg : SemGuardHolds tm si (gNumEq e1 e2)) : a = b := by
  rcases hg with ⟨v1, v2, he1, he2, hrel⟩
  cases h1.eq_of_some he1; cases h2.eq_of_some he2
  exact beq_iff_eq.mp hrel

theorem sg_gNumNe {tm : TheoryModel} {si : SemInst tm} {e1 e2 : List ExprOp} {a b : Nat}
    [h1 : EvalExprEq si.nums e1 a] [h2 : EvalExprEq si.nums e2 b]
    (hg : SemGuardHolds tm si (gNumNe e1 e2)) : a ≠ b := by
  rcases hg with ⟨v1, v2, he1, he2, hrel⟩
  cases h1.eq_of_some he1; cases h2.eq_of_some he2
  simpa [evalNumRel] using hrel

theorem sg_gWidth_of_bv {tm : TheoryModel} {si : SemInst tm} {rn r w : Nat} {x : BitVec w}
    [ht : TermRegVal si r ⟨.bv w, x⟩]
    (hg : SemGuardHolds tm si (gWidth rn r)) :
    si.nums rn = some w ∧ 0 < w ∧ w < u64Limit := by
  rcases hg with ⟨w', x', ht', hn, hwPos, hwLim⟩
  rcases den_var_bv_eq ht.eq_some ht' with ⟨rfl, _⟩
  exact ⟨hn, hwPos, hwLim⟩

theorem sg_gNumv_of_int {tm : TheoryModel} {si : SemInst tm} {rn r k : Nat}
    [ht : TermRegVal si r ⟨.int, Int.ofNat k⟩]
    (hg : SemGuardHolds tm si (gNumv rn r)) :
    si.nums rn = some k ∧ k < u64Limit := by
  rcases hg with ⟨dv, n, ht', hn, hlim, hsem⟩
  have hdv := den_var_eq ht' ht.eq_some
  rcases hsem with hInt | ⟨_, _, _, hBv⟩
  · rw [hdv] at hInt
    cases Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt).2)
    exact ⟨hn, hlim⟩
  · rw [hdv] at hBv; cases (Sigma.mk.inj hBv).1

theorem sg_gNumv_of_bvlit {tm : TheoryModel} {si : SemInst tm} {rn r w amt : Nat}
    [ht : TermRegVal si r ⟨.bv w, BitVec.ofNat w amt⟩] (hlt : amt < 2 ^ w)
    (hg : SemGuardHolds tm si (gNumv rn r)) :
    si.nums rn = some amt ∧ amt < u64Limit := by
  rcases hg with ⟨dv, n, ht', hn, hlim, hsem⟩
  have hdv := den_var_eq ht' ht.eq_some
  rcases hsem with hInt | ⟨w2, _, hnLt, hBv⟩
  · rw [hdv] at hInt; cases (Sigma.mk.inj hInt).1
  · rw [hdv] at hBv
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hBv).1; subst hw2
    have hbvEq := congrArg BitVec.toNat (dynVal_bv_inj hBv)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hnLt] at hbvEq
    subst hbvEq
    exact ⟨hn, hlim⟩

theorem den_bvlit_nat {tm : TheoryModel} {si : SemInst tm} {rv rw : Nat}
    {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pbvlit rv rw) v) :
    ∃ (w amt : Nat), 0 < w ∧ w < u64Limit ∧ amt < 2 ^ w ∧
      v = ⟨.bv w, BitVec.ofNat w amt⟩ ∧
      si.terms rv = some ⟨.bv w, BitVec.ofNat w amt⟩ ∧
      si.nums rw = some w := by
  rcases den_bvlit h with ⟨w, z, hwPos, hwLim, hz0, hzLt, rfl, ht, hn⟩
  have hpowCast : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
  have hamtLt : z.toNat < 2 ^ w := by rw [hpowCast] at hzLt; omega
  exact ⟨w, z.toNat, hwPos, hwLim, hamtLt, rfl, ht, hn⟩

theorem den_bvlit_bv {tm : TheoryModel} {si : SemInst tm} {rv rw w : Nat} {y : BitVec w}
    (h : PatDenotes tm si (pbvlit rv rw) ⟨.bv w, y⟩) :
    ∃ amt : Nat, 0 < w ∧ w < u64Limit ∧ amt < 2 ^ w ∧
      y = BitVec.ofNat w amt ∧
      si.terms rv = some ⟨.bv w, BitVec.ofNat w amt⟩ ∧
      si.nums rw = some w := by
  rcases den_bvlit_nat h with ⟨w', amt, hwPos, hwLim, hamtLt, heq, ht, hn⟩
  have hw : w = w' := SmtSort.bv.inj (Sigma.mk.inj heq).1; subst hw
  exact ⟨amt, hwPos, hwLim, hamtLt, dynVal_bv_inj heq, ht, hn⟩

theorem den_num_nat {tm : TheoryModel} {si : SemInst tm} {r k : Nat}
    (h : PatDenotes tm si (pnum r) ⟨.int, Int.ofNat k⟩) :
    si.terms r = some ⟨.int, Int.ofNat k⟩ := by
  rcases den_num h with ⟨z, hz, ht⟩
  cases eq_of_heq (Sigma.mk.inj hz).2
  exact ht

theorem den_numx_lit_nat {tm : TheoryModel} {si : SemInst tm} {k n : Nat}
    (hk : k < u64Limit) (h : PatDenotes tm si (pnumx (eLit k)) ⟨.int, Int.ofNat n⟩) :
    n = k :=
  Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit hk h)).2)

theorem bvneg_pow2_toNat {p wm : Nat} (hp : p < wm) :
    (Ops.Bv.bvneg (BitVec.ofNat wm (2 ^ p))).toNat = 2 ^ wm - 2 ^ p := by
  have hlt : 2 ^ p < 2 ^ wm := Nat.pow_lt_pow_right (by decide) hp
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  rw [Ops.Bv.bvneg, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega)]

theorem bvnot_pow2_toNat {p wm : Nat} (hp : p < wm) :
    (Ops.Bv.bvnot (BitVec.ofNat wm (2 ^ p))).toNat = 2 ^ wm - 1 - 2 ^ p := by
  have hlt : 2 ^ p < 2 ^ wm := Nat.pow_lt_pow_right (by decide) hp
  rw [Ops.Bv.bvnot, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem bvsub_pow2_one_toNat {p wm : Nat} (hp : p < wm) :
    (Ops.Bv.bvsub (BitVec.ofNat wm (2 ^ p)) (BitVec.ofNat wm 1)).toNat = 2 ^ p - 1 := by
  have hlt : 2 ^ p < 2 ^ wm := Nat.pow_lt_pow_right (by decide) hp
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  have h1 : 1 < 2 ^ wm := Nat.one_lt_two_pow (by omega)
  rw [Ops.Bv.bvsub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt h1]
  have hdecomp : 2 ^ wm - 1 + 2 ^ p = (2 ^ p - 1) + 2 ^ wm := by omega
  rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ## 3. Variadic `appv` & Bitwise-over-Concat Pullup Soundness Schemas -/

private theorem appvItems_nonlist_cons {tm : TheoryModel} {si : SemInst tm}
    {p : Pat} (hp : ∀ l, p ≠ .list l) {rest : List Pat}
    {dvs : List (DynVal tm.R tm.U tm.D)}
    (h : AppvItemsDenotes tm si (p :: rest) dvs) :
    ∃ dv tail, dvs = dv :: tail ∧ PatDenotes tm si p dv ∧ AppvItemsDenotes tm si rest tail := by
  cases p <;> first | exact absurd rfl (hp _) | exact h

private theorem unpack_appv_5items {tm : TheoryModel} {si : SemInst tm}
    {op : NodeOp} (hop : isBvVariadicOp op = true) {p1 p2 : Pat}
    (hp1 : ∀ l, p1 ≠ .list l) (hp2 : ∀ l, p2 ≠ .list l)
    {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pappv op [plist 0, p1, plist 1, p2, plist 2] false) v) :
    ∃ (w : Nat) (s0 s1 s2 : List (DynVal tm.R tm.U tm.D))
      (a0 a1 a2 : List (BitVec w)) (x1 x2 : BitVec w),
      si.lists 0 = some s0 ∧ si.lists 1 = some s1 ∧ si.lists 2 = some s2 ∧
      s0 = a0.map (fun b => ⟨.bv w, b⟩) ∧
      s1 = a1.map (fun b => ⟨.bv w, b⟩) ∧
      s2 = a2.map (fun b => ⟨.bv w, b⟩) ∧
      PatDenotes tm si p1 ⟨.bv w, x1⟩ ∧
      PatDenotes tm si p2 ⟨.bv w, x2⟩ ∧
      v = ⟨.bv w, bvVariadicFold op (a0 ++ (x1 :: (a1 ++ (x2 :: a2))))⟩ := by
  rcases den_appv_bv_any hop h (.inl rfl) with ⟨w, _, xs, hIt0, hMap, _, rfl⟩
  rcases hIt0 with ⟨s0, _, rfl, hs0, hIt1⟩
  rcases appvItems_nonlist_cons hp1 hIt1 with ⟨d1, _, rfl, hd1, hIt2⟩
  rcases hIt2 with ⟨s1, _, rfl, hs1, hIt3⟩
  rcases appvItems_nonlist_cons hp2 hIt3 with ⟨d2, _, rfl, hd2, s2, t5, rfl, hs2, ht5⟩
  cases ht5; rw [List.append_nil] at hMap
  rcases list_append_eq_map_bv hMap with ⟨a0, r1, rfl, hm0, hr1⟩
  rcases list_cons_eq_map_bv hr1 with ⟨x1, r2, rfl, rfl, hr2⟩
  rcases list_append_eq_map_bv hr2 with ⟨a1, r3, rfl, hm1, hr3⟩
  rcases list_cons_eq_map_bv hr3 with ⟨x2, a2, rfl, rfl, hm2⟩
  exact ⟨w, s0, s1, s2, a0, a1, a2, x1, x2, hs0, hs1, hs2, hm0, hm1, hm2, hd1, hd2, rfl⟩

private theorem unpack_appv_3lists {tm : TheoryModel} {si : SemInst tm}
    {op : NodeOp} (hop : isBvVariadicOp op = true) {w : Nat}
    {s0 s1 s2 : List (DynVal tm.R tm.U tm.D)} {a0 a1 a2 : List (BitVec w)}
    (hs0 : si.lists 0 = some s0) (hs1 : si.lists 1 = some s1) (hs2 : si.lists 2 = some s2)
    (hm0 : s0 = a0.map (fun b => ⟨.bv w, b⟩))
    (hm1 : s1 = a1.map (fun b => ⟨.bv w, b⟩))
    (hm2 : s2 = a2.map (fun b => ⟨.bv w, b⟩))
    {rVal : BitVec w}
    (h : PatDenotes tm si (pappv op [plist 0, plist 1, plist 2] true) ⟨.bv w, rVal⟩) :
    rVal = bvVariadicFold op (a0 ++ a1 ++ a2) := by
  rcases den_appv_bv hop h with ⟨_, _, hIt, hMap, _, rfl⟩
  rcases hIt with ⟨s0R, _, rfl, hs0R, s1R, _, rfl, hs1R, s2R, tr3, rfl, hs2R, htr3⟩
  cases htr3; rw [List.append_nil] at hMap
  rcases list_append_eq_map_bv hMap with ⟨b0, br1, rfl, hb0, hbr1⟩
  rcases list_append_eq_map_bv hbr1 with ⟨b1, b2, rfl, hb1, hb2⟩
  rw [den_list_eq hs0 hs0R, hb0] at hm0
  rw [den_list_eq hs1 hs1R, hb1] at hm1
  rw [den_list_eq hs2 hs2R, hb2] at hm2
  cases map_bv_inj hm0; cases map_bv_inj hm1; cases map_bv_inj hm2
  rw [List.append_assoc]

theorem sound_bv_and_appv_compl {p1 p2 : Pat}
    (hp1 : ∀ l, p1 ≠ .list l) (hp2 : ∀ l, p2 ≠ .list l)
    (hpair : ∀ {tm : TheoryModel} {si : SemInst tm} {w : Nat} {x1 x2 : BitVec w},
      PatDenotes tm si p1 ⟨.bv w, x1⟩ → PatDenotes tm si p2 ⟨.bv w, x2⟩ →
      ∃ x : BitVec w, si.terms 0 = some ⟨.bv w, x⟩ ∧
        ((x1 = Ops.Bv.bvnot x ∧ x2 = x) ∨ (x1 = x ∧ x2 = Ops.Bv.bvnot x))) :
    (mkRewriteRule
      (pBvAndV [plist 0, p1, plist 1, p2, plist 2])
      (withBvWidth 0 0 (bvxZero (eReg 0)))).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases unpack_appv_5items (op := .bvand) rfl hp1 hp2 hL with
    ⟨w, _, _, _, a0, a1, a2, x1, x2, _, _, _, _, _, _, hd1, hd2, rfl⟩
  rcases den_withBvWidth hR with ⟨⟨w0, x0, ht0, hn0, _, _⟩, hR'⟩
  haveI : NumRegVal si.nums 0 w0 := ⟨hn0⟩
  rw [patVal_eq hR']
  rcases hpair hd1 hd2 with ⟨x, hdx, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩ <;>
    (rw [hx1, hx2]
     rcases den_var_bv_eq hdx ht0 with ⟨rfl, _⟩
     apply dynVal_eq_of_bv_eq
     rw [bvVariadicFold_bvand_append, bvVariadicFold_bvand_cons,
       bvVariadicFold_bvand_append, bvVariadicFold_bvand_cons]
     apply BitVec.eq_of_getLsbD_eq
     intro i hi; simp [Ops.Bv.bvand, Ops.Bv.bvnot, hi]; cases x[i] <;> simp)

theorem sound_bv_or_appv_compl {p1 p2 : Pat}
    (hp1 : ∀ l, p1 ≠ .list l) (hp2 : ∀ l, p2 ≠ .list l)
    (hpair : ∀ {tm : TheoryModel} {si : SemInst tm} {w : Nat} {x1 x2 : BitVec w},
      PatDenotes tm si p1 ⟨.bv w, x1⟩ → PatDenotes tm si p2 ⟨.bv w, x2⟩ →
      ∃ x : BitVec w, si.terms 0 = some ⟨.bv w, x⟩ ∧
        ((x1 = Ops.Bv.bvnot x ∧ x2 = x) ∨ (x1 = x ∧ x2 = Ops.Bv.bvnot x))) :
    (mkRewriteRule
      (pBvOrV [plist 0, p1, plist 1, p2, plist 2])
      (pBvNot (withBvWidth 0 0 (bvxZero (eReg 0))))).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases unpack_appv_5items (op := .bvor) rfl hp1 hp2 hL with
    ⟨w, _, _, _, a0, a1, a2, x1, x2, _, _, _, _, _, _, hd1, hd2, rfl⟩
  rcases den_bvnot hR with ⟨wR, zR, hzR, rfl⟩
  rcases den_withBvWidth hzR with ⟨⟨w0, x0, ht0, hn0, _, _⟩, hzR'⟩
  haveI : NumRegVal si.nums 0 w0 := ⟨hn0⟩
  have hzEq := patVal_eq hzR'
  have hw0 : wR = w0 := SmtSort.bv.inj (Sigma.mk.inj hzEq).1; subst hw0
  cases dynVal_bv_inj hzEq
  rcases hpair hd1 hd2 with ⟨x, hdx, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩ <;>
    (rw [hx1, hx2]
     rcases den_var_bv_eq hdx ht0 with ⟨rfl, _⟩
     apply dynVal_eq_of_bv_eq
     rw [bvVariadicFold_bvor_append, bvVariadicFold_bvor_cons,
       bvVariadicFold_bvor_append, bvVariadicFold_bvor_cons]
     apply BitVec.eq_of_getLsbD_eq
     intro i hi; simp [Ops.Bv.bvor, Ops.Bv.bvnot, hi]; cases x[i] <;> simp)

theorem sound_bv_xor_appv_dup :
    (mkRewriteRule
      (pBvXorV [plist 0, pvar 0, plist 1, pvar 0, plist 2])
      (pBvXorV [plist 0, plist 1, plist 2] true)).Sound := by
  intro tm si _ _ vL vR hL hR hsort
  rcases unpack_appv_5items (op := .bvxor) rfl (by intro _ h; cases h)
    (by intro _ h; cases h) hL with
    ⟨w, s0, s1, s2, a0, a1, a2, x1, x2, hs0, hs1, hs2, hm0, hm1, hm2, hd1, hd2, rfl⟩
  cases den_var_bv_same hd1 hd2
  rcases vR with ⟨σR, rVal⟩
  dsimp only at hsort; subst hsort
  rw [unpack_appv_3lists (op := .bvxor) rfl hs0 hs1 hs2 hm0 hm1 hm2 hR, List.append_assoc]
  apply dynVal_eq_of_bv_eq
  rw [bvVariadicFold_bvxor_append, bvVariadicFold_bvxor_cons,
    bvVariadicFold_bvxor_append, bvVariadicFold_bvxor_cons,
    bvVariadicFold_bvxor_append, bvVariadicFold_bvxor_append]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [Ops.Bv.bvxor, hi]
  cases x1[i] <;> cases (bvVariadicFold .bvxor a1)[i] <;>
    cases (bvVariadicFold .bvxor a2)[i] <;> rfl

theorem sound_bv_xor_appv_compl {p1 p2 : Pat}
    (hp1 : ∀ l, p1 ≠ .list l) (hp2 : ∀ l, p2 ≠ .list l)
    (hpair : ∀ {tm : TheoryModel} {si : SemInst tm} {w : Nat} {x1 x2 : BitVec w},
      PatDenotes tm si p1 ⟨.bv w, x1⟩ → PatDenotes tm si p2 ⟨.bv w, x2⟩ →
      ∃ x : BitVec w, (x1 = Ops.Bv.bvnot x ∧ x2 = x) ∨ (x1 = x ∧ x2 = Ops.Bv.bvnot x)) :
    (mkRewriteRule
      (pBvXorV [plist 0, p1, plist 1, p2, plist 2])
      (pBvNot (pBvXorV [plist 0, plist 1, plist 2] true))).Sound := by
  intro tm si _ _ vL vR hL hR hsort
  rcases unpack_appv_5items (op := .bvxor) rfl hp1 hp2 hL with
    ⟨w, s0, s1, s2, a0, a1, a2, x1, x2, hs0, hs1, hs2, hm0, hm1, hm2, hd1, hd2, rfl⟩
  rcases den_bvnot hR with ⟨wR, rVal, hrDen, rfl⟩
  have hwEq : w = wR := SmtSort.bv.inj hsort; subst hwEq
  rw [unpack_appv_3lists (op := .bvxor) rfl hs0 hs1 hs2 hm0 hm1 hm2 hrDen, List.append_assoc]
  rcases hpair hd1 hd2 with ⟨x, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩ <;>
    (rw [hx1, hx2]
     apply dynVal_eq_of_bv_eq
     rw [bvVariadicFold_bvxor_append, bvVariadicFold_bvxor_cons,
       bvVariadicFold_bvxor_append, bvVariadicFold_bvxor_cons,
       bvVariadicFold_bvxor_append, bvVariadicFold_bvxor_append]
     apply BitVec.eq_of_getLsbD_eq
     intro i hi; simp [Ops.Bv.bvxor, Ops.Bv.bvnot, hi]
     cases x[i] <;> cases (bvVariadicFold .bvxor a1)[i] <;>
       cases (bvVariadicFold .bvxor a2)[i] <;> rfl)

private theorem unpack_mult_neg_pow2 {tm : TheoryModel} {si : SemInst tm}
    {vL : DynVal tm.R tm.U tm.D}
    (hg : ∀ g ∈ [gNumv 2 2, gLitZero 3, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
      gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0)], SemGuardHolds tm si g)
    (hp : ∀ p ∈ [pEq (pvar 1) (bvxNegPow2 (eReg 1) (eReg 0))],
      ∃ vp, PatDenotes tm si p vp ∧ dynHolds vp)
    (hL : PatDenotes tm si (pBvMulV [plist 0, pvar 0, plist 1, pbvlit 1 0, plist 2]) vL)
    {wp : Nat} {zp : BitVec wp}
    (hzp : PatDenotes tm si (pbvlit 3 1) ⟨.bv wp, zp⟩)
    {u lo wr : Nat} {mr : BitVec wr}
    (huP : PatDenotes tm si (pnum 2) ⟨.int, Int.ofNat u⟩)
    (hloP : PatDenotes tm si (pnumx (eLit 0)) ⟨.int, Int.ofNat lo⟩)
    (hmr : PatDenotes tm si (pBvMulV [plist 0, pvar 0, plist 1, plist 2] true) ⟨.bv wr, mr⟩) :
    0 < wp ∧ wp < wr ∧ u + wp + 1 = wr ∧ lo = 0 ∧ zp = 0#wp ∧
      vL = ⟨.bv wr, Ops.Bv.bvmul mr (Ops.Bv.bvneg (BitVec.ofNat wr (2 ^ wp)))⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hg hp
  rcases hg with ⟨hgn2, hgz3, hposP, hpLtW, huEqW⟩
  rcases hp with ⟨vp, hvpDen, hvpHolds⟩
  rcases unpack_appv_5items (op := .bvmul) rfl (by intro _ h; cases h)
    (by intro _ h; cases h) hL with
    ⟨w, s0, s1, s2, a0, a1, a2, x0, cVal, hs0, hs1, hs2, hm0, hm1, hm2, hdx, hdlit, rfl⟩
  rcases den_bvlit_bv hdlit with ⟨_, _, _, _, rfl, ht1, hn0⟩
  rcases den_bvlit_bv hzp with ⟨_, _, _, _, rfl, ht3, hn1⟩
  have hzp0 := sg_gLitZero_bv ht3 hgz3
  have hlo0 := den_numx_lit_nat (by decide) hloP
  have ht2 := den_num_nat huP
  haveI : TermRegVal si 1 ⟨.bv w, _⟩ := ⟨ht1⟩
  haveI : TermRegVal si 2 ⟨.int, Int.ofNat u⟩ := ⟨ht2⟩
  have hn2 := (sg_gNumv_of_int hgn2).1
  haveI : NumRegVal si.nums 0 w := ⟨hn0⟩
  haveI : NumRegVal si.nums 1 wp := ⟨hn1⟩
  haveI : NumRegVal si.nums 2 u := ⟨hn2⟩
  have hpPos : 0 < wp := sg_gNumLt hposP
  have hpLt : wp < w := sg_gNumLt hpLtW
  have huSum : u + wp + 1 = w := by have := sg_gNumEq huEqW; omega
  rw [patVal_eq hvpDen] at hvpHolds
  dsimp only [dynHolds] at hvpHolds
  rcases den_appv_bv (op := .bvmul) rfl hmr with ⟨_, _, hItR, hMapR, _, rfl⟩
  rcases hItR with ⟨s0R, _, rfl, hs0R, dxR, _, rfl, hdxR, s1R, _, rfl, hs1R, s2R, tr4, rfl,
    hs2R, htr4⟩
  cases htr4; rw [List.append_nil] at hMapR
  rcases list_append_eq_map_bv hMapR with ⟨b0, br1, rfl, hb0, hbr1⟩
  rcases list_cons_eq_map_bv hbr1 with ⟨xR, br2, rfl, rfl, hbr2⟩
  rcases list_append_eq_map_bv hbr2 with ⟨b1, b2, rfl, hb1, hb2⟩
  rcases den_var_bv_eq hdx hdxR with ⟨rfl, rfl⟩
  rw [den_list_eq hs0 hs0R, hb0] at hm0
  rw [den_list_eq hs1 hs1R, hb1] at hm1
  rw [den_list_eq hs2 hs2R, hb2] at hm2
  cases map_bv_inj hm0; cases map_bv_inj hm1; cases map_bv_inj hm2
  refine ⟨hpPos, hpLt, huSum, hlo0, hzp0, ?_⟩
  rw [hvpHolds, bvVariadicFold_bvmul_append, bvVariadicFold_bvmul_cons,
    bvVariadicFold_bvmul_append, bvVariadicFold_bvmul_cons,
    bvVariadicFold_bvmul_append, bvVariadicFold_bvmul_cons,
    bvVariadicFold_bvmul_append]
  apply congrArg (Sigma.mk (SmtSort.bv w))
  simp only [Ops.Bv.bvmul, BitVec.cast_eq, BitVec.mul_assoc, BitVec.mul_comm]

theorem sound_bv_mult_pow2_neg_inner :
    (mkRewriteRule
      (pBvMulV [plist 0, pvar 0, plist 1, pbvlit 1 0, plist 2])
      (pBvConcat
        (pBvExtract (pnum 2) (pnumx (eLit 0))
          (pBvNeg (pBvMulV [plist 0, pvar 0, plist 1, plist 2] true)))
        (pbvlit 3 1))
      [pEq (pvar 1) (bvxNegPow2 (eReg 1) (eReg 0))]
      [gNumv 2 2, gLitZero 3, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
        gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0)]).Sound := by
  intro tm si hg hp vL vR hL hR _
  rcases den_bvconcat hR with ⟨we, wp, ex, zp, hex, hzp, rfl⟩
  rcases den_bvextract hex with ⟨u, lo, wr, negMr, huP, hloP, hnegMr, hexEq⟩
  have hwe : we = u - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwe
  cases dynVal_bv_inj hexEq
  rcases den_bvneg hnegMr with ⟨wr', mr, hmr, hnegEq⟩
  have hwr' : wr = wr' := SmtSort.bv.inj (Sigma.mk.inj hnegEq).1; subst hwr'
  cases dynVal_bv_inj hnegEq
  rcases unpack_mult_neg_pow2 hg hp hL hzp huP hloP hmr with
    ⟨hpPos, hpLt, huSum, rfl, rfl, rfl⟩
  exact bvmul_negPow2_eq_concat_neg hpPos hpLt huSum mr

theorem sound_bv_mult_pow2_neg_outer :
    (mkRewriteRule
      (pBvMulV [plist 0, pvar 0, plist 1, pbvlit 1 0, plist 2])
      (pBvNeg (pBvConcat
        (pBvExtract (pnum 2) (pnumx (eLit 0))
          (pBvMulV [plist 0, pvar 0, plist 1, plist 2] true))
        (pbvlit 3 1)))
      [pEq (pvar 1) (bvxNegPow2 (eReg 1) (eReg 0))]
      [gNumv 2 2, gLitZero 3, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0),
        gNumEq (eAdd (eReg 2) (eAdd (eReg 1) (eLit 1))) (eReg 0)]).Sound := by
  intro tm si hg hp vL vR hL hR _
  rcases den_bvneg hR with ⟨wNeg, cR, hcR, rfl⟩
  rcases den_bvconcat hcR with ⟨we, wp, ex, zp, hex, hzp, hcREq⟩
  have hwNeg : wNeg = we + wp := SmtSort.bv.inj (Sigma.mk.inj hcREq).1; subst hwNeg
  cases dynVal_bv_inj hcREq
  rcases den_bvextract hex with ⟨u, lo, wr, mr, huP, hloP, hmr, hexEq⟩
  have hwe : we = u - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwe
  cases dynVal_bv_inj hexEq
  rcases unpack_mult_neg_pow2 hg hp hL hzp huP hloP hmr with
    ⟨hpPos, hpLt, huSum, rfl, rfl, rfl⟩
  exact bvmul_negPow2_eq_neg_concat hpPos hpLt huSum mr

theorem sound_bv_concat_pullup1 {op : NodeOp} (hop : isBvVariadicOp op = true)
    (hdist : ∀ {w1 w2 : Nat} (x z : BitVec w1) (y u : BitVec w2),
      bvNary2Sem op (Ops.Bv.bvconcat x y) (Ops.Bv.bvconcat z u) =
        Ops.Bv.bvconcat (bvNary2Sem op x z) (bvNary2Sem op y u)) :
    (mkRewriteRule
      (papp op [pBvConcat (pvar 0) (pvar 1), pBvConcat (pvar 2) (pvar 3)])
      (pBvConcat (papp op [pvar 0, pvar 2]) (papp op [pvar 1, pvar 3]))).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases den_bv_nary2 hop hL with ⟨w, c1, c2, hc1, hc2, rfl⟩
  rcases den_bvconcat hc1 with ⟨wx, wy, x, y, hx, hy, hc1Eq⟩
  have hwc1 : w = wx + wy := SmtSort.bv.inj (Sigma.mk.inj hc1Eq).1; subst hwc1
  cases dynVal_bv_inj hc1Eq
  rcases den_bvconcat hc2 with ⟨wz, wu, z, u, hz, hu, hc2Eq⟩
  haveI : TermRegVal si 0 ⟨.bv wx, x⟩ := ⟨hx⟩
  haveI : TermRegVal si 1 ⟨.bv wy, y⟩ := ⟨hy⟩
  haveI : TermRegVal si 2 ⟨.bv wz, z⟩ := ⟨hz⟩
  haveI : TermRegVal si 3 ⟨.bv wu, u⟩ := ⟨hu⟩
  rcases den_bvconcat hR with ⟨wr1, wr2, r1, r2, hr1, hr2, rfl⟩
  rcases den_bv_nary2 hop hr1 with ⟨wa, x', z', hx', hz', hr1Eq⟩
  have hwa : wr1 = wa := SmtSort.bv.inj (Sigma.mk.inj hr1Eq).1; subst hwa
  cases dynVal_bv_inj hr1Eq
  rcases den_bv_nary2 hop hr2 with ⟨wb, y', u', hy', hu', hr2Eq⟩
  have hwb : wr2 = wb := SmtSort.bv.inj (Sigma.mk.inj hr2Eq).1; subst hwb
  cases dynVal_bv_inj hr2Eq
  rcases den_var_bv_eq hx hx' with ⟨rfl, rfl⟩
  rcases den_var_bv_eq hy hy' with ⟨rfl, rfl⟩
  rcases den_var_bv_eq hz hz' with ⟨rfl, rfl⟩
  rcases den_var_bv_eq hu hu' with ⟨rfl, rfl⟩
  cases dynVal_bv_inj hc2Eq
  exact dynVal_eq_of_bv_eq (hdist x z y u)

theorem sound_bv_concat_pullup2 {op : NodeOp} (hop : isBvVariadicOp op = true)
    (hpull : ∀ {R : Type} {U D : Nat → Type} {wy wz : Nat} (_hwy : 0 < wy) (_hwz : 0 < wz),
      ∀ (x : BitVec (wy + wz)) (y : BitVec wy) (z : BitVec wz),
        (⟨.bv (wy + wz), bvNary2Sem op x (Ops.Bv.bvconcat y z)⟩ : DynVal R U D) =
          ⟨.bv (((wy + wz - 1) - wz + 1) + ((wz - 1) - 0 + 1)),
            Ops.Bv.bvconcat
              (bvNary2Sem op (Ops.Bv.bvextract (wy + wz - 1) wz x) (y.cast (by omega)))
              (bvNary2Sem op (Ops.Bv.bvextract (wz - 1) 0 x) (z.cast (by omega)))⟩) :
    (mkRewriteRule
      (papp op [pvar 0, pBvConcat (pvar 1) (pvar 2)])
      (withBvWidth 0 0 (withBvWidth 1 2
        (pBvConcat
          (papp op [pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0), pvar 1])
          (papp op [pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0),
            pvar 2]))))
      [] [gWidth 2 1]).Sound := by
  intro tm si hg _ vL vR hL hR _
  have hgw1 : SemGuardHolds tm si (gWidth 2 1) := hg _ (List.mem_cons_self ..)
  rcases den_bv_nary2 hop hL with ⟨w, x, cyz, hx, hcyz, rfl⟩
  rcases den_bvconcat hcyz with ⟨wy, wz, y, z, hy, hz, hcyzEq⟩
  have hwEq : w = wy + wz := SmtSort.bv.inj (Sigma.mk.inj hcyzEq).1; subst hwEq
  cases dynVal_bv_inj hcyzEq
  haveI : TermRegVal si 0 ⟨.bv (wy + wz), x⟩ := ⟨hx⟩
  haveI : TermRegVal si 1 ⟨.bv wy, y⟩ := ⟨hy⟩
  haveI : TermRegVal si 2 ⟨.bv wz, z⟩ := ⟨hz⟩
  have hwyPos := (sg_gWidth_of_bv hgw1).2.1
  rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR1⟩
  rcases den_withBvWidth hR1 with ⟨⟨wz0, z0, hz0, hn1, hwzPos, _⟩, hR2⟩
  rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
  rcases den_var_bv_eq hz hz0 with ⟨rfl, rfl⟩
  haveI : NumRegVal si.nums 0 (wy + wz) := ⟨hn0⟩
  haveI : NumRegVal si.nums 1 wz := ⟨hn1⟩
  rcases den_bvconcat hR2 with ⟨wHi, wLo, rHi, rLo, hrHi, hrLo, rfl⟩
  rcases den_bv_nary2 hop hrHi with ⟨wa, eHi, y2, heHi, hy2, hrHiEq⟩
  have hwa : wHi = wa := SmtSort.bv.inj (Sigma.mk.inj hrHiEq).1; subst hwa
  cases dynVal_bv_inj hrHiEq
  rcases den_bv_nary2 hop hrLo with ⟨wb, eLo, z2, heLo, hz2, hrLoEq⟩
  have hwb : wLo = wb := SmtSort.bv.inj (Sigma.mk.inj hrLoEq).1; subst hwb
  cases dynVal_bv_inj hrLoEq
  have heHiEq := patVal_eq heHi
  have heLoEq := patVal_eq heLo
  have hwaEq : wHi = (wy + wz - 1) - wz + 1 := SmtSort.bv.inj (Sigma.mk.inj heHiEq).1
  have hwbEq : wLo = (wz - 1) - 0 + 1 := SmtSort.bv.inj (Sigma.mk.inj heLoEq).1
  subst hwaEq hwbEq
  cases dynVal_bv_inj heHiEq; cases dynVal_bv_inj heLoEq
  rcases den_var_bv_eq hy hy2 with ⟨_, rfl⟩
  rcases den_var_bv_eq hz hz2 with ⟨_, rfl⟩
  exact hpull hwyPos hwzPos x y z

theorem sound_bv_concat_pullup3 {op : NodeOp} (hop : isBvVariadicOp op = true)
    (hcomm : ∀ {w : Nat} (a b : BitVec w), bvNary2Sem op a b = bvNary2Sem op b a)
    (hpull : ∀ {R : Type} {U D : Nat → Type} {wy wz : Nat} (_hwy : 0 < wy) (_hwz : 0 < wz),
      ∀ (x : BitVec (wy + wz)) (y : BitVec wy) (z : BitVec wz),
        (⟨.bv (wy + wz), bvNary2Sem op x (Ops.Bv.bvconcat y z)⟩ : DynVal R U D) =
          ⟨.bv (((wy + wz - 1) - wz + 1) + ((wz - 1) - 0 + 1)),
            Ops.Bv.bvconcat
              (bvNary2Sem op (Ops.Bv.bvextract (wy + wz - 1) wz x) (y.cast (by omega)))
              (bvNary2Sem op (Ops.Bv.bvextract (wz - 1) 0 x) (z.cast (by omega)))⟩) :
    (mkRewriteRule
      (papp op [pBvConcat (pvar 1) (pvar 2), pvar 0])
      (withBvWidth 0 0 (withBvWidth 1 2
        (pBvConcat
          (papp op [pvar 1, pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)])
          (papp op [pvar 2,
            pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0)]))))
      [] [gWidth 2 1]).Sound := by
  intro tm si hg _ vL vR hL hR _
  have hgw1 : SemGuardHolds tm si (gWidth 2 1) := hg _ (List.mem_cons_self ..)
  rcases den_bv_nary2 hop hL with ⟨w, cyz, x, hcyz, hx, rfl⟩
  rcases den_bvconcat hcyz with ⟨wy, wz, y, z, hy, hz, hcyzEq⟩
  have hwEq : w = wy + wz := SmtSort.bv.inj (Sigma.mk.inj hcyzEq).1; subst hwEq
  cases dynVal_bv_inj hcyzEq
  haveI : TermRegVal si 0 ⟨.bv (wy + wz), x⟩ := ⟨hx⟩
  haveI : TermRegVal si 1 ⟨.bv wy, y⟩ := ⟨hy⟩
  haveI : TermRegVal si 2 ⟨.bv wz, z⟩ := ⟨hz⟩
  have hwyPos := (sg_gWidth_of_bv hgw1).2.1
  rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR1⟩
  rcases den_withBvWidth hR1 with ⟨⟨wz0, z0, hz0, hn1, hwzPos, _⟩, hR2⟩
  rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
  rcases den_var_bv_eq hz hz0 with ⟨rfl, rfl⟩
  haveI : NumRegVal si.nums 0 (wy + wz) := ⟨hn0⟩
  haveI : NumRegVal si.nums 1 wz := ⟨hn1⟩
  rcases den_bvconcat hR2 with ⟨wHi, wLo, rHi, rLo, hrHi, hrLo, rfl⟩
  rcases den_bv_nary2 hop hrHi with ⟨wa, y2, eHi, hy2, heHi, hrHiEq⟩
  have hwa : wHi = wa := SmtSort.bv.inj (Sigma.mk.inj hrHiEq).1; subst hwa
  cases dynVal_bv_inj hrHiEq
  rcases den_bv_nary2 hop hrLo with ⟨wb, z2, eLo, hz2, heLo, hrLoEq⟩
  have hwb : wLo = wb := SmtSort.bv.inj (Sigma.mk.inj hrLoEq).1; subst hwb
  cases dynVal_bv_inj hrLoEq
  have heHiEq := patVal_eq heHi
  have heLoEq := patVal_eq heLo
  have hwaEq : wHi = (wy + wz - 1) - wz + 1 := SmtSort.bv.inj (Sigma.mk.inj heHiEq).1
  have hwbEq : wLo = (wz - 1) - 0 + 1 := SmtSort.bv.inj (Sigma.mk.inj heLoEq).1
  subst hwaEq hwbEq
  cases dynVal_bv_inj heHiEq; cases dynVal_bv_inj heLoEq
  rcases den_var_bv_eq hy hy2 with ⟨_, rfl⟩
  rcases den_var_bv_eq hz hz2 with ⟨_, rfl⟩
  rw [hcomm (Ops.Bv.bvconcat y z) x, hcomm (y.cast _) _, hcomm (z.cast _) _]
  exact hpull hwyPos hwzPos x y z

/-! ## 4. Typed `PatDenotes` `iff` Lemmas & `kit_bv_prep` Tactic Macro -/

theorem elim_and {P Q R : Prop} (h : P ∧ Q) (k : P → Q → R) : R :=
  k h.1 h.2

theorem elim_dyn_same {R : Type} {U D : Nat → Type} {σ : SmtSort}
    {v1 v2 : Value R U D σ} {Q : Prop}
    (h : (⟨σ, v1⟩ : DynVal R U D) = ⟨σ, v2⟩)
    (k : v1 = v2 → Q) : Q :=
  k (eq_of_heq (Sigma.mk.inj h).2)

theorem elim_dyn_bv_eq {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    {x1 : BitVec w1} {x2 : BitVec w2} {Q : Prop}
    (h : (⟨.bv w1, x1⟩ : DynVal R U D) = ⟨.bv w2, x2⟩)
    (k : ∀ (hw : w1 = w2), x1.cast hw = x2 → Q) : Q := by
  have hw : w1 = w2 := SmtSort.bv.inj (Sigma.mk.inj h).1
  subst hw; exact k rfl (dynVal_bv_inj h)

theorem elim_dyn_any_eq {R : Type} {U D : Nat → Type} {σ1 σ2 : SmtSort}
    {v1 : Value R U D σ1} {v2 : Value R U D σ2} {Q : Prop}
    (h : (⟨σ1, v1⟩ : DynVal R U D) = ⟨σ2, v2⟩)
    (k : ∀ (hσ : σ1 = σ2), hσ ▸ v1 = v2 → Q) : Q := by
  have hσ : σ1 = σ2 := (Sigma.mk.inj h).1
  subst hσ; exact k rfl (eq_of_heq (Sigma.mk.inj h).2)

theorem bv1_reg_cases {tm : TheoryModel} {si : SemInst tm} (r : Nat) {c : BitVec 1}
    [TermRegVal si r ⟨.bv 1, c⟩] : c = 0#1 ∨ c = 1#1 :=
  bv1_cases c

private theorem mk_patDenotes_app1 {tm : TheoryModel} {si : SemInst tm}
    {op : NodeOp} (hp : isRarePureOp op = true) {p : Pat}
    {d1 v : DynVal tm.R tm.U tm.D}
    (h1 : PatDenotes tm si p d1) (hev : evalPatPureOp? tm op [d1] = some v) :
    PatDenotes tm si (papp op [p]) v :=
  ⟨op, [d1], NodeOp.ofUInt16?_toUInt16 op, hp, ⟨d1, [], rfl, h1, rfl⟩, hev⟩

private theorem mk_patDenotes_app2 {tm : TheoryModel} {si : SemInst tm}
    {op : NodeOp} (hp : isRarePureOp op = true) {p1 p2 : Pat}
    {d1 d2 v : DynVal tm.R tm.U tm.D}
    (h1 : PatDenotes tm si p1 d1) (h2 : PatDenotes tm si p2 d2)
    (hev : evalPatPureOp? tm op [d1, d2] = some v) :
    PatDenotes tm si (papp op [p1, p2]) v :=
  ⟨op, [d1, d2], NodeOp.ofUInt16?_toUInt16 op, hp,
    ⟨d1, [d2], rfl, h1, d2, [], rfl, h2, rfl⟩, hev⟩

private theorem mk_patDenotes_app3 {tm : TheoryModel} {si : SemInst tm}
    {op : NodeOp} (hp : isRarePureOp op = true) {p1 p2 p3 : Pat}
    {d1 d2 d3 v : DynVal tm.R tm.U tm.D}
    (h1 : PatDenotes tm si p1 d1) (h2 : PatDenotes tm si p2 d2)
    (h3 : PatDenotes tm si p3 d3)
    (hev : evalPatPureOp? tm op [d1, d2, d3] = some v) :
    PatDenotes tm si (papp op [p1, p2, p3]) v :=
  ⟨op, [d1, d2, d3], NodeOp.ofUInt16?_toUInt16 op, hp,
    ⟨d1, [d2, d3], rfl, h1, d2, [d3], rfl, h2, d3, [], rfl, h3, rfl⟩, hev⟩

theorem den_iff_var {tm : TheoryModel} {si : SemInst tm} (r : Nat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pvar r) v ↔ si.terms r = some v := Iff.rfl

theorem den_iff_num_nat {tm : TheoryModel} {si : SemInst tm} (r k : Nat) :
    PatDenotes tm si (pnum r) ⟨.int, Int.ofNat k⟩ ↔
      si.terms r = some ⟨.int, Int.ofNat k⟩ :=
  ⟨den_num_nat, fun h => ⟨Int.ofNat k, rfl, h⟩⟩

theorem den_iff_numx_lit0 {tm : TheoryModel} {si : SemInst tm} (n : Nat) :
    PatDenotes tm si (pnumx (eLit 0)) ⟨.int, Int.ofNat n⟩ ↔ n = 0 :=
  ⟨den_numx_lit_nat (by decide), fun h => by subst h; exact ⟨0, rfl, rfl⟩⟩

theorem den_iff_numx_lit0_any {tm : TheoryModel} {si : SemInst tm}
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pnumx (eLit 0)) v ↔ v = ⟨.int, 0⟩ :=
  ⟨den_numx_lit (by decide), fun h => by subst h; exact ⟨0, rfl, rfl⟩⟩

theorem den_iff_withBvWidth {tm : TheoryModel} {si : SemInst tm} (rw rv : Nat)
    (body : Pat) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (withBvWidth rw rv body) v ↔
      (∃ (w : Nat) (x : BitVec w), si.terms rv = some ⟨.bv w, x⟩ ∧ si.nums rw = some w ∧
        0 < w ∧ w < u64Limit) ∧ PatDenotes tm si body v := Iff.rfl

theorem den_iff_bvlit {tm : TheoryModel} {si : SemInst tm} (rv rw : Nat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pbvlit rv rw) v ↔
      ∃ (w amt : Nat), 0 < w ∧ w < u64Limit ∧ amt < 2 ^ w ∧
        v = ⟨.bv w, BitVec.ofNat w amt⟩ ∧
        si.terms rv = some ⟨.bv w, BitVec.ofNat w amt⟩ ∧
        si.nums rw = some w := by
  refine ⟨den_bvlit_nat, ?_⟩
  rintro ⟨w, amt, hwPos, hwLim, hamtLt, rfl, ht, hn⟩
  have hpowCast : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
  exact ⟨w, Int.ofNat amt, hwPos, hwLim, Int.natCast_nonneg amt,
    by rw [hpowCast]; exact Int.ofNat_lt.mpr hamtLt, rfl, ht, hn⟩

theorem den_iff_bvxZero {tm : TheoryModel} {si : SemInst tm} (rn : Nat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (bvxZero (eReg rn)) v ↔
      ∃ w : Nat, rn < maxNumRegs ∧ si.nums rn = some w ∧ w < u64Limit ∧
        0 < w ∧ v = ⟨.bv w, 0#w⟩ := by
  constructor
  · intro h
    rcases den_bvx_zero h with ⟨w, he, hwPos, rfl⟩
    rcases (evalExpr_pushr_eq_some_iff si.nums rn w).mp he with ⟨h1, h2, h3⟩
    exact ⟨w, h1, h2, h3, hwPos, rfl⟩
  · rintro ⟨w, h1, h2, h3, hwPos, rfl⟩
    have he := (evalExpr_pushr_eq_some_iff si.nums rn w).mpr ⟨h1, h2, h3⟩
    exact ⟨w, 0, (evalBvx_zero_iff si.nums [] (eReg rn)).mpr ⟨he, hwPos, rfl⟩, rfl⟩

theorem den_iff_bvxOnes {tm : TheoryModel} {si : SemInst tm} (rn : Nat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (bvxOnes (eReg rn)) v ↔
      ∃ w : Nat, rn < maxNumRegs ∧ si.nums rn = some w ∧ w < u64Limit ∧
        0 < w ∧ v = ⟨.bv w, BitVec.allOnes w⟩ := by
  constructor
  · intro h
    rcases den_bvx_ones h with ⟨w, he, hwPos, rfl⟩
    rcases (evalExpr_pushr_eq_some_iff si.nums rn w).mp he with ⟨h1, h2, h3⟩
    exact ⟨w, h1, h2, h3, hwPos, rfl⟩
  · rintro ⟨w, h1, h2, h3, hwPos, rfl⟩
    have he := (evalExpr_pushr_eq_some_iff si.nums rn w).mpr ⟨h1, h2, h3⟩
    exact ⟨w, (2 : Int) ^ w - 1,
      (evalBvx_ones_iff si.nums [] (eReg rn)).mpr ⟨he, hwPos, rfl⟩,
      congrArg (Sigma.mk (SmtSort.bv w)) bvOfNat_ones_eq_allOnes.symm⟩

theorem den_iff_bvxOne {tm : TheoryModel} {si : SemInst tm} (rn : Nat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (bvxVal (eLit 1) (eReg rn)) v ↔
      ∃ w : Nat, rn < maxNumRegs ∧ si.nums rn = some w ∧ w < u64Limit ∧
        0 < w ∧ v = ⟨.bv w, BitVec.ofNat w 1⟩ := by
  constructor
  · intro h
    rcases den_bvx_val h with ⟨w, n, hew, hwPos, hen, _, rfl⟩
    cases Option.some.inj (hen.symm.trans (evalExpr_pushi_singleton si.nums _))
    rcases (evalExpr_pushr_eq_some_iff si.nums rn w).mp hew with ⟨h1, h2, h3⟩
    exact ⟨w, h1, h2, h3, hwPos, rfl⟩
  · rintro ⟨w, h1, h2, h3, hwPos, rfl⟩
    have hew := (evalExpr_pushr_eq_some_iff si.nums rn w).mpr ⟨h1, h2, h3⟩
    have h2pow : (2 : Nat) ≤ 2 ^ w := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) hwPos
    have hpowCast : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
    have h1lt : Int.ofNat 1 < (2 : Int) ^ w := by rw [hpowCast]; change (1 : Int) < _; omega
    exact ⟨w, 1, (evalBvx_val_iff si.nums (eLit 1) (eReg rn)).mpr
      ⟨hew, hwPos, 1, evalExpr_pushi_singleton si.nums _, h1lt, rfl⟩, rfl⟩

theorem den_iff_bvxVal11 {tm : TheoryModel} {si : SemInst tm}
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (bvxVal (eLit 1) (eLit 1)) v ↔ v = ⟨.bv 1, 1#1⟩ :=
  ⟨den_bvx_val11, fun h => by subst h; exact ⟨1, 1, rfl, rfl⟩⟩

theorem den_iff_bvxVal01 {tm : TheoryModel} {si : SemInst tm}
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (bvxVal (eLit 0) (eLit 1)) v ↔ v = ⟨.bv 1, 0#1⟩ :=
  ⟨den_bvx_val01, fun h => by subst h; exact ⟨1, 0, rfl, rfl⟩⟩

theorem den_iff_eq {tm : TheoryModel} {si : SemInst tm} (p1 p2 : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pEq p1 p2) v ↔
      ∃ (σ : SmtSort) (a b : Value tm.R tm.U tm.D σ),
        PatDenotes tm si p1 ⟨σ, a⟩ ∧ PatDenotes tm si p2 ⟨σ, b⟩ ∧ v = ⟨.bool, a = b⟩ :=
  ⟨den_eq, fun ⟨σ, a, b, h1, h2, hv⟩ => hv ▸ mk_patDenotes_app2 rfl h1 h2
    (evalPatPureOp?_eq_pair_iff.mpr ⟨σ, a, b, rfl, rfl, rfl⟩)⟩

theorem den_iff_ite {tm : TheoryModel} {si : SemInst tm} (pc pt pe : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pIte pc pt pe) v ↔
      ∃ (c : Prop) (σ : SmtSort) (vt ve : Value tm.R tm.U tm.D σ),
        PatDenotes tm si pc ⟨.bool, c⟩ ∧ PatDenotes tm si pt ⟨σ, vt⟩ ∧
        PatDenotes tm si pe ⟨σ, ve⟩ ∧ v = ⟨σ, Ops.Core.smtIte c vt ve⟩ :=
  ⟨den_ite, fun ⟨c, σ, vt, ve, h1, h2, h3, hv⟩ => hv ▸ mk_patDenotes_app3 rfl h1 h2 h3
    (evalPatPureOp?_ite_iff.mpr ⟨c, σ, vt, ve, rfl, rfl⟩)⟩

theorem den_iff_bvnot {tm : TheoryModel} {si : SemInst tm} (p : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pBvNot p) v ↔
      ∃ (w : Nat) (x : BitVec w), PatDenotes tm si p ⟨.bv w, x⟩ ∧ v = ⟨.bv w, Ops.Bv.bvnot x⟩ :=
  ⟨den_bvnot, fun ⟨_, _, hp, hv⟩ => hv ▸ mk_patDenotes_app1 rfl hp rfl⟩

theorem den_iff_bvneg {tm : TheoryModel} {si : SemInst tm} (p : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pBvNeg p) v ↔
      ∃ (w : Nat) (x : BitVec w), PatDenotes tm si p ⟨.bv w, x⟩ ∧ v = ⟨.bv w, Ops.Bv.bvneg x⟩ :=
  ⟨den_bvneg, fun ⟨_, _, hp, hv⟩ => hv ▸ mk_patDenotes_app1 rfl hp rfl⟩

theorem den_iff_bvnego {tm : TheoryModel} {si : SemInst tm} (p : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pBvNego p) v ↔
      ∃ (w : Nat) (x : BitVec w), PatDenotes tm si p ⟨.bv w, x⟩ ∧ v = ⟨.bool, Ops.Bv.bvnego x⟩ :=
  ⟨den_bvnego, fun ⟨_, _, hp, hv⟩ => hv ▸ mk_patDenotes_app1 rfl hp rfl⟩

theorem den_iff_ubvToInt {tm : TheoryModel} {si : SemInst tm} (p : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pUbvToInt p) v ↔
      ∃ (w : Nat) (x : BitVec w), PatDenotes tm si p ⟨.bv w, x⟩ ∧ v = ⟨.int, Ops.Bv.ubvToInt x⟩ :=
  ⟨den_ubvToInt, fun ⟨_, _, hp, hv⟩ => hv ▸ mk_patDenotes_app1 rfl hp rfl⟩

theorem den_iff_bvcomp {tm : TheoryModel} {si : SemInst tm} (p1 p2 : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pBvComp p1 p2) v ↔
      ∃ (w : Nat) (x y : BitVec w),
        PatDenotes tm si p1 ⟨.bv w, x⟩ ∧ PatDenotes tm si p2 ⟨.bv w, y⟩ ∧
        v = ⟨.bv 1, Ops.Bv.bvcomp x y⟩ :=
  ⟨den_bvcomp, fun ⟨w, x, y, h1, h2, hv⟩ => hv ▸ mk_patDenotes_app2 rfl h1 h2
    (evalPatPureOp?_bvcomp_iff.mpr ⟨w, x, y, rfl, rfl⟩)⟩

theorem den_iff_bvconcat {tm : TheoryModel} {si : SemInst tm} (p1 p2 : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pBvConcat p1 p2) v ↔
      ∃ (w1 w2 : Nat) (x1 : BitVec w1) (x2 : BitVec w2),
        PatDenotes tm si p1 ⟨.bv w1, x1⟩ ∧ PatDenotes tm si p2 ⟨.bv w2, x2⟩ ∧
        v = ⟨.bv (w1 + w2), Ops.Bv.bvconcat x1 x2⟩ :=
  ⟨den_bvconcat, fun ⟨w1, w2, x1, x2, h1, h2, hv⟩ => hv ▸ mk_patDenotes_app2 rfl h1 h2
    (evalPatPureOp?_bvconcat_pair_iff.mpr ⟨w1, w2, x1, x2, rfl, rfl, rfl⟩)⟩

theorem den_iff_bvextract {tm : TheoryModel} {si : SemInst tm} (pHi pLo pX : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pBvExtract pHi pLo pX) v ↔
      ∃ (hi lo w : Nat) (x : BitVec w),
        PatDenotes tm si pHi ⟨.int, Int.ofNat hi⟩ ∧
        PatDenotes tm si pLo ⟨.int, Int.ofNat lo⟩ ∧
        PatDenotes tm si pX ⟨.bv w, x⟩ ∧
        v = ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩ :=
  ⟨den_bvextract, fun ⟨_, _, _, _, h1, h2, h3, hv⟩ => hv ▸ mk_patDenotes_app3 rfl h1 h2 h3 rfl⟩

theorem den_iff_bvZeroExt {tm : TheoryModel} {si : SemInst tm} (pK pX : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pBvZeroExt pK pX) v ↔
      ∃ (k w : Nat) (x : BitVec w),
        PatDenotes tm si pK ⟨.int, Int.ofNat k⟩ ∧ PatDenotes tm si pX ⟨.bv w, x⟩ ∧
        v = ⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩ :=
  ⟨den_bvZeroExtend, fun ⟨_, _, _, h1, h2, hv⟩ => hv ▸ mk_patDenotes_app2 rfl h1 h2 rfl⟩

theorem den_iff_bvSignExt {tm : TheoryModel} {si : SemInst tm} (pK pX : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pBvSignExt pK pX) v ↔
      ∃ (k w : Nat) (x : BitVec w),
        PatDenotes tm si pK ⟨.int, Int.ofNat k⟩ ∧ PatDenotes tm si pX ⟨.bv w, x⟩ ∧
        v = ⟨.bv (w + k), Ops.Bv.bvsignExtend k x⟩ :=
  ⟨den_bvSignExtend, fun ⟨_, _, _, h1, h2, hv⟩ => hv ▸ mk_patDenotes_app2 rfl h1 h2 rfl⟩

theorem den_iff_bvRotL {tm : TheoryModel} {si : SemInst tm} (pK pX : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pBvRotL pK pX) v ↔
      ∃ (k w : Nat) (x : BitVec w),
        PatDenotes tm si pK ⟨.int, Int.ofNat k⟩ ∧ PatDenotes tm si pX ⟨.bv w, x⟩ ∧
        v = ⟨.bv w, Ops.Bv.bvrotateLeft k x⟩ :=
  ⟨den_bvRotateLeft, fun ⟨_, _, _, h1, h2, hv⟩ => hv ▸ mk_patDenotes_app2 rfl h1 h2 rfl⟩

theorem den_iff_bvRotR {tm : TheoryModel} {si : SemInst tm} (pK pX : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pBvRotR pK pX) v ↔
      ∃ (k w : Nat) (x : BitVec w),
        PatDenotes tm si pK ⟨.int, Int.ofNat k⟩ ∧ PatDenotes tm si pX ⟨.bv w, x⟩ ∧
        v = ⟨.bv w, Ops.Bv.bvrotateRight k x⟩ :=
  ⟨den_bvRotateRight, fun ⟨_, _, _, h1, h2, hv⟩ => hv ▸ mk_patDenotes_app2 rfl h1 h2 rfl⟩

theorem den_iff_intToBv {tm : TheoryModel} {si : SemInst tm} (pW pN : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pIntToBv pW pN) v ↔
      ∃ (w : Nat) (n : Int),
        PatDenotes tm si pW ⟨.int, Int.ofNat w⟩ ∧ PatDenotes tm si pN ⟨.int, n⟩ ∧
        v = ⟨.bv w, Ops.Bv.intToBv w n⟩ :=
  ⟨den_intToBv, fun ⟨_, _, h1, h2, hv⟩ => hv ▸ mk_patDenotes_app2 rfl h1 h2 rfl⟩

theorem den_iff_intGe {tm : TheoryModel} {si : SemInst tm} (p1 p2 : Pat)
    (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (pIntGe p1 p2) v ↔
      ∃ a b : Int, PatDenotes tm si p1 ⟨.int, a⟩ ∧ PatDenotes tm si p2 ⟨.int, b⟩ ∧
        v = ⟨.bool, Ops.Ints.intGe a b⟩ :=
  ⟨den_int_cmp (op := .intGe) rfl, fun ⟨a, b, h1, h2, hv⟩ => hv ▸ mk_patDenotes_app2 rfl h1 h2
    ((evalPatPureOp?_int_cmp_iff (op := .intGe) rfl).mpr ⟨a, b, rfl, rfl⟩)⟩

private theorem den_iff_nary2_aux {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    (hp : isRarePureOp op = true) (hop : isBvVariadicOp op = true)
    (p1 p2 : Pat) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (papp op [p1, p2]) v ↔
      ∃ (w : Nat) (x y : BitVec w),
        PatDenotes tm si p1 ⟨.bv w, x⟩ ∧ PatDenotes tm si p2 ⟨.bv w, y⟩ ∧
        v = ⟨.bv w, bvNary2Sem op x y⟩ := by
  refine ⟨den_bv_nary2 hop, ?_⟩
  rintro ⟨w, x, y, h1, h2, rfl⟩
  refine mk_patDenotes_app2 hp h1 h2 ((evalPatPureOp?_bv_nary_iff hop).mpr ⟨w, x, [y], rfl, ?_⟩)
  cases op <;> first
    | (cases hop; done)
    | (dsimp only [bvVariadicFold, bvNary2Sem, NodeOp.casesOn]
       rw [foldLeft1_cons_cons, foldLeft1_singleton])

private theorem den_iff_bin_aux {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    (hp : isRarePureOp op = true) (hop : isBvBinOp op = true)
    (p1 p2 : Pat) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (papp op [p1, p2]) v ↔
      ∃ (w : Nat) (x y : BitVec w),
        PatDenotes tm si p1 ⟨.bv w, x⟩ ∧ PatDenotes tm si p2 ⟨.bv w, y⟩ ∧
        v = ⟨.bv w, bvBinSem op x y⟩ :=
  ⟨den_bv_bin hop, fun ⟨w, x, y, h1, h2, hv⟩ => hv ▸ mk_patDenotes_app2 hp h1 h2
    ((evalPatPureOp?_bv_bin_iff hop).mpr ⟨w, x, y, rfl, rfl⟩)⟩

private theorem den_iff_cmp_aux {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    (hp : isRarePureOp op = true) (hop : isBvCmpOp op = true)
    (p1 p2 : Pat) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (papp op [p1, p2]) v ↔
      ∃ (w : Nat) (x y : BitVec w),
        PatDenotes tm si p1 ⟨.bv w, x⟩ ∧ PatDenotes tm si p2 ⟨.bv w, y⟩ ∧
        v = ⟨.bool, bvCmpSem op x y⟩ :=
  ⟨den_bv_cmp hop, fun ⟨w, x, y, h1, h2, hv⟩ => hv ▸ mk_patDenotes_app2 hp h1 h2
    ((evalPatPureOp?_bv_cmp_iff hop).mpr ⟨w, x, y, rfl, rfl⟩)⟩

theorem den_iff_bvand2 {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvAnd2 a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvand x y⟩ := den_iff_nary2_aux (op := .bvand) rfl rfl a b v

theorem den_iff_bvor2 {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvOr2 a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvor x y⟩ := den_iff_nary2_aux (op := .bvor) rfl rfl a b v

theorem den_iff_bvxor2 {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvXor2 a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvxor x y⟩ := den_iff_nary2_aux (op := .bvxor) rfl rfl a b v

theorem den_iff_bvadd2 {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvAdd2 a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvadd x y⟩ := den_iff_nary2_aux (op := .bvadd) rfl rfl a b v

theorem den_iff_bvmul2 {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvMul2 a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvmul x y⟩ := den_iff_nary2_aux (op := .bvmul) rfl rfl a b v

theorem den_iff_bvsub {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvSub a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvsub x y⟩ := den_iff_bin_aux (op := .bvsub) rfl rfl a b v

theorem den_iff_bvudiv {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvUdiv a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvudiv x y⟩ := den_iff_bin_aux (op := .bvudiv) rfl rfl a b v

theorem den_iff_bvurem {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvUrem a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvurem x y⟩ := den_iff_bin_aux (op := .bvurem) rfl rfl a b v

theorem den_iff_bvsdiv {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvSdiv a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvsdiv x y⟩ := den_iff_bin_aux (op := .bvsdiv) rfl rfl a b v

theorem den_iff_bvsrem {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvSrem a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvsrem x y⟩ := den_iff_bin_aux (op := .bvsrem) rfl rfl a b v

theorem den_iff_bvsmod {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvSmod a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvsmod x y⟩ := den_iff_bin_aux (op := .bvsmod) rfl rfl a b v

theorem den_iff_bvshl {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvShl a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvshl x y⟩ := den_iff_bin_aux (op := .bvshl) rfl rfl a b v

theorem den_iff_bvlshr {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvLshr a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvlshr x y⟩ := den_iff_bin_aux (op := .bvlshr) rfl rfl a b v

theorem den_iff_bvashr {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvAshr a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvashr x y⟩ := den_iff_bin_aux (op := .bvashr) rfl rfl a b v

theorem den_iff_bvult {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvUlt a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bool, Ops.Bv.bvult x y⟩ := den_iff_cmp_aux (op := .bvult) rfl rfl a b v

theorem den_iff_bvule {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvUle a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bool, Ops.Bv.bvule x y⟩ := den_iff_cmp_aux (op := .bvule) rfl rfl a b v

theorem den_iff_bvugt {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (pBvUgt a b) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bool, Ops.Bv.bvugt x y⟩ := den_iff_cmp_aux (op := .bvugt) rfl rfl a b v

theorem den_iff_bvuaddo {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (papp .bvuaddo [a, b]) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bool, Ops.Bv.bvuaddo x y⟩ := den_iff_cmp_aux (op := .bvuaddo) rfl rfl a b v

theorem den_iff_bvsaddo {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (papp .bvsaddo [a, b]) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bool, Ops.Bv.bvsaddo x y⟩ := den_iff_cmp_aux (op := .bvsaddo) rfl rfl a b v

theorem den_iff_bvusubo {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (papp .bvusubo [a, b]) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bool, Ops.Bv.bvusubo x y⟩ := den_iff_cmp_aux (op := .bvusubo) rfl rfl a b v

theorem den_iff_bvssubo {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (papp .bvssubo [a, b]) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bool, Ops.Bv.bvssubo x y⟩ := den_iff_cmp_aux (op := .bvssubo) rfl rfl a b v

theorem den_iff_bvsdivo {tm : TheoryModel} {si : SemInst tm} (a b : Pat)
    (v : DynVal tm.R tm.U tm.D) : PatDenotes tm si (papp .bvsdivo [a, b]) v ↔
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si a ⟨.bv w, x⟩ ∧ PatDenotes tm si b ⟨.bv w, y⟩ ∧
      v = ⟨.bool, Ops.Bv.bvsdivo x y⟩ := den_iff_cmp_aux (op := .bvsdivo) rfl rfl a b v

syntax (name := kitBvBindRegTac) "kit_bv_bind_reg" num : tactic
syntax (name := kitBvElimEqsTac) "kit_bv_elim_eqs" : tactic
syntax (name := kitBvUnifyRegsTac) "kit_bv_unify_regs" : tactic
syntax (name := kitBv1CasesTac) "kit_bv1_cases" : tactic
syntax (name := kitBv1Cases2Tac) "kit_bv1_cases2" : tactic
syntax (name := kitBvPrepTac) "kit_bv_prep" : tactic

fc_simp_set! kitBvDenIffSet := [
  den_iff_withBvWidth, den_iff_bvnot, den_iff_bvneg, den_iff_bvnego, den_iff_ubvToInt,
  den_iff_bvand2, den_iff_bvor2, den_iff_bvxor2, den_iff_bvadd2, den_iff_bvmul2, den_iff_bvsub,
  den_iff_bvudiv, den_iff_bvurem, den_iff_bvsdiv, den_iff_bvsrem, den_iff_bvsmod,
  den_iff_bvshl, den_iff_bvlshr, den_iff_bvashr, den_iff_bvcomp, den_iff_bvconcat,
  den_iff_bvextract, den_iff_bvZeroExt, den_iff_bvSignExt, den_iff_bvRotL, den_iff_bvRotR,
  den_iff_intToBv, den_iff_intGe, den_iff_bvult, den_iff_bvule, den_iff_bvugt,
  den_iff_bvuaddo, den_iff_bvsaddo, den_iff_bvusubo, den_iff_bvssubo, den_iff_bvsdivo,
  den_iff_eq, den_iff_ite, den_iff_bvlit, den_iff_num_nat, den_iff_numx_lit0,
  den_iff_numx_lit0_any, den_iff_bvxZero, den_iff_bvxOnes, den_iff_bvxOne, den_iff_bvxVal11,
  den_iff_bvxVal01, den_iff_var]

fc_recipe! kitBvBindRegR (r) := "
  repeat' (
    revert ‹SemInst.terms _ $r = some _›; intro _ht
    first | (have _i := ‹TermRegVal _ $r _›; have _ := Option.some.inj (_i.eq_some.symm.trans _ht)
             clear _i _ht)
          | (haveI : TermRegVal _ $r _ := ⟨_ht⟩; clear _ht))
  repeat' (
    revert ‹SemInst.nums _ $r = some _›; intro _hn
    first | (have _i := ‹NumRegVal _ $r _›; have _ := Option.some.inj (_i.eq_some.symm.trans _hn)
             clear _i _hn)
          | (haveI : NumRegVal _ $r _ := ⟨_hn⟩; clear _hn))"

fc_recipe! kitBvElimEqsR := "
  try subst_vars
  repeat' (first
    | (revert ‹(⟨SmtSort.int, Int.ofNat _⟩ : DynVal _ _ _) = ⟨SmtSort.int, Int.ofNat _⟩›; intro _h
       have _hEq := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj _h).2); clear _h; try subst _hEq)
    | (revert ‹(⟨_, _⟩ : DynVal _ _ _) = ⟨_, _⟩›; intro _h
       first
         | (apply elim_dyn_same _h; clear _h; intro _hEq; try subst _hEq)
         | (apply elim_dyn_bv_eq _h; clear _h; intro _hw _hEq; first | subst _hw | cases _hw
            dsimp only [BitVec.cast_eq] at _hEq; try subst _hEq)
         | (apply elim_dyn_any_eq _h; clear _h; intro _hσ _hEq; first | subst _hσ | cases _hσ
            dsimp only at _hEq; try subst _hEq)))
  try subst_vars"

fc_recipe! kitBvUnifyRegsR := "
  kit_bv_elim_eqs; kit_bv_bind_reg 0; kit_bv_bind_reg 1
  kit_bv_bind_reg 2; kit_bv_bind_reg 3; kit_bv_bind_reg 4; kit_bv_elim_eqs"

fc_recipe! kitBv1CasesR := "
  try apply congrArg (Sigma.mk _)
  rcases bv1_reg_cases (si := ‹SemInst _›) 0 with _h0 | _h0 <;>
    simp [_h0, Ops.Core.smtIte, Ops.Bv.bvnot]"

fc_recipe! kitBv1Cases2R := "
  try apply congrArg (Sigma.mk _)
  rcases bv1_reg_cases (si := ‹SemInst _›) 0 with _h0 | _h0 <;>
    rcases bv1_reg_cases (si := ‹SemInst _›) 1 with _h1 | _h1 <;>
      simp [_h0, _h1, Ops.Core.smtIte, Ops.Bv.bvand, Ops.Bv.bvnot]"

fc_recipe! kitBvPrepR := "
  intro _tm _si _hg _hp _vL _vR _hL _hR _hsort; clear _hsort
  dsimp only [mkRewriteRule] at _hg _hp _hL _hR; fsimp [kitBvDenIffSet] at _hL
  revert _hg _hp _hR
  repeat' (first | (revert ‹∃ _, _›; intro _hE; rcases _hE with ⟨_, _⟩)
                 | (revert ‹_ ∧ _›; intro _hA; rcases _hA with ⟨_, _⟩))
  intro _hg _hp _hR
  try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at _hg
  try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at _hp
  repeat' (apply elim_and _hg; clear _hg; intro _ _hg)
  repeat' (first | (rcases den_withBvWidth_guard _hR with ⟨_, _hR⟩)
                 | (rcases den_withNumv_guard _hR with ⟨_, _hR⟩))
  try (rcases den_bvconcat _hR with ⟨_, _, _, _, _hR1, _hR2, -⟩
       rcases den_bvlit_nat _hR1 with ⟨_, _, _, _, _, _, _, _⟩; clear _hR1 _hR2)
  kit_bv_unify_regs
  repeat' (first
    | (revert ‹SemGuardHolds _tm _si (gWidth _ _)›; intro _g
       rcases sg_gWidth_of_bv _g with ⟨_, _hwPos, _⟩
       haveI : PosNat _ := ⟨_hwPos⟩; clear _g; kit_bv_unify_regs)
    | (revert ‹SemGuardHolds _tm _si (gNumv _ _)›; intro _g
       first | (rcases sg_gNumv_of_int _g with ⟨_, _⟩; clear _g; kit_bv_unify_regs)
             | (rcases sg_gNumv_of_bvlit ‹_ < 2 ^ _› _g with ⟨_, _⟩; clear _g; kit_bv_unify_regs)))
  try rw [patVal_eq _hR]
  repeat' (first
    | (revert ‹SemGuardHolds _tm _si (gLitZero _)›; intro _g
       have _hz := sg_gLitZero_of_reg _g; clear _g; rw [_hz] at *; clear _hz)
    | (revert ‹SemGuardHolds _tm _si (gLitOnes _)›; intro _g
       have _ho := sg_gLitOnes_bv _g; clear _g; rw [_ho] at *; clear _ho)
    | (revert ‹SemGuardHolds _tm _si (gLitPow2 _ _)›; intro _g
       have _hp2 := sg_gLitPow2_bv _g; clear _g; rw [_hp2] at *; clear _hp2)
    | (revert ‹SemGuardHolds _tm _si (gNumLt _ _)›; intro _g; have _ := sg_gNumLt _g; clear _g)
    | (revert ‹SemGuardHolds _tm _si (gNumLe _ _)›; intro _g; have _ := sg_gNumLe _g; clear _g)
    | (revert ‹SemGuardHolds _tm _si (gNumEq _ _)›; intro _g; have _ := sg_gNumEq _g; clear _g)
    | (revert ‹SemGuardHolds _tm _si (gNumNe _ _)›; intro _g; have _ := sg_gNumNe _g; clear _g))
  try (rcases _hp with ⟨_vp, _hvpDen, _hvpHolds⟩; try have _ := den_prem_pow2_lt rfl _hvpDen
       rw [patVal_eq _hvpDen] at _hvpHolds; dsimp only [dynHolds] at _hvpHolds; clear _hvpDen _vp)"

end

meta section

open Lean Elab Tactic

private def bvKitRunRecipe (nm : Name) (args : Array Syntax := #[]) : TacticM Unit :=
  LeanQbe.T.FC.Ext.evalTacFrecipeImpl
    (mkIdent (`LeanQbe.T.Examples.Cpc.Rare.Lib.BvRareKit ++ nm)) args

@[tactic kitBvBindRegTac] public def evalKitBvBindReg : Tactic :=
  fun stx => bvKitRunRecipe `kitBvBindRegR #[stx[1]]
@[tactic kitBvElimEqsTac] public def evalKitBvElimEqs : Tactic :=
  fun _ => bvKitRunRecipe `kitBvElimEqsR
@[tactic kitBvUnifyRegsTac] public def evalKitBvUnifyRegs : Tactic :=
  fun _ => bvKitRunRecipe `kitBvUnifyRegsR
@[tactic kitBv1CasesTac] public def evalKitBv1Cases : Tactic :=
  fun _ => bvKitRunRecipe `kitBv1CasesR
@[tactic kitBv1Cases2Tac] public def evalKitBv1Cases2 : Tactic :=
  fun _ => bvKitRunRecipe `kitBv1Cases2R
@[tactic kitBvPrepTac] public def evalKitBvPrep : Tactic :=
  fun _ => bvKitRunRecipe `kitBvPrepR

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvRareKit
