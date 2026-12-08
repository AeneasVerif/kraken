/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Tactics
import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# CPC Phase 2 Library C (Part 2): Ring Axioms & Relational Scaling (`Cpc.Rare.Lib.Ring`)

Verified (`<= std3`, `0` unsafe) commutative ring axioms and polynomial equality/relational
normalization rules for `cpc_rare_vm` and `PolyCert` (Gate G2.5):

1. **Integer Ring Axioms (`34` verified `VerifiedRewriteRule`s)**: additive commutative group,
   multiplicative commutative monoid, sign laws (`-a = (-1) * a`), left/right distributivity over
   `+` and `-`, monomial coefficient collection, and variadic `+`/`*` unit elimination.
2. **Real Ring Axioms & `to_real` Homomorphisms (`29` verified `VerifiedRewriteRule`s)**:
   commutative ring laws over arbitrary `RealField R`, monomial collection, and `to_real` ring
   homomorphisms (`+`, `-`, `*`, unary `-`).
3. **Bit-Vector Modular Ring Axioms (`Z/2^w Z`, `26` verified `VerifiedRewriteRule`s)**:
   width-polymorphic modular ring laws (`bvadd`, `bvsub`, `bvneg`, `bvmul`, `-x = allOnes * x`,
   distributivity, monomial collection, and variadic `bvadd`/`bvmul` identity elimination).
4. **Polynomial Equality & Relational Scaling (`22` verified `VerifiedRewriteRule`s)**:
   `bv_poly_norm_eq` (odd-unit cancellation over `Z/2^w Z`) and `arith_poly_norm_rel` (`=`, `<`,
   `<=`, `>`, `>=` over `Int` and `Real`).
5. **Deterministic `"CPCR"` ROM Packaging**: `ringVerifiedRules` (`111` verified rules),
   `ringRomBytes`, and `ringRom_sound : SemRomSound ringRomBytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.Ring

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl

/-! ## 1. Pattern Combinators for Real & Integer Ring Constants -/

@[expose] public section

abbrev pToReal (a : Pat) : Pat := papp .toReal [a]
abbrev pRealNeg (x : Pat) : Pat := papp .realNegOp [x]
abbrev pRealAdd2 (x y : Pat) : Pat := papp .realAdd [x, y]
abbrev pRealSub (x y : Pat) : Pat := papp .realSub [x, y]
abbrev pRealMul2 (x y : Pat) : Pat := papp .realMul [x, y]
abbrev pRealLe (x y : Pat) : Pat := papp .realLe [x, y]
abbrev pRealLt (x y : Pat) : Pat := papp .realLt [x, y]
abbrev pRealGe (x y : Pat) : Pat := papp .realGe [x, y]
abbrev pRealGt (x y : Pat) : Pat := papp .realGt [x, y]

abbrev pRealZero : Pat := papp .toReal [pnumx (eLit 0)]
abbrev pRealOne : Pat := papp .toReal [pnumx (eLit 1)]
abbrev pIntNegOneOp : Pat := papp .intNegOp [pnumx (eLit 1)]
abbrev pRealNegOne : Pat := papp .realNegOp [pRealOne]

end

/-! ## 2. Fast Pattern Evaluator & Algebraic Domain Helpers (`Int`, `RealField`, `BitVec w`) -/

mutual

private def isSimplePat : Pat → Bool
  | .var _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ | .const _ => true
  | .withGuard _ body => isSimplePat body
  | .app _ args => isSimplePatList args
  | .wild _ | .appv _ _ _ | .list _ => false

private def isSimplePatList : List Pat → Bool
  | [] => true
  | p :: ps => isSimplePat p && isSimplePatList ps

end

private def asIntDyn? {R : Type} {U D : Nat → Type} :
    Option (DynVal R U D) → Option (DynVal R U D)
  | some ⟨.int, z⟩ => some ⟨.int, z⟩
  | _ => none

mutual

private noncomputable def evalSimplePat? (tm : TheoryModel) (si : SemInst tm) :
    Pat → Option (DynVal tm.R tm.U tm.D)
  | .var r => si.terms r
  | .num r => asIntDyn? (si.terms r)
  | .numx e =>
    match evalExpr si.nums e with
    | some v => some ⟨.int, Int.ofNat v⟩
    | none => none
  | .bvlit rv _ => si.terms rv
  | .bvx k e1 e2 =>
    match evalBvx si.nums k e1 e2 with
    | some (w, z) => some ⟨.bv w, BitVec.ofNat w z.toNat⟩
    | none => none
  | .const c =>
    match NodeOp.ofUInt16? c with
    | some sop => if isRareConstOp sop then evalPatPureOp? tm sop [] else none
    | none => none
  | .withGuard _ body => evalSimplePat? tm si body
  | .app op args =>
    match NodeOp.ofUInt16? op, evalSimplePatList? tm si args with
    | some sop, some dvs => if isRarePureOp sop then evalPatPureOp? tm sop dvs else none
    | _, _ => none
  | .wild _ | .appv _ _ _ | .list _ => none

private noncomputable def evalSimplePatList? (tm : TheoryModel) (si : SemInst tm) :
    List Pat → Option (List (DynVal tm.R tm.U tm.D))
  | [] => some []
  | p :: ps =>
    match evalSimplePat? tm si p, evalSimplePatList? tm si ps with
    | some v, some vs => some (v :: vs)
    | _, _ => none

end

mutual

private theorem patDenotes_imp_evalSimplePat? {tm : TheoryModel} {si : SemInst tm} :
    ∀ {p : Pat} {v : DynVal tm.R tm.U tm.D},
      isSimplePat p = true → PatDenotes tm si p v → evalSimplePat? tm si p = some v
  | .var _, _, _, h => h
  | .num _, _, _, ⟨z, rfl, h⟩ => by simp [evalSimplePat?, asIntDyn?, h]
  | .numx _, _, _, ⟨n, he, rfl⟩ => by simp [evalSimplePat?, he]
  | .bvlit _ _, _, _, ⟨_, _, _, _, _, _, _, hrv, _⟩ => hrv
  | .bvx _ _ _, _, _, ⟨w, z, hb, rfl⟩ => by simp [evalSimplePat?, hb]
  | .const _, _, _, ⟨sop, hop, hc, hev⟩ => by simp [evalSimplePat?, hop, hc, hev]
  | .withGuard _ body, _, hs, ⟨_, hb⟩ => patDenotes_imp_evalSimplePat? (p := body) hs hb
  | .app _ _, _, hs, ⟨sop, dvs, hop, hp, hlist, hev⟩ => by
    have hl := patListDenotes_imp_evalSimplePatList? hs hlist
    simp [evalSimplePat?, hop, hl, hp, hev]
  | .wild _, _, hs, _ => by cases hs
  | .appv _ _ _, _, hs, _ => by cases hs
  | .list _, _, hs, _ => by cases hs

private theorem patListDenotes_imp_evalSimplePatList? {tm : TheoryModel} {si : SemInst tm} :
    ∀ {ps : List Pat} {dvs : List (DynVal tm.R tm.U tm.D)},
      isSimplePatList ps = true → PatListDenotes tm si ps dvs →
        evalSimplePatList? tm si ps = some dvs
  | [], _, _, rfl => rfl
  | p :: ps, _, hs, ⟨dv, rest, rfl, hp, hps⟩ => by
    simp only [isSimplePatList, Bool.and_eq_true] at hs
    have h1 := patDenotes_imp_evalSimplePat? hs.1 hp
    have h2 := patListDenotes_imp_evalSimplePatList? hs.2 hps
    simp [evalSimplePatList?, h1, h2]

end

private noncomputable def optApp1 {α β : Type} (f : α → Option β) : Option α → Option β
  | some a => f a
  | none => none

private noncomputable def optApp2 {α β γ : Type} (f : α → β → Option γ) :
    Option α → Option β → Option γ
  | some a, some b => f a b
  | _, _ => none

@[simp] private theorem optApp1_some {α β : Type} (f : α → Option β) (a : α) :
    optApp1 f (some a) = f a := rfl
@[simp] private theorem optApp1_none {α β : Type} (f : α → Option β) :
    optApp1 f none = none := rfl
@[simp] private theorem optApp2_some {α β γ : Type} (f : α → β → Option γ) (a : α) (b : β) :
    optApp2 f (some a) (some b) = f a b := rfl
@[simp] private theorem optApp2_none1 {α β γ : Type} (f : α → β → Option γ) (o2 : Option β) :
    optApp2 f none o2 = none := rfl
@[simp] private theorem optApp2_none2 {α β γ : Type} (f : α → β → Option γ) (o1 : Option α) :
    optApp2 f o1 none = none := by cases o1 <;> rfl

private theorem asIntDyn?_none {R : Type} {U D : Nat → Type} :
    asIntDyn? (none : Option (DynVal R U D)) = none := rfl
private theorem asIntDyn?_int {R : Type} {U D : Nat → Type} (z : Int) :
    asIntDyn? (some (⟨.int, z⟩ : DynVal R U D)) = some ⟨.int, z⟩ := rfl
private theorem asIntDyn?_ne_int {R : Type} {U D : Nat → Type} {s : SmtSort}
    (hs : s ≠ .int) (x : Value R U D s) :
    asIntDyn? (some (⟨s, x⟩ : DynVal R U D)) = none := by
  cases s <;> first | exact absurd rfl hs | rfl

private theorem dyn_mk_eq {R : Type} {U D : Nat → Type} {σ : SmtSort}
    {a b : Value R U D σ} (h : a = b) :
    (⟨σ, a⟩ : DynVal R U D) = ⟨σ, b⟩ :=
  congrArg (Sigma.mk (β := Value R U D) σ) h

private theorem dyn_int_eq {R : Type} {U D : Nat → Type} {a b : Int} (h : a = b) :
    (⟨.int, a⟩ : DynVal R U D) = ⟨.int, b⟩ :=
  congrArg (Sigma.mk (β := Value R U D) .int) h

private theorem eval_papp1 {tm : TheoryModel} {si : SemInst tm} (op : NodeOp) (a : Pat) :
    evalSimplePat? tm si (papp op [a]) =
      if isRarePureOp op then
        optApp1 (fun d0 => evalPatPureOp? tm op [d0]) (evalSimplePat? tm si a)
      else none := by
  simp only [papp, evalSimplePat?, evalSimplePatList?, NodeOp.ofUInt16?_toUInt16]
  cases hop : isRarePureOp op <;> cases evalSimplePat? tm si a <;> simp [hop, optApp1]

private theorem eval_papp2 {tm : TheoryModel} {si : SemInst tm} (op : NodeOp) (a b : Pat) :
    evalSimplePat? tm si (papp op [a, b]) =
      if isRarePureOp op then
        optApp2 (fun d0 d1 => evalPatPureOp? tm op [d0, d1])
          (evalSimplePat? tm si a) (evalSimplePat? tm si b)
      else none := by
  simp only [papp, evalSimplePat?, evalSimplePatList?, NodeOp.ofUInt16?_toUInt16]
  cases hop : isRarePureOp op <;> cases evalSimplePat? tm si a <;>
    cases evalSimplePat? tm si b <;> simp [hop, optApp2]

private theorem eval_var {tm : TheoryModel} {si : SemInst tm} (r : Nat) :
    evalSimplePat? tm si (.var r) = si.terms r := rfl
private theorem eval_num {tm : TheoryModel} {si : SemInst tm} (r : Nat) :
    evalSimplePat? tm si (.num r) = asIntDyn? (si.terms r) := rfl
private theorem eval_bvlit {tm : TheoryModel} {si : SemInst tm} (rv rw : Nat) :
    evalSimplePat? tm si (.bvlit rv rw) = si.terms rv := rfl
private theorem eval_withGuard {tm : TheoryModel} {si : SemInst tm} (g : Guard) (b : Pat) :
    evalSimplePat? tm si (.withGuard g b) = evalSimplePat? tm si b := rfl
private theorem eval_pTrue {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si pTrue = some ⟨.bool, True⟩ := rfl
private theorem eval_pFalse {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si pFalse = some ⟨.bool, False⟩ := rfl
private theorem eval_numx0 {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si (pnumx (eLit 0)) = some ⟨.int, 0⟩ := rfl
private theorem eval_numx1 {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si (pnumx (eLit 1)) = some ⟨.int, 1⟩ := rfl

private theorem eval_bvxZero {tm : TheoryModel} {si : SemInst tm} {w : Nat}
    (hnum : si.nums 0 = some w) (hw : 0 < w) (hlim : w < u64Limit) :
    evalSimplePat? tm si (bvxZero (eReg 0)) = some ⟨.bv w, 0#w⟩ := by
  have hmr : 0 < maxNumRegs := by decide
  have hmd : 0 < maxRpnDepth := by decide
  simp [bvxZero, eReg, evalSimplePat?, evalBvx, evalExpr, evalExprGo, evalExprStep,
    hmr, hmd, hlim, hnum, hw]

private theorem eval_bvxOnes {tm : TheoryModel} {si : SemInst tm} {w : Nat}
    (hnum : si.nums 0 = some w) (hw : 0 < w) (hlim : w < u64Limit) :
    evalSimplePat? tm si (bvxOnes (eReg 0)) = some ⟨.bv w, BitVec.allOnes w⟩ := by
  have hmr : 0 < maxNumRegs := by decide
  have hmd : 0 < maxRpnDepth := by decide
  rw [← bvOfNat_ones_eq_allOnes]
  simp [bvxOnes, eReg, evalSimplePat?, evalBvx, evalExpr, evalExprGo, evalExprStep,
    hmr, hmd, hlim, hnum, hw]

private theorem eval_bvxOne {tm : TheoryModel} {si : SemInst tm} {w : Nat}
    (hnum : si.nums 0 = some w) (hw : 0 < w) (hlim : w < u64Limit) :
    evalSimplePat? tm si (bvxVal (eLit 1) (eReg 0)) = some ⟨.bv w, BitVec.ofNat w 1⟩ := by
  have hmr : 0 < maxNumRegs := by decide
  have hmd : 0 < maxRpnDepth := by decide
  have h2 : (2 : Nat) ≤ 2 ^ w := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) hw
  have hpowCast : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
  have h1lt : (1 : Int) < (2 : Int) ^ w := by rw [hpowCast]; omega
  simp [bvxVal, eLit, eReg, evalSimplePat?, evalBvx, evalExpr, evalExprGo, evalExprStep,
    hmr, hmd, hlim, hnum, hw, h1lt]

private theorem castDynVal?_same {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (x : Value R U D σ) : castDynVal? σ ⟨σ, x⟩ = some x := by simp [castDynVal?]
private theorem castDynVal?_diff {R : Type} {U D : Nat → Type} {σ σ' : SmtSort}
    (hne : σ' ≠ σ) (x : Value R U D σ') : castDynVal? σ ⟨σ', x⟩ = none := by
  simp [castDynVal?, hne]

private theorem sg_gLitPos_int {tm : TheoryModel} {si : SemInst tm} {r : Nat} {c : Int}
    (hr : si.terms r = some ⟨.int, c⟩) :
    SemGuardHolds tm si (gLitPos r) → 0 < c := by
  simp only [gLitPos, semGuardHolds_glit_iff, hr, Option.some.injEq,
    SemLitVal, evalLitPred, decide_eq_true_eq]
  rintro ⟨dv, w, z, rfl, (⟨_, h⟩ | ⟨_, _, _, h⟩), hz⟩
  · cases eq_of_heq (Sigma.mk.inj h).2; exact hz
  · cases (Sigma.mk.inj h).1

private theorem sg_gLitNeg_int {tm : TheoryModel} {si : SemInst tm} {r : Nat} {c : Int}
    (hr : si.terms r = some ⟨.int, c⟩) :
    SemGuardHolds tm si (gLitNeg r) → c < 0 := by
  simp only [gLitNeg, semGuardHolds_glit_iff, hr, Option.some.injEq,
    SemLitVal, evalLitPred, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rintro ⟨dv, w, z, rfl, (⟨_, h⟩ | ⟨_, _, _, h⟩), _, hz⟩
  · cases eq_of_heq (Sigma.mk.inj h).2; exact hz
  · cases (Sigma.mk.inj h).1

private theorem sg_gLitZero_bv {tm : TheoryModel} {si : SemInst tm} {rv w : Nat}
    {c : BitVec w} (ht : si.terms rv = some ⟨.bv w, c⟩)
    (hg : SemGuardHolds tm si (gLitZero rv)) : c = 0#w := by
  rcases hg with ⟨dv, w', z, htr, hlit, hpred⟩
  rw [ht] at htr; injection htr with hdv; subst hdv
  rcases hlit with ⟨_, hEq⟩ | ⟨_, _, _, hEq⟩
  · cases (Sigma.mk.inj hEq).1
  · have hwEq : w = w' := by cases (Sigma.mk.inj hEq).1; rfl
    subst hwEq
    have hcEq : c = BitVec.ofNat w z.toNat := dynVal_bv_inj hEq
    simp only [evalLitPred, beq_iff_eq] at hpred
    subst hpred; simpa using hcEq

private theorem sg_gLitOne_bv {tm : TheoryModel} {si : SemInst tm} {rv w : Nat}
    {c : BitVec w} (ht : si.terms rv = some ⟨.bv w, c⟩)
    (hg : SemGuardHolds tm si (gLitOne rv)) : c = BitVec.ofNat w 1 := by
  rcases hg with ⟨dv, w', z, htr, hlit, hpred⟩
  rw [ht] at htr; injection htr with hdv; subst hdv
  rcases hlit with ⟨_, hEq⟩ | ⟨_, _, _, hEq⟩
  · cases (Sigma.mk.inj hEq).1
  · have hwEq : w = w' := by cases (Sigma.mk.inj hEq).1; rfl
    subst hwEq
    have hcEq : c = BitVec.ofNat w z.toNat := dynVal_bv_inj hEq
    simp only [evalLitPred, Bool.and_eq_true, beq_iff_eq] at hpred
    rw [hpred.1] at hcEq; exact hcEq

private theorem sg_gLitOdd_bv {tm : TheoryModel} {si : SemInst tm} {rv w : Nat}
    {c : BitVec w} (ht : si.terms rv = some ⟨.bv w, c⟩)
    (hg : SemGuardHolds tm si (gLitOdd rv)) : c.toNat % 2 = 1 := by
  rcases hg with ⟨dv, w', z, htr, hlit, hpred⟩
  rw [ht] at htr; injection htr with hdv; subst hdv
  rcases hlit with ⟨_, hEq⟩ | ⟨_, hz0, hzLt, hEq⟩
  · cases (Sigma.mk.inj hEq).1
  · have hwEq : w = w' := by cases (Sigma.mk.inj hEq).1; rfl
    subst hwEq
    have hcEq : c = BitVec.ofNat w z.toNat := dynVal_bv_inj hEq
    simp only [evalLitPred, beq_iff_eq] at hpred
    have hpowCast : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
    have hznLt : z.toNat < 2 ^ w := by rw [hpowCast] at hzLt; omega
    rw [hcEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hznLt]; omega

/-! ### BitVec Modular Ring (`Z/2^w Z`) & Odd-Unit Cancellation Lemmas -/

private theorem bv_add_comm {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvadd a b = Ops.Bv.bvadd b a := by
  apply BitVec.eq_of_toNat_eq; simp only [Ops.Bv.bvadd, BitVec.toNat_add, Nat.add_comm]

private theorem bv_add_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvadd (Ops.Bv.bvadd a b) c = Ops.Bv.bvadd a (Ops.Bv.bvadd b c) :=
  bvadd_assoc a b c

private theorem bv_add_left_comm {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvadd a (Ops.Bv.bvadd b c) = Ops.Bv.bvadd b (Ops.Bv.bvadd a c) := by
  rw [← bv_add_assoc, bv_add_comm a b, bv_add_assoc]

private theorem bv_add_neg_self {w : Nat} (a : BitVec w) :
    Ops.Bv.bvadd a (Ops.Bv.bvneg a) = 0#w := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  simp only [Ops.Bv.bvadd, Ops.Bv.bvneg, BitVec.toNat_add, BitVec.toNat_neg,
    BitVec.toNat_ofNat, Nat.zero_mod]
  by_cases h0 : a.toNat = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (a := 2 ^ w - a.toNat) (by omega),
        show a.toNat + (2 ^ w - a.toNat) = 2 ^ w from by omega, Nat.mod_self]

private theorem bv_neg_add_self {w : Nat} (a : BitVec w) :
    Ops.Bv.bvadd (Ops.Bv.bvneg a) a = 0#w := by rw [bv_add_comm, bv_add_neg_self]

private theorem bv_sub_elim {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvsub a b = Ops.Bv.bvadd a (Ops.Bv.bvneg b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Ops.Bv.bvsub, Ops.Bv.bvadd, Ops.Bv.bvneg, BitVec.toNat_sub,
    BitVec.toNat_add, BitVec.toNat_neg]
  rw [Nat.add_mod a.toNat, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]

private theorem bv_neg_neg {w : Nat} (a : BitVec w) :
    Ops.Bv.bvneg (Ops.Bv.bvneg a) = a := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  simp only [Ops.Bv.bvneg, BitVec.toNat_neg]
  by_cases h0 : a.toNat = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (a := 2 ^ w - a.toNat) (by omega),
        show 2 ^ w - (2 ^ w - a.toNat) = a.toNat from by omega, Nat.mod_eq_of_lt ha]

private theorem bv_neg_eq_allOnes_mul {w : Nat} (x : BitVec w) :
    Ops.Bv.bvneg x = Ops.Bv.bvmul (BitVec.allOnes w) x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [Ops.Bv.bvneg, Ops.Bv.bvmul, BitVec.toNat_neg, BitVec.toNat_mul,
    BitVec.toNat_allOnes]
  by_cases h0 : x.toNat = 0
  · simp [h0]
  · have hEq : (2 ^ w - 1) * x.toNat = (2 ^ w - x.toNat) + 2 ^ w * (x.toNat - 1) := by
      have h1 : 1 ≤ x.toNat := by omega
      calc (2 ^ w - 1) * x.toNat
          = 2 ^ w * x.toNat - x.toNat := by rw [Nat.sub_mul, Nat.one_mul]
        _ = 2 ^ w * ((x.toNat - 1) + 1) - x.toNat := by rw [Nat.sub_add_cancel h1]
        _ = 2 ^ w * (x.toNat - 1) + 2 ^ w - x.toNat := by rw [Nat.mul_add, Nat.mul_one]
        _ = (2 ^ w - x.toNat) + 2 ^ w * (x.toNat - 1) := by omega
    rw [hEq, Nat.add_mul_mod_self_left]

private theorem bv_mul_comm {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvmul a b = Ops.Bv.bvmul b a := by
  apply BitVec.eq_of_toNat_eq; simp only [Ops.Bv.bvmul, BitVec.toNat_mul, Nat.mul_comm]

private theorem bv_mul_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvmul (Ops.Bv.bvmul a b) c = Ops.Bv.bvmul a (Ops.Bv.bvmul b c) :=
  bvmul_assoc a b c

private theorem bv_mul_left_comm {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvmul a (Ops.Bv.bvmul b c) = Ops.Bv.bvmul b (Ops.Bv.bvmul a c) := by
  rw [← bv_mul_assoc, bv_mul_comm a b, bv_mul_assoc]

private theorem bv_mul_zero_right {w : Nat} (a : BitVec w) :
    Ops.Bv.bvmul a 0#w = 0#w := by
  apply BitVec.eq_of_toNat_eq; simp [Ops.Bv.bvmul]

private theorem bv_mul_zero_left {w : Nat} (a : BitVec w) :
    Ops.Bv.bvmul 0#w a = 0#w := by rw [bv_mul_comm, bv_mul_zero_right]

private theorem bv_left_distrib {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvmul a (Ops.Bv.bvadd b c) =
      Ops.Bv.bvadd (Ops.Bv.bvmul a b) (Ops.Bv.bvmul a c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Ops.Bv.bvmul, Ops.Bv.bvadd, BitVec.toNat_mul, BitVec.toNat_add]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod (a.toNat * b.toNat)]

private theorem bv_right_distrib {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvmul (Ops.Bv.bvadd a b) c =
      Ops.Bv.bvadd (Ops.Bv.bvmul a c) (Ops.Bv.bvmul b c) := by
  rw [bv_mul_comm, bv_left_distrib, bv_mul_comm c a, bv_mul_comm c b]

private theorem bv_neg_add {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvneg (Ops.Bv.bvadd a b) =
      Ops.Bv.bvadd (Ops.Bv.bvneg a) (Ops.Bv.bvneg b) := by
  rw [bv_neg_eq_allOnes_mul, bv_left_distrib, ← bv_neg_eq_allOnes_mul, ← bv_neg_eq_allOnes_mul]

private theorem bv_neg_mul {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvmul (Ops.Bv.bvneg a) b = Ops.Bv.bvneg (Ops.Bv.bvmul a b) := by
  rw [bv_neg_eq_allOnes_mul a, bv_mul_assoc, ← bv_neg_eq_allOnes_mul (Ops.Bv.bvmul a b)]

private theorem bv_mul_neg {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvmul a (Ops.Bv.bvneg b) = Ops.Bv.bvneg (Ops.Bv.bvmul a b) := by
  rw [bv_mul_comm, bv_neg_mul, bv_mul_comm b a]

private theorem nat_odd_mul_mod_two_pow_eq_zero :
    ∀ (w c n : Nat), c % 2 = 1 → (c * n) % (2 ^ w) = 0 → n < 2 ^ w → n = 0
  | 0, _, n, _, _, hlt => by simp only [Nat.pow_zero] at hlt; omega
  | k + 1, c, n, hc, hmod, hlt => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hdvd : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, hpow⟩
    have hmod2 : (c * n) % 2 = 0 := by rw [← Nat.mod_mod_of_dvd (c * n) hdvd, hmod]
    have hn2 : n % 2 = 0 := by rw [Nat.mul_mod, hc] at hmod2; omega
    have hnEq : n = 2 * (n / 2) := by omega
    have hmLt : n / 2 < 2 ^ k := by rw [hpow] at hlt; omega
    have hcm : c * n = 2 * (c * (n / 2)) := by
      calc c * n = c * (2 * (n / 2)) := by rw [← hnEq]
        _ = 2 * (c * (n / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm c 2, Nat.mul_assoc]
    have hmodK : (c * (n / 2)) % (2 ^ k) = 0 := by
      rw [hcm, hpow, Nat.mul_mod_mul_left] at hmod; omega
    have hm0 := nat_odd_mul_mod_two_pow_eq_zero k c (n / 2) hc hmodK hmLt
    omega

private theorem bv_odd_mul_eq_zero {w : Nat} {c d : BitVec w}
    (hc : c.toNat % 2 = 1) (hmul : Ops.Bv.bvmul c d = 0#w) : d = 0#w := by
  apply BitVec.eq_of_toNat_eq
  have hmod : (c.toNat * d.toNat) % (2 ^ w) = 0 := by
    have h := congrArg BitVec.toNat hmul
    simpa [Ops.Bv.bvmul, BitVec.toNat_mul] using h
  simpa using nat_odd_mul_mod_two_pow_eq_zero w c.toNat d.toNat hc hmod d.isLt

private theorem bv_sub_eq_zero_iff {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvsub a b = 0#w ↔ a = b := by
  constructor
  · intro h
    have h1 : Ops.Bv.bvadd (Ops.Bv.bvsub a b) b = Ops.Bv.bvadd 0#w b :=
      congrArg (fun t => Ops.Bv.bvadd t b) h
    rw [bv_sub_elim, bv_add_assoc, bv_neg_add_self, bvadd_zero_right, bvadd_zero_left] at h1
    exact h1
  · intro h; subst h; rw [bv_sub_elim, bv_add_neg_self]

private theorem bv_poly_norm_eq_iff {w : Nat} {cx cy x1 x2 y1 y2 : BitVec w}
    (hcx : cx.toNat % 2 = 1) (hcy : cy.toNat % 2 = 1)
    (hprem : Ops.Bv.bvmul cx (Ops.Bv.bvsub x1 x2) =
             Ops.Bv.bvmul cy (Ops.Bv.bvsub y1 y2)) :
    (x1 = x2) ↔ (y1 = y2) := by
  constructor
  · intro hx
    rw [(bv_sub_eq_zero_iff x1 x2).mpr hx, bv_mul_zero_right] at hprem
    exact (bv_sub_eq_zero_iff y1 y2).mp (bv_odd_mul_eq_zero hcy hprem.symm)
  · intro hy
    rw [(bv_sub_eq_zero_iff y1 y2).mpr hy, bv_mul_zero_right] at hprem
    exact (bv_sub_eq_zero_iff x1 x2).mp (bv_odd_mul_eq_zero hcx hprem)

/-! ### `Int` & `RealField` Relational Scaling Lemmas (`arith_poly_norm_rel`) -/

private theorem int_mul_eq_zero_right {c d : Int} (hc : c ≠ 0) (h : c * d = 0) : d = 0 := by
  rcases Int.mul_eq_zero.mp h with h0 | hd
  · exact absurd h0 hc
  · exact hd

private theorem int_poly_norm_rel_eq {cx cy x1 x2 y1 y2 : Int}
    (hcx : cx ≠ 0) (hcy : cy ≠ 0) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 = x2) ↔ (y1 = y2) := by
  constructor
  · intro hx
    have h0 : cy * (y1 - y2) = 0 := by rw [← hp, show x1 - x2 = 0 from by omega, Int.mul_zero]
    have hd := int_mul_eq_zero_right hcy h0; omega
  · intro hy
    have h0 : cx * (x1 - x2) = 0 := by rw [hp, show y1 - y2 = 0 from by omega, Int.mul_zero]
    have hd := int_mul_eq_zero_right hcx h0; omega

private theorem int_mul_pos_imp_pos {c d : Int} (hc : 0 < c) (h : 0 < c * d) : 0 < d := by
  by_cases hd : 0 < d
  · exact hd
  · have hle : c * d ≤ c * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_zero] at hle; omega

private theorem int_swap_sub_eq {cx cy x1 x2 y1 y2 : Int}
    (hp : cx * (x1 - x2) = cy * (y1 - y2)) : cx * (x2 - x1) = cy * (y2 - y1) := by
  calc cx * (x2 - x1) = -(cx * (x1 - x2)) := by rw [← Int.mul_neg]; congr 1; omega
    _ = -(cy * (y1 - y2)) := by rw [hp]
    _ = cy * (y2 - y1) := by rw [← Int.mul_neg]; congr 1; omega

private theorem int_poly_norm_rel_lt_pos {cx cy x1 x2 y1 y2 : Int}
    (hcx : 0 < cx) (hcy : 0 < cy) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 < x2) ↔ (y1 < y2) := by
  have hp' := int_swap_sub_eq hp
  constructor
  · intro hx
    have hd := int_mul_pos_imp_pos hcy (by rw [← hp']; exact Int.mul_pos hcx (by omega))
    omega
  · intro hy
    have hd := int_mul_pos_imp_pos hcx (by rw [hp']; exact Int.mul_pos hcy (by omega))
    omega

private theorem int_poly_norm_rel_lt_neg {cx cy x1 x2 y1 y2 : Int}
    (hcx : cx < 0) (hcy : cy < 0) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 < x2) ↔ (y1 < y2) := by
  have hp' : (-cx) * (x1 - x2) = (-cy) * (y1 - y2) := by rw [Int.neg_mul, Int.neg_mul, hp]
  exact int_poly_norm_rel_lt_pos (by omega) (by omega) hp'

private theorem int_poly_norm_rel_le_pos {cx cy x1 x2 y1 y2 : Int}
    (hcx : 0 < cx) (hcy : 0 < cy) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 ≤ x2) ↔ (y1 ≤ y2) := by
  have hlt := int_poly_norm_rel_lt_pos hcx hcy (int_swap_sub_eq hp); omega

private theorem int_poly_norm_rel_le_neg {cx cy x1 x2 y1 y2 : Int}
    (hcx : cx < 0) (hcy : cy < 0) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 ≤ x2) ↔ (y1 ≤ y2) := by
  have hlt := int_poly_norm_rel_lt_neg hcx hcy (int_swap_sub_eq hp); omega

private theorem real_mul_eq_zero_right {R : Type} [RealField R] {c d : R}
    (hc : c ≠ 0) (h : c * d = 0) : d = 0 := by
  open Lean.Grind in
  calc d = 1 * d := (Semiring.one_mul d).symm
    _ = (c⁻¹ * c) * d := by rw [CommRing.mul_comm c⁻¹ c, Field.mul_inv_cancel hc]
    _ = c⁻¹ * (c * d) := Semiring.mul_assoc c⁻¹ c d
    _ = c⁻¹ * 0 := by rw [h]
    _ = 0 := Semiring.mul_zero c⁻¹

private theorem real_sub_eq_zero_imp_eq {R : Type} [RealField R] {a b : R}
    (h : a - b = 0) : a = b := by
  open Lean.Grind in
  calc a = (a - b) + b := by
        rw [AddCommGroup.sub_eq_add_neg, AddCommMonoid.add_assoc,
            AddCommGroup.neg_add_cancel, AddCommMonoid.add_zero]
    _ = 0 + b := by rw [h]
    _ = b := AddCommMonoid.zero_add b

private theorem real_poly_norm_rel_eq {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hcx : cx ≠ 0) (hcy : cy ≠ 0) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 = x2) ↔ (y1 = y2) := by
  open Lean.Grind in
  constructor
  · intro hx; subst hx
    have h0 : cy * (y1 - y2) = 0 := by rw [← hp, AddCommGroup.sub_self, Semiring.mul_zero]
    exact real_sub_eq_zero_imp_eq (real_mul_eq_zero_right hcy h0)
  · intro hy; subst hy
    have h0 : cx * (x1 - x2) = 0 := by rw [hp, AddCommGroup.sub_self, Semiring.mul_zero]
    exact real_sub_eq_zero_imp_eq (real_mul_eq_zero_right hcx h0)

private theorem real_mul_pos_imp_pos {R : Type} [RealField R] {c d : R}
    (hc : (0 : R) < c) (h : (0 : R) < c * d) : (0 : R) < d := by
  open Lean.Grind in
  cases Std.le_total (a := d) (b := (0 : R)) with
  | inl hd0 =>
    have hle := OrderedRing.mul_le_mul_of_nonneg_left hd0 (Preorder.le_of_lt hc)
    rw [Semiring.mul_zero] at hle
    exact False.elim ((Preorder.lt_irrefl (0 : R)) (Preorder.lt_of_lt_of_le h hle))
  | inr h0d =>
    by_cases heq : d = 0
    · subst heq; rw [Semiring.mul_zero] at h
      exact False.elim ((Preorder.lt_irrefl (0 : R)) h)
    · exact (Std.LawfulOrderLT.lt_iff _ _).mpr ⟨h0d, fun h' => heq (Std.le_antisymm h' h0d)⟩

private theorem real_neg_sub {R : Type} [RealField R] (a b : R) : -(a - b) = b - a := by
  open Lean.Grind in
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg,
      AddCommMonoid.add_comm, ← AddCommGroup.sub_eq_add_neg]

private theorem real_swap_sub_eq {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hp : cx * (x1 - x2) = cy * (y1 - y2)) : cx * (x2 - x1) = cy * (y2 - y1) := by
  rw [← real_neg_sub x1 x2, ← real_neg_sub y1 y2,
      Lean.Grind.Ring.mul_neg, Lean.Grind.Ring.mul_neg, hp]

private theorem real_poly_norm_rel_lt_pos {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hcx : (0 : R) < cx) (hcy : (0 : R) < cy) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 < x2) ↔ (y1 < y2) := by
  open Lean.Grind in
  have hp' := real_swap_sub_eq hp
  constructor
  · intro hx
    have hpos : (0 : R) < cy * (y2 - y1) := by
      rw [← hp', ← Semiring.mul_zero cx]
      exact OrderedRing.mul_lt_mul_of_pos_left (OrderedAdd.sub_pos_iff.mpr hx) hcx
    exact OrderedAdd.sub_pos_iff.mp (real_mul_pos_imp_pos hcy hpos)
  · intro hy
    have hpos : (0 : R) < cx * (x2 - x1) := by
      rw [hp', ← Semiring.mul_zero cy]
      exact OrderedRing.mul_lt_mul_of_pos_left (OrderedAdd.sub_pos_iff.mpr hy) hcy
    exact OrderedAdd.sub_pos_iff.mp (real_mul_pos_imp_pos hcx hpos)

private theorem real_poly_norm_rel_lt_neg {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hcx : cx < (0 : R)) (hcy : cy < (0 : R)) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 < x2) ↔ (y1 < y2) := by
  open Lean.Grind in
  have hcx' : (0 : R) < -cx := by
    have h := OrderedAdd.add_lt_left hcx (-cx)
    rw [AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add] at h; exact h
  have hcy' : (0 : R) < -cy := by
    have h := OrderedAdd.add_lt_left hcy (-cy)
    rw [AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add] at h; exact h
  have hp' : (-cx) * (x1 - x2) = (-cy) * (y1 - y2) := by rw [Ring.neg_mul, Ring.neg_mul, hp]
  exact real_poly_norm_rel_lt_pos hcx' hcy' hp'

private theorem real_le_iff_not_lt {R : Type} [RealField R] (a b : R) : a ≤ b ↔ ¬ (b < a) :=
  ⟨fun hle hlt => (Lean.Grind.Preorder.lt_irrefl a) (Lean.Grind.Preorder.lt_of_le_of_lt hle hlt),
   Lean.Grind.LinearOrder.le_of_not_lt⟩

private theorem real_poly_norm_rel_le_pos {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hcx : (0 : R) < cx) (hcy : (0 : R) < cy) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 ≤ x2) ↔ (y1 ≤ y2) := by
  rw [real_le_iff_not_lt, real_le_iff_not_lt,
      real_poly_norm_rel_lt_pos hcx hcy (real_swap_sub_eq hp)]

private theorem real_poly_norm_rel_le_neg {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hcx : cx < (0 : R)) (hcy : cy < (0 : R)) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 ≤ x2) ↔ (y1 ≤ y2) := by
  rw [real_le_iff_not_lt, real_le_iff_not_lt,
      real_poly_norm_rel_lt_neg hcx hcy (real_swap_sub_eq hp)]

/-! ### Per-Rule ROM Bounds Checker & Local Proof Macros -/

private def ruleCodeBounded (r : Rule) : Bool :=
  let len := (encodeInstrsWords (compileRuleInstrs r)).length
  len < 400 && r.nPrem < 256 && r.nList < 256

private theorem buildRomSections_of_all_bounded :
    ∀ (rules : List Rule) (curOff : Nat),
      rules.all ruleCodeBounded = true →
      curOff + 400 * rules.length < 4294967296 →
      ∃ idxWords codeWords,
        buildRomSections curOff rules = some (idxWords, codeWords) ∧
        codeWords.length ≤ 400 * rules.length
  | [], _, _, _ => ⟨[], [], rfl, by simp⟩
  | r :: rs, curOff, hall, hbound => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases hall with ⟨hr, hrs⟩
    simp only [ruleCodeBounded, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨⟨hlen400, hnp⟩, hnl⟩
    simp only [List.length_cons] at hbound
    have hcur : curOff < 4294967296 := by omega
    have hlen64k : (encodeInstrsWords (compileRuleInstrs r)).length < 65536 := by omega
    have hnext : (curOff + (encodeInstrsWords (compileRuleInstrs r)).length) +
        400 * rs.length < 4294967296 := by omega
    rcases buildRomSections_of_all_bounded rs
        (curOff + (encodeInstrsWords (compileRuleInstrs r)).length) hrs hnext with
      ⟨idxTail, codeTail, htail, hclen⟩
    have hcond : (decide (curOff < 4294967296) &&
        decide ((encodeInstrsWords (compileRuleInstrs r)).length < 65536) &&
        decide (r.nPrem < 256) && decide (r.nList < 256)) = true := by
      simp [hcur, hlen64k, hnp, hnl]
    refine ⟨romIndexEntryToWords
        { off := UInt32.ofNat curOff
          len := UInt16.ofNat (encodeInstrsWords (compileRuleInstrs r)).length
          nPrem := UInt8.ofNat r.nPrem
          nList := UInt8.ofNat r.nList } ++ idxTail,
      encodeInstrsWords (compileRuleInstrs r) ++ codeTail, ?_, ?_⟩
    · unfold buildRomSections; simp only [hcond, ↓reduceIte, htail]
    · rw [List.length_append]; simp only [List.length_cons]; omega

private theorem encodeRom_isSome_of_bounded {rules : List Rule}
    (hlen : rules.length < 1000)
    (hall : rules.all ruleCodeBounded = true) :
    (encodeRom rules).isSome = true := by
  have hlen32 : rules.length < 4294967296 := by omega
  have hbound : 0 + 400 * rules.length < 4294967296 := by omega
  rcases buildRomSections_of_all_bounded rules 0 hall hbound with
    ⟨idxWords, codeWords, hsec, hclen⟩
  have hclen32 : codeWords.length < 4294967296 := by omega
  unfold encodeRom; simp [hlen32, hsec, hclen32]

local macro "eval_pat_simp" : tactic =>
  `(tactic| (
    try dsimp only [mkRule, mkRewriteRule] at *
    simp only [
      pNot, pImp, pAnd2, pOr2, pEq, pIte, pguard, withBvWidth,
      pIntNeg, pIntAdd2, pIntSub, pIntMul2, pIntLe, pIntLt, pIntGe, pIntGt,
      pBvNeg, pBvAdd2, pBvSub, pBvMul2, pvar, pnum, pbvlit,
      eval_var, eval_num, eval_bvlit, eval_withGuard,
      eval_pTrue, eval_pFalse, eval_numx0, eval_numx1,
      eval_papp1, eval_papp2, isRarePureOp, ↓reduceIte,
      optApp1_some, optApp1_none, optApp2_some, optApp2_none1, optApp2_none2,
      asIntDyn?_none, asIntDyn?_int, evalPatPureOp?, evalTheoryOp?,
      castDynList?, castDynVal?_same, castDynVal?_diff, castDynVal?,
      ↓reduceDIte, foldLeft1, Bind.bind, Option.bind,
      Ops.Core.smtNot, Ops.Core.smtAnd, Ops.Core.smtOr,
      Ops.Ints.intNeg, Ops.Ints.intAdd, Ops.Ints.intSub, Ops.Ints.intMul,
      Ops.Ints.intLe, Ops.Ints.intLt, Ops.Ints.intGe, Ops.Ints.intGt,
      Ops.Reals.realNeg, Ops.Reals.realAdd, Ops.Reals.realSub, Ops.Reals.realMul,
      Ops.Reals.realLe, Ops.Reals.realLt, Ops.Reals.realGe, Ops.Reals.realGt,
      Ops.Reals.toReal, RealField.ofInt_zero, RealField.ofInt_one,
      Option.some.injEq, dynHolds
    ] at *
    try dsimp only [Value] at *))

local macro "eval_pat_tree" : tactic =>
  `(tactic| (
    try dsimp only [mkRule, mkRewriteRule] at *
    try simp only [
      pNot, pImp, pAnd2, pOr2, pEq, pIte, pguard, withBvWidth,
      pIntNeg, pIntAdd2, pIntSub, pIntMul2, pIntLe, pIntLt, pIntGe, pIntGt,
      pBvNeg, pBvAdd2, pBvSub, pBvMul2, pvar, pnum, pbvlit,
      eval_var, eval_num, eval_bvlit, eval_withGuard,
      eval_pTrue, eval_pFalse, eval_numx0, eval_numx1,
      eval_papp1, eval_papp2, isRarePureOp, ↓reduceIte
    ] at *))

local macro "bind_opt" si:ident idx:num s:ident x:ident hEval:ident : tactic =>
  `(tactic| (
    eval_pat_tree
    generalize _hReg : SemInst.terms $si $idx = _rv at *
    rcases _rv with _ | ⟨$s, $x⟩
    focus (
      exfalso
      simp only [optApp1_some, optApp1_none, optApp2_some, optApp2_none1, optApp2_none2,
        asIntDyn?_none] at $hEval:ident
      cases $hEval:ident)))

local macro "req_sort_of" s:ident "(" targetSort:term ")" x:ident hEval:ident : tactic =>
  `(tactic| (
    by_cases _hs : $s = $targetSort
    rotate_left
    focus (
      exfalso
      have _hcd : castDynVal? (R := _) (U := _) (D := _) $targetSort ⟨$s, $x⟩ = none :=
        castDynVal?_diff _hs $x
      have _hsSymm : ¬ ($targetSort = $s) := fun _h => _hs _h.symm
      try have _hnum : asIntDyn? (some ⟨$s, $x⟩) = none := asIntDyn?_ne_int _hs $x
      simp only [optApp1_some, optApp1_none, optApp2_some, optApp2_none1, optApp2_none2,
        asIntDyn?_none, asIntDyn?_int, evalPatPureOp?, evalTheoryOp?,
        castDynList?, castDynVal?_same, castDynVal?, _hcd, _hs, _hsSymm, ↓reduceDIte,
        foldLeft1, Bind.bind, Option.bind] at $hEval:ident
      try simp only [_hnum, optApp1_none, optApp2_none1, optApp2_none2] at $hEval:ident
      cases $hEval:ident)
    subst _hs
    try dsimp only [Value] at $x:ident))

local macro "req_bv_first" s:ident w:ident x:ident hEval:ident : tactic =>
  `(tactic| (
    rcases ($s : SmtSort) with _ | _ | _ | $w | _ | _ | _ | _ | _ | _ <;>
      try (
        exfalso
        simp only [optApp1_some, optApp1_none, optApp2_some, optApp2_none1, optApp2_none2,
          evalPatPureOp?, evalTheoryOp?, Bind.bind, Option.bind] at $hEval:ident
        cases $hEval:ident
        done)
    try dsimp only [Value] at $x:ident))

local macro "req_bv" s:ident w:ident x:ident hEval:ident : tactic =>
  `(tactic| (
    rcases ($s : SmtSort) with _ | _ | _ | _w1 | _ | _ | _ | _ | _ | _ <;>
      try (
        exfalso
        simp only [optApp1_some, optApp1_none, optApp2_some, optApp2_none1, optApp2_none2,
          evalPatPureOp?, evalTheoryOp?, castDynList?, castDynVal?, reduceCtorEq, ↓reduceDIte,
          Bind.bind, Option.bind] at $hEval:ident
        try cases $hEval:ident
        done)
    by_cases _hw1 : _w1 = $w
    rotate_left
    focus (
      exfalso
      have _hne : SmtSort.bv $w ≠ SmtSort.bv _w1 := fun h => _hw1 (SmtSort.bv.inj h).symm
      have _hneS : SmtSort.bv _w1 ≠ SmtSort.bv $w := fun h => _hw1 (SmtSort.bv.inj h)
      simp only [optApp1_some, optApp1_none, optApp2_some, optApp2_none1, optApp2_none2,
        evalPatPureOp?, evalTheoryOp?, castDynList?, castDynVal?_same, castDynVal?,
        _hne, _hneS, reduceCtorEq, ↓reduceDIte, Bind.bind, Option.bind] at $hEval:ident
      try cases $hEval:ident)
    subst _w1
    try dsimp only [Value] at $x:ident))

local macro "req_bv_head_eq" s:ident w:ident x:ident hE:ident : tactic =>
  `(tactic| req_bv $s $w $x $hE)

local macro "req_int" s:ident x:ident hE:ident : tactic =>
  `(tactic| req_sort_of $s (SmtSort.int) $x $hE)
local macro "req_real" s:ident x:ident hE:ident : tactic =>
  `(tactic| req_sort_of $s (SmtSort.real) $x $hE)

local macro "bind_int1" si:ident i0:num x0:ident hE:ident : tactic =>
  `(tactic| (bind_opt $si $i0 _s0 $x0 $hE; req_int _s0 $x0 $hE))
local macro "bind_int2" si:ident i0:num x0:ident i1:num x1:ident hE:ident : tactic =>
  `(tactic| (
    bind_opt $si $i0 _s0 $x0 $hE; bind_opt $si $i1 _s1 $x1 $hE
    req_int _s0 $x0 $hE; req_int _s1 $x1 $hE))
local macro "bind_int3" si:ident i0:num x0:ident i1:num x1:ident i2:num x2:ident hE:ident :
    tactic =>
  `(tactic| (
    bind_opt $si $i0 _s0 $x0 $hE; bind_opt $si $i1 _s1 $x1 $hE; bind_opt $si $i2 _s2 $x2 $hE
    req_int _s0 $x0 $hE; req_int _s1 $x1 $hE; req_int _s2 $x2 $hE))

local macro "bind_real1" si:ident i0:num x0:ident hE:ident : tactic =>
  `(tactic| (bind_opt $si $i0 _s0 $x0 $hE; req_real _s0 $x0 $hE))
local macro "bind_real2" si:ident i0:num x0:ident i1:num x1:ident hE:ident : tactic =>
  `(tactic| (
    bind_opt $si $i0 _s0 $x0 $hE; bind_opt $si $i1 _s1 $x1 $hE
    req_real _s0 $x0 $hE; req_real _s1 $x1 $hE))
local macro "bind_real3" si:ident i0:num x0:ident i1:num x1:ident i2:num x2:ident hE:ident :
    tactic =>
  `(tactic| (
    bind_opt $si $i0 _s0 $x0 $hE; bind_opt $si $i1 _s1 $x1 $hE; bind_opt $si $i2 _s2 $x2 $hE
    req_real _s0 $x0 $hE; req_real _s1 $x1 $hE; req_real _s2 $x2 $hE))

local macro "prep_int1" i0:num x0:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int1 si $i0 $x0 eL; eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_int2" i0:num x0:ident i1:num x1:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int2 si $i0 $x0 $i1 $x1 eL; eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_int3L" i0:num x0:ident i1:num x1:ident i2:num x2:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int3 si $i0 $x0 $i1 $x1 $i2 $x2 eL; eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_int3R" i0:num x0:ident i1:num x1:ident i2:num x2:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_int3 si $i0 $x0 $i1 $x1 $i2 $x2 eR; eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_real1" i0:num x0:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real1 si $i0 $x0 eL; eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_real2" i0:num x0:ident i1:num x1:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real2 si $i0 $x0 $i1 $x1 eL; eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_real3L" i0:num x0:ident i1:num x1:ident i2:num x2:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real3 si $i0 $x0 $i1 $x1 $i2 $x2 eL; eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_real3R" i0:num x0:ident i1:num x1:ident i2:num x2:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_real3 si $i0 $x0 $i1 $x1 $i2 $x2 eR; eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_bv1" w:ident i0:num x0:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si $i0 _s0 $x0 eL; req_bv_first _s0 $w $x0 eL
    eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_bv2" w:ident i0:num x0:ident i1:num x1:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si $i0 _s0 $x0 eL; bind_opt si $i1 _s1 $x1 eL
    req_bv_first _s0 $w $x0 eL; req_bv _s1 $w $x1 eL
    eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_bv3L" w:ident i0:num x0:ident i1:num x1:ident i2:num x2:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si $i0 _s0 $x0 eL; bind_opt si $i1 _s1 $x1 eL; bind_opt si $i2 _s2 $x2 eL
    req_bv_first _s0 $w $x0 eL; req_bv _s1 $w $x1 eL; req_bv _s2 $w $x2 eL
    eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_bv3R" w:ident i0:num x0:ident i1:num x1:ident i2:num x2:ident : tactic =>
  `(tactic| (
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si $i0 _s0 $x0 eR; bind_opt si $i1 _s1 $x1 eR; bind_opt si $i2 _s2 $x2 eR
    req_bv_first _s0 $w $x0 eR; req_bv _s1 $w $x1 eR; req_bv _s2 $w $x2 eR
    eval_pat_simp; rw [← eL, ← eR]))

local macro "prep_int_poly_eq" tm:ident si:ident cx:ident cy:ident
    hg4:ident hg5:ident hvp:ident : tactic =>
  `(tactic| (
    intro $tm $si hg hp vL vR hL hR _
    have $hg4 : SemGuardHolds $tm $si _ := hg _ (List.mem_cons_self ..)
    have $hg5 : SemGuardHolds $tm $si _ :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases hp _ (List.mem_cons_self ..) with ⟨_vp, _hvpD, $hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) _hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt $si 4 _s4 $cx eP; bind_opt $si 5 _s5 $cy eP
    bind_opt $si 0 _s0 _x1 eP; bind_opt $si 1 _s1 _x2 eP
    bind_opt $si 2 _s2 _y1 eP; bind_opt $si 3 _s3 _y2 eP
    req_int _s4 $cx eP; req_int _s0 _x1 eP; req_int _s1 _x2 eP
    req_int _s5 $cy eP; req_int _s2 _y1 eP; req_int _s3 _y2 eP
    eval_pat_simp; rw [← eP] at $hvp:ident; rw [← eL, ← eR]))

local macro "prep_int_poly_ord" tm:ident si:ident cx:ident cy:ident
    hg4:ident hg5:ident hvp:ident : tactic =>
  `(tactic| (
    intro $tm $si hg hp vL vR hL hR _
    have $hg4 : SemGuardHolds $tm $si _ := hg _ (List.mem_cons_self ..)
    have $hg5 : SemGuardHolds $tm $si _ :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases hp _ (List.mem_cons_self ..) with ⟨_vp, _hvpD, $hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) _hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt $si 4 _s4 $cx eP; bind_opt $si 5 _s5 $cy eP
    bind_opt $si 0 _s0 _x1 eL; bind_opt $si 1 _s1 _x2 eL
    bind_opt $si 2 _s2 _y1 eR; bind_opt $si 3 _s3 _y2 eR
    req_int _s0 _x1 eL; req_int _s1 _x2 eL; req_int _s2 _y1 eR; req_int _s3 _y2 eR
    req_int _s4 $cx eP; req_int _s5 $cy eP
    eval_pat_simp; rw [← eP] at $hvp:ident; rw [← eL, ← eR]))

local macro "prep_real_poly_ord" tm:ident si:ident cx:ident cy:ident
    hvp0:ident hvp1:ident hvp2:ident : tactic =>
  `(tactic| (
    intro $tm $si _ hp vL vR hL hR _
    letI : RealField ($tm).R := ($tm).realField
    rcases hp _ (List.mem_cons_self ..) with ⟨_vp0, _hvp0D, $hvp0⟩
    rcases hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨_vp1, _hvp1D, $hvp1⟩
    rcases hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) with
      ⟨_vp2, _hvp2D, $hvp2⟩
    have eP0 := patDenotes_imp_evalSimplePat? (by decide) _hvp0D
    have eP1 := patDenotes_imp_evalSimplePat? (by decide) _hvp1D
    have eP2 := patDenotes_imp_evalSimplePat? (by decide) _hvp2D
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt $si 0 _s0 _x1 eL; bind_opt $si 1 _s1 _x2 eL
    bind_opt $si 2 _s2 _y1 eR; bind_opt $si 3 _s3 _y2 eR
    bind_opt $si 4 _s4 $cx eP1; bind_opt $si 5 _s5 $cy eP2
    req_real _s0 _x1 eL; req_real _s1 _x2 eL
    req_real _s2 _y1 eR; req_real _s3 _y2 eR
    req_real _s4 $cx eP1; req_real _s5 $cy eP2
    eval_pat_simp
    rw [← eP0] at $hvp0:ident; rw [← eP1] at $hvp1:ident; rw [← eP2] at $hvp2:ident
    rw [← eL, ← eR]))

/-! ## 3. Verified Ring Axioms & Relational Scaling Rules (`111` Rules) -/

@[expose] public section

/-! ### 3.1 Integer Commutative Ring Axioms (`34` Rules for `arith_poly_norm`) -/

rare_rewrite ruleRingIntAddComm :
  pIntAdd2 (pvar 0) (pvar 1) ↦ pIntAdd2 (pvar 1) (pvar 0)
  by prep_int2 0 a 1 b; apply dyn_int_eq; omega

rare_rewrite ruleRingIntAddAssoc :
  pIntAdd2 (pIntAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pIntAdd2 (pvar 0) (pIntAdd2 (pvar 1) (pvar 2))
  by prep_int3L 0 a 1 b 2 c; apply dyn_int_eq; omega

rare_rewrite ruleRingIntAddLeftComm :
  pIntAdd2 (pvar 0) (pIntAdd2 (pvar 1) (pvar 2)) ↦
    pIntAdd2 (pvar 1) (pIntAdd2 (pvar 0) (pvar 2))
  by prep_int3L 1 b 2 c 0 a; apply dyn_int_eq; omega

rare_rewrite ruleRingIntAddZeroRight :
  pIntAdd2 (pvar 0) (pnumx (eLit 0)) ↦ pvar 0 with [gInt 0]
  by rare_arith

rare_rewrite ruleRingIntAddZeroLeft :
  pIntAdd2 (pnumx (eLit 0)) (pvar 0) ↦ pvar 0 with [gInt 0]
  by rare_arith

rare_rewrite ruleRingIntAddNegSelf :
  pIntAdd2 (pvar 0) (pIntNeg (pvar 0)) ↦ pnumx (eLit 0) with [gInt 0]
  by prep_int1 0 a; apply dyn_int_eq; omega

rare_rewrite ruleRingIntNegAddSelf :
  pIntAdd2 (pIntNeg (pvar 0)) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by prep_int1 0 a; apply dyn_int_eq; omega

rare_rewrite ruleRingIntSubElim :
  pIntSub (pvar 0) (pvar 1) ↦ pIntAdd2 (pvar 0) (pIntNeg (pvar 1))
  by prep_int2 0 a 1 b; apply dyn_int_eq; omega

rare_rewrite ruleRingIntSubSelf :
  pIntSub (pvar 0) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_arith

rare_rewrite ruleRingIntSubZero :
  pIntSub (pvar 0) (pnumx (eLit 0)) ↦ pvar 0 with [gInt 0]
  by rare_arith

rare_rewrite ruleRingIntZeroSub :
  pIntSub (pnumx (eLit 0)) (pvar 0) ↦ pIntNeg (pvar 0)
  by rare_arith

rare_rewrite ruleRingIntNegNeg :
  pIntNeg (pIntNeg (pvar 0)) ↦ pvar 0 with [gInt 0]
  by rare_arith

rare_rewrite ruleRingIntNegZero :
  pIntNeg (pnumx (eLit 0)) ↦ pnumx (eLit 0)
  by rare_arith

rare_rewrite ruleRingIntNegAdd :
  pIntNeg (pIntAdd2 (pvar 0) (pvar 1)) ↦ pIntAdd2 (pIntNeg (pvar 0)) (pIntNeg (pvar 1))
  by prep_int2 0 a 1 b; apply dyn_int_eq; omega

rare_rewrite ruleRingIntNegSub :
  pIntNeg (pIntSub (pvar 0) (pvar 1)) ↦ pIntSub (pvar 1) (pvar 0)
  by prep_int2 0 a 1 b; apply dyn_int_eq; omega

rare_rewrite ruleRingIntNegMulNegOneOp :
  pIntNeg (pvar 0) ↦ pIntMul2 pIntNegOneOp (pvar 0)
  by prep_int1 0 a; apply dyn_int_eq; omega

rare_rewrite ruleRingIntNegMulNegOneLit :
  [pEq (pIntAdd2 (pnum 1) (pnumx (eLit 1))) (pnumx (eLit 0))] ⊢
    pIntNeg (pvar 0) ↦ pIntMul2 (pnum 1) (pvar 0)
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si 0 s0 a eL; bind_opt si 1 s1 m eP
    req_int s0 a eL; req_int s1 m eP
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    have hm : m = -1 := by omega
    subst hm; apply dyn_int_eq; omega

rare_rewrite ruleRingIntMulComm :
  pIntMul2 (pvar 0) (pvar 1) ↦ pIntMul2 (pvar 1) (pvar 0)
  by prep_int2 0 a 1 b; exact dyn_mk_eq (Int.mul_comm a b)

rare_rewrite ruleRingIntMulAssoc :
  pIntMul2 (pIntMul2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pIntMul2 (pvar 0) (pIntMul2 (pvar 1) (pvar 2))
  by prep_int3L 0 a 1 b 2 c; exact dyn_mk_eq (Int.mul_assoc a b c)

rare_rewrite ruleRingIntMulLeftComm :
  pIntMul2 (pvar 0) (pIntMul2 (pvar 1) (pvar 2)) ↦
    pIntMul2 (pvar 1) (pIntMul2 (pvar 0) (pvar 2))
  by prep_int3L 1 b 2 c 0 a; exact dyn_mk_eq (Int.mul_left_comm a b c)

rare_rewrite ruleRingIntMulOneRight :
  pIntMul2 (pvar 0) (pnumx (eLit 1)) ↦ pvar 0 with [gInt 0]
  by rare_arith

rare_rewrite ruleRingIntMulOneLeft :
  pIntMul2 (pnumx (eLit 1)) (pvar 0) ↦ pvar 0 with [gInt 0]
  by rare_arith

rare_rewrite ruleRingIntMulZeroRight :
  pIntMul2 (pvar 0) (pnumx (eLit 0)) ↦ pnumx (eLit 0) with [gInt 0]
  by prep_int1 0 a; exact dyn_mk_eq (Int.mul_zero a)

rare_rewrite ruleRingIntMulZeroLeft :
  pIntMul2 (pnumx (eLit 0)) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by prep_int1 0 a; exact dyn_mk_eq (Int.zero_mul a)

rare_rewrite ruleRingIntNegMul :
  pIntMul2 (pIntNeg (pvar 0)) (pvar 1) ↦ pIntNeg (pIntMul2 (pvar 0) (pvar 1))
  by prep_int2 0 a 1 b; exact dyn_mk_eq (Int.neg_mul a b)

rare_rewrite ruleRingIntMulNeg :
  pIntMul2 (pvar 0) (pIntNeg (pvar 1)) ↦ pIntNeg (pIntMul2 (pvar 0) (pvar 1))
  by prep_int2 1 b 0 a; exact dyn_mk_eq (Int.mul_neg a b)

rare_rewrite ruleRingIntLeftDistrib :
  pIntMul2 (pvar 0) (pIntAdd2 (pvar 1) (pvar 2)) ↦
    pIntAdd2 (pIntMul2 (pvar 0) (pvar 1)) (pIntMul2 (pvar 0) (pvar 2))
  by prep_int3L 1 b 2 c 0 a; exact dyn_mk_eq (Int.mul_add a b c)

rare_rewrite ruleRingIntRightDistrib :
  pIntMul2 (pIntAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pIntAdd2 (pIntMul2 (pvar 0) (pvar 2)) (pIntMul2 (pvar 1) (pvar 2))
  by prep_int3L 0 a 1 b 2 c; exact dyn_mk_eq (Int.add_mul a b c)

rare_rewrite ruleRingIntLeftDistribSub :
  pIntMul2 (pvar 0) (pIntSub (pvar 1) (pvar 2)) ↦
    pIntSub (pIntMul2 (pvar 0) (pvar 1)) (pIntMul2 (pvar 0) (pvar 2))
  by prep_int3L 1 b 2 c 0 a; exact dyn_mk_eq (Int.mul_sub a b c)

rare_rewrite ruleRingIntRightDistribSub :
  pIntMul2 (pIntSub (pvar 0) (pvar 1)) (pvar 2) ↦
    pIntSub (pIntMul2 (pvar 0) (pvar 2)) (pIntMul2 (pvar 1) (pvar 2))
  by prep_int3L 0 a 1 b 2 c; exact dyn_mk_eq (Int.sub_mul a b c)

rare_rewrite ruleRingIntCollectCoeff :
  pIntAdd2 (pIntMul2 (pvar 0) (pvar 2)) (pIntMul2 (pvar 1) (pvar 2)) ↦
    pIntMul2 (pIntAdd2 (pvar 0) (pvar 1)) (pvar 2)
  by prep_int3R 0 a 1 b 2 m; exact dyn_mk_eq (Int.add_mul a b m).symm

rare_rewrite ruleRingIntCollectUnitRight :
  pIntAdd2 (pIntMul2 (pvar 0) (pvar 1)) (pvar 1) ↦
    pIntMul2 (pIntAdd2 (pvar 0) (pnumx (eLit 1))) (pvar 1)
  by prep_int2 0 a 1 m; apply dyn_mk_eq; rw [Int.add_mul, Int.one_mul]

rare_rewrite ruleRingIntAddDropZeroV :
  pIntAddV [plist 0, pnumx (eLit 0), plist 1] true ↦ pIntAddV [plist 0, plist 1] true
  by
    intro tm si _ _ vL vR hL hR hsort
    rcases (patDenotes_appv_op_iff .intAdd true _ _).mp hL with ⟨_, _, hItL, hSemL⟩
    rcases hItL with ⟨sl0, _, rfl, hsl0, dc, _, rfl, hc, sl1, _, rfl, hsl1, rfl⟩
    rcases hc with ⟨n, he, rfl⟩
    have hn : n = 0 := by
      have hmd : 0 < maxRpnDepth := by decide
      simp [eLit, evalExpr, evalExprGo, evalExprStep, hmd] at he
      exact he.symm
    subst hn
    rcases (patDenotes_appv_op_iff .intAdd true _ _).mp hR with ⟨_, _, hItR, hSemR⟩
    rcases hItR with ⟨_, _, rfl, hsl0', _, _, rfl, hsl1', rfl⟩
    cases Option.some.inj (hsl0.symm.trans hsl0')
    cases Option.some.inj (hsl1.symm.trans hsl1')
    have hvLSort : ∃ xL : Int, vL = ⟨.int, xL⟩ := by
      rcases vL with ⟨σL, valL⟩
      rcases hSemL with ⟨hEmp, _⟩ | ⟨_, hSing⟩ | ⟨_, hev⟩
      · simp at hEmp
      · cases sl0 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hSing
          have hσ : σL = .int := (Sigma.mk.inj hSing.1).1.symm
          subst hσ; exact ⟨_, rfl⟩
        | cons a as => cases as <;> simp at hSing
      · rw [← evalPatPureOp?_eq_evalTheoryOp? (op := .intAdd) rfl .bool rfl] at hev
        rcases (evalPatPureOp?_int_nary_iff (op := .intAdd) rfl).mp hev with ⟨_, _, hv⟩
        have hσ : σL = .int := (Sigma.mk.inj hv).1
        subst hσ; exact ⟨_, rfl⟩
    rcases hvLSort with ⟨xL, rfl⟩
    rcases vR with ⟨σR, xR⟩; dsimp only at hsort; subst hsort
    rcases (appvSemOp_int_iff (sop := .intAdd) rfl).mp hSemL with ⟨nsL, hmapL, hvL⟩
    rcases (appvSemOp_int_iff (sop := .intAdd) rfl).mp hSemR with ⟨nsR, hmapR, hvR⟩
    cases dynVal_int_inj hvL; cases dynVal_int_inj hvR
    rcases append_eq_map hmapL with ⟨as1, rest1, rfl, has1, hrest1⟩
    rcases cons_eq_map hrest1 with ⟨m, bs1, rfl, hm, hbs1⟩
    cases dynVal_int_inj hm
    rcases append_eq_map hmapR with ⟨as2, bs2, rfl, has2, hbs2⟩
    have hasEq := map_dyn_int_eq_iff.mp (has1.symm.trans has2); subst hasEq
    have hbsEq := map_dyn_int_eq_iff.mp (hbs1.symm.trans hbs2); subst hbsEq
    apply dyn_int_eq
    change intVariadicFold .intAdd (as1 ++ 0 :: bs1) = intVariadicFold .intAdd (as1 ++ bs1)
    rw [intVariadicFold_intAdd_append, intVariadicFold_intAdd_cons,
        intAdd_zero_left, ← intVariadicFold_intAdd_append]

rare_rewrite ruleRingIntMulDropOneV :
  pIntMulV [plist 0, pnumx (eLit 1), plist 1] true ↦ pIntMulV [plist 0, plist 1] true
  by
    intro tm si _ _ vL vR hL hR hsort
    rcases (patDenotes_appv_op_iff .intMul true _ _).mp hL with ⟨_, _, hItL, hSemL⟩
    rcases hItL with ⟨sl0, _, rfl, hsl0, dc, _, rfl, hc, sl1, _, rfl, hsl1, rfl⟩
    rcases hc with ⟨n, he, rfl⟩
    have hn : n = 1 := by
      have hmd : 0 < maxRpnDepth := by decide
      simp [eLit, evalExpr, evalExprGo, evalExprStep, hmd] at he
      exact he.symm
    subst hn
    rcases (patDenotes_appv_op_iff .intMul true _ _).mp hR with ⟨_, _, hItR, hSemR⟩
    rcases hItR with ⟨_, _, rfl, hsl0', _, _, rfl, hsl1', rfl⟩
    cases Option.some.inj (hsl0.symm.trans hsl0')
    cases Option.some.inj (hsl1.symm.trans hsl1')
    have hvLSort : ∃ xL : Int, vL = ⟨.int, xL⟩ := by
      rcases vL with ⟨σL, valL⟩
      rcases hSemL with ⟨hEmp, _⟩ | ⟨_, hSing⟩ | ⟨_, hev⟩
      · simp at hEmp
      · cases sl0 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hSing
          have hσ : σL = .int := (Sigma.mk.inj hSing.1).1.symm
          subst hσ; exact ⟨_, rfl⟩
        | cons a as => cases as <;> simp at hSing
      · rw [← evalPatPureOp?_eq_evalTheoryOp? (op := .intMul) rfl .bool rfl] at hev
        rcases (evalPatPureOp?_int_nary_iff (op := .intMul) rfl).mp hev with ⟨_, _, hv⟩
        have hσ : σL = .int := (Sigma.mk.inj hv).1
        subst hσ; exact ⟨_, rfl⟩
    rcases hvLSort with ⟨xL, rfl⟩
    rcases vR with ⟨σR, xR⟩; dsimp only at hsort; subst hsort
    rcases (appvSemOp_int_iff (sop := .intMul) rfl).mp hSemL with ⟨nsL, hmapL, hvL⟩
    rcases (appvSemOp_int_iff (sop := .intMul) rfl).mp hSemR with ⟨nsR, hmapR, hvR⟩
    cases dynVal_int_inj hvL; cases dynVal_int_inj hvR
    rcases append_eq_map hmapL with ⟨as1, rest1, rfl, has1, hrest1⟩
    rcases cons_eq_map hrest1 with ⟨m, bs1, rfl, hm, hbs1⟩
    cases dynVal_int_inj hm
    rcases append_eq_map hmapR with ⟨as2, bs2, rfl, has2, hbs2⟩
    have hasEq := map_dyn_int_eq_iff.mp (has1.symm.trans has2); subst hasEq
    have hbsEq := map_dyn_int_eq_iff.mp (hbs1.symm.trans hbs2); subst hbsEq
    apply dyn_int_eq
    change intVariadicFold .intMul (as1 ++ 1 :: bs1) = intVariadicFold .intMul (as1 ++ bs1)
    rw [intVariadicFold_intMul_append, intVariadicFold_intMul_cons,
        intMul_one_left, ← intVariadicFold_intMul_append]

/-! ### 3.2 Real Ring Axioms & `to_real` Homomorphisms (`29` Rules over `RealField`) -/

rare_rewrite ruleRingRealAddComm :
  pRealAdd2 (pvar 0) (pvar 1) ↦ pRealAdd2 (pvar 1) (pvar 0)
  by prep_real2 0 x 1 y; exact dyn_mk_eq (Lean.Grind.AddCommMonoid.add_comm x y)

rare_rewrite ruleRingRealAddAssoc :
  pRealAdd2 (pRealAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pRealAdd2 (pvar 0) (pRealAdd2 (pvar 1) (pvar 2))
  by prep_real3L 0 x 1 y 2 z; exact dyn_mk_eq (Lean.Grind.AddCommMonoid.add_assoc x y z)

rare_rewrite ruleRingRealAddLeftComm :
  pRealAdd2 (pvar 0) (pRealAdd2 (pvar 1) (pvar 2)) ↦
    pRealAdd2 (pvar 1) (pRealAdd2 (pvar 0) (pvar 2))
  by
    prep_real3L 1 y 2 z 0 x; apply dyn_mk_eq
    rw [← Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm x y,
        Lean.Grind.AddCommMonoid.add_assoc]

rare_rewrite ruleRingRealAddZeroRight :
  pRealAdd2 (pvar 0) pRealZero ↦ pvar 0 with [gReal 0]
  by prep_real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommMonoid.add_zero x)

rare_rewrite ruleRingRealAddZeroLeft :
  pRealAdd2 pRealZero (pvar 0) ↦ pvar 0 with [gReal 0]
  by prep_real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommMonoid.zero_add x)

rare_rewrite ruleRingRealAddNegSelf :
  pRealAdd2 (pvar 0) (pRealNeg (pvar 0)) ↦ pRealZero with [gReal 0]
  by prep_real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommGroup.add_neg_cancel x)

rare_rewrite ruleRingRealNegAddSelf :
  pRealAdd2 (pRealNeg (pvar 0)) (pvar 0) ↦ pRealZero with [gReal 0]
  by prep_real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommGroup.neg_add_cancel x)

rare_rewrite ruleRingRealSubElim :
  pRealSub (pvar 0) (pvar 1) ↦ pRealAdd2 (pvar 0) (pRealNeg (pvar 1))
  by prep_real2 0 x 1 y; exact dyn_mk_eq (Lean.Grind.AddCommGroup.sub_eq_add_neg x y)

rare_rewrite ruleRingRealSubSelf :
  pRealSub (pvar 0) (pvar 0) ↦ pRealZero with [gReal 0]
  by prep_real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommGroup.sub_self x)

rare_rewrite ruleRingRealNegNeg :
  pRealNeg (pRealNeg (pvar 0)) ↦ pvar 0 with [gReal 0]
  by prep_real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommGroup.neg_neg x)

rare_rewrite ruleRingRealNegAdd :
  pRealNeg (pRealAdd2 (pvar 0) (pvar 1)) ↦ pRealAdd2 (pRealNeg (pvar 0)) (pRealNeg (pvar 1))
  by prep_real2 0 x 1 y; exact dyn_mk_eq (Lean.Grind.AddCommGroup.neg_add x y)

rare_rewrite ruleRingRealNegSub :
  pRealNeg (pRealSub (pvar 0) (pvar 1)) ↦ pRealSub (pvar 1) (pvar 0)
  by prep_real2 0 x 1 y; exact dyn_mk_eq (real_neg_sub x y)

rare_rewrite ruleRingRealNegMulNegOne :
  pRealNeg (pvar 0) ↦ pRealMul2 pRealNegOne (pvar 0)
  by
    prep_real1 0 x; apply dyn_mk_eq
    rw [Lean.Grind.Ring.neg_mul, Lean.Grind.Semiring.one_mul]

rare_rewrite ruleRingRealMulComm :
  pRealMul2 (pvar 0) (pvar 1) ↦ pRealMul2 (pvar 1) (pvar 0)
  by prep_real2 0 x 1 y; exact dyn_mk_eq (Lean.Grind.CommRing.mul_comm x y)

rare_rewrite ruleRingRealMulAssoc :
  pRealMul2 (pRealMul2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pRealMul2 (pvar 0) (pRealMul2 (pvar 1) (pvar 2))
  by prep_real3L 0 x 1 y 2 z; exact dyn_mk_eq (Lean.Grind.Semiring.mul_assoc x y z)

rare_rewrite ruleRingRealMulLeftComm :
  pRealMul2 (pvar 0) (pRealMul2 (pvar 1) (pvar 2)) ↦
    pRealMul2 (pvar 1) (pRealMul2 (pvar 0) (pvar 2))
  by
    prep_real3L 1 y 2 z 0 x; apply dyn_mk_eq
    rw [← Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommRing.mul_comm x y,
        Lean.Grind.Semiring.mul_assoc]

rare_rewrite ruleRingRealMulOneRight :
  pRealMul2 (pvar 0) pRealOne ↦ pvar 0 with [gReal 0]
  by prep_real1 0 x; exact dyn_mk_eq (Lean.Grind.Semiring.mul_one x)

rare_rewrite ruleRingRealMulOneLeft :
  pRealMul2 pRealOne (pvar 0) ↦ pvar 0 with [gReal 0]
  by prep_real1 0 x; exact dyn_mk_eq (Lean.Grind.Semiring.one_mul x)

rare_rewrite ruleRingRealMulZeroRight :
  pRealMul2 (pvar 0) pRealZero ↦ pRealZero with [gReal 0]
  by prep_real1 0 x; exact dyn_mk_eq (Lean.Grind.Semiring.mul_zero x)

rare_rewrite ruleRingRealMulZeroLeft :
  pRealMul2 pRealZero (pvar 0) ↦ pRealZero with [gReal 0]
  by prep_real1 0 x; exact dyn_mk_eq (Lean.Grind.Semiring.zero_mul x)

rare_rewrite ruleRingRealNegMul :
  pRealMul2 (pRealNeg (pvar 0)) (pvar 1) ↦ pRealNeg (pRealMul2 (pvar 0) (pvar 1))
  by prep_real2 0 x 1 y; exact dyn_mk_eq (Lean.Grind.Ring.neg_mul x y)

rare_rewrite ruleRingRealMulNeg :
  pRealMul2 (pvar 0) (pRealNeg (pvar 1)) ↦ pRealNeg (pRealMul2 (pvar 0) (pvar 1))
  by prep_real2 1 y 0 x; exact dyn_mk_eq (Lean.Grind.Ring.mul_neg x y)

rare_rewrite ruleRingRealLeftDistrib :
  pRealMul2 (pvar 0) (pRealAdd2 (pvar 1) (pvar 2)) ↦
    pRealAdd2 (pRealMul2 (pvar 0) (pvar 1)) (pRealMul2 (pvar 0) (pvar 2))
  by prep_real3L 1 y 2 z 0 x; exact dyn_mk_eq (Lean.Grind.Semiring.left_distrib x y z)

rare_rewrite ruleRingRealRightDistrib :
  pRealMul2 (pRealAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pRealAdd2 (pRealMul2 (pvar 0) (pvar 2)) (pRealMul2 (pvar 1) (pvar 2))
  by prep_real3L 0 x 1 y 2 z; exact dyn_mk_eq (Lean.Grind.Semiring.right_distrib x y z)

rare_rewrite ruleRingRealCollectCoeff :
  pRealAdd2 (pRealMul2 (pvar 0) (pvar 2)) (pRealMul2 (pvar 1) (pvar 2)) ↦
    pRealMul2 (pRealAdd2 (pvar 0) (pvar 1)) (pvar 2)
  by prep_real3R 0 a 1 b 2 m; exact dyn_mk_eq (Lean.Grind.Semiring.right_distrib a b m).symm

rare_rewrite ruleRingToRealAdd :
  pToReal (pIntAdd2 (pvar 0) (pvar 1)) ↦ pRealAdd2 (pToReal (pvar 0)) (pToReal (pvar 1))
  by prep_int2 0 a 1 b; exact dyn_mk_eq (RealField.ofInt_add a b)

rare_rewrite ruleRingToRealSub :
  pToReal (pIntSub (pvar 0) (pvar 1)) ↦ pRealSub (pToReal (pvar 0)) (pToReal (pvar 1))
  by prep_int2 0 a 1 b; exact dyn_mk_eq (RealField.ofInt_sub a b)

rare_rewrite ruleRingToRealMul :
  pToReal (pIntMul2 (pvar 0) (pvar 1)) ↦ pRealMul2 (pToReal (pvar 0)) (pToReal (pvar 1))
  by prep_int2 0 a 1 b; exact dyn_mk_eq (RealField.ofInt_mul a b)

rare_rewrite ruleRingToRealNeg :
  pToReal (pIntNeg (pvar 0)) ↦ pRealNeg (pToReal (pvar 0))
  by prep_int1 0 a; exact dyn_mk_eq (RealField.ofInt_neg a)

/-! ### 3.3 Bit-Vector Modular Ring Axioms (`Z/2^w Z`, `26` Rules for `bv_poly_norm`) -/

rare_rewrite ruleRingBvAddComm :
  pBvAdd2 (pvar 0) (pvar 1) ↦ pBvAdd2 (pvar 1) (pvar 0)
  by prep_bv2 w 0 x 1 y; exact dyn_mk_eq (bv_add_comm x y)

rare_rewrite ruleRingBvAddAssoc :
  pBvAdd2 (pBvAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pBvAdd2 (pvar 0) (pBvAdd2 (pvar 1) (pvar 2))
  by prep_bv3L w 0 x 1 y 2 z; exact dyn_mk_eq (bv_add_assoc x y z)

rare_rewrite ruleRingBvAddLeftComm :
  pBvAdd2 (pvar 0) (pBvAdd2 (pvar 1) (pvar 2)) ↦
    pBvAdd2 (pvar 1) (pBvAdd2 (pvar 0) (pvar 2))
  by prep_bv3L w 1 y 2 z 0 x; exact dyn_mk_eq (bv_add_left_comm x y z)

rare_rewrite ruleRingBvAddZeroRight :
  pBvAdd2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by rare_bv

rare_rewrite ruleRingBvAddZeroLeft :
  pBvAdd2 (pbvlit 1 0) (pvar 0) ↦ pvar 0 with [gLitZero 1, gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hg0 : SemGuardHolds tm si (gLitZero 1) := hg _ (List.mem_cons_self ..)
    rcases hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨w, x, hx, _, _, _⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL eR; bind_opt si 1 s1 c eL; req_bv_head_eq s1 w c eL
    have hc0 := sg_gLitZero_bv ‹si.terms 1 = some ⟨.bv w, c⟩› hg0; subst hc0
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bvadd_zero_left x)

rare_rewrite ruleRingBvAddNegSelf :
  pBvAdd2 (pvar 0) (pBvNeg (pvar 0)) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL; rw [eval_bvxZero hnum hw hlim] at eR
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bv_add_neg_self x)

rare_rewrite ruleRingBvNegAddSelf :
  pBvAdd2 (pBvNeg (pvar 0)) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL; rw [eval_bvxZero hnum hw hlim] at eR
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bv_neg_add_self x)

rare_rewrite ruleRingBvSubElim :
  pBvSub (pvar 0) (pvar 1) ↦ pBvAdd2 (pvar 0) (pBvNeg (pvar 1))
  by prep_bv2 w 0 x 1 y; exact dyn_mk_eq (bv_sub_elim x y)

rare_rewrite ruleRingBvSubSelf :
  pBvSub (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL; rw [eval_bvxZero hnum hw hlim] at eR
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq ((bv_sub_eq_zero_iff x x).mpr rfl)

rare_rewrite ruleRingBvNegNeg :
  pBvNeg (pBvNeg (pvar 0)) ↦ pvar 0
  by prep_bv1 w 0 x; exact dyn_mk_eq (bv_neg_neg x)

rare_rewrite ruleRingBvNegAdd :
  pBvNeg (pBvAdd2 (pvar 0) (pvar 1)) ↦ pBvAdd2 (pBvNeg (pvar 0)) (pBvNeg (pvar 1))
  by prep_bv2 w 0 x 1 y; exact dyn_mk_eq (bv_neg_add x y)

rare_rewrite ruleRingBvNegMulOnes :
  pBvNeg (pvar 0) ↦ pBvMul2 (withBvWidth 0 0 (bvxOnes (eReg 0))) (pvar 0) with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL eR; rw [eval_bvxOnes hnum hw hlim] at eR
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bv_neg_eq_allOnes_mul x)

rare_rewrite ruleRingBvMulComm :
  pBvMul2 (pvar 0) (pvar 1) ↦ pBvMul2 (pvar 1) (pvar 0)
  by prep_bv2 w 0 x 1 y; exact dyn_mk_eq (bv_mul_comm x y)

rare_rewrite ruleRingBvMulAssoc :
  pBvMul2 (pBvMul2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pBvMul2 (pvar 0) (pBvMul2 (pvar 1) (pvar 2))
  by prep_bv3L w 0 x 1 y 2 z; exact dyn_mk_eq (bv_mul_assoc x y z)

rare_rewrite ruleRingBvMulLeftComm :
  pBvMul2 (pvar 0) (pBvMul2 (pvar 1) (pvar 2)) ↦
    pBvMul2 (pvar 1) (pBvMul2 (pvar 0) (pvar 2))
  by prep_bv3L w 1 y 2 z 0 x; exact dyn_mk_eq (bv_mul_left_comm x y z)

rare_rewrite ruleRingBvMulOneRight :
  pBvMul2 (pvar 0) (withBvWidth 0 0 (bvxVal (eLit 1) (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL eR; rw [eval_bvxOne hnum hw hlim] at eL
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bvmul_one_right x)

rare_rewrite ruleRingBvMulOneLeft :
  pBvMul2 (pbvlit 1 0) (pvar 0) ↦ pvar 0 with [gLitOne 1, gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hg0 : SemGuardHolds tm si (gLitOne 1) := hg _ (List.mem_cons_self ..)
    rcases hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨w, x, hx, _, _, _⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL eR; bind_opt si 1 s1 c eL; req_bv_head_eq s1 w c eL
    have hc1 := sg_gLitOne_bv ‹si.terms 1 = some ⟨.bv w, c⟩› hg0; subst hc1
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bvmul_one_left x)

rare_rewrite ruleRingBvMulZeroRight :
  pBvMul2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦
    withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL; rw [eval_bvxZero hnum hw hlim] at eL eR
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bv_mul_zero_right x)

rare_rewrite ruleRingBvMulZeroLeft :
  pBvMul2 (pbvlit 1 0) (pvar 0) ↦ bvxZero (eReg 0) with [gLitZero 1, gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hg0 : SemGuardHolds tm si (gLitZero 1) := hg _ (List.mem_cons_self ..)
    rcases hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with
      ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL; rw [eval_bvxZero hnum hw hlim] at eR
    bind_opt si 1 s1 c eL; req_bv_head_eq s1 w c eL
    have hc0 := sg_gLitZero_bv ‹si.terms 1 = some ⟨.bv w, c⟩› hg0; subst hc0
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bv_mul_zero_left x)

rare_rewrite ruleRingBvNegMul :
  pBvMul2 (pBvNeg (pvar 0)) (pvar 1) ↦ pBvNeg (pBvMul2 (pvar 0) (pvar 1))
  by prep_bv2 w 0 x 1 y; exact dyn_mk_eq (bv_neg_mul x y)

rare_rewrite ruleRingBvMulNeg :
  pBvMul2 (pvar 0) (pBvNeg (pvar 1)) ↦ pBvNeg (pBvMul2 (pvar 0) (pvar 1))
  by prep_bv2 w 1 y 0 x; exact dyn_mk_eq (bv_mul_neg x y)

rare_rewrite ruleRingBvLeftDistrib :
  pBvMul2 (pvar 0) (pBvAdd2 (pvar 1) (pvar 2)) ↦
    pBvAdd2 (pBvMul2 (pvar 0) (pvar 1)) (pBvMul2 (pvar 0) (pvar 2))
  by prep_bv3L w 1 y 2 z 0 x; exact dyn_mk_eq (bv_left_distrib x y z)

rare_rewrite ruleRingBvRightDistrib :
  pBvMul2 (pBvAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pBvAdd2 (pBvMul2 (pvar 0) (pvar 2)) (pBvMul2 (pvar 1) (pvar 2))
  by prep_bv3L w 0 x 1 y 2 z; exact dyn_mk_eq (bv_right_distrib x y z)

rare_rewrite ruleRingBvCollectCoeff :
  pBvAdd2 (pBvMul2 (pvar 0) (pvar 2)) (pBvMul2 (pvar 1) (pvar 2)) ↦
    pBvMul2 (pBvAdd2 (pvar 0) (pvar 1)) (pvar 2)
  by prep_bv3R w 0 a 1 b 2 m; exact dyn_mk_eq (bv_right_distrib a b m).symm

rare_rewrite ruleRingBvAddDropZeroV :
  pBvAddV [plist 0, pbvlit 0 0, plist 1] true ↦
    pBvAddV [plist 0, plist 1] true with [gLitZero 0]
  by
    intro tm si hg _ vL vR hL hR hsort
    have hg0 := hg _ (List.mem_cons_self ..)
    rcases (patDenotes_appv_op_iff .bvadd true _ _).mp hL with ⟨_, _, hItL, hSemL⟩
    rcases hItL with ⟨sl0, _, rfl, hsl0, dc, _, rfl, hc, sl1, _, rfl, hsl1, rfl⟩
    rcases hc with ⟨w, z, _, _, _, _, rfl, htr0, _⟩
    have hc0 := sg_gLitZero_bv htr0 hg0
    rcases (patDenotes_appv_op_iff .bvadd true _ _).mp hR with ⟨_, _, hItR, hSemR⟩
    rcases hItR with ⟨_, _, rfl, hsl0', _, _, rfl, hsl1', rfl⟩
    cases Option.some.inj (hsl0.symm.trans hsl0')
    cases Option.some.inj (hsl1.symm.trans hsl1')
    have hvLSort : ∃ xL : BitVec w, vL = ⟨.bv w, xL⟩ := by
      rcases vL with ⟨σL, valL⟩
      rcases hSemL with ⟨hEmp, _⟩ | ⟨_, hSing⟩ | ⟨_, hev⟩
      · simp at hEmp
      · cases sl0 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hSing
          have hσ : σL = .bv w := (Sigma.mk.inj hSing.1).1.symm; subst hσ; exact ⟨_, rfl⟩
        | cons a as => cases as <;> simp at hSing
      · rw [← evalPatPureOp?_eq_evalTheoryOp? (op := .bvadd) rfl .bool rfl] at hev
        rcases (evalPatPureOp?_bv_nary_iff (op := .bvadd) rfl).mp hev with ⟨w', x0, xs, hmap, hv⟩
        rcases append_eq_map hmap with ⟨_, rest, _, _, hrest⟩
        rcases cons_eq_map hrest with ⟨_, _, _, hm, _⟩
        have hw' : SmtSort.bv w = SmtSort.bv w' := (Sigma.mk.inj hm).1; cases hw'
        have hσ : σL = .bv w := (Sigma.mk.inj hv).1; subst hσ; exact ⟨_, rfl⟩
    rcases hvLSort with ⟨xL, rfl⟩
    rcases vR with ⟨σR, xR⟩; dsimp only at hsort; subst hsort
    rcases (appvSemOp_bv_iff (sop := .bvadd) rfl).mp hSemL with ⟨xsL, hmapL, _, hxL⟩
    rcases (appvSemOp_bv_iff (sop := .bvadd) rfl).mp hSemR with ⟨xsR, hmapR, _, hxR⟩
    rcases append_eq_map hmapL with ⟨as1, rest1, rfl, has1, hrest1⟩
    rcases cons_eq_map hrest1 with ⟨m, bs1, rfl, hm, hbs1⟩
    have hmEq : m = BitVec.ofNat w z.toNat := (dynVal_bv_inj hm).symm
    rw [hc0] at hmEq; subst hmEq
    rcases append_eq_map hmapR with ⟨as2, bs2, rfl, has2, hbs2⟩
    have hasEq := map_dyn_bv_eq_iff.mp (has1.symm.trans has2); subst hasEq
    have hbsEq := map_dyn_bv_eq_iff.mp (hbs1.symm.trans hbs2); subst hbsEq
    apply dyn_mk_eq
    rw [hxL, hxR, bvVariadicFold_bvadd_append, bvVariadicFold_bvadd_cons,
        bvadd_zero_left, ← bvVariadicFold_bvadd_append]

rare_rewrite ruleRingBvMulDropOneV :
  pBvMulV [plist 0, pbvlit 0 0, plist 1] true ↦
    pBvMulV [plist 0, plist 1] true with [gLitOne 0]
  by
    intro tm si hg _ vL vR hL hR hsort
    have hg0 := hg _ (List.mem_cons_self ..)
    rcases (patDenotes_appv_op_iff .bvmul true _ _).mp hL with ⟨_, _, hItL, hSemL⟩
    rcases hItL with ⟨sl0, _, rfl, hsl0, dc, _, rfl, hc, sl1, _, rfl, hsl1, rfl⟩
    rcases hc with ⟨w, z, _, _, _, _, rfl, htr0, _⟩
    have hc1 := sg_gLitOne_bv htr0 hg0
    rcases (patDenotes_appv_op_iff .bvmul true _ _).mp hR with ⟨_, _, hItR, hSemR⟩
    rcases hItR with ⟨_, _, rfl, hsl0', _, _, rfl, hsl1', rfl⟩
    cases Option.some.inj (hsl0.symm.trans hsl0')
    cases Option.some.inj (hsl1.symm.trans hsl1')
    have hvLSort : ∃ xL : BitVec w, vL = ⟨.bv w, xL⟩ := by
      rcases vL with ⟨σL, valL⟩
      rcases hSemL with ⟨hEmp, _⟩ | ⟨_, hSing⟩ | ⟨_, hev⟩
      · simp at hEmp
      · cases sl0 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hSing
          have hσ : σL = .bv w := (Sigma.mk.inj hSing.1).1.symm; subst hσ; exact ⟨_, rfl⟩
        | cons a as => cases as <;> simp at hSing
      · rw [← evalPatPureOp?_eq_evalTheoryOp? (op := .bvmul) rfl .bool rfl] at hev
        rcases (evalPatPureOp?_bv_nary_iff (op := .bvmul) rfl).mp hev with ⟨w', x0, xs, hmap, hv⟩
        rcases append_eq_map hmap with ⟨_, rest, _, _, hrest⟩
        rcases cons_eq_map hrest with ⟨_, _, _, hm, _⟩
        have hw' : SmtSort.bv w = SmtSort.bv w' := (Sigma.mk.inj hm).1; cases hw'
        have hσ : σL = .bv w := (Sigma.mk.inj hv).1; subst hσ; exact ⟨_, rfl⟩
    rcases hvLSort with ⟨xL, rfl⟩
    rcases vR with ⟨σR, xR⟩; dsimp only at hsort; subst hsort
    rcases (appvSemOp_bv_iff (sop := .bvmul) rfl).mp hSemL with ⟨xsL, hmapL, _, hxL⟩
    rcases (appvSemOp_bv_iff (sop := .bvmul) rfl).mp hSemR with ⟨xsR, hmapR, _, hxR⟩
    rcases append_eq_map hmapL with ⟨as1, rest1, rfl, has1, hrest1⟩
    rcases cons_eq_map hrest1 with ⟨m, bs1, rfl, hm, hbs1⟩
    have hmEq : m = BitVec.ofNat w z.toNat := (dynVal_bv_inj hm).symm
    rw [hc1] at hmEq; subst hmEq
    rcases append_eq_map hmapR with ⟨as2, bs2, rfl, has2, hbs2⟩
    have hasEq := map_dyn_bv_eq_iff.mp (has1.symm.trans has2); subst hasEq
    have hbsEq := map_dyn_bv_eq_iff.mp (hbs1.symm.trans hbs2); subst hbsEq
    apply dyn_mk_eq
    rw [hxL, hxR, bvVariadicFold_bvmul_append, bvVariadicFold_bvmul_cons,
        bvmul_one_left, ← bvVariadicFold_bvmul_append]

/-! ### 3.4 `bv_poly_norm_eq` & `arith_poly_norm_rel` Scaling Rules (`22` Rules for Gate G2.5) -/

rare_rewrite ruleRingBvPolyNormEq :
  [pEq (pBvMul2 (pbvlit 4 0) (pBvSub (pvar 0) (pvar 1)))
       (pBvMul2 (pbvlit 5 0) (pBvSub (pvar 2) (pvar 3)))] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3)
    with [gLitOdd 4, gLitOdd 5]
  by
    intro tm si hg hp vL vR hL hR _
    have hg4 : SemGuardHolds tm si (gLitOdd 4) := hg _ (List.mem_cons_self ..)
    have hg5 : SemGuardHolds tm si (gLitOdd 5) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si 0 s0 x1 eP; bind_opt si 1 s1 x2 eP
    bind_opt si 2 s2 y1 eP; bind_opt si 3 s3 y2 eP
    bind_opt si 4 s4 cx eP; bind_opt si 5 s5 cy eP
    req_bv_first s0 w x1 eP; req_bv s1 w x2 eP; req_bv s4 w cx eP
    req_bv_first s2 w2 y1 eP; req_bv s3 w2 y2 eP; req_bv s5 w2 cy eP
    by_cases hwEq : w2 = w
    · subst w2
      have hcxOdd := sg_gLitOdd_bv ‹si.terms 4 = some ⟨.bv w, cx⟩› hg4
      have hcyOdd := sg_gLitOdd_bv ‹si.terms 5 = some ⟨.bv w, cy⟩› hg5
      eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
      apply dyn_mk_eq; apply propext; exact bv_poly_norm_eq_iff hcxOdd hcyOdd hvp
    · exfalso
      have hneSort : SmtSort.bv w2 ≠ SmtSort.bv w := fun h => hwEq (SmtSort.bv.inj h)
      simp only [optApp2_some, evalPatPureOp?, evalTheoryOp?, castDynList?,
        castDynVal?, hneSort, reduceCtorEq, ↓reduceDIte, Bind.bind, Option.bind] at eP
      try cases eP

rare_rewrite ruleRingIntPolyNormRelEqPosPos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3) with [gLitPos 4, gLitPos 5]
  by
    prep_int_poly_eq tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitPos_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitPos_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext; exact int_poly_norm_rel_eq (by omega) (by omega) hvp

rare_rewrite ruleRingIntPolyNormRelEqPosNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3) with [gLitPos 4, gLitNeg 5]
  by
    prep_int_poly_eq tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitPos_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitNeg_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext; exact int_poly_norm_rel_eq (by omega) (by omega) hvp

rare_rewrite ruleRingIntPolyNormRelEqNegPos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3) with [gLitNeg 4, gLitPos 5]
  by
    prep_int_poly_eq tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitNeg_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitPos_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext; exact int_poly_norm_rel_eq (by omega) (by omega) hvp

rare_rewrite ruleRingIntPolyNormRelEqNegNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3) with [gLitNeg 4, gLitNeg 5]
  by
    prep_int_poly_eq tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitNeg_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitNeg_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext; exact int_poly_norm_rel_eq (by omega) (by omega) hvp

rare_rewrite ruleRingIntPolyNormRelLtPos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntLt (pvar 0) (pvar 1) ↦ pIntLt (pvar 2) (pvar 3) with [gLitPos 4, gLitPos 5]
  by
    prep_int_poly_ord tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitPos_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitPos_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext; exact int_poly_norm_rel_lt_pos hcx hcy hvp

rare_rewrite ruleRingIntPolyNormRelLtNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntLt (pvar 0) (pvar 1) ↦ pIntLt (pvar 2) (pvar 3) with [gLitNeg 4, gLitNeg 5]
  by
    prep_int_poly_ord tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitNeg_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitNeg_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext; exact int_poly_norm_rel_lt_neg hcx hcy hvp

rare_rewrite ruleRingIntPolyNormRelLePos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntLe (pvar 0) (pvar 1) ↦ pIntLe (pvar 2) (pvar 3) with [gLitPos 4, gLitPos 5]
  by
    prep_int_poly_ord tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitPos_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitPos_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext; exact int_poly_norm_rel_le_pos hcx hcy hvp

rare_rewrite ruleRingIntPolyNormRelLeNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntLe (pvar 0) (pvar 1) ↦ pIntLe (pvar 2) (pvar 3) with [gLitNeg 4, gLitNeg 5]
  by
    prep_int_poly_ord tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitNeg_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitNeg_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext; exact int_poly_norm_rel_le_neg hcx hcy hvp

rare_rewrite ruleRingIntPolyNormRelGtPos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntGt (pvar 0) (pvar 1) ↦ pIntGt (pvar 2) (pvar 3) with [gLitPos 4, gLitPos 5]
  by
    prep_int_poly_ord tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitPos_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitPos_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext
    exact int_poly_norm_rel_lt_pos hcx hcy (int_swap_sub_eq hvp)

rare_rewrite ruleRingIntPolyNormRelGtNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntGt (pvar 0) (pvar 1) ↦ pIntGt (pvar 2) (pvar 3) with [gLitNeg 4, gLitNeg 5]
  by
    prep_int_poly_ord tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitNeg_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitNeg_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext
    exact int_poly_norm_rel_lt_neg hcx hcy (int_swap_sub_eq hvp)

rare_rewrite ruleRingIntPolyNormRelGePos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntGe (pvar 0) (pvar 1) ↦ pIntGe (pvar 2) (pvar 3) with [gLitPos 4, gLitPos 5]
  by
    prep_int_poly_ord tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitPos_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitPos_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext
    exact int_poly_norm_rel_le_pos hcx hcy (int_swap_sub_eq hvp)

rare_rewrite ruleRingIntPolyNormRelGeNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntGe (pvar 0) (pvar 1) ↦ pIntGe (pvar 2) (pvar 3) with [gLitNeg 4, gLitNeg 5]
  by
    prep_int_poly_ord tm si cx cy hg4 hg5 hvp
    have hcx := sg_gLitNeg_int ‹si.terms 4 = some ⟨.int, cx⟩› hg4
    have hcy := sg_gLitNeg_int ‹si.terms 5 = some ⟨.int, cy⟩› hg5
    apply dyn_mk_eq; apply propext
    exact int_poly_norm_rel_le_neg hcx hcy (int_swap_sub_eq hvp)

rare_rewrite ruleRingRealPolyNormRelEqNz :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pEq (pvar 4) pRealZero) pFalse
  , pEq (pEq (pvar 5) pRealZero) pFalse ] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3)
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp0, hvp0D, hvp0⟩
    rcases hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨vp1, hvp1D, hvp1⟩
    rcases hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) with
      ⟨vp2, hvp2D, hvp2⟩
    have eP0 := patDenotes_imp_evalSimplePat? (by decide) hvp0D
    have eP1 := patDenotes_imp_evalSimplePat? (by decide) hvp1D
    have eP2 := patDenotes_imp_evalSimplePat? (by decide) hvp2D
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    bind_opt si 0 s0 x1 eP0; bind_opt si 1 s1 x2 eP0
    bind_opt si 2 s2 y1 eP0; bind_opt si 3 s3 y2 eP0
    bind_opt si 4 s4 cx eP0; bind_opt si 5 s5 cy eP0
    req_real s0 x1 eP0; req_real s1 x2 eP0; req_real s4 cx eP0
    req_real s2 y1 eP0; req_real s3 y2 eP0; req_real s5 cy eP0
    eval_pat_simp
    rw [← eP0] at hvp0; rw [← eP1] at hvp1; rw [← eP2] at hvp2; rw [← eL, ← eR]
    have hcx : cx ≠ 0 := by simpa using hvp1
    have hcy : cy ≠ 0 := by simpa using hvp2
    apply dyn_mk_eq; apply propext; exact real_poly_norm_rel_eq hcx hcy hvp0

rare_rewrite ruleRingRealPolyNormRelLtPos :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt pRealZero (pvar 4)) pTrue
  , pEq (pRealLt pRealZero (pvar 5)) pTrue ] ⊢
    pRealLt (pvar 0) (pvar 1) ↦ pRealLt (pvar 2) (pvar 3)
  by
    prep_real_poly_ord tm si cx cy hvp0 hvp1 hvp2
    have hcx : (0 : tm.R) < cx := by simpa using hvp1
    have hcy : (0 : tm.R) < cy := by simpa using hvp2
    apply dyn_mk_eq; apply propext; exact real_poly_norm_rel_lt_pos hcx hcy hvp0

rare_rewrite ruleRingRealPolyNormRelLtNeg :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt (pvar 4) pRealZero) pTrue
  , pEq (pRealLt (pvar 5) pRealZero) pTrue ] ⊢
    pRealLt (pvar 0) (pvar 1) ↦ pRealLt (pvar 2) (pvar 3)
  by
    prep_real_poly_ord tm si cx cy hvp0 hvp1 hvp2
    have hcx : cx < (0 : tm.R) := by simpa using hvp1
    have hcy : cy < (0 : tm.R) := by simpa using hvp2
    apply dyn_mk_eq; apply propext; exact real_poly_norm_rel_lt_neg hcx hcy hvp0

rare_rewrite ruleRingRealPolyNormRelLePos :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt pRealZero (pvar 4)) pTrue
  , pEq (pRealLt pRealZero (pvar 5)) pTrue ] ⊢
    pRealLe (pvar 0) (pvar 1) ↦ pRealLe (pvar 2) (pvar 3)
  by
    prep_real_poly_ord tm si cx cy hvp0 hvp1 hvp2
    have hcx : (0 : tm.R) < cx := by simpa using hvp1
    have hcy : (0 : tm.R) < cy := by simpa using hvp2
    apply dyn_mk_eq; apply propext; exact real_poly_norm_rel_le_pos hcx hcy hvp0

rare_rewrite ruleRingRealPolyNormRelLeNeg :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt (pvar 4) pRealZero) pTrue
  , pEq (pRealLt (pvar 5) pRealZero) pTrue ] ⊢
    pRealLe (pvar 0) (pvar 1) ↦ pRealLe (pvar 2) (pvar 3)
  by
    prep_real_poly_ord tm si cx cy hvp0 hvp1 hvp2
    have hcx : cx < (0 : tm.R) := by simpa using hvp1
    have hcy : cy < (0 : tm.R) := by simpa using hvp2
    apply dyn_mk_eq; apply propext; exact real_poly_norm_rel_le_neg hcx hcy hvp0

rare_rewrite ruleRingRealPolyNormRelGtPos :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt pRealZero (pvar 4)) pTrue
  , pEq (pRealLt pRealZero (pvar 5)) pTrue ] ⊢
    pRealGt (pvar 0) (pvar 1) ↦ pRealGt (pvar 2) (pvar 3)
  by
    prep_real_poly_ord tm si cx cy hvp0 hvp1 hvp2
    have hcx : (0 : tm.R) < cx := by simpa using hvp1
    have hcy : (0 : tm.R) < cy := by simpa using hvp2
    apply dyn_mk_eq; apply propext
    exact real_poly_norm_rel_lt_pos hcx hcy (real_swap_sub_eq hvp0)

rare_rewrite ruleRingRealPolyNormRelGtNeg :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt (pvar 4) pRealZero) pTrue
  , pEq (pRealLt (pvar 5) pRealZero) pTrue ] ⊢
    pRealGt (pvar 0) (pvar 1) ↦ pRealGt (pvar 2) (pvar 3)
  by
    prep_real_poly_ord tm si cx cy hvp0 hvp1 hvp2
    have hcx : cx < (0 : tm.R) := by simpa using hvp1
    have hcy : cy < (0 : tm.R) := by simpa using hvp2
    apply dyn_mk_eq; apply propext
    exact real_poly_norm_rel_lt_neg hcx hcy (real_swap_sub_eq hvp0)

rare_rewrite ruleRingRealPolyNormRelGePos :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt pRealZero (pvar 4)) pTrue
  , pEq (pRealLt pRealZero (pvar 5)) pTrue ] ⊢
    pRealGe (pvar 0) (pvar 1) ↦ pRealGe (pvar 2) (pvar 3)
  by
    prep_real_poly_ord tm si cx cy hvp0 hvp1 hvp2
    have hcx : (0 : tm.R) < cx := by simpa using hvp1
    have hcy : (0 : tm.R) < cy := by simpa using hvp2
    apply dyn_mk_eq; apply propext
    exact real_poly_norm_rel_le_pos hcx hcy (real_swap_sub_eq hvp0)

rare_rewrite ruleRingRealPolyNormRelGeNeg :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt (pvar 4) pRealZero) pTrue
  , pEq (pRealLt (pvar 5) pRealZero) pTrue ] ⊢
    pRealGe (pvar 0) (pvar 1) ↦ pRealGe (pvar 2) (pvar 3)
  by
    prep_real_poly_ord tm si cx cy hvp0 hvp1 hvp2
    have hcx : cx < (0 : tm.R) := by simpa using hvp1
    have hcy : cy < (0 : tm.R) := by simpa using hvp2
    apply dyn_mk_eq; apply propext
    exact real_poly_norm_rel_le_neg hcx hcy (real_swap_sub_eq hvp0)

/-! ## 4. Bundled Rule Lists & Deterministic `"CPCR"` ROM Packaging -/

/-- Complete `Cpc.Rare.Lib.Ring` verified rule table (`111` verified `VerifiedRule`s). -/
def ringVerifiedRules : List VerifiedRule :=
  [ toVerifiedRule ruleRingIntAddComm, toVerifiedRule ruleRingIntAddAssoc
  , toVerifiedRule ruleRingIntAddLeftComm
  , toVerifiedRule ruleRingIntAddZeroRight, toVerifiedRule ruleRingIntAddZeroLeft
  , toVerifiedRule ruleRingIntAddNegSelf, toVerifiedRule ruleRingIntNegAddSelf
  , toVerifiedRule ruleRingIntSubElim, toVerifiedRule ruleRingIntSubSelf
  , toVerifiedRule ruleRingIntSubZero, toVerifiedRule ruleRingIntZeroSub
  , toVerifiedRule ruleRingIntNegNeg, toVerifiedRule ruleRingIntNegZero
  , toVerifiedRule ruleRingIntNegAdd, toVerifiedRule ruleRingIntNegSub
  , toVerifiedRule ruleRingIntNegMulNegOneOp, toVerifiedRule ruleRingIntNegMulNegOneLit
  , toVerifiedRule ruleRingIntMulComm, toVerifiedRule ruleRingIntMulAssoc
  , toVerifiedRule ruleRingIntMulLeftComm
  , toVerifiedRule ruleRingIntMulOneRight, toVerifiedRule ruleRingIntMulOneLeft
  , toVerifiedRule ruleRingIntMulZeroRight, toVerifiedRule ruleRingIntMulZeroLeft
  , toVerifiedRule ruleRingIntNegMul, toVerifiedRule ruleRingIntMulNeg
  , toVerifiedRule ruleRingIntLeftDistrib, toVerifiedRule ruleRingIntRightDistrib
  , toVerifiedRule ruleRingIntLeftDistribSub, toVerifiedRule ruleRingIntRightDistribSub
  , toVerifiedRule ruleRingIntCollectCoeff, toVerifiedRule ruleRingIntCollectUnitRight
  , toVerifiedRule ruleRingIntAddDropZeroV, toVerifiedRule ruleRingIntMulDropOneV
  , toVerifiedRule ruleRingRealAddComm, toVerifiedRule ruleRingRealAddAssoc
  , toVerifiedRule ruleRingRealAddLeftComm
  , toVerifiedRule ruleRingRealAddZeroRight, toVerifiedRule ruleRingRealAddZeroLeft
  , toVerifiedRule ruleRingRealAddNegSelf, toVerifiedRule ruleRingRealNegAddSelf
  , toVerifiedRule ruleRingRealSubElim, toVerifiedRule ruleRingRealSubSelf
  , toVerifiedRule ruleRingRealNegNeg, toVerifiedRule ruleRingRealNegAdd
  , toVerifiedRule ruleRingRealNegSub, toVerifiedRule ruleRingRealNegMulNegOne
  , toVerifiedRule ruleRingRealMulComm, toVerifiedRule ruleRingRealMulAssoc
  , toVerifiedRule ruleRingRealMulLeftComm
  , toVerifiedRule ruleRingRealMulOneRight, toVerifiedRule ruleRingRealMulOneLeft
  , toVerifiedRule ruleRingRealMulZeroRight, toVerifiedRule ruleRingRealMulZeroLeft
  , toVerifiedRule ruleRingRealNegMul, toVerifiedRule ruleRingRealMulNeg
  , toVerifiedRule ruleRingRealLeftDistrib, toVerifiedRule ruleRingRealRightDistrib
  , toVerifiedRule ruleRingRealCollectCoeff
  , toVerifiedRule ruleRingToRealAdd, toVerifiedRule ruleRingToRealSub
  , toVerifiedRule ruleRingToRealMul, toVerifiedRule ruleRingToRealNeg
  , toVerifiedRule ruleRingBvAddComm, toVerifiedRule ruleRingBvAddAssoc
  , toVerifiedRule ruleRingBvAddLeftComm
  , toVerifiedRule ruleRingBvAddZeroRight, toVerifiedRule ruleRingBvAddZeroLeft
  , toVerifiedRule ruleRingBvAddNegSelf, toVerifiedRule ruleRingBvNegAddSelf
  , toVerifiedRule ruleRingBvSubElim, toVerifiedRule ruleRingBvSubSelf
  , toVerifiedRule ruleRingBvNegNeg, toVerifiedRule ruleRingBvNegAdd
  , toVerifiedRule ruleRingBvNegMulOnes
  , toVerifiedRule ruleRingBvMulComm, toVerifiedRule ruleRingBvMulAssoc
  , toVerifiedRule ruleRingBvMulLeftComm
  , toVerifiedRule ruleRingBvMulOneRight, toVerifiedRule ruleRingBvMulOneLeft
  , toVerifiedRule ruleRingBvMulZeroRight, toVerifiedRule ruleRingBvMulZeroLeft
  , toVerifiedRule ruleRingBvNegMul, toVerifiedRule ruleRingBvMulNeg
  , toVerifiedRule ruleRingBvLeftDistrib, toVerifiedRule ruleRingBvRightDistrib
  , toVerifiedRule ruleRingBvCollectCoeff
  , toVerifiedRule ruleRingBvAddDropZeroV, toVerifiedRule ruleRingBvMulDropOneV
  , toVerifiedRule ruleRingBvPolyNormEq
  , toVerifiedRule ruleRingIntPolyNormRelEqPosPos, toVerifiedRule ruleRingIntPolyNormRelEqPosNeg
  , toVerifiedRule ruleRingIntPolyNormRelEqNegPos, toVerifiedRule ruleRingIntPolyNormRelEqNegNeg
  , toVerifiedRule ruleRingIntPolyNormRelLtPos, toVerifiedRule ruleRingIntPolyNormRelLtNeg
  , toVerifiedRule ruleRingIntPolyNormRelLePos, toVerifiedRule ruleRingIntPolyNormRelLeNeg
  , toVerifiedRule ruleRingIntPolyNormRelGtPos, toVerifiedRule ruleRingIntPolyNormRelGtNeg
  , toVerifiedRule ruleRingIntPolyNormRelGePos, toVerifiedRule ruleRingIntPolyNormRelGeNeg
  , toVerifiedRule ruleRingRealPolyNormRelEqNz
  , toVerifiedRule ruleRingRealPolyNormRelLtPos, toVerifiedRule ruleRingRealPolyNormRelLtNeg
  , toVerifiedRule ruleRingRealPolyNormRelLePos, toVerifiedRule ruleRingRealPolyNormRelLeNeg
  , toVerifiedRule ruleRingRealPolyNormRelGtPos, toVerifiedRule ruleRingRealPolyNormRelGtNeg
  , toVerifiedRule ruleRingRealPolyNormRelGePos, toVerifiedRule ruleRingRealPolyNormRelGeNeg ]

/-- Deterministic `"CPCR"` binary ROM compiled from `ringVerifiedRules`. -/
def ringRomBytes : ByteArray :=
  (encodeVerifiedRom ringVerifiedRules).getD ByteArray.empty

end

public section

theorem ringRom_encode_isSome : (encodeVerifiedRom ringVerifiedRules).isSome = true :=
  encodeRom_isSome_of_bounded (by decide) (by decide)

/-- Semantic ROM soundness (`SemRomSound`) for `ringRomBytes` (`<= std3`). -/
theorem ringRom_sound : SemRomSound ringRomBytes := by
  have hs := ringRom_encode_isSome
  cases h : encodeVerifiedRom ringVerifiedRules with
  | none => simp [h] at hs
  | some rom =>
    have hEq : ringRomBytes = rom := by simp [ringRomBytes, h]
    rw [hEq]
    exact encodeVerifiedRom_sound h

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.Ring
