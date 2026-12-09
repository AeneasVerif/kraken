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
# Shared RARE Pattern Evaluator, Guard Unpackers, & ROM Packaging Kit (`Cpc.Rare.Lib.ArithRingKit`)

Shared infrastructure (`<= std3`, `0` unsafe) factored out of `Cpc.Rare.Lib.Arith` and
`Cpc.Rare.Lib.Ring`:

1. **Fast Total Pattern Evaluator**: `isSimplePat`, `evalSimplePat?`, and
   `patDenotes_imp_evalSimplePat?` (`O(|pat|)` existential-free denotation reduction).
2. **Typed Option Combinators & Guard Extractors**: `optApp1`–`optApp3`, `asIntDyn?`,
   `castDynVal?_same`/`castDynVal?_diff`, and `sg_g{Int,Real,LitPos_int,LitNeg_int,Lit*_bv}`.
3. **Congr-Free Pattern Simplification Macros**: `eval_pat_tree`, `eval_pat_simp`, `bind_opt`,
   `req_*`, and `prep_*` tactics using `dsimp only` + targeted `rw` so zero `evalTheoryOp?` or
   `isSimplePat` match/congruence equations leak into public `.olean` artifacts.
4. **Bounded `"CPCR"` ROM Packaging**: `ruleCodeBounded`, `encodeRom_isSome_of_bounded`, and
   `encodeVerifiedRom_getD_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl

/-! ## 1. Fast Pattern Evaluator & Algebraic Option Helpers -/

@[expose] public section

mutual

def isSimplePat : Pat → Bool
  | .var _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ | .const _ => true
  | .withGuard _ body => isSimplePat body
  | .app _ args => isSimplePatList args
  | .wild _ | .appv _ _ _ | .list _ => false

def isSimplePatList : List Pat → Bool
  | [] => true
  | p :: ps => isSimplePat p && isSimplePatList ps

end

def asIntDyn? {R : Type} {U D : Nat → Type} :
    Option (DynVal R U D) → Option (DynVal R U D)
  | some ⟨.int, z⟩ => some ⟨.int, z⟩
  | _ => none

noncomputable def optApp1 {α β : Type} (f : α → Option β) : Option α → Option β
  | some a => f a
  | none => none

noncomputable def optApp2 {α β γ : Type} (f : α → β → Option γ) :
    Option α → Option β → Option γ
  | some a, some b => f a b
  | _, _ => none

noncomputable def optApp3 {α β γ δ : Type} (f : α → β → γ → Option δ) :
    Option α → Option β → Option γ → Option δ
  | some a, some b, some c => f a b c
  | _, _, _ => none

def ruleCodeBounded (r : Rule) : Bool :=
  let len := (encodeInstrsWords (compileRuleInstrs r)).length
  len < 400 && r.nPrem < 256 && r.nList < 256

end

public section

mutual

noncomputable def evalSimplePat? (tm : TheoryModel) (si : SemInst tm) :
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

noncomputable def evalSimplePatList? (tm : TheoryModel) (si : SemInst tm) :
    List Pat → Option (List (DynVal tm.R tm.U tm.D))
  | [] => some []
  | p :: ps =>
    match evalSimplePat? tm si p, evalSimplePatList? tm si ps with
    | some v, some vs => some (v :: vs)
    | _, _ => none

end

end

mutual

private theorem patDenotes_imp_evalSimplePat?_aux {tm : TheoryModel} {si : SemInst tm} :
    ∀ {p : Pat} {v : DynVal tm.R tm.U tm.D},
      isSimplePat p = true → PatDenotes tm si p v → evalSimplePat? tm si p = some v
  | .var _, _, _, h => h
  | .num _, _, _, ⟨z, rfl, h⟩ => by
    dsimp only [evalSimplePat?]; rw [h]; rfl
  | .numx _, _, _, ⟨n, he, rfl⟩ => by
    dsimp only [evalSimplePat?]; rw [he]
  | .bvlit _ _, _, _, ⟨_, _, _, _, _, _, _, hrv, _⟩ => hrv
  | .bvx _ _ _, _, _, ⟨w, z, hb, rfl⟩ => by
    dsimp only [evalSimplePat?]; rw [hb]
  | .const _, _, _, ⟨sop, hop, hc, hev⟩ => by
    dsimp only [evalSimplePat?]; rw [hop]; dsimp only; rw [hc]; exact hev
  | .withGuard _ body, _, hs, ⟨_, hb⟩ =>
    patDenotes_imp_evalSimplePat?_aux (p := body) hs hb
  | .app _ _, _, hs, ⟨sop, dvs, hop, hp, hlist, hev⟩ => by
    have hl := patListDenotes_imp_evalSimplePatList?_aux hs hlist
    dsimp only [evalSimplePat?]; rw [hop, hl]; dsimp only; rw [hp]; exact hev
  | .wild _, _, hs, _ => by cases hs
  | .appv _ _ _, _, hs, _ => by cases hs
  | .list _, _, hs, _ => by cases hs

private theorem patListDenotes_imp_evalSimplePatList?_aux {tm : TheoryModel} {si : SemInst tm} :
    ∀ {ps : List Pat} {dvs : List (DynVal tm.R tm.U tm.D)},
      isSimplePatList ps = true → PatListDenotes tm si ps dvs →
        evalSimplePatList? tm si ps = some dvs
  | [], _, _, rfl => rfl
  | p :: ps, _, hs, ⟨dv, rest, rfl, hp, hps⟩ => by
    dsimp only [isSimplePatList] at hs
    rcases Bool.and_eq_true_iff.mp hs with ⟨hs1, hs2⟩
    have h1 := patDenotes_imp_evalSimplePat?_aux hs1 hp
    have h2 := patListDenotes_imp_evalSimplePatList?_aux hs2 hps
    dsimp only [evalSimplePatList?]; rw [h1, h2]

end

private theorem buildRomSections_of_all_bounded :
    ∀ (rules : List Rule) (curOff : Nat),
      rules.all ruleCodeBounded = true →
      curOff + 400 * rules.length < 4294967296 →
      ∃ idxWords codeWords,
        buildRomSections curOff rules = some (idxWords, codeWords) ∧
        codeWords.length ≤ 400 * rules.length
  | [], _, _, _ => ⟨[], [], rfl, Nat.zero_le _⟩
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
      simp only [decide_eq_true hcur, decide_eq_true hlen64k,
        decide_eq_true hnp, decide_eq_true hnl, Bool.and_self]
    refine ⟨romIndexEntryToWords
        { off := UInt32.ofNat curOff
          len := UInt16.ofNat (encodeInstrsWords (compileRuleInstrs r)).length
          nPrem := UInt8.ofNat r.nPrem
          nList := UInt8.ofNat r.nList } ++ idxTail,
      encodeInstrsWords (compileRuleInstrs r) ++ codeTail, ?_, ?_⟩
    · unfold buildRomSections; simp only [hcond, ↓reduceIte, htail]
    · rw [List.length_append]; simp only [List.length_cons]; omega

public section

theorem patDenotes_imp_evalSimplePat? {tm : TheoryModel} {si : SemInst tm}
    {p : Pat} {v : DynVal tm.R tm.U tm.D}
    (hs : isSimplePat p = true) (h : PatDenotes tm si p v) :
    evalSimplePat? tm si p = some v :=
  patDenotes_imp_evalSimplePat?_aux hs h

theorem optApp1_some {α β : Type} (f : α → Option β) (a : α) :
    optApp1 f (some a) = f a := rfl
theorem optApp1_none {α β : Type} (f : α → Option β) :
    optApp1 f none = none := rfl
theorem optApp2_some {α β γ : Type} (f : α → β → Option γ) (a : α) (b : β) :
    optApp2 f (some a) (some b) = f a b := rfl
theorem optApp2_none1 {α β γ : Type} (f : α → β → Option γ) (o2 : Option β) :
    optApp2 f none o2 = none := rfl
theorem optApp2_none2 {α β γ : Type} (f : α → β → Option γ) (o1 : Option α) :
    optApp2 f o1 none = none := by cases o1 <;> rfl
theorem optApp3_some {α β γ δ : Type} (f : α → β → γ → Option δ)
    (a : α) (b : β) (c : γ) : optApp3 f (some a) (some b) (some c) = f a b c := rfl
theorem optApp3_none1 {α β γ δ : Type} (f : α → β → γ → Option δ)
    (o2 : Option β) (o3 : Option γ) : optApp3 f none o2 o3 = none := rfl
theorem optApp3_none2 {α β γ δ : Type} (f : α → β → γ → Option δ)
    (o1 : Option α) (o3 : Option γ) : optApp3 f o1 none o3 = none := by cases o1 <;> rfl
theorem optApp3_none3 {α β γ δ : Type} (f : α → β → γ → Option δ)
    (o1 : Option α) (o2 : Option β) : optApp3 f o1 o2 none = none := by
  cases o1 <;> cases o2 <;> rfl

theorem asIntDyn?_none {R : Type} {U D : Nat → Type} :
    asIntDyn? (none : Option (DynVal R U D)) = none := rfl
theorem asIntDyn?_int {R : Type} {U D : Nat → Type} (z : Int) :
    asIntDyn? (some (⟨.int, z⟩ : DynVal R U D)) = some ⟨.int, z⟩ := rfl
theorem asIntDyn?_ne_int {R : Type} {U D : Nat → Type} {s : SmtSort}
    (hs : s ≠ .int) (x : Value R U D s) :
    asIntDyn? (some (⟨s, x⟩ : DynVal R U D)) = none := by
  cases s <;> first | exact absurd rfl hs | rfl

theorem dyn_mk_eq {R : Type} {U D : Nat → Type} {σ : SmtSort}
    {a b : Value R U D σ} (h : a = b) :
    (⟨σ, a⟩ : DynVal R U D) = ⟨σ, b⟩ :=
  congrArg (Sigma.mk (β := Value R U D) σ) h

theorem dyn_int_eq {R : Type} {U D : Nat → Type} {a b : Int} (h : a = b) :
    (⟨.int, a⟩ : DynVal R U D) = ⟨.int, b⟩ :=
  congrArg (Sigma.mk (β := Value R U D) .int) h

theorem eval_papp1 {tm : TheoryModel} {si : SemInst tm} (op : NodeOp) (a : Pat) :
    evalSimplePat? tm si (papp op [a]) =
      if isRarePureOp op then
        optApp1 (fun d0 => evalPatPureOp? tm op [d0]) (evalSimplePat? tm si a)
      else none := by
  dsimp only [papp, evalSimplePat?, evalSimplePatList?]
  rw [NodeOp.ofUInt16?_toUInt16]
  cases evalSimplePat? tm si a <;> dsimp only <;> cases isRarePureOp op <;> rfl

theorem eval_papp2 {tm : TheoryModel} {si : SemInst tm} (op : NodeOp) (a b : Pat) :
    evalSimplePat? tm si (papp op [a, b]) =
      if isRarePureOp op then
        optApp2 (fun d0 d1 => evalPatPureOp? tm op [d0, d1])
          (evalSimplePat? tm si a) (evalSimplePat? tm si b)
      else none := by
  dsimp only [papp, evalSimplePat?, evalSimplePatList?]
  rw [NodeOp.ofUInt16?_toUInt16]
  cases evalSimplePat? tm si a <;> cases evalSimplePat? tm si b <;>
    dsimp only <;> cases isRarePureOp op <;> rfl

theorem eval_papp3 {tm : TheoryModel} {si : SemInst tm} (op : NodeOp) (a b c : Pat) :
    evalSimplePat? tm si (papp op [a, b, c]) =
      if isRarePureOp op then
        optApp3 (fun d0 d1 d2 => evalPatPureOp? tm op [d0, d1, d2])
          (evalSimplePat? tm si a) (evalSimplePat? tm si b) (evalSimplePat? tm si c)
      else none := by
  dsimp only [papp, evalSimplePat?, evalSimplePatList?]
  rw [NodeOp.ofUInt16?_toUInt16]
  cases evalSimplePat? tm si a <;> cases evalSimplePat? tm si b <;>
    cases evalSimplePat? tm si c <;> dsimp only <;> cases isRarePureOp op <;> rfl

theorem eval_var {tm : TheoryModel} {si : SemInst tm} (r : Nat) :
    evalSimplePat? tm si (.var r) = si.terms r := by rfl
theorem eval_num {tm : TheoryModel} {si : SemInst tm} (r : Nat) :
    evalSimplePat? tm si (.num r) = asIntDyn? (si.terms r) := by rfl
theorem eval_bvlit {tm : TheoryModel} {si : SemInst tm} (rv rw : Nat) :
    evalSimplePat? tm si (.bvlit rv rw) = si.terms rv := by rfl
theorem eval_withGuard {tm : TheoryModel} {si : SemInst tm} (g : Guard) (b : Pat) :
    evalSimplePat? tm si (.withGuard g b) = evalSimplePat? tm si b := by rfl
theorem eval_pTrue {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si pTrue = some ⟨.bool, True⟩ := by rfl
theorem eval_pFalse {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si pFalse = some ⟨.bool, False⟩ := by rfl
theorem eval_numx0 {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si (pnumx (eLit 0)) = some ⟨.int, 0⟩ := by rfl
theorem eval_numx1 {tm : TheoryModel} {si : SemInst tm} :
    evalSimplePat? tm si (pnumx (eLit 1)) = some ⟨.int, 1⟩ := by rfl

private theorem evalExpr_eReg0 {tm : TheoryModel} {si : SemInst tm} {w : Nat}
    (hnum : si.nums 0 = some w) (hlim : w < u64Limit) :
    evalExpr si.nums (eReg 0) = some w := by
  have hmr : 0 < maxNumRegs := by decide
  have hmd : 0 < maxRpnDepth := by decide
  dsimp only [eReg, evalExpr, evalExprGo, evalExprStep]
  simp only [hmr, hmd, hlim, hnum, List.length_nil, decide_true, Bool.and_self, ↓reduceIte]
  rfl

theorem eval_bvxZero {tm : TheoryModel} {si : SemInst tm} {w : Nat}
    (hnum : si.nums 0 = some w) (hw : 0 < w) (hlim : w < u64Limit) :
    evalSimplePat? tm si (bvxZero (eReg 0)) = some ⟨.bv w, 0#w⟩ := by
  dsimp only [bvxZero, pbvx, evalSimplePat?, evalBvx]
  rw [evalExpr_eReg0 hnum hlim]
  dsimp only
  simp only [hw, ↓reduceIte]
  rfl

theorem eval_bvxOnes {tm : TheoryModel} {si : SemInst tm} {w : Nat}
    (hnum : si.nums 0 = some w) (hw : 0 < w) (hlim : w < u64Limit) :
    evalSimplePat? tm si (bvxOnes (eReg 0)) = some ⟨.bv w, BitVec.allOnes w⟩ := by
  rw [← bvOfNat_ones_eq_allOnes]
  dsimp only [bvxOnes, pbvx, evalSimplePat?, evalBvx]
  rw [evalExpr_eReg0 hnum hlim]
  dsimp only
  simp only [hw, ↓reduceIte]

theorem eval_bvxOne {tm : TheoryModel} {si : SemInst tm} {w : Nat}
    (hnum : si.nums 0 = some w) (hw : 0 < w) (hlim : w < u64Limit) :
    evalSimplePat? tm si (bvxVal (eLit 1) (eReg 0)) = some ⟨.bv w, BitVec.ofNat w 1⟩ := by
  have h2 : (2 : Nat) ≤ 2 ^ w := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) hw
  have hpowCast : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
  have h1lt : Int.ofNat 1 < (2 : Int) ^ w := by
    change (1 : Int) < (2 : Int) ^ w; rw [hpowCast]; omega
  have he1 : evalExpr si.nums (eLit 1) = some 1 := rfl
  dsimp only [bvxVal, pbvx, evalSimplePat?, evalBvx]
  rw [evalExpr_eReg0 hnum hlim, he1]
  dsimp only
  simp only [hw, h1lt, ↓reduceIte]
  rfl

theorem castDynVal?_same {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (x : Value R U D σ) : castDynVal? σ ⟨σ, x⟩ = some x := by
  simp only [castDynVal?, ↓reduceDIte]

theorem castDynVal?_diff {R : Type} {U D : Nat → Type} {σ σ' : SmtSort}
    (hne : σ' ≠ σ) (x : Value R U D σ') : castDynVal? σ ⟨σ', x⟩ = none := by
  simp only [castDynVal?, hne, ↓reduceDIte]

theorem foldLeft1_pair {α : Type} (op : α → α → α) (u a b : α) :
    foldLeft1 op u [a, b] = op a b := by
  unfold foldLeft1; unfold foldLeft1; rfl

/-! ## 2. Semantic Guard Extractors & Bounded ROM Packaging -/

theorem sg_gReal {tm : TheoryModel} {si : SemInst tm} {r : Nat} :
    SemGuardHolds tm si (gReal r) ↔ ∃ x : tm.R, si.terms r = some ⟨.real, x⟩ := by
  simp only [gReal, semGuardHolds_sort_real_iff]
  exact ⟨fun ⟨⟨s, v⟩, h, hs⟩ => by subst hs; exact ⟨v, h⟩,
    fun ⟨x, h⟩ => ⟨⟨.real, x⟩, h, rfl⟩⟩

theorem sg_gInt {tm : TheoryModel} {si : SemInst tm} {r : Nat} :
    SemGuardHolds tm si (gInt r) ↔ ∃ x : Int, si.terms r = some ⟨.int, x⟩ := by
  simp only [gInt, semGuardHolds_sort_int_iff]
  exact ⟨fun ⟨⟨s, v⟩, h, hs⟩ => by subst hs; exact ⟨v, h⟩,
    fun ⟨x, h⟩ => ⟨⟨.int, x⟩, h, rfl⟩⟩

theorem sg_gLitPos_int {tm : TheoryModel} {si : SemInst tm} {r : Nat} {c : Int}
    (hr : si.terms r = some ⟨.int, c⟩) :
    SemGuardHolds tm si (gLitPos r) → 0 < c := by
  simp only [gLitPos, semGuardHolds_glit_iff, hr, Option.some.injEq,
    SemLitVal, evalLitPred, decide_eq_true_eq]
  rintro ⟨dv, w, z, rfl, (⟨_, h⟩ | ⟨_, _, _, h⟩), hz⟩
  · cases eq_of_heq (Sigma.mk.inj h).2; exact hz
  · cases (Sigma.mk.inj h).1

theorem sg_gLitNeg_int {tm : TheoryModel} {si : SemInst tm} {r : Nat} {c : Int}
    (hr : si.terms r = some ⟨.int, c⟩) :
    SemGuardHolds tm si (gLitNeg r) → c < 0 := by
  simp only [gLitNeg, semGuardHolds_glit_iff, hr, Option.some.injEq,
    SemLitVal, evalLitPred, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rintro ⟨dv, w, z, rfl, (⟨_, h⟩ | ⟨_, _, _, h⟩), _, hz⟩
  · cases eq_of_heq (Sigma.mk.inj h).2; exact hz
  · cases (Sigma.mk.inj h).1

theorem sg_gLitZero_bv {tm : TheoryModel} {si : SemInst tm} {rv w : Nat}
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

theorem sg_gLitOne_bv {tm : TheoryModel} {si : SemInst tm} {rv w : Nat}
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

theorem sg_gLitOdd_bv {tm : TheoryModel} {si : SemInst tm} {rv w : Nat}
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

theorem encodeRom_isSome_of_bounded {rules : List Rule}
    (hlen : rules.length < 1000)
    (hall : rules.all ruleCodeBounded = true) :
    (encodeRom rules).isSome = true := by
  have hlen32 : rules.length < 4294967296 := by omega
  have hbound : 0 + 400 * rules.length < 4294967296 := by omega
  rcases buildRomSections_of_all_bounded rules 0 hall hbound with
    ⟨idxWords, codeWords, hsec, hclen⟩
  have hclen32 : codeWords.length < 4294967296 := by omega
  unfold encodeRom
  simp only [hlen32, ↓reduceIte, hsec, hclen32, Option.isSome_some]

theorem encodeVerifiedRom_getD_sound {vrs : List VerifiedRule}
    (hs : (encodeVerifiedRom vrs).isSome = true) :
    SemRomSound ((encodeVerifiedRom vrs).getD ByteArray.empty) := by
  cases h : encodeVerifiedRom vrs with
  | none => rw [h] at hs; cases hs
  | some rom => exact encodeVerifiedRom_sound h

/-! ## 3. Congr-Free Rule Macros & Pattern Evaluation Tactics -/

private meta def mkSimpLelems (nms : Array Lean.Name) :
    Lean.MacroM (Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma)) :=
  nms.mapM fun nm => `(Lean.Parser.Tactic.simpLemma| $(Lean.mkCIdent nm):ident)

private meta def theoryWfNames : Array Lean.Name := #[
  ``RewriteRule.theoryWf, ``Rule.theoryWf, ``mkRule, ``mkRewriteRule,
  ``pvar, ``pwild, ``plist, ``pnum, ``pnumx, ``pbvlit, ``pbvx, ``pguard, ``withBvWidth, ``withNumv,
  ``bvxVal, ``bvxZero, ``bvxOnes, ``papp, ``pappv,
  ``pTrue, ``pFalse, ``pNot, ``pImp, ``pAnd2, ``pOr2, ``pEq, ``pIte,
  ``pBvNeg, ``pBvAdd2, ``pBvMul2, ``pBvSub, ``pBvAddV, ``pBvMulV,
  ``pIntNeg, ``pIntAbs, ``pIntPow2, ``pIntLog2,
  ``pIntAdd2, ``pIntSub, ``pIntMul2, ``pIntDivTotal, ``pIntModTotal,
  ``pIntLe, ``pIntLt, ``pIntGe, ``pIntGt, ``pIntAddV, ``pIntMulV,
  ``pat_theoryWf_var, ``pat_theoryWf_wild, ``pat_theoryWf_list, ``pat_theoryWf_num,
  ``pat_theoryWf_numx, ``pat_theoryWf_bvlit, ``pat_theoryWf_bvx, ``pat_theoryWf_withGuard,
  ``pat_theoryWf_const_op, ``pat_theoryWf_app_op, ``pat_theoryWf_appv_op,
  ``List.all_cons, ``List.all_nil
]

private meta def evalPatTreeNames : Array Lean.Name := #[
  ``pNot, ``pImp, ``pAnd2, ``pOr2, ``pEq, ``pIte, ``pguard, ``withBvWidth,
  ``pIntNeg, ``pIntAbs, ``pIntPow2, ``pIntLog2, ``pIntAdd2, ``pIntSub, ``pIntMul2,
  ``pIntDivTotal, ``pIntModTotal, ``pIntLe, ``pIntLt, ``pIntGe, ``pIntGt,
  ``pBvNeg, ``pBvAdd2, ``pBvSub, ``pBvMul2, ``pvar, ``pnum, ``pbvlit,
  ``eval_var, ``eval_num, ``eval_bvlit, ``eval_withGuard,
  ``eval_pTrue, ``eval_pFalse, ``eval_numx0, ``eval_numx1,
  ``eval_papp1, ``eval_papp2, ``eval_papp3
]

private meta def evalOpsDsimpNames : Array Lean.Name := #[
  ``Ops.Core.smtPurify, ``Ops.Core.smtNot, ``Ops.Core.smtAnd, ``Ops.Core.smtOr, ``Ops.Core.smtImp,
  ``Ops.Ints.intNeg, ``Ops.Ints.intAdd, ``Ops.Ints.intSub, ``Ops.Ints.intMul,
  ``Ops.Ints.intLe, ``Ops.Ints.intLt, ``Ops.Ints.intGe, ``Ops.Ints.intGt,
  ``Ops.Ints.intDiv, ``Ops.Ints.intMod, ``Model.intDiv, ``Model.intMod,
  ``Ops.Reals.realNeg, ``Ops.Reals.realAdd, ``Ops.Reals.realSub, ``Ops.Reals.realMul,
  ``Ops.Reals.realDivTotal, ``Ops.Reals.realDiv, ``Model.realDiv,
  ``Ops.Reals.realLe, ``Ops.Reals.realLt, ``Ops.Reals.realGe, ``Ops.Reals.realGt,
  ``Ops.Reals.toReal, ``Ops.Reals.toInt, ``Ops.Reals.isInt,
  ``Value
]

syntax "kit_theory_wf" : tactic
syntax "kit_dsimp_core" : tactic
syntax "kit_dsimp_ops" : tactic
syntax "kit_dsimp_step_at" ident : tactic
syntax "kit_dsimp_at" ident : tactic
syntax "kit_fin_at" ident : tactic
syntax "eval_pat_tree" : tactic
syntax "eval_pat_simp" : tactic
syntax "rare_bind" ident (colGt (ident <|> num))* : tactic
syntax "rare_prep" ident (colGt (ident <|> num))* : tactic

macro_rules
  | `(tactic| kit_theory_wf) => do
      let lems ← mkSimpLelems theoryWfNames
      `(tactic| (simp only [$[$lems],*]; rfl))
  | `(tactic| kit_dsimp_core) =>
      `(tactic| try dsimp only [optApp1, optApp2, optApp3, asIntDyn?, castDynList?, foldLeft1,
          Bind.bind] at *)
  | `(tactic| kit_dsimp_ops) => do
      let lems ← mkSimpLelems evalOpsDsimpNames
      `(tactic| try dsimp only [$[$lems],*] at *)
  | `(tactic| kit_dsimp_step_at $h:ident) =>
      `(tactic| try dsimp only [optApp1, optApp2, optApp3, castDynList?, foldLeft1,
          Bind.bind] at $h:ident)
  | `(tactic| kit_dsimp_at $h:ident) =>
      `(tactic| (
        kit_dsimp_step_at $h:ident
        try delta evalPatPureOp? evalTheoryOp? Option.bind at $h:ident
        kit_dsimp_step_at $h:ident
        try delta Option.bind at $h:ident
        kit_dsimp_step_at $h:ident))
  | `(tactic| kit_fin_at $h:ident) =>
      `(tactic| (
        try simp only [optApp1_none, optApp2_none1, optApp2_none2,
          optApp3_none1, optApp3_none2, optApp3_none3] at $h:ident
        cases $h:ident))

private meta def elabKitRewrite (n : Lean.TSyntax `ident)
    (pPrems? : Option (Lean.TSyntax `term)) (pLhs pRhs : Lean.TSyntax `term)
    (pGuards? : Option (Lean.TSyntax `term))
    (tac : Lean.TSyntax ``Lean.Parser.Tactic.tacticSeq) : Lean.MacroM Lean.Syntax.Command := do
  let prems ← match pPrems? with | some p => pure p | none => `([])
  let guards ← match pGuards? with | some g => pure g | none => `([])
  `(def $n : VerifiedRewriteRule :=
      verifyRewriteRule (mkRewriteRule $pLhs $pRhs $prems $guards)
        (by decide) (by kit_theory_wf) (by $tac))

private meta def elabKitStep (n : Lean.TSyntax `ident)
    (pPrems? : Option (Lean.TSyntax `term)) (pConcl : Lean.TSyntax `term)
    (pGuards? : Option (Lean.TSyntax `term))
    (tac : Lean.TSyntax ``Lean.Parser.Tactic.tacticSeq) : Lean.MacroM Lean.Syntax.Command := do
  let prems ← match pPrems? with | some p => pure p | none => `([])
  let guards ← match pGuards? with | some g => pure g | none => `([])
  `(def $n : VerifiedRule :=
      verifyRule (mkRule $pConcl $prems $guards)
        (by decide) (by kit_theory_wf) (by $tac))

macro "kit_rewrite" n:ident ":" l:term "↦" r:term "by" t:tacticSeq : command =>
  elabKitRewrite n none l r none t
macro "kit_rewrite" n:ident ":" l:term "↦" r:term "with" g:term "by" t:tacticSeq : command =>
  elabKitRewrite n none l r (some g) t
macro "kit_rewrite" n:ident ":" p:term "⊢" l:term "↦" r:term "by" t:tacticSeq : command =>
  elabKitRewrite n (some p) l r none t
macro "kit_rewrite" n:ident ":" p:term "⊢" l:term "↦" r:term "with" g:term "by" t:tacticSeq :
    command =>
  elabKitRewrite n (some p) l r (some g) t

macro "kit_step" n:ident ":" c:term "by" t:tacticSeq : command =>
  elabKitStep n none c none t
macro "kit_step" n:ident ":" c:term "with" g:term "by" t:tacticSeq : command =>
  elabKitStep n none c (some g) t
macro "kit_step" n:ident ":" p:term "⊢" c:term "by" t:tacticSeq : command =>
  elabKitStep n (some p) c none t
macro "kit_step" n:ident ":" p:term "⊢" c:term "with" g:term "by" t:tacticSeq : command =>
  elabKitStep n (some p) c (some g) t

macro_rules
  | `(tactic| eval_pat_tree) => do
      let lems ← mkSimpLelems evalPatTreeNames
      `(tactic| (
        try dsimp only [mkRule, mkRewriteRule] at *
        try simp only [$[$lems],*] at *
        try delta isRarePureOp at *
        try dsimp only at *
        try simp only [↓reduceIte] at *))

macro_rules
  | `(tactic| eval_pat_simp) =>
      `(tactic| (
        eval_pat_tree
        kit_dsimp_core
        try delta evalPatPureOp? evalTheoryOp? at *
        kit_dsimp_core
        kit_dsimp_ops
        try delta Option.bind at *
        kit_dsimp_core
        try delta Option.bind at *
        try dsimp only [foldLeft1, Value] at *
        repeat (
          rw [castDynVal?_same] at *
          try delta Option.bind at *
          kit_dsimp_core
          try delta evalPatPureOp? evalTheoryOp? Option.bind at *
          kit_dsimp_core
          try delta Option.bind at *
          try dsimp only [foldLeft1, Value] at *)
        try simp only [foldLeft1_pair, RealField.ofInt_zero, RealField.ofInt_one,
          Option.some.injEq] at *
        kit_dsimp_ops
        try delta dynHolds at *))

private meta def mkReqSortCore (s x hEval : Lean.TSyntax `ident)
    (targetSort : Lean.TSyntax `term) : Lean.MacroM (Lean.TSyntax `tactic) :=
  `(tactic| (
    by_cases _hs : $s = $targetSort
    rotate_left
    focus (
      exfalso
      have _hsSymm : ¬ ($targetSort = $s) := fun _h => _hs _h.symm
      try simp only [optApp1_some, optApp1_none,
        optApp2_some, optApp2_none1, optApp2_none2,
        optApp3_some, optApp3_none1, optApp3_none2, optApp3_none3,
        asIntDyn?_none, asIntDyn?_int, asIntDyn?_ne_int _hs] at $hEval:ident
      kit_dsimp_at $hEval:ident
      repeat (
        (first
          | rw [castDynVal?_same] at $hEval:ident
          | rw [castDynVal?_diff _hs] at $hEval:ident
          | rw [castDynVal?_diff _hsSymm] at $hEval:ident)
        kit_dsimp_at $hEval:ident)
      kit_fin_at $hEval:ident)
    subst _hs
    try dsimp only [Value] at $x:ident))

private meta def mkPrepRw (si eL eR : Lean.TSyntax `ident)
    (bindTac : Lean.TSyntax `tactic) : Lean.MacroM (Lean.TSyntax `tactic) :=
  `(tactic| (
    intro tm $si:ident _ _ vL vR hL hR _
    letI : RealField tm.R := tm.realField
    have $eL:ident := patDenotes_imp_evalSimplePat? (by decide) hL
    have $eR:ident := patDenotes_imp_evalSimplePat? (by decide) hR
    $bindTac
    eval_pat_simp; rw [← $eL:ident, ← $eR:ident]))

private meta def mkPrepStep (si eC : Lean.TSyntax `ident)
    (bindTac : Lean.TSyntax `tactic) : Lean.MacroM (Lean.TSyntax `tactic) :=
  `(tactic| (
    intro tm $si:ident _ _ _ hc
    letI : RealField tm.R := tm.realField
    have $eC:ident := patDenotes_imp_evalSimplePat? (by decide) hc
    $bindTac
    eval_pat_simp; rw [← $eC:ident]))

private meta def asIdent (s : Lean.TSyntax [`ident, `num]) : Lean.TSyntax `ident :=
  ⟨s.raw⟩

private meta def asNum (s : Lean.TSyntax [`ident, `num]) : Lean.TSyntax `num :=
  ⟨s.raw⟩

private meta def mkBindOpt (si : Lean.TSyntax `ident) (idx : Lean.TSyntax `num)
    (s x hEval : Lean.TSyntax `ident) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let sP ← `(Lean.Parser.Tactic.rcasesPatLo| $s:ident)
  let xP ← `(Lean.Parser.Tactic.rcasesPatLo| $x:ident)
  `(tactic| (
    eval_pat_tree
    generalize _hReg : SemInst.terms $si $idx = _rv at *
    rcases _rv with _ | ⟨$sP, $xP⟩
    focus (
      exfalso
      simp only [optApp1_some, optApp1_none,
        optApp2_some, optApp2_none1, optApp2_none2,
        optApp3_some, optApp3_none1, optApp3_none2, optApp3_none3,
        asIntDyn?_none] at $hEval:ident
      cases $hEval:ident)))

private meta def mkBindTypedList (si hE : Lean.TSyntax `ident)
    (specs : Array (Lean.TSyntax `num × Lean.TSyntax `ident × Lean.Name)) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  let mut tacs : Array (Lean.TSyntax `tactic) := #[]
  let mut sNames : Array (Lean.TSyntax `ident) := #[]
  for k in [0:specs.size] do
    let (idx, x, _) := specs[k]!
    let s := Lean.mkIdent (Lean.Name.mkSimple s!"_s{k}")
    sNames := sNames.push s
    tacs := tacs.push (← mkBindOpt si idx s x hE)
  for k in [0:specs.size] do
    let (_, x, tag) := specs[k]!
    let s := sNames[k]!
    let sortTerm ←
      if tag == `real then `(SmtSort.real)
      else if tag == `bool then `(SmtSort.bool)
      else `(SmtSort.int)
    tacs := tacs.push (← mkReqSortCore s x hE sortTerm)
  `(tactic| ($[$tacs]*))

private meta def mkBindBvFirst (s w x hEval : Lean.TSyntax `ident) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  let wP ← `(rcasesPat| $w:ident)
  `(tactic| (
    rcases $s:ident with _ | _ | _ | $wP | _ | _ | _ | _ | _ | _ <;>
      try (
        exfalso; kit_dsimp_at $hEval:ident
        repeat (rw [castDynVal?_same] at $hEval:ident; kit_dsimp_at $hEval:ident)
        kit_fin_at $hEval:ident; done)
    try dsimp only [Value] at $x:ident))

private meta def mkBindBvEq (s w x hEval : Lean.TSyntax `ident) :
    Lean.MacroM (Lean.TSyntax `tactic) :=
  `(tactic| (
    by_cases _hs : $s:ident = SmtSort.bv $w
    rotate_left
    focus (
      exfalso
      have _hsSymm : ¬ (SmtSort.bv $w = $s:ident) := fun h => _hs h.symm
      kit_dsimp_at $hEval:ident
      repeat (
        (first
          | rw [castDynVal?_same] at $hEval:ident
          | rw [castDynVal?_diff _hs] at $hEval:ident
          | rw [castDynVal?_diff _hsSymm] at $hEval:ident)
        kit_dsimp_at $hEval:ident)
      first
        | (kit_fin_at $hEval:ident; done)
        | (cases $s:ident <;> (
            kit_dsimp_at $hEval:ident
            repeat (
              (first
                | rw [castDynVal?_same] at $hEval:ident
                | rw [castDynVal?_diff _hs] at $hEval:ident
                | rw [castDynVal?_diff _hsSymm] at $hEval:ident)
              kit_dsimp_at $hEval:ident)
            kit_fin_at $hEval:ident)))
    subst _hs
    try dsimp only [Value] at $x:ident))

private meta def mkBindBvList (si w hE : Lean.TSyntax `ident)
    (vars : Array (Lean.TSyntax `num × Lean.TSyntax `ident)) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  let mut tacs : Array (Lean.TSyntax `tactic) := #[]
  let mut sNames : Array (Lean.TSyntax `ident) := #[]
  for k in [0:vars.size] do
    let (idx, x) := vars[k]!
    let s := Lean.mkIdent (Lean.Name.mkSimple s!"_sb{k}")
    sNames := sNames.push s
    tacs := tacs.push (← mkBindOpt si idx s x hE)
  for k in [0:vars.size] do
    let (_, x) := vars[k]!
    let s := sNames[k]!
    if k == 0 then
      tacs := tacs.push (← mkBindBvFirst s w x hE)
    else
      tacs := tacs.push (← mkBindBvEq s w x hE)
  `(tactic| ($[$tacs]*))

macro_rules
  | `(tactic| rare_bind $mode:ident $args*) => do
      let m := mode.getId.eraseMacroScopes
      if m == `opt && args.size == 5 then
        mkBindOpt (asIdent args[0]!) (asNum args[1]!) (asIdent args[2]!)
          (asIdent args[3]!) (asIdent args[4]!)
      else if m == `int && args.size == 3 then
        mkReqSortCore (asIdent args[0]!) (asIdent args[1]!) (asIdent args[2]!) (← `(SmtSort.int))
      else if m == `real && args.size == 3 then
        mkReqSortCore (asIdent args[0]!) (asIdent args[1]!) (asIdent args[2]!) (← `(SmtSort.real))
      else if m == `bool && args.size == 3 then
        mkReqSortCore (asIdent args[0]!) (asIdent args[1]!) (asIdent args[2]!) (← `(SmtSort.bool))
      else if m == `bvFirst && args.size == 4 then
        mkBindBvFirst (asIdent args[0]!) (asIdent args[1]!) (asIdent args[2]!) (asIdent args[3]!)
      else if m == `bv && args.size == 4 then
        mkBindBvEq (asIdent args[0]!) (asIdent args[1]!) (asIdent args[2]!) (asIdent args[3]!)
      else if m == `int1 && args.size == 4 then
        mkBindTypedList (asIdent args[0]!) (asIdent args[3]!)
          #[(asNum args[1]!, asIdent args[2]!, `int)]
      else if m == `int2 && args.size == 6 then
        mkBindTypedList (asIdent args[0]!) (asIdent args[5]!)
          #[(asNum args[1]!, asIdent args[2]!, `int), (asNum args[3]!, asIdent args[4]!, `int)]
      else if m == `real1 && args.size == 4 then
        mkBindTypedList (asIdent args[0]!) (asIdent args[3]!)
          #[(asNum args[1]!, asIdent args[2]!, `real)]
      else if m == `real2 && args.size == 6 then
        mkBindTypedList (asIdent args[0]!) (asIdent args[5]!)
          #[(asNum args[1]!, asIdent args[2]!, `real), (asNum args[3]!, asIdent args[4]!, `real)]
      else if m == `intReal && args.size == 6 then
        mkBindTypedList (asIdent args[0]!) (asIdent args[5]!)
          #[(asNum args[1]!, asIdent args[2]!, `int), (asNum args[3]!, asIdent args[4]!, `real)]
      else
        Lean.Macro.throwUnsupported

macro_rules
  | `(tactic| rare_prep $mode:ident $args*) => do
      let m := mode.getId.eraseMacroScopes
      let si ← `(ident| _si)
      let eL ← `(ident| _eL)
      let eR ← `(ident| _eR)
      let eC ← `(ident| _eC)
      if m == `int1 && args.size == 2 then
        mkPrepRw si eL eR (← mkBindTypedList si eL #[(asNum args[0]!, asIdent args[1]!, `int)])
      else if m == `int2 && args.size == 4 then
        mkPrepRw si eL eR (← mkBindTypedList si eL
          #[(asNum args[0]!, asIdent args[1]!, `int), (asNum args[2]!, asIdent args[3]!, `int)])
      else if m == `int3L && args.size == 6 then
        mkPrepRw si eL eR (← mkBindTypedList si eL
          #[(asNum args[0]!, asIdent args[1]!, `int), (asNum args[2]!, asIdent args[3]!, `int),
            (asNum args[4]!, asIdent args[5]!, `int)])
      else if m == `int3R && args.size == 6 then
        mkPrepRw si eL eR (← mkBindTypedList si eR
          #[(asNum args[0]!, asIdent args[1]!, `int), (asNum args[2]!, asIdent args[3]!, `int),
            (asNum args[4]!, asIdent args[5]!, `int)])
      else if m == `real1 && args.size == 2 then
        mkPrepRw si eL eR (← mkBindTypedList si eL #[(asNum args[0]!, asIdent args[1]!, `real)])
      else if m == `real2 && args.size == 4 then
        mkPrepRw si eL eR (← mkBindTypedList si eL
          #[(asNum args[0]!, asIdent args[1]!, `real), (asNum args[2]!, asIdent args[3]!, `real)])
      else if m == `real3L && args.size == 6 then
        mkPrepRw si eL eR (← mkBindTypedList si eL
          #[(asNum args[0]!, asIdent args[1]!, `real), (asNum args[2]!, asIdent args[3]!, `real),
            (asNum args[4]!, asIdent args[5]!, `real)])
      else if m == `real3R && args.size == 6 then
        mkPrepRw si eL eR (← mkBindTypedList si eR
          #[(asNum args[0]!, asIdent args[1]!, `real), (asNum args[2]!, asIdent args[3]!, `real),
            (asNum args[4]!, asIdent args[5]!, `real)])
      else if m == `intReal && args.size == 4 then
        mkPrepRw si eL eR (← mkBindTypedList si eL
          #[(asNum args[0]!, asIdent args[1]!, `int), (asNum args[2]!, asIdent args[3]!, `real)])
      else if m == `bv1 && args.size == 3 then
        mkPrepRw si eL eR
          (← mkBindBvList si (asIdent args[0]!) eL #[(asNum args[1]!, asIdent args[2]!)])
      else if m == `bv2 && args.size == 5 then
        mkPrepRw si eL eR (← mkBindBvList si (asIdent args[0]!) eL
          #[(asNum args[1]!, asIdent args[2]!), (asNum args[3]!, asIdent args[4]!)])
      else if m == `bv3L && args.size == 7 then
        mkPrepRw si eL eR (← mkBindBvList si (asIdent args[0]!) eL
          #[(asNum args[1]!, asIdent args[2]!), (asNum args[3]!, asIdent args[4]!),
            (asNum args[5]!, asIdent args[6]!)])
      else if m == `bv3R && args.size == 7 then
        mkPrepRw si eL eR (← mkBindBvList si (asIdent args[0]!) eR
          #[(asNum args[1]!, asIdent args[2]!), (asNum args[3]!, asIdent args[4]!),
            (asNum args[5]!, asIdent args[6]!)])
      else if m == `stepInt1 && args.size == 2 then
        mkPrepStep si eC (← mkBindTypedList si eC #[(asNum args[0]!, asIdent args[1]!, `int)])
      else if m == `stepInt2 && args.size == 4 then
        mkPrepStep si eC (← mkBindTypedList si eC
          #[(asNum args[0]!, asIdent args[1]!, `int), (asNum args[2]!, asIdent args[3]!, `int)])
      else if m == `stepReal1 && args.size == 2 then
        mkPrepStep si eC (← mkBindTypedList si eC #[(asNum args[0]!, asIdent args[1]!, `real)])
      else if m == `stepReal2 && args.size == 4 then
        mkPrepStep si eC (← mkBindTypedList si eC
          #[(asNum args[0]!, asIdent args[1]!, `real), (asNum args[2]!, asIdent args[3]!, `real)])
      else
        Lean.Macro.throwUnsupported

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
