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

noncomputable def bvUnApp {R : Type} {U D : Nat → Type}
    (f : ∀ {w : Nat}, BitVec w → BitVec w) :
    DynVal R U D → Option (DynVal R U D)
  | ⟨.bv w, x⟩ => some ⟨.bv w, f x⟩
  | _ => none

noncomputable def bvBinApp {R : Type} {U D : Nat → Type}
    (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) :
    DynVal R U D → DynVal R U D → Option (DynVal R U D)
  | ⟨.bv w, x⟩, dv2 => Option.bind (castDynVal? (.bv w) dv2) fun y => some ⟨.bv w, f x y⟩
  | _, _ => none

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

end

private theorem evalExpr_eReg0 {tm : TheoryModel} {si : SemInst tm} {w : Nat}
    (hnum : si.nums 0 = some w) (hlim : w < u64Limit) :
    evalExpr si.nums (eReg 0) = some w := by
  have hmr : 0 < maxNumRegs := by decide
  have hmd : 0 < maxRpnDepth := by decide
  dsimp only [eReg, evalExpr, evalExprGo, evalExprStep]
  simp only [hmr, hmd, hlim, hnum, List.length_nil, decide_true, Bool.and_self, ↓reduceIte]
  rfl

public section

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

theorem dynHolds_bool {R : Type} {U D : Nat → Type} (P : Prop) :
    dynHolds (⟨.bool, P⟩ : DynVal R U D) = P := rfl

theorem eval_papp1_of_pure {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    (hop : isRarePureOp op = true) (a : Pat) :
    evalSimplePat? tm si (papp op [a]) =
      optApp1 (fun d0 => evalPatPureOp? tm op [d0]) (evalSimplePat? tm si a) := by
  rw [eval_papp1, hop]; rfl

theorem eval_papp2_of_pure {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    (hop : isRarePureOp op = true) (a b : Pat) :
    evalSimplePat? tm si (papp op [a, b]) =
      optApp2 (fun d0 d1 => evalPatPureOp? tm op [d0, d1])
        (evalSimplePat? tm si a) (evalSimplePat? tm si b) := by
  rw [eval_papp2, hop]; rfl

theorem eval_papp3_of_pure {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    (hop : isRarePureOp op = true) (a b c : Pat) :
    evalSimplePat? tm si (papp op [a, b, c]) =
      optApp3 (fun d0 d1 d2 => evalPatPureOp? tm op [d0, d1, d2])
        (evalSimplePat? tm si a) (evalSimplePat? tm si b) (evalSimplePat? tm si c) := by
  rw [eval_papp3, hop]; rfl

theorem Option_bind_some {α β : Type} (a : α) (f : α → Option β) :
    Option.bind (some a) f = f a := rfl
theorem Option_bind_none {α β : Type} (f : α → Option β) :
    Option.bind none f = none := rfl
theorem Option_bind_const_none {α β : Type} (o : Option α) :
    Option.bind o (fun _ => (none : Option β)) = none := by cases o <;> rfl
theorem Option_bind_assoc {α β γ : Type} (o : Option α) (f : α → Option β)
    (g : β → Option γ) :
    Option.bind (Option.bind o f) g = Option.bind o (fun a => Option.bind (f a) g) := by
  cases o <;> rfl

theorem optApp1_bind {α β γ : Type} (f : β → Option γ) (o : Option α) (g : α → Option β) :
    optApp1 f (Option.bind o g) = Option.bind o (fun a => optApp1 f (g a)) := by
  cases o <;> rfl
theorem optApp2_bind1 {α β γ δ : Type} (f : β → γ → Option δ)
    (o1 : Option α) (g : α → Option β) (o2 : Option γ) :
    optApp2 f (Option.bind o1 g) o2 = Option.bind o1 (fun a => optApp2 f (g a) o2) := by
  cases o1 <;> rfl
theorem optApp2_bind2 {α β γ δ : Type} (f : α → γ → Option δ)
    (o1 : Option α) (o2 : Option β) (g : β → Option γ) :
    optApp2 f o1 (Option.bind o2 g) = Option.bind o2 (fun b => optApp2 f o1 (g b)) := by
  cases o1 <;> cases o2 <;> rfl
theorem optApp3_bind1 {α β γ δ ε : Type} (f : β → γ → δ → Option ε)
    (o1 : Option α) (g : α → Option β) (o2 : Option γ) (o3 : Option δ) :
    optApp3 f (Option.bind o1 g) o2 o3 = Option.bind o1 (fun a => optApp3 f (g a) o2 o3) := by
  cases o1 <;> rfl
theorem optApp3_bind2 {α β γ δ ε : Type} (f : α → γ → δ → Option ε)
    (o1 : Option α) (o2 : Option β) (g : β → Option γ) (o3 : Option δ) :
    optApp3 f o1 (Option.bind o2 g) o3 = Option.bind o2 (fun b => optApp3 f o1 (g b) o3) := by
  cases o1 <;> cases o2 <;> rfl
theorem optApp3_bind3 {α β γ δ ε : Type} (f : α → β → δ → Option ε)
    (o1 : Option α) (o2 : Option β) (o3 : Option γ) (g : γ → Option δ) :
    optApp3 f o1 o2 (Option.bind o3 g) = Option.bind o3 (fun c => optApp3 f o1 o2 (g c)) := by
  cases o1 <;> cases o2 <;> cases o3 <;> rfl

theorem bvUnApp_bv {R : Type} {U D : Nat → Type}
    (f : ∀ {w : Nat}, BitVec w → BitVec w) (w : Nat) (x : BitVec w) :
    bvUnApp (R := R) (U := U) (D := D) f ⟨.bv w, x⟩ = some ⟨.bv w, f x⟩ := rfl
theorem bvUnApp_of_isBv_false {R : Type} {U D : Nat → Type}
    (f : ∀ {w : Nat}, BitVec w → BitVec w) {σ : SmtSort}
    (hs : (match σ with | .bv _ => false | _ => true) = true) (x : Value R U D σ) :
    bvUnApp (R := R) (U := U) (D := D) f ⟨σ, x⟩ = none := by
  cases σ <;> first | exact False.elim (Bool.false_ne_true hs) | rfl
theorem bvBinApp_bv {R : Type} {U D : Nat → Type}
    (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w)
    (w : Nat) (x : BitVec w) (d : DynVal R U D) :
    bvBinApp (R := R) (U := U) (D := D) f ⟨.bv w, x⟩ d =
      Option.bind (castDynVal? (.bv w) d) fun y => some ⟨.bv w, f x y⟩ := rfl
theorem bvBinApp_of_isBv_false {R : Type} {U D : Nat → Type}
    (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) {σ : SmtSort}
    (hs : (match σ with | .bv _ => false | _ => true) = true) (x : Value R U D σ)
    (d : DynVal R U D) :
    bvBinApp (R := R) (U := U) (D := D) f ⟨σ, x⟩ d = none := by
  cases σ <;> first | exact False.elim (Bool.false_ne_true hs) | rfl

theorem smtSort_bv_or_nonBv (σ : SmtSort) :
    (∃ w, σ = .bv w) ∨ (match σ with | .bv _ => false | _ => true) = true := by
  cases σ with
  | bv w => exact .inl ⟨w, rfl⟩
  | _ => exact .inr rfl

/-! ### Equational Lemmas for `evalPatPureOp?` (Core, Int, Real, BV) -/

theorem evalPatPureOp?_boolTrue {tm : TheoryModel} :
    evalPatPureOp? tm .boolTrue [] = some ⟨.bool, True⟩ := rfl
theorem evalPatPureOp?_boolFalse {tm : TheoryModel} :
    evalPatPureOp? tm .boolFalse [] = some ⟨.bool, False⟩ := rfl
theorem evalPatPureOp?_not {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .not [d0] =
      Option.bind (castDynVal? .bool d0) fun P => some ⟨.bool, ¬ P⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .bool d0 <;> rfl
theorem evalPatPureOp?_and_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .and [d0, d1] =
      Option.bind (castDynVal? .bool d0) fun P =>
      Option.bind (castDynVal? .bool d1) fun Q => some ⟨.bool, P ∧ Q⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .bool d0 <;> cases castDynVal? .bool d1 <;>
    simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_or_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .or [d0, d1] =
      Option.bind (castDynVal? .bool d0) fun P =>
      Option.bind (castDynVal? .bool d1) fun Q => some ⟨.bool, P ∨ Q⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .bool d0 <;> cases castDynVal? .bool d1 <;>
    simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_xor_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .xor [d0, d1] =
      Option.bind (castDynVal? .bool d0) fun P =>
      Option.bind (castDynVal? .bool d1) fun Q =>
      some ⟨.bool, Ops.Core.smtXor P Q⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .bool d0 <;> cases castDynVal? .bool d1 <;>
    simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_implies {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .implies [d0, d1] =
      Option.bind (castDynVal? .bool d0) fun P =>
      Option.bind (castDynVal? .bool d1) fun Q => some ⟨.bool, P → Q⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .bool d0 <;> cases castDynVal? .bool d1 <;> rfl
theorem evalPatPureOp?_eq_pair {tm : TheoryModel} {σ : SmtSort}
    (a : Value tm.R tm.U tm.D σ) (d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .eq [⟨σ, a⟩, d1] =
      Option.bind (castDynVal? σ d1) fun b => some ⟨.bool, a = b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  rw [castDynVal?_same]
  dsimp only
  cases castDynVal? σ d1 <;> rfl
theorem evalPatPureOp?_distinct_pair {tm : TheoryModel} {σ : SmtSort}
    (a : Value tm.R tm.U tm.D σ) (d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .distinct [⟨σ, a⟩, d1] =
      Option.bind (castDynVal? σ d1) fun b => some ⟨.bool, Ops.Core.smtDistinct [a, b]⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  rw [castDynVal?_same]
  dsimp only
  cases castDynVal? σ d1 <;> rfl
theorem evalPatPureOp?_ite {tm : TheoryModel} {σ : SmtSort}
    (d0 : DynVal tm.R tm.U tm.D) (t : Value tm.R tm.U tm.D σ) (d2 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .ite [d0, ⟨σ, t⟩, d2] =
      Option.bind (castDynVal? .bool d0) fun c =>
      Option.bind (castDynVal? σ d2) fun e =>
      some ⟨σ, Ops.Core.smtIte c t e⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, Bind.bind, Option.bind]
theorem evalPatPureOp?_purify {tm : TheoryModel} {σ : SmtSort} (x : Value tm.R tm.U tm.D σ) :
    evalPatPureOp? tm .purify [⟨σ, x⟩] = some ⟨σ, x⟩ := rfl

theorem evalPatPureOp?_intNegOp {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intNegOp [d0] =
      Option.bind (castDynVal? .int d0) fun a => some ⟨.int, -a⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> rfl
theorem evalPatPureOp?_intAbs {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intAbs [d0] =
      Option.bind (castDynVal? .int d0) fun a => some ⟨.int, Ops.Ints.intAbs a⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> rfl
theorem evalPatPureOp?_intPow2 {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intPow2 [d0] =
      Option.bind (castDynVal? .int d0) fun a => some ⟨.int, Ops.Ints.intPow2 a⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> rfl
theorem evalPatPureOp?_intLog2 {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intLog2 [d0] =
      Option.bind (castDynVal? .int d0) fun a => some ⟨.int, Ops.Ints.intLog2 a⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> rfl
theorem evalPatPureOp?_intIsPow2 {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intIsPow2 [d0] =
      Option.bind (castDynVal? .int d0) fun a => some ⟨.bool, Ops.Ints.intIsPow2 a⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> rfl
theorem evalPatPureOp?_intDivByZero {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intDivByZero [d0] =
      Option.bind (castDynVal? .int d0) fun a => some ⟨.int, tm.divZ a⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> rfl
theorem evalPatPureOp?_modByZero {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .modByZero [d0] =
      Option.bind (castDynVal? .int d0) fun a => some ⟨.int, tm.modZ a⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> rfl
theorem evalPatPureOp?_intAdd_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intAdd [d0, d1] =
      Option.bind (castDynVal? .int d0) fun a =>
      Option.bind (castDynVal? .int d1) fun b => some ⟨.int, a + b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> cases castDynVal? .int d1 <;>
    simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_intMul_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intMul [d0, d1] =
      Option.bind (castDynVal? .int d0) fun a =>
      Option.bind (castDynVal? .int d1) fun b => some ⟨.int, a * b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> cases castDynVal? .int d1 <;>
    simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_intSub {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intSub [d0, d1] =
      Option.bind (castDynVal? .int d0) fun a =>
      Option.bind (castDynVal? .int d1) fun b => some ⟨.int, a - b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> cases castDynVal? .int d1 <;> rfl
theorem evalPatPureOp?_intDiv {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intDiv [d0, d1] =
      Option.bind (castDynVal? .int d0) fun a =>
      Option.bind (castDynVal? .int d1) fun b =>
      some ⟨.int, if b = 0 then tm.divZ a else Int.ediv a b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> cases castDynVal? .int d1 <;> rfl
theorem evalPatPureOp?_intMod {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intMod [d0, d1] =
      Option.bind (castDynVal? .int d0) fun a =>
      Option.bind (castDynVal? .int d1) fun b =>
      some ⟨.int, if b = 0 then tm.modZ a else Int.emod a b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> cases castDynVal? .int d1 <;> rfl
theorem evalPatPureOp?_intDivTotal {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intDivTotal [d0, d1] =
      Option.bind (castDynVal? .int d0) fun a =>
      Option.bind (castDynVal? .int d1) fun b =>
      some ⟨.int, Ops.Ints.intDivTotal a b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> cases castDynVal? .int d1 <;> rfl
theorem evalPatPureOp?_intModTotal {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intModTotal [d0, d1] =
      Option.bind (castDynVal? .int d0) fun a =>
      Option.bind (castDynVal? .int d1) fun b =>
      some ⟨.int, Ops.Ints.intModTotal a b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> cases castDynVal? .int d1 <;> rfl
theorem evalPatPureOp?_intLe {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intLe [d0, d1] =
      Option.bind (castDynVal? .int d0) fun a =>
      Option.bind (castDynVal? .int d1) fun b => some ⟨.bool, a ≤ b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> cases castDynVal? .int d1 <;> rfl
theorem evalPatPureOp?_intLt {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intLt [d0, d1] =
      Option.bind (castDynVal? .int d0) fun a =>
      Option.bind (castDynVal? .int d1) fun b => some ⟨.bool, a < b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> cases castDynVal? .int d1 <;> rfl
theorem evalPatPureOp?_intGe {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intGe [d0, d1] =
      Option.bind (castDynVal? .int d0) fun a =>
      Option.bind (castDynVal? .int d1) fun b => some ⟨.bool, b ≤ a⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> cases castDynVal? .int d1 <;> rfl
theorem evalPatPureOp?_intGt {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .intGt [d0, d1] =
      Option.bind (castDynVal? .int d0) fun a =>
      Option.bind (castDynVal? .int d1) fun b => some ⟨.bool, b < a⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> cases castDynVal? .int d1 <;> rfl

theorem evalPatPureOp?_toReal {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .toReal [d0] =
      Option.bind (castDynVal? .int d0) fun a =>
      letI : RealField tm.R := tm.realField; some ⟨.real, RealField.ofInt a⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .int d0 <;> rfl
theorem evalPatPureOp?_toInt {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .toInt [d0] =
      Option.bind (castDynVal? .real d0) fun x =>
      letI : RealField tm.R := tm.realField; some ⟨.int, RealField.floor x⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> rfl
theorem evalPatPureOp?_isInt {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .isInt [d0] =
      Option.bind (castDynVal? .real d0) fun x =>
      letI : RealField tm.R := tm.realField; some ⟨.bool, RealField.isInt x⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> rfl
theorem evalPatPureOp?_realNegOp {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realNegOp [d0] =
      Option.bind (castDynVal? .real d0) fun x =>
      letI : RealField tm.R := tm.realField; some ⟨.real, -x⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> rfl
theorem evalPatPureOp?_realAbs {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realAbs [d0] =
      Option.bind (castDynVal? .real d0) fun x =>
      letI : RealField tm.R := tm.realField; some ⟨.real, Ops.Reals.realAbs x⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> rfl
theorem evalPatPureOp?_realDivByZero {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realDivByZero [d0] =
      Option.bind (castDynVal? .real d0) fun x => some ⟨.real, tm.divR x⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> rfl
theorem evalPatPureOp?_realAdd_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realAdd [d0, d1] =
      Option.bind (castDynVal? .real d0) fun x =>
      Option.bind (castDynVal? .real d1) fun y =>
      letI : RealField tm.R := tm.realField; some ⟨.real, x + y⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> cases castDynVal? .real d1 <;>
    simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_realMul_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realMul [d0, d1] =
      Option.bind (castDynVal? .real d0) fun x =>
      Option.bind (castDynVal? .real d1) fun y =>
      letI : RealField tm.R := tm.realField; some ⟨.real, x * y⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> cases castDynVal? .real d1 <;>
    simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_realSub {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realSub [d0, d1] =
      Option.bind (castDynVal? .real d0) fun x =>
      Option.bind (castDynVal? .real d1) fun y =>
      letI : RealField tm.R := tm.realField; some ⟨.real, x - y⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> cases castDynVal? .real d1 <;> rfl
theorem evalPatPureOp?_realDiv {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realDiv [d0, d1] =
      Option.bind (castDynVal? .real d0) fun x =>
      Option.bind (castDynVal? .real d1) fun y =>
      letI : RealField tm.R := tm.realField
      some ⟨.real, @ite tm.R (y = 0) (Classical.propDecidable _) (tm.divR x) (x / y)⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> cases castDynVal? .real d1 <;> rfl
theorem evalPatPureOp?_realDivTotal {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realDivTotal [d0, d1] =
      Option.bind (castDynVal? .real d0) fun x =>
      Option.bind (castDynVal? .real d1) fun y =>
      letI : RealField tm.R := tm.realField; some ⟨.real, x / y⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> cases castDynVal? .real d1 <;> rfl
theorem evalPatPureOp?_realLe {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realLe [d0, d1] =
      Option.bind (castDynVal? .real d0) fun x =>
      Option.bind (castDynVal? .real d1) fun y =>
      letI : RealField tm.R := tm.realField; some ⟨.bool, x ≤ y⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> cases castDynVal? .real d1 <;> rfl
theorem evalPatPureOp?_realLt {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realLt [d0, d1] =
      Option.bind (castDynVal? .real d0) fun x =>
      Option.bind (castDynVal? .real d1) fun y =>
      letI : RealField tm.R := tm.realField; some ⟨.bool, x < y⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> cases castDynVal? .real d1 <;> rfl
theorem evalPatPureOp?_realGe {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realGe [d0, d1] =
      Option.bind (castDynVal? .real d0) fun x =>
      Option.bind (castDynVal? .real d1) fun y =>
      letI : RealField tm.R := tm.realField; some ⟨.bool, y ≤ x⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> cases castDynVal? .real d1 <;> rfl
theorem evalPatPureOp?_realGt {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .realGt [d0, d1] =
      Option.bind (castDynVal? .real d0) fun x =>
      Option.bind (castDynVal? .real d1) fun y =>
      letI : RealField tm.R := tm.realField; some ⟨.bool, y < x⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind]
  cases castDynVal? .real d0 <;> cases castDynVal? .real d1 <;> rfl

theorem evalPatPureOp?_bvneg {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .bvneg [d0] = bvUnApp Ops.Bv.bvneg d0 := by
  rcases d0 with ⟨σ, x⟩; cases σ <;> rfl
theorem evalPatPureOp?_bvnot {tm : TheoryModel} (d0 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .bvnot [d0] = bvUnApp Ops.Bv.bvnot d0 := by
  rcases d0 with ⟨σ, x⟩; cases σ <;> rfl
theorem evalPatPureOp?_bvand_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .bvand [d0, d1] = bvBinApp Ops.Bv.bvand d0 d1 := by
  rcases d0 with ⟨σ, x⟩
  cases σ <;> try rfl
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind, bvBinApp]
  rw [castDynVal?_same]; dsimp only
  cases castDynVal? (.bv _) d1 <;> simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_bvor_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .bvor [d0, d1] = bvBinApp Ops.Bv.bvor d0 d1 := by
  rcases d0 with ⟨σ, x⟩
  cases σ <;> try rfl
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind, bvBinApp]
  rw [castDynVal?_same]; dsimp only
  cases castDynVal? (.bv _) d1 <;> simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_bvxor_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .bvxor [d0, d1] = bvBinApp Ops.Bv.bvxor d0 d1 := by
  rcases d0 with ⟨σ, x⟩
  cases σ <;> try rfl
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind, bvBinApp]
  rw [castDynVal?_same]; dsimp only
  cases castDynVal? (.bv _) d1 <;> simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_bvadd_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .bvadd [d0, d1] = bvBinApp Ops.Bv.bvadd d0 d1 := by
  rcases d0 with ⟨σ, x⟩
  cases σ <;> try rfl
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind, bvBinApp]
  rw [castDynVal?_same]; dsimp only
  cases castDynVal? (.bv _) d1 <;> simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_bvmul_pair {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .bvmul [d0, d1] = bvBinApp Ops.Bv.bvmul d0 d1 := by
  rcases d0 with ⟨σ, x⟩
  cases σ <;> try rfl
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, evalBinaryOp?, castDynList?, Bind.bind,
    Option.bind, bvBinApp]
  rw [castDynVal?_same]; dsimp only
  cases castDynVal? (.bv _) d1 <;> simp only [foldLeft1_pair] <;> rfl
theorem evalPatPureOp?_bvsub {tm : TheoryModel} (d0 d1 : DynVal tm.R tm.U tm.D) :
    evalPatPureOp? tm .bvsub [d0, d1] = bvBinApp Ops.Bv.bvsub d0 d1 := by
  rcases d0 with ⟨σ, x⟩
  cases σ <;> rfl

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
  dsimp only [gLitPos]; rw [semGuardHolds_glit_iff]; dsimp only [evalLitPred]
  simp only [hr, Option.some.injEq, SemLitVal, decide_eq_true_eq]
  rintro ⟨dv, w, z, rfl, (⟨_, h⟩ | ⟨_, _, _, h⟩), hz⟩
  · cases eq_of_heq (Sigma.mk.inj h).2; exact hz
  · cases (Sigma.mk.inj h).1

theorem sg_gLitNeg_int {tm : TheoryModel} {si : SemInst tm} {r : Nat} {c : Int}
    (hr : si.terms r = some ⟨.int, c⟩) :
    SemGuardHolds tm si (gLitNeg r) → c < 0 := by
  dsimp only [gLitNeg]; rw [semGuardHolds_glit_iff]; dsimp only [evalLitPred]
  simp only [hr, Option.some.injEq, SemLitVal, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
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
    dsimp only [evalLitPred] at hpred
    simp only [beq_iff_eq] at hpred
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
    dsimp only [evalLitPred] at hpred
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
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
    dsimp only [evalLitPred] at hpred
    simp only [beq_iff_eq] at hpred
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

end

/-! ## 3. Congr-Free Rule Macros & Pattern Evaluation Tactics -/

public section

syntax "kit_theory_wf" : tactic
syntax "kit_dsimp_core" : tactic
syntax "kit_dsimp_ops" : tactic
syntax "kit_dsimp_step_at" ident : tactic
syntax "kit_dsimp_at" ident : tactic
syntax "kit_fin_at" ident : tactic
syntax "eval_pat_tree" : tactic
syntax "eval_pat_simp_core" : tactic
syntax "eval_pat_simp" : tactic
syntax "rare_bind" ident (colGt (ident <|> num))* : tactic
syntax "rare_prep" ident (colGt (ident <|> num))* : tactic

fc_recipe! kitTheoryWfR := "rare_theory_wf"
fc_recipe! kitDsimpCoreR := "rare_kit_simp core"
fc_recipe! kitDsimpOpsR := "rare_kit_simp pure"
fc_recipe! kitDsimpAtR (h) := "rare_kit_simp at $h pure"
fc_recipe! kitFinAtR (h) := "rare_kit_simp at $h opt_none; first | done | cases $h"
fc_recipe! kitEvalPatTreeR := "rare_kit_simp dec tree"
fc_recipe! kitEvalPatSimpCoreR := "rare_kit_simp pure; try delta dynHolds at *"
fc_recipe! kitEvalPatSimpR :=
  "rare_kit_simp dec tree; rare_kit_simp pure; try delta dynHolds at *"

fc_recipe! kitBindOptR (si idx s x hEval) := "
  generalize _hReg : SemInst.terms $si $idx = _rv at *
  rcases _rv with _ | ⟨$s, $x⟩
  focus (
    exfalso
    rare_kit_simp at $hEval opt
    first | done | cases $hEval)"

fc_recipe! kitReqSortIntR (s x hEval) := "
  by_cases _hs : $s = SmtSort.int
  rotate_left
  focus (
    exfalso
    have _hsSymm : ¬ (SmtSort.int = $s) := fun _h => _hs _h.symm
    rare_kit_simp at $hEval collapse
      with [asIntDyn?_ne_int _hs, castDynVal?_diff _hs, castDynVal?_diff _hsSymm]
    first | done | cases $hEval)
  subst _hs
  try dsimp only [Value] at $x"

fc_recipe! kitReqSortR (tgt s x hEval) := "
  by_cases _hs : $s = $tgt
  rotate_left
  focus (
    exfalso
    have _hsSymm : ¬ ($tgt = $s) := fun _h => _hs _h.symm
    rare_kit_simp at $hEval collapse with [castDynVal?_diff _hs, castDynVal?_diff _hsSymm]
    first | done | cases $hEval)
  subst _hs
  try dsimp only [Value] at $x"

fc_recipe! kitBindBvFirstR (s w x hEval) := "
  rcases smtSort_bv_or_nonBv $s with ⟨$w, _hbvEq⟩ | _hnonBv
  rotate_left
  focus (
    exfalso
    rare_kit_simp at $hEval collapse
      with [bvUnApp_of_isBv_false _ _hnonBv, bvBinApp_of_isBv_false _ _hnonBv]
    first
      | done
      | (cases $hEval; done)
      | (rare_kit_simp dec at $hEval bvunfold
           with [bvUnApp_of_isBv_false _ _hnonBv, bvBinApp_of_isBv_false _ _hnonBv]
         first | done | (cases $hEval; done)))
  subst _hbvEq
  try dsimp only [Value] at $x"

fc_recipe! kitBindBvEqR (s w x hEval) := "
  by_cases _hs : $s = SmtSort.bv $w
  rotate_left
  focus (
    exfalso
    have _hsSymm : ¬ (SmtSort.bv $w = $s) := fun h => _hs h.symm
    first
      | (rare_kit_simp at $hEval collapse with [castDynVal?_diff _hs, castDynVal?_diff _hsSymm]
         first | done | (cases $hEval; done))
      | (rcases smtSort_bv_or_nonBv $s with ⟨_wOther, _hbvO⟩ | _hnonBv
         · subst _hbvO
           rare_kit_simp at $hEval pure with [castDynVal?_diff _hs, castDynVal?_diff _hsSymm]
           first | done | cases $hEval
         · rare_kit_simp at $hEval pure with [castDynVal?_diff _hs, castDynVal?_diff _hsSymm,
             bvUnApp_of_isBv_false _ _hnonBv, bvBinApp_of_isBv_false _ _hnonBv]
           first | done | cases $hEval))
  subst _hs
  try dsimp only [Value] at $x"

fc_recipe! kitPrepRwHeadR (si patH) := "
  intro tm $si _ _ vL vR hL hR _
  letI : RealField tm.R := tm.realField
  have $patH := patDenotes_imp_evalSimplePat? (by decide) hL
  have _eR := patDenotes_imp_evalSimplePat? (by decide) hR"
fc_recipe! kitPrepRwTailR (patH) := "eval_pat_simp_core; rw [← $patH, ← _eR]"
fc_recipe! kitPrepStepHeadR (si patH) := "
  intro tm $si _ _ _ hc
  letI : RealField tm.R := tm.realField
  have $patH := patDenotes_imp_evalSimplePat? (by decide) hc"
fc_recipe! kitPrepStepTailR (patH) := "eval_pat_simp_core; rw [← $patH]"

meta def asId (s : Lean.TSyntax [`ident, `num]) : Lean.TSyntax `ident := ⟨s.raw⟩
meta def asNm (s : Lean.TSyntax [`ident, `num]) : Lean.TSyntax `num := ⟨s.raw⟩

meta def mkBindOptBody (si : Lean.TSyntax `ident) (idx : Lean.TSyntax `num)
    (s x hEval : Lean.TSyntax `ident) : Lean.MacroM (Lean.TSyntax `tactic) :=
  `(tactic|
    frecipe LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit.kitBindOptR
      $si:ident $idx:num $s:ident $x:ident $hEval:ident)

meta def mkReqSortBody (s x hEval : Lean.TSyntax `ident) (sortTag : Lean.Name) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  if sortTag == `int then
    `(tactic|
      frecipe LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit.kitReqSortIntR
        $s:ident $x:ident $hEval:ident)
  else
    let tgt ← if sortTag == `real then `(ident| SmtSort.real) else `(ident| SmtSort.bool)
    `(tactic|
      frecipe LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit.kitReqSortR
        $tgt:ident $s:ident $x:ident $hEval:ident)

meta def mkBindEntries (si : Lean.TSyntax `ident)
    (entries : Array (Lean.Name × Lean.TSyntax `num × Lean.TSyntax `ident × Lean.TSyntax `ident)) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  let mut tacs : Array (Lean.TSyntax `tactic) := #[← `(tactic| eval_pat_tree)]
  let mut sNames : Array (Lean.TSyntax `ident) := #[]
  let mut seen : Array Lean.Name := #[]
  for k in [0:entries.size] do
    let (_, idx, x, hE) := entries[k]!
    let s := Lean.mkIdent (Lean.Name.mkSimple s!"_s{k}")
    sNames := sNames.push s
    tacs := tacs.push (← mkBindOptBody si idx s x hE)
  for (_, _, _, hE) in entries do
    let hn := hE.getId
    if !seen.contains hn then
      seen := seen.push hn
      tacs := tacs.push (← `(tactic| kit_dsimp_at $hE:ident))
  for k in [0:entries.size] do
    let (tag, _, x, hE) := entries[k]!
    tacs := tacs.push (← mkReqSortBody sNames[k]! x hE tag)
  `(tactic| ($[$tacs]*))

meta def mkBindBvFirst (s w x hEval : Lean.TSyntax `ident) :
    Lean.MacroM (Lean.TSyntax `tactic) :=
  `(tactic|
    frecipe LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit.kitBindBvFirstR
      $s:ident $w:ident $x:ident $hEval:ident)

meta def mkBindBvEq (s w x hEval : Lean.TSyntax `ident) :
    Lean.MacroM (Lean.TSyntax `tactic) :=
  `(tactic|
    frecipe LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit.kitBindBvEqR
      $s:ident $w:ident $x:ident $hEval:ident)

meta def mkBindBvList (si w hE : Lean.TSyntax `ident)
    (vars : Array (Lean.TSyntax `num × Lean.TSyntax `ident)) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  let mut tacs : Array (Lean.TSyntax `tactic) := #[← `(tactic| eval_pat_tree)]
  let mut sNames : Array (Lean.TSyntax `ident) := #[]
  for k in [0:vars.size] do
    let s := Lean.mkIdent (Lean.Name.mkSimple s!"_sb{k}")
    sNames := sNames.push s
    tacs := tacs.push (← mkBindOptBody si vars[k]!.1 s vars[k]!.2 hE)
  tacs := tacs.push (← `(tactic| kit_dsimp_at $hE:ident))
  for k in [0:vars.size] do
    if k == 0 then tacs := tacs.push (← mkBindBvFirst sNames[k]! w vars[k]!.2 hE)
    else tacs := tacs.push (← mkBindBvEq sNames[k]! w vars[k]!.2 hE)
  `(tactic| ($[$tacs]*))

meta def mkPrepTac (si patH : Lean.TSyntax `ident) (isRw : Bool) (bindTac : Lean.TSyntax `tactic) :
    Lean.MacroM (Lean.TSyntax `tactic) :=
  if isRw then
    `(tactic| (
      frecipe LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit.kitPrepRwHeadR $si:ident $patH:ident
      $bindTac
      frecipe LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit.kitPrepRwTailR $patH:ident))
  else
    `(tactic| (
      frecipe LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit.kitPrepStepHeadR $si:ident $patH:ident
      $bindTac
      frecipe LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit.kitPrepStepTailR $patH:ident))

macro_rules
  | `(tactic| kit_theory_wf) => `(tactic| frecipe kitTheoryWfR)
  | `(tactic| kit_dsimp_core) => `(tactic| frecipe kitDsimpCoreR)
  | `(tactic| kit_dsimp_ops) => `(tactic| frecipe kitDsimpOpsR)
  | `(tactic| kit_dsimp_step_at $h:ident) => `(tactic| frecipe kitDsimpAtR $h:ident)
  | `(tactic| kit_dsimp_at $h:ident) => `(tactic| frecipe kitDsimpAtR $h:ident)
  | `(tactic| kit_fin_at $h:ident) => `(tactic| frecipe kitFinAtR $h:ident)
  | `(tactic| eval_pat_tree) => `(tactic| frecipe kitEvalPatTreeR)
  | `(tactic| eval_pat_simp_core) => `(tactic| frecipe kitEvalPatSimpCoreR)
  | `(tactic| eval_pat_simp) => `(tactic| frecipe kitEvalPatSimpR)

macro "kit_rewrite" n:ident ":" p:term "⊢" l:term "↦" r:term "with" g:term "by" t:tacticSeq :
    command =>
  `(def $n : VerifiedRewriteRule :=
      verifyRewriteRule (mkRewriteRule $l $r $p $g) (by decide) (by kit_theory_wf) (by $t))
macro "kit_rewrite" n:ident ":" l:term "↦" r:term "by" t:tacticSeq : command =>
  `(command| kit_rewrite $n : [] ⊢ $l ↦ $r with [] by $t)
macro "kit_rewrite" n:ident ":" l:term "↦" r:term "with" g:term "by" t:tacticSeq : command =>
  `(command| kit_rewrite $n : [] ⊢ $l ↦ $r with $g by $t)
macro "kit_rewrite" n:ident ":" p:term "⊢" l:term "↦" r:term "by" t:tacticSeq : command =>
  `(command| kit_rewrite $n : $p ⊢ $l ↦ $r with [] by $t)

macro "kit_step" n:ident ":" p:term "⊢" c:term "with" g:term "by" t:tacticSeq : command =>
  `(def $n : VerifiedRule :=
      verifyRule (mkRule $c $p $g) (by decide) (by kit_theory_wf) (by $t))
macro "kit_step" n:ident ":" c:term "by" t:tacticSeq : command =>
  `(command| kit_step $n : [] ⊢ $c with [] by $t)
macro "kit_step" n:ident ":" c:term "with" g:term "by" t:tacticSeq : command =>
  `(command| kit_step $n : [] ⊢ $c with $g by $t)
macro "kit_step" n:ident ":" p:term "⊢" c:term "by" t:tacticSeq : command =>
  `(command| kit_step $n : $p ⊢ $c with [] by $t)

meta def mkPairs (tag : Lean.Name) (hE : Lean.TSyntax `ident)
    (args : Lean.TSyntaxArray [`ident, `num]) (s e : Nat) :
    Array (Lean.Name × Lean.TSyntax `num × Lean.TSyntax `ident × Lean.TSyntax `ident) :=
  (Array.range ((e - s) / 2)).map fun i =>
    (tag, asNm args[s + 2 * i]!, asId args[s + 2 * i + 1]!, hE)

macro_rules
  | `(tactic| rare_bind $mode:ident $args*) => do
      let m := mode.getId.eraseMacroScopes
      if m == `opt && args.size == 5 then
        let body ← mkBindOptBody (asId args[0]!) (asNm args[1]!) (asId args[2]!)
          (asId args[3]!) (asId args[4]!)
        `(tactic| (eval_pat_tree; $body))
      else if (m == `int || m == `real || m == `bool) && args.size == 3 then
        let hE := asId args[2]!
        let body ← mkReqSortBody (asId args[0]!) (asId args[1]!) hE m
        `(tactic| (kit_dsimp_at $hE:ident; $body))
      else if m == `bvFirst && args.size == 4 then
        let hE := asId args[3]!
        let body ← mkBindBvFirst (asId args[0]!) (asId args[1]!) (asId args[2]!) hE
        `(tactic| (kit_dsimp_at $hE:ident; $body))
      else if m == `bv && args.size == 4 then
        mkBindBvEq (asId args[0]!) (asId args[1]!) (asId args[2]!) (asId args[3]!)
      else if m == `multi && args.size >= 5 && (args.size - 1) % 4 == 0 then
        let es := (Array.range ((args.size - 1) / 4)).map fun i =>
          let b := 1 + 4 * i
          ((asId args[b]!).getId.eraseMacroScopes, asNm args[b + 1]!,
            asId args[b + 2]!, asId args[b + 3]!)
        mkBindEntries (asId args[0]!) es
      else if (m == `int1 || m == `int2 || m == `int3 || m == `int6 ||
          m == `real1 || m == `real2 || m == `real3 || m == `real6) &&
          args.size >= 4 && args.size % 2 == 0 then
        let tag := if m.toString.startsWith "real" then `real else `int
        let hE := asId args[args.size - 1]!
        mkBindEntries (asId args[0]!) (mkPairs tag hE args 1 (args.size - 1))
      else if m == `intReal && args.size == 6 then
        mkBindEntries (asId args[0]!) #[
          (`int, asNm args[1]!, asId args[2]!, asId args[5]!),
          (`real, asNm args[3]!, asId args[4]!, asId args[5]!)]
      else if m == `bvGroup && args.size >= 5 && (args.size - 3) % 2 == 0 then
        let vars := (Array.range ((args.size - 3) / 2)).map fun i =>
          (asNm args[3 + 2 * i]!, asId args[4 + 2 * i]!)
        mkBindBvList (asId args[0]!) (asId args[1]!) (asId args[2]!) vars
      else Lean.Macro.throwUnsupported

macro_rules
  | `(tactic| rare_prep $mode:ident $args*) => do
      let m := mode.getId.eraseMacroScopes
      let si ← `(ident| _si); let eL ← `(ident| _eL); let eR ← `(ident| _eR); let eC ← `(ident| _eC)
      let mkBv := fun s => (Array.range ((args.size - s) / 2)).map fun i =>
        (asNm args[s + 2 * i]!, asId args[s + 2 * i + 1]!)
      if (m == `int1 || m == `int2 || m == `int3 || m == `int3L || m == `int3R) &&
          args.size % 2 == 0 then
        mkPrepTac si eL true
          (← mkBindEntries si (mkPairs `int (if m == `int3R then eR else eL) args 0 args.size))
      else if (m == `real1 || m == `real2 || m == `real3 || m == `real3L || m == `real3R) &&
          args.size % 2 == 0 then
        mkPrepTac si eL true
          (← mkBindEntries si (mkPairs `real (if m == `real3R then eR else eL) args 0 args.size))
      else if m == `intReal && args.size == 4 then
        mkPrepTac si eL true (← mkBindEntries si #[
          (`int, asNm args[0]!, asId args[1]!, eL), (`real, asNm args[2]!, asId args[3]!, eL)])
      else if (m == `bv1 || m == `bv2 || m == `bv3L || m == `bv3R) &&
          args.size >= 3 && args.size % 2 == 1 then
        mkPrepTac si eL true
          (← mkBindBvList si (asId args[0]!) (if m == `bv3R then eR else eL) (mkBv 1))
      else if (m == `stepInt1 || m == `stepInt2 || m == `stepReal1 || m == `stepReal2) &&
          args.size % 2 == 0 then
        let tag := if m == `stepReal1 || m == `stepReal2 then `real else `int
        mkPrepTac si eC false (← mkBindEntries si (mkPairs tag eC args 0 args.size))
      else Lean.Macro.throwUnsupported

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
