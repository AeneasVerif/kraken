/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Sem
import LeanQbe.T.Examples.Cpc.Rare.Tactics

/-!
# Ergonomic Verified RARE Rule DSL & ROM Builder (`Cpc.Rare.Dsl`)

Provides clean pattern/guard combinators, verified rule packaging, `"CPCR"` ROM compilation
with `SemRomSound`, and declarative `rare_rewrite` / `rare_step` verification syntax
(`<= std3`, zero `public meta import`, zero `public import ...Tactics`):

1. **Pattern Combinators**: term/wild/list/num/numx/bvlit/bvx/withGuard builders, RPN `ExprOp`
   builders, and typed operator wrappers for Core/Bool, Eq, ITE, BitVec (fixed-arity, indexed,
   variadic), and Int.
2. **Inline Guard Helper**: `withBvWidth` attaches `.width rw rv` inline on a pattern so
   `Bytecode.compileRuleInstrs` binds numeric width registers before `.bvx` evaluation.
3. **ROM Packaging**: `encodeVerifiedRom` + `encodeVerifiedRom_sound` (`SemRomSound`).
4. **Declarative Commands & Sample Rules**: `rare_rewrite` and `rare_step` plus verified sample
   Bool, Eq, ITE, BV, and Int RARE rules proved end-to-end via `rare_bool` / `rare_bv` /
   `rare_arith`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Dsl

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare

@[expose] public section

/-! ## 1. Pattern, RPN Expression, and Guard Combinators -/

/-- Term pattern variable register `r`. -/
def pvar (r : Nat) : Pat := .var r

/-- Wildcard pattern register `w`. -/
def pwild (w : Nat) : Pat := .wild w

/-- List splice pattern variable register `l` (valid inside `appv`). -/
def plist (l : Nat) : Pat := .list l

/-- Numeric literal/value pattern binding register `r`. -/
def pnum (r : Nat) : Pat := .num r

/-- Computed integer literal from RPN numeric expression `e`. -/
def pnumx (e : List ExprOp) : Pat := .numx e

/-- Bit-vector literal binding value term register `rv` and width numeric register `rw`. -/
def pbvlit (rv rw : Nat) : Pat := .bvlit rv rw

/-- Computed bit-vector literal from `BvxKind` and two RPN expressions. -/
def pbvx (k : BvxKind) (e1 e2 : List ExprOp) : Pat := .bvx k e1 e2

/-- Wrap pattern `body` with inline guard `g` executed immediately during matching/emission. -/
def pguard (g : Guard) (body : Pat) : Pat := .withGuard g body

/-- Attach an inline `.width rw rv` guard so `rw` is bound before `body` evaluates `.bvx`. -/
def withBvWidth (rw rv : Nat) (body : Pat) : Pat := .withGuard (.width rw rv) body

/-- Attach an inline `.numv rn r` guard so `rn` is bound before `body` evaluates `.numx`. -/
def withNumv (rn r : Nat) (body : Pat) : Pat := .withGuard (.numv rn r) body

/-- RPN literal push (`u64`). -/
def eLit (n : Nat) : List ExprOp := [.pushi (UInt64.ofNat n)]

/-- RPN numeric-register push. -/
def eReg (rn : Nat) : List ExprOp := [.pushr rn]

/-- RPN addition (`a + b`). -/
def eAdd (a b : List ExprOp) : List ExprOp := a ++ b ++ [.add]

/-- RPN subtraction (`a - b`). -/
def eSub (a b : List ExprOp) : List ExprOp := a ++ b ++ [.sub]

/-- RPN multiplication (`a * b`). -/
def eMul (a b : List ExprOp) : List ExprOp := a ++ b ++ [.mul]

/-- RPN Euclidean quotient (`a / b`). -/
def eDiv (a b : List ExprOp) : List ExprOp := a ++ b ++ [.div]

/-- RPN Euclidean remainder (`a % b`). -/
def eMod (a b : List ExprOp) : List ExprOp := a ++ b ++ [.mod]

/-- RPN power of two (`2 ^ a`). -/
def ePow2 (a : List ExprOp) : List ExprOp := a ++ [.pow2]

/-- Computed BV literal of value expression `v` at width expression `w`. -/
def bvxVal (v w : List ExprOp) : Pat := .bvx .val v w

/-- Computed zero bit-vector literal of width `w`. -/
def bvxZero (w : List ExprOp) : Pat := .bvx .zero [] w

/-- Computed all-ones bit-vector literal of width `w`. -/
def bvxOnes (w : List ExprOp) : Pat := .bvx .ones [] w

/-- Computed `2^p` bit-vector literal of width `w`. -/
def bvxPow2 (p w : List ExprOp) : Pat := .bvx .pow2 p w

/-- Computed `2^w - 2^p` bit-vector literal of width `w`. -/
def bvxNegPow2 (p w : List ExprOp) : Pat := .bvx .negpow2 p w

/-- Fixed-arity `Pat.app` helper from `NodeOp`. -/
def papp (op : NodeOp) (args : List Pat) : Pat := .app op.toUInt16 args

/-- Variadic `Pat.appv` helper from `NodeOp` (`se = false` by default). -/
def pappv (op : NodeOp) (items : List Pat) (se : Bool := false) : Pat :=
  .appv op.toUInt16 se items

/-! ### Core / Boolean / Equality / ITE Constructors -/

def pTrue : Pat := .const NodeOp.boolTrue.toUInt16
def pFalse : Pat := .const NodeOp.boolFalse.toUInt16
def pNot (p : Pat) : Pat := papp .not [p]
def pImp (p q : Pat) : Pat := papp .implies [p, q]
def pAnd2 (p q : Pat) : Pat := papp .and [p, q]
def pOr2 (p q : Pat) : Pat := papp .or [p, q]
def pXor2 (p q : Pat) : Pat := papp .xor [p, q]
def pEq (a b : Pat) : Pat := papp .eq [a, b]
def pDistinct (a b : Pat) : Pat := papp .distinct [a, b]
def pIte (c t e : Pat) : Pat := papp .ite [c, t, e]
def pAndV (items : List Pat) (se : Bool := false) : Pat := pappv .and items se
def pOrV (items : List Pat) (se : Bool := false) : Pat := pappv .or items se
def pXorV (items : List Pat) (se : Bool := false) : Pat := pappv .xor items se

/-! ### Bit-Vector Constructors (Fixed-Arity, Indexed, Variadic, ArithBvConv) -/

def pBvNot (x : Pat) : Pat := papp .bvnot [x]
def pBvNeg (x : Pat) : Pat := papp .bvneg [x]
def pBvNego (x : Pat) : Pat := papp .bvnego [x]
def pBvAnd2 (x y : Pat) : Pat := papp .bvand [x, y]
def pBvOr2 (x y : Pat) : Pat := papp .bvor [x, y]
def pBvXor2 (x y : Pat) : Pat := papp .bvxor [x, y]
def pBvAdd2 (x y : Pat) : Pat := papp .bvadd [x, y]
def pBvMul2 (x y : Pat) : Pat := papp .bvmul [x, y]
def pBvNand (x y : Pat) : Pat := papp .bvnand [x, y]
def pBvNor (x y : Pat) : Pat := papp .bvnor [x, y]
def pBvXnor (x y : Pat) : Pat := papp .bvxnor [x, y]
def pBvSub (x y : Pat) : Pat := papp .bvsub [x, y]
def pBvUdiv (x y : Pat) : Pat := papp .bvudiv [x, y]
def pBvUrem (x y : Pat) : Pat := papp .bvurem [x, y]
def pBvSdiv (x y : Pat) : Pat := papp .bvsdiv [x, y]
def pBvSrem (x y : Pat) : Pat := papp .bvsrem [x, y]
def pBvSmod (x y : Pat) : Pat := papp .bvsmod [x, y]
def pBvShl (x y : Pat) : Pat := papp .bvshl [x, y]
def pBvLshr (x y : Pat) : Pat := papp .bvlshr [x, y]
def pBvAshr (x y : Pat) : Pat := papp .bvashr [x, y]
def pBvComp (x y : Pat) : Pat := papp .bvcomp [x, y]
def pBvConcat (x y : Pat) : Pat := papp .bvconcat [x, y]
def pBvExtract (hi lo x : Pat) : Pat := papp .bvextract [hi, lo, x]
def pBvZeroExt (k x : Pat) : Pat := papp .bvZeroExtend [k, x]
def pBvSignExt (k x : Pat) : Pat := papp .bvSignExtend [k, x]
def pBvRepeat (k x : Pat) : Pat := papp .bvRepeat [k, x]
def pBvRotL (k x : Pat) : Pat := papp .bvRotateLeft [k, x]
def pBvRotR (k x : Pat) : Pat := papp .bvRotateRight [k, x]
def pIntToBv (w n : Pat) : Pat := papp .intToBv [w, n]
def pUbvToInt (x : Pat) : Pat := papp .ubvToInt [x]
def pSbvToInt (x : Pat) : Pat := papp .sbvToInt [x]
def pBvUlt (x y : Pat) : Pat := papp .bvult [x, y]
def pBvUle (x y : Pat) : Pat := papp .bvule [x, y]
def pBvUgt (x y : Pat) : Pat := papp .bvugt [x, y]
def pBvUge (x y : Pat) : Pat := papp .bvuge [x, y]
def pBvSlt (x y : Pat) : Pat := papp .bvslt [x, y]
def pBvSle (x y : Pat) : Pat := papp .bvsle [x, y]
def pBvSgt (x y : Pat) : Pat := papp .bvsgt [x, y]
def pBvSge (x y : Pat) : Pat := papp .bvsge [x, y]
def pBvAndV (items : List Pat) (se : Bool := false) : Pat := pappv .bvand items se
def pBvOrV (items : List Pat) (se : Bool := false) : Pat := pappv .bvor items se
def pBvXorV (items : List Pat) (se : Bool := false) : Pat := pappv .bvxor items se
def pBvAddV (items : List Pat) (se : Bool := false) : Pat := pappv .bvadd items se
def pBvMulV (items : List Pat) (se : Bool := false) : Pat := pappv .bvmul items se

/-! ### Integer Arithmetic Constructors -/

def pIntNeg (a : Pat) : Pat := papp .intNegOp [a]
def pIntAbs (a : Pat) : Pat := papp .intAbs [a]
def pIntPow2 (a : Pat) : Pat := papp .intPow2 [a]
def pIntLog2 (a : Pat) : Pat := papp .intLog2 [a]
def pIntIsPow2 (a : Pat) : Pat := papp .intIsPow2 [a]
def pIntAdd2 (a b : Pat) : Pat := papp .intAdd [a, b]
def pIntSub (a b : Pat) : Pat := papp .intSub [a, b]
def pIntMul2 (a b : Pat) : Pat := papp .intMul [a, b]
def pIntDivTotal (a b : Pat) : Pat := papp .intDivTotal [a, b]
def pIntModTotal (a b : Pat) : Pat := papp .intModTotal [a, b]
def pIntLe (a b : Pat) : Pat := papp .intLe [a, b]
def pIntLt (a b : Pat) : Pat := papp .intLt [a, b]
def pIntGe (a b : Pat) : Pat := papp .intGe [a, b]
def pIntGt (a b : Pat) : Pat := papp .intGt [a, b]
def pIntAddV (items : List Pat) (se : Bool := false) : Pat := pappv .intAdd items se
def pIntMulV (items : List Pat) (se : Bool := false) : Pat := pappv .intMul items se

/-! ### Guard Constructors -/

def gBool (r : Nat) : Guard := .sort r .bool
def gInt (r : Nat) : Guard := .sort r .int
def gReal (r : Nat) : Guard := .sort r .real
def gSeq (r : Nat) : Guard := .sort r .seq
def gBv (r rw : Nat) : Guard := .sort r (.bv rw)
def gSame (r1 r2 : Nat) : Guard := .sort r1 (.same r2)
def gNumv (rn r : Nat) : Guard := .numv rn r
def gWidth (rn r : Nat) : Guard := .width rn r
def gNumEq (e1 e2 : List ExprOp) : Guard := .gnum .eq e1 e2
def gNumNe (e1 e2 : List ExprOp) : Guard := .gnum .ne e1 e2
def gNumLt (e1 e2 : List ExprOp) : Guard := .gnum .lt e1 e2
def gNumLe (e1 e2 : List ExprOp) : Guard := .gnum .le e1 e2
def gLitZero (r : Nat) : Guard := .glit .zero r []
def gLitOne (r : Nat) : Guard := .glit .one r []
def gLitOnes (r : Nat) : Guard := .glit .ones r []
def gLitPow2 (r : Nat) (e : List ExprOp) : Guard := .glit .pow2 r e
def gLitPos (r : Nat) : Guard := .glit .pos r []
def gLitNeg (r : Nat) : Guard := .glit .neg r []
def gLitOdd (r : Nat) : Guard := .glit .odd r []
def gLitEqNum (r : Nat) (e : List ExprOp) : Guard := .glit .eqnum r e

/-! ## 2. Verified Rule Lowering & `"CPCR"` ROM Compilation -/

/-- Build an unverified `Rule` with sensible defaults for `prems` and `guards`. -/
def mkRule (concl : Pat) (prems : List Pat := []) (guards : List Guard := []) : Rule :=
  { concl, prems, guards }

/-- Build an unverified `RewriteRule` with sensible defaults for `prems` and `guards`. -/
def mkRewriteRule (lhs rhs : Pat) (prems : List Pat := [])
    (guards : List Guard := []) : RewriteRule :=
  { lhs, rhs, prems, guards }

/-- Package a `Rule` with syntactic, theory, and semantic soundness proofs. -/
def verifyRule (r : Rule) (hwf : r.wf = true) (htwf : r.theoryWf = true)
    (hsound : r.Sound) : VerifiedRule :=
  { rule := r, wf := hwf, theoryWf := htwf, sound := hsound }

/-- Package a `RewriteRule` (`eqOp := NodeOp.eq.toUInt16`) with its verification proofs. -/
def verifyRewriteRule (rw : RewriteRule) (hwf : rw.wf NodeOp.eq.toUInt16 = true)
    (htwf : rw.theoryWf = true) (hsound : rw.Sound) : VerifiedRewriteRule :=
  { rw := rw, eqOp := NodeOp.eq.toUInt16, wf := hwf, theoryWf := htwf, sound := hsound }

/-- Lower a `VerifiedRewriteRule` (at `eqOp := NodeOp.eq.toUInt16`) to a `VerifiedRule`. -/
def toVerifiedRule (vrw : VerifiedRewriteRule)
    (heq : vrw.eqOp = NodeOp.eq.toUInt16 := by rfl) : VerifiedRule :=
  { rule := vrw.rw.toRule NodeOp.eq.toUInt16
    wf := by
      have h := vrw.wf
      rw [heq] at h
      exact h
    theoryWf := by
      have ht := vrw.theoryWf
      simp only [RewriteRule.theoryWf, Bool.and_eq_true] at ht
      simp only [RewriteRule.toRule, Rule.theoryWf, Pat.theoryWf, NodeOp.ofUInt16?_toUInt16,
        isRarePureOp, List.all_cons, List.all_nil, Bool.and_true, ht.1.1, ht.1.2, ht.2]
    sound := RewriteRule.sound_toRule vrw.sound }

/-- Encode a list of `VerifiedRule`s into a `"CPCR"` binary ROM byte array. -/
def encodeVerifiedRom (vrs : List VerifiedRule) : Option ByteArray :=
  encodeRom (vrs.map VerifiedRule.rule)

end

/-! ## 3. ROM Soundness Transfer Theorem & Declarative Rule Macros -/

public section

private theorem ruleId_lt_of_encodeRom_lookup {rules : List Rule} {rom : ByteArray}
    {ruleId : Nat} {rmeta : RomEntryMeta} {ruleWords : List UInt32}
    (henc : encodeRom rules = some rom)
    (hlu : romLookupEntry rom ruleId = some (rmeta, ruleWords)) :
    ruleId < rules.length := by
  unfold encodeRom at henc
  by_cases hrlen : rules.length < 4294967296
  · simp only [hrlen, ↓reduceIte] at henc
    cases hsec : buildRomSections 0 rules with
    | none => rw [hsec] at henc; cases henc
    | some pr =>
      rw [hsec] at henc; rcases pr with ⟨idxWords, codeWords⟩; dsimp only at henc
      by_cases hclen : codeWords.length < 4294967296
      · simp only [hclen, ↓reduceIte, Option.some.injEq] at henc; subst henc
        let hdr : Wire.RomHeader :=
          { magic := Wire.romMagic
            version := Wire.formatVersion
            nRules := UInt32.ofNat rules.length
            codeWords := UInt32.ofNat codeWords.length }
        have hhdrList : hdr.toWords.toList =
            [Wire.romMagic, Wire.formatVersion, UInt32.ofNat rules.length,
              UInt32.ofNat codeWords.length] := rfl
        have hnr : hdr.nRules.toNat = rules.length := by
          change UInt32.toNat (UInt32.ofNat rules.length) = rules.length
          rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hrlen
        unfold romLookupEntry at hlu
        rw [bytesToWordsLE_wordsToBytesLE, hhdrList] at hlu
        simp only [List.cons_append, List.nil_append, romLookupWords] at hlu
        have hhdr : Wire.RomHeader.ofWords?
            #[Wire.romMagic, Wire.formatVersion, UInt32.ofNat rules.length,
              UInt32.ofNat codeWords.length] = some hdr := Wire.RomHeader.ofWords?_toWords hdr
        rw [hhdr] at hlu
        dsimp only at hlu
        have hmagic : hdr.magic = Wire.romMagic := rfl
        have hver : hdr.version = Wire.formatVersion := rfl
        simp only [hmagic, hver, hnr, beq_self_eq_true, Bool.true_and] at hlu
        by_cases hk : ruleId < rules.length
        · exact hk
        · have hfalse : decide (ruleId < rules.length) = false := decide_eq_false hk
          simp [hfalse] at hlu
      · simp only [hclen, ↓reduceIte] at henc; cases henc
  · simp only [hrlen, ↓reduceIte] at henc; cases henc

/-- Any `"CPCR"` ROM produced by `encodeVerifiedRom` satisfies `SemRomSound rom` (`<= std3`). -/
theorem encodeVerifiedRom_sound {vrs : List VerifiedRule} {rom : ByteArray}
    (henc : encodeVerifiedRom vrs = some rom) :
    SemRomSound rom := by
  intro ruleId rmeta ruleWords hlu
  have hk : ruleId < (vrs.map VerifiedRule.rule).length :=
    ruleId_lt_of_encodeRom_lookup henc hlu
  have hkVr : ruleId < vrs.length := by simpa using hk
  let vr := vrs[ruleId]
  have hdec := decodeRomRule_encodeRom henc ruleId hk (by simpa [vr] using vr.wf)
  refine ⟨(vrs.map VerifiedRule.rule)[ruleId], hdec, ?_, ?_, ?_⟩
  · simpa using vr.wf
  · simpa using vr.theoryWf
  · simpa using vr.sound

theorem pat_theoryWf_var (r : Nat) : Pat.theoryWf (.var r) = true := by simp [Pat.theoryWf]
theorem pat_theoryWf_wild (w : Nat) : Pat.theoryWf (.wild w) = true := by simp [Pat.theoryWf]
theorem pat_theoryWf_list (l : Nat) : Pat.theoryWf (.list l) = true := by simp [Pat.theoryWf]
theorem pat_theoryWf_num (r : Nat) : Pat.theoryWf (.num r) = true := by simp [Pat.theoryWf]
theorem pat_theoryWf_numx (e : List ExprOp) : Pat.theoryWf (.numx e) = true := by
  simp [Pat.theoryWf]
theorem pat_theoryWf_bvlit (rv rw : Nat) : Pat.theoryWf (.bvlit rv rw) = true := by
  simp [Pat.theoryWf]
theorem pat_theoryWf_bvx (k : BvxKind) (e1 e2 : List ExprOp) :
    Pat.theoryWf (.bvx k e1 e2) = true := by simp [Pat.theoryWf]
theorem pat_theoryWf_withGuard (g : Guard) (body : Pat) :
    Pat.theoryWf (.withGuard g body) = body.theoryWf := by simp [Pat.theoryWf]

theorem pat_theoryWf_const_op (op : NodeOp) :
    Pat.theoryWf (.const op.toUInt16) = isRareConstOp op := by
  simp [Pat.theoryWf, NodeOp.ofUInt16?_toUInt16]

theorem pat_theoryWf_app_op (op : NodeOp) (args : List Pat) :
    Pat.theoryWf (.app op.toUInt16 args) = (isRarePureOp op && args.all Pat.theoryWf) := by
  simp [Pat.theoryWf, NodeOp.ofUInt16?_toUInt16]

theorem pat_theoryWf_appv_op (op : NodeOp) (se : Bool) (items : List Pat) :
    Pat.theoryWf (.appv op.toUInt16 se items) =
      (isVariadicOp op && items.all Pat.theoryWf) := by
  simp [Pat.theoryWf, NodeOp.ofUInt16?_toUInt16]

/-- Discharge `.theoryWf = true` without kernel-reducing `NodeOp.ofUInt16?`. -/
macro "rare_theory_wf" : tactic =>
  `(tactic| (
    simp only [
      RewriteRule.theoryWf, Rule.theoryWf,
      mkRule, mkRewriteRule,
      pvar, pwild, plist, pnum, pnumx, pbvlit, pbvx, pguard, withBvWidth, withNumv,
      bvxVal, bvxZero, bvxOnes, bvxPow2, bvxNegPow2, papp, pappv,
      pTrue, pFalse, pNot, pImp, pAnd2, pOr2, pXor2, pEq, pDistinct, pIte, pAndV, pOrV, pXorV,
      pBvNot, pBvNeg, pBvNego, pBvAnd2, pBvOr2, pBvXor2, pBvAdd2, pBvMul2,
      pBvNand, pBvNor, pBvXnor, pBvSub, pBvUdiv, pBvUrem, pBvSdiv, pBvSrem, pBvSmod,
      pBvShl, pBvLshr, pBvAshr, pBvComp, pBvConcat, pBvExtract,
      pBvZeroExt, pBvSignExt, pBvRepeat, pBvRotL, pBvRotR,
      pIntToBv, pUbvToInt, pSbvToInt,
      pBvUlt, pBvUle, pBvUgt, pBvUge, pBvSlt, pBvSle, pBvSgt, pBvSge,
      pBvAndV, pBvOrV, pBvXorV, pBvAddV, pBvMulV,
      pIntNeg, pIntAbs, pIntPow2, pIntLog2, pIntIsPow2,
      pIntAdd2, pIntSub, pIntMul2, pIntDivTotal, pIntModTotal,
      pIntLe, pIntLt, pIntGe, pIntGt, pIntAddV, pIntMulV,
      pat_theoryWf_var, pat_theoryWf_wild, pat_theoryWf_list, pat_theoryWf_num,
      pat_theoryWf_numx, pat_theoryWf_bvlit, pat_theoryWf_bvx, pat_theoryWf_withGuard,
      pat_theoryWf_const_op, pat_theoryWf_app_op, pat_theoryWf_appv_op,
      isRareConstOp, isRarePureOp, isVariadicOp,
      List.all_cons, List.all_nil, Bool.and_true, Bool.true_and
    ]
    try rfl))

/-- Declare and kernel-verify an equational RARE `VerifiedRewriteRule` (`lhs ↦ rhs`). -/
macro "rare_rewrite" n:ident ":" pLhs:term "↦" pRhs:term "by" tac:tacticSeq : command =>
  `(def $n : VerifiedRewriteRule :=
      verifyRewriteRule (mkRewriteRule $pLhs $pRhs [] [])
        (by decide) (by rare_theory_wf) (by $tac))

/-- Declare and kernel-verify an equational RARE `VerifiedRewriteRule` with guards. -/
macro "rare_rewrite" n:ident ":"
    pLhs:term "↦" pRhs:term "with" pGuards:term "by" tac:tacticSeq : command =>
  `(def $n : VerifiedRewriteRule :=
      verifyRewriteRule (mkRewriteRule $pLhs $pRhs [] $pGuards)
        (by decide) (by rare_theory_wf) (by $tac))

/-- Declare and kernel-verify an equational RARE `VerifiedRewriteRule` with premises. -/
macro "rare_rewrite" n:ident ":"
    pPrems:term "⊢" pLhs:term "↦" pRhs:term "by" tac:tacticSeq : command =>
  `(def $n : VerifiedRewriteRule :=
      verifyRewriteRule (mkRewriteRule $pLhs $pRhs $pPrems [])
        (by decide) (by rare_theory_wf) (by $tac))

/-- Declare and verify an equational RARE `VerifiedRewriteRule` with premises & guards. -/
macro "rare_rewrite" n:ident ":"
    pPrems:term "⊢" pLhs:term "↦" pRhs:term "with" pGuards:term "by" tac:tacticSeq : command =>
  `(def $n : VerifiedRewriteRule :=
      verifyRewriteRule (mkRewriteRule $pLhs $pRhs $pPrems $pGuards)
        (by decide) (by rare_theory_wf) (by $tac))

/-- Declare and kernel-verify a general `VerifiedRule` (`concl`) via `by tac`. -/
macro "rare_step" n:ident ":" pConcl:term "by" tac:tacticSeq : command =>
  `(def $n : VerifiedRule :=
      verifyRule (mkRule $pConcl [] []) (by decide) (by rare_theory_wf) (by $tac))

/-- Declare and kernel-verify a general `VerifiedRule` with guards. -/
macro "rare_step" n:ident ":" pConcl:term "with" pGuards:term "by" tac:tacticSeq : command =>
  `(def $n : VerifiedRule :=
      verifyRule (mkRule $pConcl [] $pGuards) (by decide) (by rare_theory_wf) (by $tac))

/-- Declare and kernel-verify a general `VerifiedRule` (`prems ⊢ concl`). -/
macro "rare_step" n:ident ":" pPrems:term "⊢" pConcl:term "by" tac:tacticSeq : command =>
  `(def $n : VerifiedRule :=
      verifyRule (mkRule $pConcl $pPrems []) (by decide) (by rare_theory_wf) (by $tac))

/-- Declare and kernel-verify a general `VerifiedRule` (`prems ⊢ concl`) with guards. -/
macro "rare_step" n:ident ":"
    pPrems:term "⊢" pConcl:term "with" pGuards:term "by" tac:tacticSeq : command =>
  `(def $n : VerifiedRule :=
      verifyRule (mkRule $pConcl $pPrems $pGuards) (by decide) (by rare_theory_wf) (by $tac))

end

/-! ## 4. Sample Verified RARE Rules Across Bool, Eq, ITE, BV, and Int -/

public section

rare_rewrite ruleBoolNotNot :
  pNot (pNot (pvar 0)) ↦ pvar 0 with [gBool 0]
  by rare_bool

rare_rewrite ruleBoolAndTrue :
  pAndV [plist 0, pTrue, plist 1] ↦ pAndV [plist 0, plist 1]
  by rare_bool

rare_rewrite ruleBoolOrFalse :
  pOrV [plist 0, pFalse, plist 1] ↦ pOrV [plist 0, plist 1]
  by rare_bool

rare_rewrite ruleEqRefl :
  pEq (pvar 0) (pvar 0) ↦ pTrue
  by rare_bool

rare_rewrite ruleEqSymm :
  pEq (pvar 0) (pvar 1) ↦ pEq (pvar 1) (pvar 0)
  by rare_bool

rare_rewrite ruleIteTrue :
  pIte pTrue (pvar 0) (pvar 1) ↦ pvar 0 with [gSame 0 1]
  by rare_bool

rare_rewrite ruleIteSame :
  pIte (pvar 0) (pvar 1) (pvar 1) ↦ pvar 1 with [gBool 0]
  by rare_bool

rare_rewrite ruleIteNot :
  pIte (pNot (pvar 0)) (pvar 1) (pvar 2) ↦ pIte (pvar 0) (pvar 2) (pvar 1) with [gBool 0, gSame 1 2]
  by rare_bool

rare_rewrite ruleBvAddZero :
  pBvAdd2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by rare_bv

rare_rewrite ruleBvAndNotSelf :
  pBvAnd2 (pvar 0) (pBvNot (pvar 0)) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by rare_bv

rare_rewrite ruleBvXorSelf :
  pBvXor2 (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by rare_bv

rare_rewrite ruleIntAddZero :
  pIntAdd2 (pvar 0) (pnumx (eLit 0)) ↦ pvar 0 with [gInt 0]
  by rare_arith

rare_rewrite ruleIntSubSelf :
  pIntSub (pvar 0) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_arith

rare_rewrite ruleIntNegNeg :
  pIntNeg (pIntNeg (pvar 0)) ↦ pvar 0 with [gInt 0]
  by rare_arith

/-- Pre-verified starter ROM bundling all 14 sample rules across Bool, Eq, ITE, BV, and Int. -/
@[expose] public def sampleVerifiedRules : List VerifiedRule :=
  [ toVerifiedRule ruleBoolNotNot
  , toVerifiedRule ruleBoolAndTrue
  , toVerifiedRule ruleBoolOrFalse
  , toVerifiedRule ruleEqRefl
  , toVerifiedRule ruleEqSymm
  , toVerifiedRule ruleIteTrue
  , toVerifiedRule ruleIteSame
  , toVerifiedRule ruleIteNot
  , toVerifiedRule ruleBvAddZero
  , toVerifiedRule ruleBvAndNotSelf
  , toVerifiedRule ruleBvXorSelf
  , toVerifiedRule ruleIntAddZero
  , toVerifiedRule ruleIntSubSelf
  , toVerifiedRule ruleIntNegNeg
  ]

/-- Compile `sampleVerifiedRules` into a `"CPCR"` ROM and certify `SemRomSound`. -/
theorem sampleVerifiedRules_encode_sound {rom : ByteArray}
    (h : encodeVerifiedRom sampleVerifiedRules = some rom) :
    SemRomSound rom :=
  encodeVerifiedRom_sound h

end

end LeanQbe.T.Examples.Cpc.Rare.Dsl
