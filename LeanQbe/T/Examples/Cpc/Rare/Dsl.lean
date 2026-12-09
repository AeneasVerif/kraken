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
      dsimp only [RewriteRule.theoryWf] at ht
      simp only [Bool.and_eq_true] at ht
      dsimp only [RewriteRule.toRule, Rule.theoryWf]
      conv => lhs; unfold Pat.theoryWf
      rw [NodeOp.ofUInt16?_toUInt16]
      dsimp only [isRarePureOp, List.all]
      simp only [Bool.and_true, ht.1.1, ht.1.2, ht.2]
    sound := RewriteRule.sound_toRule vrw.sound }

/-- Encode a list of `VerifiedRule`s into a `"CPCR"` binary ROM byte array. -/
def encodeVerifiedRom (vrs : List VerifiedRule) : Option ByteArray :=
  encodeRom (vrs.map VerifiedRule.rule)

end

/-! ## 3. ROM Soundness Transfer Theorem & Declarative Rule Macros -/

private theorem ruleId_lt_of_encodeRom_lookup {rules : List Rule} {rom : ByteArray}
    {ruleId : Nat} {rmeta : RomEntryMeta} {ruleWords : List UInt32}
    (henc : encodeRom rules = some rom)
    (hlu : romLookupEntry rom ruleId = some (rmeta, ruleWords)) :
    ruleId < rules.length := by
  dsimp only [encodeRom] at henc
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
        dsimp only [romLookupEntry] at hlu
        rw [bytesToWordsLE_wordsToBytesLE, hhdrList] at hlu
        simp only [List.cons_append, List.nil_append] at hlu
        dsimp only [romLookupWords] at hlu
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
          simp only [hfalse, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hlu
          cases hlu
      · simp only [hclen, ↓reduceIte] at henc; cases henc
  · simp only [hrlen, ↓reduceIte] at henc; cases henc

/-- Any `"CPCR"` ROM produced by `encodeVerifiedRom` satisfies `SemRomSound rom` (`<= std3`). -/
public theorem encodeVerifiedRom_sound {vrs : List VerifiedRule} {rom : ByteArray}
    (henc : encodeVerifiedRom vrs = some rom) :
    SemRomSound rom := by
  intro ruleId rmeta ruleWords hlu
  have hk : ruleId < (vrs.map VerifiedRule.rule).length :=
    ruleId_lt_of_encodeRom_lookup henc hlu
  have hkVr : ruleId < vrs.length := by
    rw [List.length_map] at hk; exact hk
  let vr := vrs[ruleId]
  have hwfElem : (vrs.map VerifiedRule.rule)[ruleId].wf = true := by
    rw [List.getElem_map]; exact vr.wf
  have hdec := decodeRomRule_encodeRom henc ruleId hk hwfElem
  refine ⟨(vrs.map VerifiedRule.rule)[ruleId], hdec, ?_, ?_, ?_⟩
  · exact hwfElem
  · rw [List.getElem_map]; exact vr.theoryWf
  · rw [List.getElem_map]; exact vr.sound

public theorem pat_theoryWf_var (r : Nat) : Pat.theoryWf (.var r) = true := by
  conv => lhs; unfold Pat.theoryWf
public theorem pat_theoryWf_wild (w : Nat) : Pat.theoryWf (.wild w) = true := by
  conv => lhs; unfold Pat.theoryWf
public theorem pat_theoryWf_list (l : Nat) : Pat.theoryWf (.list l) = true := by
  conv => lhs; unfold Pat.theoryWf
public theorem pat_theoryWf_num (r : Nat) : Pat.theoryWf (.num r) = true := by
  conv => lhs; unfold Pat.theoryWf
public theorem pat_theoryWf_numx (e : List ExprOp) : Pat.theoryWf (.numx e) = true := by
  conv => lhs; unfold Pat.theoryWf
public theorem pat_theoryWf_bvlit (rv rw : Nat) : Pat.theoryWf (.bvlit rv rw) = true := by
  conv => lhs; unfold Pat.theoryWf
public theorem pat_theoryWf_bvx (k : BvxKind) (e1 e2 : List ExprOp) :
    Pat.theoryWf (.bvx k e1 e2) = true := by
  conv => lhs; unfold Pat.theoryWf
public theorem pat_theoryWf_withGuard (g : Guard) (body : Pat) :
    Pat.theoryWf (.withGuard g body) = body.theoryWf := by
  conv => lhs; unfold Pat.theoryWf

public theorem pat_theoryWf_const_op (op : NodeOp) :
    Pat.theoryWf (.const op.toUInt16) = isRareConstOp op := by
  conv => lhs; unfold Pat.theoryWf
  rw [NodeOp.ofUInt16?_toUInt16]

public theorem pat_theoryWf_app_op (op : NodeOp) (args : List Pat) :
    Pat.theoryWf (.app op.toUInt16 args) = (isRarePureOp op && args.all Pat.theoryWf) := by
  conv => lhs; unfold Pat.theoryWf
  rw [NodeOp.ofUInt16?_toUInt16]

public theorem pat_theoryWf_appv_op (op : NodeOp) (se : Bool) (items : List Pat) :
    Pat.theoryWf (.appv op.toUInt16 se items) =
      (isVariadicOp op && items.all Pat.theoryWf) := by
  conv => lhs; unfold Pat.theoryWf
  rw [NodeOp.ofUInt16?_toUInt16]

public section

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
      List.all_cons, List.all_nil, Bool.and_true, Bool.true_and
    ]
    try dsimp only [isRareConstOp, isRarePureOp, isVariadicOp]
    try simp only [Bool.and_true, Bool.true_and]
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

private theorem dyn_congr {R : Type} {U D : Nat → Type} {σ : SmtSort}
    {a b : Value R U D σ} (h : a = b) : (⟨σ, a⟩ : DynVal R U D) = ⟨σ, b⟩ :=
  h ▸ rfl

private theorem map_bool_inj {tm : TheoryModel} {xs ys : List Prop}
    (h : xs.map (fun Q => (⟨.bool, Q⟩ : DynVal tm.R tm.U tm.D)) =
      ys.map (fun Q => ⟨.bool, Q⟩)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      dsimp only [List.map] at h
      have hhd := dynVal_bool_inj (List.cons.inj h).1
      have htl := ih (List.cons.inj h).2
      rw [hhd, htl]

private theorem foldLeft1_bool_insert (op : Prop → Prop → Prop) (u mid : Prop)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (huL : ∀ a, op u a = a) (huR : ∀ a, op a u = a) (hmid : mid = u)
    (xs ys : List Prop) :
    foldLeft1 op u (xs ++ mid :: ys) = foldLeft1 op u (xs ++ ys) := by
  subst mid
  rw [foldLeft1_append op u hassoc huL huR xs (u :: ys),
    foldLeft1_prepend op u hassoc huL huR ys u,
    huL, foldLeft1_append op u hassoc huL huR xs ys]

private theorem app1_den_elim {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    {p : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (papp op [p]) v) :
    ∃ x, PatDenotes tm si p x ∧ evalPatPureOp? tm op [x] = some v := by
  dsimp only [papp, PatDenotes] at h
  rcases h with ⟨sop, dvs, hdec, _, hl, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16] at hdec; cases hdec
  dsimp only [PatListDenotes] at hl
  rcases hl with ⟨x, _, rfl, hx, rfl⟩
  exact ⟨x, hx, hev⟩

private theorem app2_den_elim {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    {p1 p2 : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (papp op [p1, p2]) v) :
    ∃ x y, PatDenotes tm si p1 x ∧ PatDenotes tm si p2 y ∧
      evalPatPureOp? tm op [x, y] = some v := by
  dsimp only [papp, PatDenotes] at h
  rcases h with ⟨sop, dvs, hdec, _, hl, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16] at hdec; cases hdec
  dsimp only [PatListDenotes] at hl
  rcases hl with ⟨x, _, rfl, hx, y, _, rfl, hy, rfl⟩
  exact ⟨x, y, hx, hy, hev⟩

private theorem app3_den_elim {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    {p1 p2 p3 : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (papp op [p1, p2, p3]) v) :
    ∃ x y z, PatDenotes tm si p1 x ∧ PatDenotes tm si p2 y ∧
      PatDenotes tm si p3 z ∧ evalPatPureOp? tm op [x, y, z] = some v := by
  dsimp only [papp, PatDenotes] at h
  rcases h with ⟨sop, dvs, hdec, _, hl, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16] at hdec; cases hdec
  dsimp only [PatListDenotes] at hl
  rcases hl with ⟨x, _, rfl, hx, y, _, rfl, hy, z, _, rfl, hz, rfl⟩
  exact ⟨x, y, z, hx, hy, hz, hev⟩

private theorem const_den_elim {tm : TheoryModel} {si : SemInst tm} {op : NodeOp}
    {v : DynVal tm.R tm.U tm.D} (h : PatDenotes tm si (.const op.toUInt16) v) :
    evalPatPureOp? tm op [] = some v := by
  dsimp only [PatDenotes] at h
  rcases h with ⟨sop, hdec, _, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16] at hdec; cases hdec
  exact hev

private theorem var_den_eq {tm : TheoryModel} {si : SemInst tm} {r : Nat}
    {v : DynVal tm.R tm.U tm.D} (h : PatDenotes tm si (pvar r) v) :
    si.terms r = some v := h

private theorem bvZeroWidth_den_elim {tm : TheoryModel} {si : SemInst tm}
    {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (withBvWidth 0 0 (bvxZero (eReg 0))) v) :
    ∃ (w : Nat) (x : BitVec w), si.terms 0 = some ⟨.bv w, x⟩ ∧ v = ⟨.bv w, 0#w⟩ := by
  dsimp only [withBvWidth, bvxZero, pbvx, pguard, PatDenotes, SemGuardHolds,
    evalBvx, evalExpr, eReg, evalExprGo, evalExprStep] at h
  rcases h with ⟨⟨w, x, hterm, hnum, hwPos, hlt⟩, ⟨w1, z1, hbw, rfl⟩⟩
  dsimp only [maxNumRegs, maxRpnDepth, List.length, List.all,
    ExprOp.wf, exprWf, bind, Option.bind] at hbw
  rw [hnum] at hbw
  have hlt16 : (0 : Nat) < 16 := by decide
  simp only [hlt16, hlt, decide_true, Bool.and_self, ↓reduceIte] at hbw
  dsimp only [evalExprGo] at hbw
  simp only [hwPos, ↓reduceIte] at hbw
  cases hbw
  exact ⟨w, x, hterm, rfl⟩

private theorem numxZero_den_eq {tm : TheoryModel} {si : SemInst tm}
    {v : DynVal tm.R tm.U tm.D} (h : PatDenotes tm si (pnumx (eLit 0)) v) :
    v = ⟨.int, 0⟩ := by
  dsimp only [pnumx, eLit, PatDenotes, evalExpr, evalExprGo, evalExprStep,
    ExprOp.wf, exprWf, maxRpnDepth, List.length, List.all] at h
  rcases h with ⟨n, hn, rfl⟩
  cases hn
  rfl

private theorem bool_appv_const_mid_sound {sop opC : NodeOp} {u : Prop}
    (hsop : sop = .and ∨ sop = .or)
    (hconst : ∀ {tm : TheoryModel} {v : DynVal tm.R tm.U tm.D},
      evalPatPureOp? tm opC [] = some v → v = ⟨.bool, u⟩)
    (hins : ∀ xs ys : List Prop,
      boolVariadicFold sop (xs ++ u :: ys) = boolVariadicFold sop (xs ++ ys))
    {tm : TheoryModel} {si : SemInst tm} {vL vR : DynVal tm.R tm.U tm.D}
    (hL : PatDenotes tm si
      (pappv sop [plist 0, .const opC.toUInt16, plist 1]) vL)
    (hR : PatDenotes tm si (pappv sop [plist 0, plist 1]) vR) :
    vL = vR := by
  dsimp only [pappv, plist, PatDenotes] at hL hR
  rcases hL with ⟨_, dvsL, hdecL, _, hitemsL, hevL⟩
  rw [NodeOp.ofUInt16?_toUInt16] at hdecL; cases hdecL
  rcases hR with ⟨_, dvsR, hdecR, _, hitemsR, hevR⟩
  rw [NodeOp.ofUInt16?_toUInt16] at hdecR; cases hdecR
  dsimp only [AppvItemsDenotes] at hitemsL hitemsR
  rcases hitemsL with ⟨xs0, _, rfl, hl0, vC, _, rfl, hC, xs1, _, rfl, hl1, rfl⟩
  rcases hitemsR with ⟨ys0, _, rfl, jl0, ys1, _, rfl, jl1, rfl⟩
  rw [hl0] at jl0; cases jl0
  rw [hl1] at jl1; cases jl1
  have hvC : vC = ⟨.bool, u⟩ := hconst (const_den_elim hC)
  subst hvC
  have hsop' : sop = .and ∨ sop = .or ∨ sop = .xor := hsop.elim .inl (fun h => .inr (.inl h))
  rcases (appvSemOp_bool_false_iff hsop').mp hevL with ⟨psL, hmapL, rfl⟩
  rcases (appvSemOp_bool_false_iff hsop').mp hevR with ⟨psR, hmapR, rfl⟩
  rcases append_eq_map hmapL with ⟨ps0, psRest, rfl, hx0, hrest⟩
  rcases cons_eq_map hrest with ⟨mid, ps1, rfl, hmid, hx1⟩
  have hmidEq : mid = u := (dynVal_bool_inj hmid).symm
  rcases append_eq_map hmapR with ⟨qs0, qs1, rfl, hq0, hq1⟩
  obtain rfl := map_bool_inj (hx0.symm.trans hq0)
  obtain rfl := map_bool_inj (hx1.symm.trans hq1)
  rw [hmidEq]
  exact dyn_congr (hins ps0 ps1)

public section

rare_rewrite ruleBoolNotNot :
  pNot (pNot (pvar 0)) ↦ pvar 0 with [gBool 0]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app1_den_elim hL with ⟨v1, h1, hevL⟩
    rcases (evalPatPureOp?_not_iff).mp hevL with ⟨P1, hdv1, rfl⟩
    have hv1 : v1 = ⟨.bool, P1⟩ := by cases hdv1; rfl
    subst hv1
    rcases app1_den_elim h1 with ⟨v0, h0, hev1⟩
    rcases (evalPatPureOp?_not_iff).mp hev1 with ⟨P0, hdv0, hP1⟩
    have hv0 : v0 = ⟨.bool, P0⟩ := by cases hdv0; rfl
    subst hv0
    have hPeq : P1 = ¬ P0 := dynVal_bool_inj hP1
    obtain rfl : vR = ⟨.bool, P0⟩ := Option.some.inj ((var_den_eq hR).symm.trans (var_den_eq h0))
    rw [hPeq]
    exact dyn_congr (propext Classical.not_not)

rare_rewrite ruleBoolAndTrue :
  pAndV [plist 0, pTrue, plist 1] ↦ pAndV [plist 0, plist 1]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule, pAndV, pTrue] at hL hR
    exact bool_appv_const_mid_sound (Or.inl rfl)
      (fun h => (evalPatPureOp?_boolTrue_iff).mp h)
      (fun xs ys => by
        dsimp only [boolVariadicFold]
        exact foldLeft1_bool_insert _ True True smtAnd_assoc smtAnd_true_left
          smtAnd_true_right rfl xs ys)
      hL hR

rare_rewrite ruleBoolOrFalse :
  pOrV [plist 0, pFalse, plist 1] ↦ pOrV [plist 0, plist 1]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule, pOrV, pFalse] at hL hR
    exact bool_appv_const_mid_sound (Or.inr rfl)
      (fun h => (evalPatPureOp?_boolFalse_iff).mp h)
      (fun xs ys => by
        dsimp only [boolVariadicFold]
        exact foldLeft1_bool_insert _ False False smtOr_assoc smtOr_false_left
          smtOr_false_right rfl xs ys)
      hL hR

rare_rewrite ruleEqRefl :
  pEq (pvar 0) (pvar 0) ↦ pTrue
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app2_den_elim hL with ⟨x, y, hx, hy, hevL⟩
    obtain rfl : x = y := Option.some.inj ((var_den_eq hx).symm.trans (var_den_eq hy))
    rcases (evalPatPureOp?_eq_pair_iff).mp hevL with ⟨σ, a, b, ha, hb, rfl⟩
    subst ha
    have hab : a = b := eq_of_heq (Sigma.mk.inj hb).2
    subst hab
    rw [(evalPatPureOp?_boolTrue_iff).mp (const_den_elim hR)]
    exact dyn_congr (propext ⟨fun _ => trivial, fun _ => rfl⟩)

rare_rewrite ruleEqSymm :
  pEq (pvar 0) (pvar 1) ↦ pEq (pvar 1) (pvar 0)
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app2_den_elim hL with ⟨xL, yL, hxL, hyL, hevL⟩
    rcases app2_den_elim hR with ⟨yR, xR, hyR, hxR, hevR⟩
    obtain rfl : xL = xR := Option.some.inj ((var_den_eq hxL).symm.trans (var_den_eq hxR))
    obtain rfl : yL = yR := Option.some.inj ((var_den_eq hyL).symm.trans (var_den_eq hyR))
    rcases (evalPatPureOp?_eq_pair_iff).mp hevL with ⟨σ, a, b, rfl, hb, rfl⟩
    rcases (evalPatPureOp?_eq_pair_iff).mp hevR with ⟨σ', b', a', hb', ha', rfl⟩
    cases ha'
    have hbeq : b = b' := eq_of_heq (Sigma.mk.inj (hb.symm.trans hb')).2
    subst hbeq
    exact dyn_congr (propext eq_comm)

rare_rewrite ruleIteTrue :
  pIte pTrue (pvar 0) (pvar 1) ↦ pvar 0 with [gSame 0 1]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app3_den_elim hL with ⟨vc, v0, v1, hc, h0, h1, hevL⟩
    rw [(evalPatPureOp?_boolTrue_iff).mp (const_den_elim hc)] at hevL
    rcases (evalPatPureOp?_ite_iff).mp hevL with ⟨c, σ, t, e, heq, rfl⟩
    have hcT : c = True := (dynVal_bool_inj (List.cons.inj heq).1).symm
    have hv0 : v0 = ⟨σ, t⟩ := (List.cons.inj (List.cons.inj heq).2).1
    obtain rfl : vR = v0 := Option.some.inj ((var_den_eq hR).symm.trans (var_den_eq h0))
    rw [hv0, hcT]
    dsimp only [Ops.Core.smtIte]
    simp only [↓reduceIte]

rare_rewrite ruleIteSame :
  pIte (pvar 0) (pvar 1) (pvar 1) ↦ pvar 1 with [gBool 0]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app3_den_elim hL with ⟨vc, v1, v1', _, h1, h1', hevL⟩
    obtain rfl : v1 = v1' := Option.some.inj ((var_den_eq h1).symm.trans (var_den_eq h1'))
    rcases (evalPatPureOp?_ite_iff).mp hevL with ⟨c, σ, t, e, heq, rfl⟩
    have hv1 : v1 = ⟨σ, t⟩ := (List.cons.inj (List.cons.inj heq).2).1
    have hv1' : v1 = ⟨σ, e⟩ := (List.cons.inj (List.cons.inj (List.cons.inj heq).2).2).1
    have hte : t = e := eq_of_heq (Sigma.mk.inj (hv1.symm.trans hv1')).2
    obtain rfl : vR = v1 := Option.some.inj ((var_den_eq hR).symm.trans (var_den_eq h1))
    rw [hv1, hte]
    dsimp only [Ops.Core.smtIte]
    exact dyn_congr (ite_self e)

rare_rewrite ruleIteNot :
  pIte (pNot (pvar 0)) (pvar 1) (pvar 2) ↦
    pIte (pvar 0) (pvar 2) (pvar 1) with [gBool 0, gSame 1 2]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app3_den_elim hL with ⟨vn, v1L, v2L, hn, h1L, h2L, hevL⟩
    rcases app1_den_elim hn with ⟨v0L, h0L, hevn⟩
    rcases (evalPatPureOp?_not_iff).mp hevn with ⟨P0, hdv0, hvn⟩
    have hv0L : v0L = ⟨.bool, P0⟩ := by cases hdv0; rfl
    subst hv0L; subst hvn
    rcases app3_den_elim hR with ⟨v0R, v2R, v1R, h0R, h2R, h1R, hevR⟩
    obtain rfl : v1L = v1R := Option.some.inj ((var_den_eq h1L).symm.trans (var_den_eq h1R))
    obtain rfl : v2L = v2R := Option.some.inj ((var_den_eq h2L).symm.trans (var_den_eq h2R))
    have hv0Eq : v0R = ⟨.bool, P0⟩ :=
      Option.some.inj ((var_den_eq h0R).symm.trans (var_den_eq h0L))
    subst hv0Eq
    rcases (evalPatPureOp?_ite_iff).mp hevL with ⟨cL, σ, tL, eL, heqL, rfl⟩
    rcases (evalPatPureOp?_ite_iff).mp hevR with ⟨cR, σ', tR, eR, heqR, rfl⟩
    have hcL : cL = ¬ P0 := (dynVal_bool_inj (List.cons.inj heqL).1).symm
    have hcR : cR = P0 := (dynVal_bool_inj (List.cons.inj heqR).1).symm
    have ht1 : (⟨σ, tL⟩ : DynVal tm.R tm.U tm.D) = ⟨σ', eR⟩ :=
      (List.cons.inj (List.cons.inj heqL).2).1.symm.trans
        (List.cons.inj (List.cons.inj (List.cons.inj heqR).2).2).1
    cases ht1
    have he1 : eL = tR := eq_of_heq (Sigma.mk.inj
      ((List.cons.inj (List.cons.inj (List.cons.inj heqL).2).2).1.symm.trans
        (List.cons.inj (List.cons.inj heqR).2).1)).2
    subst he1; rw [hcL, hcR]
    apply dyn_congr
    dsimp only [Ops.Core.smtIte]
    by_cases hP : P0
    · simp only [hP, not_true_eq_false, ↓reduceIte]
    · simp only [hP, not_false_eq_true, ↓reduceIte]

rare_rewrite ruleBvAddZero :
  pBvAdd2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app2_den_elim hL with ⟨x, z, hx, hz, hevL⟩
    rcases bvZeroWidth_den_elim hz with ⟨w, x0, hterm0, rfl⟩
    have hxEq : x = ⟨.bv w, x0⟩ := Option.some.inj ((var_den_eq hx).symm.trans hterm0)
    subst hxEq
    rcases (evalPatPureOp?_bv_nary_iff (op := .bvadd) rfl).mp hevL with
      ⟨w', y0, ys, hmap, rfl⟩
    cases (Sigma.mk.inj (List.cons.inj hmap).1).1
    have hy0 : x0 = y0 := dynVal_bv_inj (List.cons.inj hmap).1
    have hys : ys = [0#w] := by
      have htl := (List.cons.inj hmap).2
      cases ys with
      | nil => cases htl
      | cons y1 ys' =>
        cases ys' with
        | cons _ _ => cases (List.cons.inj htl).2
        | nil =>
          dsimp only [List.map] at htl
          exact congrArg (· :: []) (dynVal_bv_inj (List.cons.inj htl).1).symm
    subst hy0; subst hys
    obtain rfl : vR = ⟨.bv w, x0⟩ := Option.some.inj ((var_den_eq hR).symm.trans hterm0)
    dsimp only [bvVariadicFold, Ops.Bv.bvadd]
    rw [foldLeft1_cons_cons, foldLeft1_singleton]
    exact dyn_congr (BitVec.add_zero x0)

rare_rewrite ruleBvAndNotSelf :
  pBvAnd2 (pvar 0) (pBvNot (pvar 0)) ↦
    withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app2_den_elim hL with ⟨x, nx, hx, hnx, hevL⟩
    rcases app1_den_elim hnx with ⟨x', hx', hevnx⟩
    rcases bvZeroWidth_den_elim hR with ⟨w, x0, hterm0, rfl⟩
    have hxEq : x = ⟨.bv w, x0⟩ := Option.some.inj ((var_den_eq hx).symm.trans hterm0)
    have hx'Eq : x' = ⟨.bv w, x0⟩ := Option.some.inj ((var_den_eq hx').symm.trans hterm0)
    subst hxEq; subst hx'Eq
    rcases (evalPatPureOp?_bv_un_iff (Or.inl rfl)).mp hevnx with ⟨w1, x1, hx1, rfl⟩
    cases (Sigma.mk.inj (List.cons.inj hx1).1).1
    have hx1Eq : x0 = x1 := dynVal_bv_inj (List.cons.inj hx1).1
    subst hx1Eq
    rcases (evalPatPureOp?_bv_nary_iff (op := .bvand) rfl).mp hevL with
      ⟨w', y0, ys, hmap, rfl⟩
    cases (Sigma.mk.inj (List.cons.inj hmap).1).1
    have hy0 : x0 = y0 := dynVal_bv_inj (List.cons.inj hmap).1
    have hys : ys = [Ops.Bv.bvnot x0] := by
      have htl := (List.cons.inj hmap).2
      cases ys with
      | nil => cases htl
      | cons y1 ys' =>
        cases ys' with
        | cons _ _ => cases (List.cons.inj htl).2
        | nil =>
          dsimp only [List.map] at htl
          exact congrArg (· :: []) (dynVal_bv_inj (List.cons.inj htl).1).symm
    subst hy0; subst hys
    dsimp only [bvVariadicFold, Ops.Bv.bvand, Ops.Bv.bvnot]
    rw [foldLeft1_cons_cons, foldLeft1_singleton]
    exact dyn_congr (BitVec.and_not_self x0)

rare_rewrite ruleBvXorSelf :
  pBvXor2 (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app2_den_elim hL with ⟨x, y, hx, hy, hevL⟩
    rcases bvZeroWidth_den_elim hR with ⟨w, x0, hterm0, rfl⟩
    have hxEq : x = ⟨.bv w, x0⟩ := Option.some.inj ((var_den_eq hx).symm.trans hterm0)
    have hyEq : y = ⟨.bv w, x0⟩ := Option.some.inj ((var_den_eq hy).symm.trans hterm0)
    subst hxEq; subst hyEq
    rcases (evalPatPureOp?_bv_nary_iff (op := .bvxor) rfl).mp hevL with
      ⟨w', y0, ys, hmap, rfl⟩
    cases (Sigma.mk.inj (List.cons.inj hmap).1).1
    have hy0 : x0 = y0 := dynVal_bv_inj (List.cons.inj hmap).1
    have hys : ys = [x0] := by
      have htl := (List.cons.inj hmap).2
      cases ys with
      | nil => cases htl
      | cons y1 ys' =>
        cases ys' with
        | cons _ _ => cases (List.cons.inj htl).2
        | nil =>
          dsimp only [List.map] at htl
          exact congrArg (· :: []) (dynVal_bv_inj (List.cons.inj htl).1).symm
    subst hy0; subst hys
    dsimp only [bvVariadicFold, Ops.Bv.bvxor]
    rw [foldLeft1_cons_cons, foldLeft1_singleton]
    exact dyn_congr (BitVec.xor_self (x := x0))

rare_rewrite ruleIntAddZero :
  pIntAdd2 (pvar 0) (pnumx (eLit 0)) ↦ pvar 0 with [gInt 0]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app2_den_elim hL with ⟨x, z, hx, hz, hevL⟩
    rw [numxZero_den_eq hz] at hevL
    rcases (evalPatPureOp?_int_nary_iff (op := .intAdd) rfl).mp hevL with ⟨ns, hns, rfl⟩
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | _⟩⟩ <;> try (cases hns; done)
    have hxEq : x = ⟨.int, n0⟩ := (List.cons.inj hns).1
    have hzEq : (0 : Int) = n1 := dynVal_int_inj (List.cons.inj (List.cons.inj hns).2).1
    subst hzEq
    obtain rfl : vR = x := Option.some.inj ((var_den_eq hR).symm.trans (var_den_eq hx))
    rw [hxEq]
    dsimp only [intVariadicFold, Ops.Ints.intAdd]
    rw [foldLeft1_cons_cons, foldLeft1_singleton]
    exact dyn_congr (Int.add_zero n0)

rare_rewrite ruleIntSubSelf :
  pIntSub (pvar 0) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app2_den_elim hL with ⟨x, y, hx, hy, hevL⟩
    obtain rfl : x = y := Option.some.inj ((var_den_eq hx).symm.trans (var_den_eq hy))
    rcases (evalPatPureOp?_int_bin_iff (op := .intSub) rfl).mp hevL with ⟨a, b, hab, rfl⟩
    have ha : x = ⟨.int, a⟩ := (List.cons.inj hab).1
    have hb : x = ⟨.int, b⟩ := (List.cons.inj (List.cons.inj hab).2).1
    have habEq : a = b := dynVal_int_inj (ha.symm.trans hb)
    subst habEq
    rw [numxZero_den_eq hR]
    dsimp only [intBinTotalSem, Ops.Ints.intSub]
    exact dyn_congr (Int.sub_self a)

rare_rewrite ruleIntNegNeg :
  pIntNeg (pIntNeg (pvar 0)) ↦ pvar 0 with [gInt 0]
  by
    intro tm si _ _ vL vR hL hR _
    dsimp only [mkRewriteRule] at hL hR
    rcases app1_den_elim hL with ⟨v1, h1, hevL⟩
    rcases (evalPatPureOp?_int_un_iff (op := .intNegOp) rfl).mp hevL with ⟨a1, ha1, rfl⟩
    rcases app1_den_elim h1 with ⟨v0, h0, hev1⟩
    rcases (evalPatPureOp?_int_un_iff (op := .intNegOp) rfl).mp hev1 with ⟨a0, ha0, hv1⟩
    have h1eq : v1 = ⟨.int, a1⟩ := (List.cons.inj ha1).1
    have hv0eq : v0 = ⟨.int, a0⟩ := (List.cons.inj ha0).1
    have haEq : a1 = -a0 := dynVal_int_inj (h1eq.symm.trans hv1)
    obtain rfl : vR = v0 := Option.some.inj ((var_den_eq hR).symm.trans (var_den_eq h0))
    rw [hv0eq, haEq]
    dsimp only [intUnSem, Ops.Ints.intNeg]
    exact dyn_congr (Int.neg_neg a0)

/-- Pre-verified starter ROM bundling all 14 sample rules across Bool, Eq, ITE, BV, and Int. -/
@[expose] def sampleVerifiedRules : List VerifiedRule :=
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
