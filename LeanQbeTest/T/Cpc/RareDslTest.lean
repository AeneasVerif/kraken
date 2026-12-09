/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Tactics
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.Wf
import LeanQbe.T.Examples.Cpc.Dag.View
import LeanQbe.T.Examples.Cpc.Dag.Typing
import LeanQbe.T.Examples.Cpc.Dag.Eval
import LeanQbe.T.Examples.Cpc.Dag.Sound
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Examples.Cpc.Rare.Dsl

/-!
# `Cpc.RareDslTest`: End-to-End Verified RARE DSL, ROM & `DagView` Soundness Tests (`<= std3`)

Standalone leaf verification suite (`[M6]` private imports only) covering `Cpc.Rare`:

1. **28 Verified RARE Rules** built with `rare_rewrite` / `rare_step` and automated via
   `rare_bool` / `rare_bv` / `rare_arith` across Bool, Equality, ITE, BitVector (width-generic,
   indexed, bitwise, comparison, variadic), and Int (unary, binary, comparison, variadic),
   plus conditional premise rules (`⊢`).
2. **`"CPCR"` ROM Compilation & `SemRomSound`**: compiles all 28 test rules (`#guard`) plus a
   focused 4-rule execution ROM (`execRomBytes`) with kernel-proved `SemRomSound`.
3. **End-to-End `Dag.DagView` Execution Soundness**: builds a well-formed `Dag.DagView`
   (`rareTestDag_wf : rareTestDag.Wf`), executes `rareVmExec` & `rareVmExecStep` on Boolean,
   BitVector, Int, and conditional premise steps, and transfers truth/equality directly to
   any `Model rareTestDag.sig` via `rareVmExecStep_rom_dag_sound` and `rareVmExec_dag_sound`.
4. **Axiom & Firewall Audit**: `#assert_std3` + `AxiomAudit.checkAllowedAxioms` (`<= std3`,
   `0` unsafe) plus module-import hygiene checks on `Cpc.Rare.{Pat,Sem,Dsl}`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.RareDslTest

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl

/-! ## 1. Verified RARE Rules Across Bool, Equality, ITE, BV, and Int (28 Rules) -/

-- Bool (7 rules: fixed-arity, variadic APPV+LIST, conditional `rare_step`)
rare_rewrite tBoolNotNot :
  pNot (pNot (pvar 0)) ↦ pvar 0 with [gBool 0]
  by rare_bool

rare_rewrite tBoolAndTrueV :
  pAndV [plist 0, pTrue, plist 1] ↦ pAndV [plist 0, plist 1]
  by rare_bool

rare_rewrite tBoolOrFalseV :
  pOrV [plist 0, pFalse, plist 1] ↦ pOrV [plist 0, plist 1]
  by rare_bool

rare_rewrite tBoolXorFalseV :
  pXorV [plist 0, pFalse, plist 1] ↦ pXorV [plist 0, plist 1]
  by rare_bool

rare_rewrite tBoolAndSelf :
  pAnd2 (pvar 0) (pvar 0) ↦ pvar 0 with [gBool 0]
  by rare_bool

rare_rewrite tBoolOrSelf :
  pOr2 (pvar 0) (pvar 0) ↦ pvar 0 with [gBool 0]
  by rare_bool

rare_step tBoolAndContra :
  [pvar 0, pNot (pvar 0)] ⊢ pFalse with [gBool 0]
  by rare_bool

-- Equality & Distinct (4 rules)
rare_rewrite tEqRefl :
  pEq (pvar 0) (pvar 0) ↦ pTrue
  by rare_bool

rare_rewrite tEqSymm :
  pEq (pvar 0) (pvar 1) ↦ pEq (pvar 1) (pvar 0)
  by rare_bool

rare_rewrite tDistinctSelfFalse :
  pDistinct (pvar 0) (pvar 0) ↦ pFalse
  by rare_bool

rare_rewrite tDistinctSymm :
  pDistinct (pvar 0) (pvar 1) ↦ pDistinct (pvar 1) (pvar 0)
  by rare_bool

-- ITE (4 rules)
rare_rewrite tIteTrue :
  pIte pTrue (pvar 0) (pvar 1) ↦ pvar 0 with [gSame 0 1]
  by rare_bool

rare_rewrite tIteFalse :
  pIte pFalse (pvar 0) (pvar 1) ↦ pvar 1 with [gSame 0 1]
  by rare_bool

rare_rewrite tIteSame :
  pIte (pvar 0) (pvar 1) (pvar 1) ↦ pvar 1 with [gBool 0]
  by rare_bool

rare_rewrite tIteNot :
  pIte (pNot (pvar 0)) (pvar 1) (pvar 2) ↦ pIte (pvar 0) (pvar 2) (pvar 1) with [gBool 0, gSame 1 2]
  by rare_bool

-- BitVector (7 rules: arithmetic, bitwise, indexed, comparison, variadic)
rare_rewrite tBvAddZero :
  pBvAdd2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by rare_bv

rare_rewrite tBvOrZero :
  pBvOr2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by rare_bv

rare_rewrite tBvXorSelf :
  pBvXor2 (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by rare_bv

rare_rewrite tBvAndNotSelf :
  pBvAnd2 (pvar 0) (pBvNot (pvar 0)) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by rare_bv

rare_rewrite tBvUremSelf :
  pBvUrem (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by rare_bv

rare_rewrite tBvAndAllOnesV :
  pBvAndV [pvar 0, plist 0, withBvWidth 0 0 (bvxOnes (eReg 0)), plist 1] ↦
    pBvAndV [pvar 0, plist 0, plist 1]
  by rare_bv

rare_rewrite tBvZeroExt0 :
  pBvZeroExt (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
  by rare_bv

-- Int Arithmetic (6 rules: unary, binary, comparison, variadic)
rare_rewrite tIntAddZero :
  pIntAdd2 (pvar 0) (pnumx (eLit 0)) ↦ pvar 0 with [gInt 0]
  by rare_arith

rare_rewrite tIntAddZeroV :
  pIntAddV [plist 0, pnumx (eLit 0), plist 1] ↦ pIntAddV [plist 0, plist 1]
  by rare_arith

rare_rewrite tIntSubSelf :
  pIntSub (pvar 0) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_arith

rare_rewrite tIntNegNeg :
  pIntNeg (pIntNeg (pvar 0)) ↦ pvar 0 with [gInt 0]
  by rare_arith

rare_rewrite tIntLtRefl :
  pIntLt (pvar 0) (pvar 0) ↦ pFalse with [gInt 0]
  by rare_arith

rare_rewrite tIntAbsNeg :
  pIntAbs (pIntNeg (pvar 0)) ↦ pIntAbs (pvar 0) with [gInt 0]
  by rare_arith

private def testVerifiedRules : List VerifiedRule :=
  [ toVerifiedRule tBoolNotNot
  , toVerifiedRule tBoolAndTrueV
  , toVerifiedRule tBoolOrFalseV
  , toVerifiedRule tBoolXorFalseV
  , toVerifiedRule tBoolAndSelf
  , toVerifiedRule tBoolOrSelf
  , tBoolAndContra
  , toVerifiedRule tEqRefl
  , toVerifiedRule tEqSymm
  , toVerifiedRule tDistinctSelfFalse
  , toVerifiedRule tDistinctSymm
  , toVerifiedRule tIteTrue
  , toVerifiedRule tIteFalse
  , toVerifiedRule tIteSame
  , toVerifiedRule tIteNot
  , toVerifiedRule tBvAddZero
  , toVerifiedRule tBvOrZero
  , toVerifiedRule tBvXorSelf
  , toVerifiedRule tBvAndNotSelf
  , toVerifiedRule tBvUremSelf
  , toVerifiedRule tBvAndAllOnesV
  , toVerifiedRule tBvZeroExt0
  , toVerifiedRule tIntAddZero
  , toVerifiedRule tIntAddZeroV
  , toVerifiedRule tIntSubSelf
  , toVerifiedRule tIntNegNeg
  , toVerifiedRule tIntLtRefl
  , toVerifiedRule tIntAbsNeg
  ]

#guard testVerifiedRules.length == 28
#guard sampleVerifiedRules.length == 14

/-! ## 2. `"CPCR"` ROM Compilation & `SemRomSound` Verification -/

private def testRomBytes : ByteArray :=
  (encodeVerifiedRom testVerifiedRules).getD ByteArray.empty

private def sampleRomBytes : ByteArray :=
  (encodeVerifiedRom sampleVerifiedRules).getD ByteArray.empty

private def execRomRules : List VerifiedRule :=
  [ toVerifiedRule tBoolNotNot
  , tBoolAndContra
  , toVerifiedRule tBvAddZero
  , toVerifiedRule tIntSubSelf
  ]

private def execRomBytes : ByteArray :=
  (encodeVerifiedRom execRomRules).getD ByteArray.empty

#guard (encodeVerifiedRom testVerifiedRules).isSome
#guard (encodeVerifiedRom sampleVerifiedRules).isSome
#guard (encodeVerifiedRom execRomRules).isSome

private theorem execRom_eq_some :
    ∃ rom, encodeVerifiedRom execRomRules = some rom ∧ execRomBytes = rom := by
  have hsome : (encodeVerifiedRom execRomRules).isSome = true := by decide
  cases h : encodeVerifiedRom execRomRules with
  | none => simp [h] at hsome
  | some rom => exact ⟨rom, rfl, by simp [execRomBytes, h]⟩

private theorem execRom_sound : SemRomSound execRomBytes := by
  rcases execRom_eq_some with ⟨rom, henc, hrom⟩
  rw [hrom]
  exact encodeVerifiedRom_sound henc

private theorem execRom_decode2 :
    decodeRomRule execRomBytes 2 = some (tBvAddZero.rw.toRule NodeOp.eq.toUInt16) := by
  rcases execRom_eq_some with ⟨rom, henc, hrom⟩
  rw [hrom]
  exact decodeRomRule_encodeRom henc 2 (by simp [execRomRules]) tBvAddZero.wf

private theorem execRom_decode3 :
    decodeRomRule execRomBytes 3 = some (tIntSubSelf.rw.toRule NodeOp.eq.toUInt16) := by
  rcases execRom_eq_some with ⟨rom, henc, hrom⟩
  rw [hrom]
  exact decodeRomRule_encodeRom henc 3 (by simp [execRomRules]) tIntSubSelf.wf

/-! ## 3. End-to-End `Dag.DagView` Execution & Theory-Model Transfer -/

private def finalizeTestProb (sorts : Array SortRec) (syms : Array SymRec)
    (nodes : Array NodeRec) (lits : Array UInt64) (asserts : Array TermId) : Prob :=
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := UInt32.ofNat sorts.size, nSyms := UInt32.ofNat syms.size,
      nNodes := UInt32.ofNat nodes.size, nPool := 0,
      nLit := UInt32.ofNat lits.size, nAsserts := UInt32.ofNat asserts.size,
      nLemmas := 0, nDt := 0, probBytes := 0, romBytes := 0 }
  { header := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes },
    sorts, syms, nodes, pool := #[], lits, asserts, lemmas := #[], dt := #[] }

private def emptyTestCert : Cert :=
  let hdr : CertHeader :=
    { magic := certMagic, version := formatVersion,
      nSortsX := 0, nSymsX := 0, nNodesX := 0, nPoolX := 0, nLitX := 0,
      nSteps := 0, stepWords := 0, maxDepth := 0, auxBytes := 0, scratchBytes := 0 }
  { header := hdr, sortsX := #[], symsX := #[], nodesX := #[], poolX := #[],
    litsX := #[], steps := #[], aux := [] }

-- Nodes (0..12):
--  0: symRef p : Bool
--  1: not(0) : Bool
--  2: not(1) : Bool
--  3: eq(2, 0) : Bool          -- ((not (not p)) = p), rule 0 (`tBoolNotNot`)
--  4: symRef a : BV8
--  5: bvLit 0#8 : BV8
--  6: bvadd(4, 5) : BV8
--  7: eq(6, 4) : Bool          -- ((bvadd a 0#8) = a), rule 2 (`tBvAddZero`)
--  8: symRef z : Int
--  9: intPos 0 : Int
-- 10: intSub(8, 8) : Int
-- 11: eq(10, 9) : Bool         -- ((z - z) = 0), rule 3 (`tIntSubSelf`)
-- 12: boolFalse : Bool         -- false via `prems := #[0, 1]`, rule 1 (`tBoolAndContra`)
private def rareTestDag : Dag.DagView :=
  let sorts : Array SortRec :=
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .int,  a := 0, b := 0 }
     , { self := 2, kind := .bv,   a := 8, b := 0 } ]
  let syms : Array SymRec :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 }
     , { self := 1, kind := .funSym, arity := 0, retSort := 2, argPoolOff := 0 }
     , { self := 2, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 } ]
  let nodes : Array NodeRec :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.not.toUInt16,       ar := .inline1, sortId := 0 }
     , { a0 := 1, a1 := 0, op := NodeOp.not.toUInt16,       ar := .inline1, sortId := 0 }
     , { a0 := 2, a1 := 0, op := NodeOp.eq.toUInt16,        ar := .inline2, sortId := 0 }
     , { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 2 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16,     ar := .literal, sortId := 2 }
     , { a0 := 4, a1 := 5, op := NodeOp.bvadd.toUInt16,     ar := .inline2, sortId := 2 }
     , { a0 := 6, a1 := 4, op := NodeOp.eq.toUInt16,        ar := .inline2, sortId := 0 }
     , { a0 := 2, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 1 }
     , { a0 := 0, a1 := 0, op := NodeOp.intPos.toUInt16,    ar := .literal, sortId := 1 }
     , { a0 := 8, a1 := 8, op := NodeOp.intSub.toUInt16,    ar := .inline2, sortId := 1 }
     , { a0 := 10, a1 := 9, op := NodeOp.eq.toUInt16,       ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ]
  let prob := finalizeTestProb sorts syms nodes #[0] #[0, 1]
  { prob, cert := emptyTestCert }

#guard rareTestDag.checkWf
#guard rareVmExec (toRareDagView rareTestDag) execRomBytes 0 2 0 #[] #[] NodeOp.eq.toUInt16
#guard rareVmExecStep (toRareDagView rareTestDag) execRomBytes 0 3 #[] #[]
#guard rareVmExec (toRareDagView rareTestDag) execRomBytes 2 6 4 #[] #[] NodeOp.eq.toUInt16
#guard rareVmExecStep (toRareDagView rareTestDag) execRomBytes 2 7 #[] #[]
#guard rareVmExec (toRareDagView rareTestDag) execRomBytes 3 10 9 #[] #[] NodeOp.eq.toUInt16
#guard rareVmExecStep (toRareDagView rareTestDag) execRomBytes 3 11 #[] #[]
#guard rareVmExecStep (toRareDagView rareTestDag) execRomBytes 1 12 #[0, 1] #[]
#guard rareVmExecStep (toRareDagView rareTestDag) testRomBytes 0 3 #[] #[]
#guard rareVmExecStep (toRareDagView rareTestDag) testRomBytes 15 7 #[] #[]
#guard rareVmExecStep (toRareDagView rareTestDag) testRomBytes 24 11 #[] #[]
#guard rareVmExecStep (toRareDagView rareTestDag) testRomBytes 6 12 #[0, 1] #[]
#guard rareVmExecStep (toRareDagView rareTestDag) sampleRomBytes 0 3 #[] #[]
#guard rareVmExecStep (toRareDagView rareTestDag) sampleRomBytes 8 7 #[] #[]
#guard rareVmExecStep (toRareDagView rareTestDag) sampleRomBytes 12 11 #[] #[]

private theorem checkDagWf_emptyCert_of_tables {p : Prob} {pSorts : Array SmtSort}
    {pSyms : Array (SymKind × FunSig)} {pNodes : Array ValidNodeInfo}
    (hpFr : p.wellFramedB = true) (hpDt : (p.header.nDt != 0) = false)
    (hpS : resolveSortTable? p.sorts.toList #[] = some pSorts)
    (hpSy : resolveSymTable? p.pool pSorts p.syms.toList #[] = some pSyms)
    (hpN : validateNodeTable? p.pool p.lits pSorts pSyms p.nodes.toList #[] = some pNodes)
    (hAss : allBoolNodeIdsB pNodes p.asserts.toList = true)
    (hLem : allBoolNodeIdsB pNodes p.lemmas.toList = true) :
    DagWf p emptyTestCert := by
  have hvp : validateProbTables? p = some (pSorts, pSyms, pNodes) := by
    unfold validateProbTables?
    simp only [hpFr, hpDt, hpS, hpSy, hpN, hAss, hLem, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, Bool.and_self, Bind.bind, Option.bind]
  have hcFr : emptyTestCert.wellFramedB = true := by decide
  have hcS : resolveSortTable? emptyTestCert.sortsX.toList pSorts = some pSorts := rfl
  have hcSy : resolveSymTable? emptyTestCert.poolX pSorts emptyTestCert.symsX.toList pSyms =
      some pSyms := rfl
  have hcN : validateNodeTable? emptyTestCert.poolX emptyTestCert.litsX pSorts pSyms
      emptyTestCert.nodesX.toList pNodes = some pNodes := rfl
  have hSt : validateCertStepsLoop p emptyTestCert pNodes 0 #[] []
      emptyTestCert.steps.toList = true := rfl
  unfold DagWf checkDagWf
  simp only [hcFr, hvp, hcS, hcSy, hcN, hSt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem vNode_cons {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {r : NodeRec} {rs : List NodeRec} {acc out : Array ValidNodeInfo} {info : ValidNodeInfo}
    (h1 : validateNodeRec? pool lits sorts syms acc r = some info)
    (h2 : validateNodeTable? pool lits sorts syms rs (acc.push info) = some out) :
    validateNodeTable? pool lits sorts syms (r :: rs) acc = some out := by
  simp only [validateNodeTable?, h1, h2]

private theorem vNode_symRef {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {a0 sid : UInt32} {skind : SymKind} {ret : SmtSort}
    (hsid : sorts[sid.toNat]? = some ret)
    (hsym : syms[a0.toNat]? = some (skind, { args := [], ret := ret })) :
    validateNodeRec? pool lits sorts syms acc
      { a0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := sid } =
      some { sort := ret, varSymId? := if skind == .varSym then some a0.toNat else none } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  rcases Array.getElem?_eq_some_iff.mp hsym with ⟨hltSy, hgetSy⟩
  have hneOp : (NodeOp.symRef != NodeOp.symRef) = false := rfl
  unfold validateNodeRec?
  simp only [hltS, hltSy, ↓reduceDIte, hgetS, hgetSy, NodeOp.ofUInt16?_toUInt16, hneOp,
    bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
    beq_self_eq_true, Bool.and_self, Bind.bind, Option.bind]

private theorem vNode_inline0 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {sid : UInt32} {op : NodeOp} {declSort : SmtSort}
    (hsid : sorts[sid.toNat]? = some declSort)
    (hno : isNonOpNodeTag op = false) (hnb : isBinderNodeOp op = false)
    (htyp : checkOpTypingB acc op [] declSort = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0 := 0, a1 := 0, op := op.toUInt16, ar := .inline0, sortId := sid } =
      some { sort := declSort } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  unfold validateNodeRec?
  simp [hltS, hgetS, NodeOp.ofUInt16?_toUInt16, hno, hnb, htyp]

private theorem vNode_inline1 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {a0 sid : UInt32} {op : NodeOp} {declSort : SmtSort}
    (hsid : sorts[sid.toNat]? = some declSort)
    (hno : isNonOpNodeTag op = false) (hnb : isBinderNodeOp op = false)
    (ha0 : a0.toNat < acc.size)
    (htyp : checkOpTypingB acc op [a0.toNat] declSort = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0, a1 := 0, op := op.toUInt16, ar := .inline1, sortId := sid } =
      some { sort := declSort } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  have h0 : ¬ a0.toNat ≥ acc.size := by omega
  unfold validateNodeRec?
  simp [hltS, hgetS, NodeOp.ofUInt16?_toUInt16, hno, hnb, h0, htyp]

private theorem vNode_inline2 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {a0 a1 sid : UInt32} {op : NodeOp} {declSort : SmtSort}
    (hsid : sorts[sid.toNat]? = some declSort)
    (hno : isNonOpNodeTag op = false) (hnb : isBinderNodeOp op = false)
    (ha0 : a0.toNat < acc.size) (ha1 : a1.toNat < acc.size)
    (htyp : checkOpTypingB acc op [a0.toNat, a1.toNat] declSort = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0, a1, op := op.toUInt16, ar := .inline2, sortId := sid } =
      some { sort := declSort } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  have h0 : ¬ a0.toNat ≥ acc.size := by omega
  have h1 : ¬ a1.toNat ≥ acc.size := by omega
  unfold validateNodeRec?
  simp only [hltS, ↓reduceDIte, hgetS, NodeOp.ofUInt16?_toUInt16, hno, hnb, h0, h1, htyp,
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]

private theorem vNode_intPos0 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {sid : UInt32} (hsid : sorts[sid.toNat]? = some .int) :
    validateNodeRec? pool lits sorts syms acc
      { a0 := 0, a1 := 0, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := sid } =
      some { sort := .int, natLit? := some 0 } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  unfold validateNodeRec?
  simp [hltS, hgetS, NodeOp.ofUInt16?_toUInt16, extractLitLimbs?,
    nonZeroTopLimbB, limbsToNat]

private theorem vNode_bvLit0 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {sid : UInt32} {w : Nat} (hsid : sorts[sid.toNat]? = some (.bv w))
    (hlit0 : lits[0]? = some 0)
    (hcan : bvLitCanonicalB w [0] = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16, ar := .literal, sortId := sid } =
      some { sort := .bv w } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  rcases Array.getElem?_eq_some_iff.mp hlit0 with ⟨hltL, hgetL⟩
  have hnotgt : ¬ (0 + 1 > lits.size) := by omega
  have hlimbs : extractLitLimbs? lits 0 1 = some [0] := by
    simp [extractLitLimbs?, hltL, hgetL]
  unfold validateNodeRec?
  simp [hltS, hgetS, NodeOp.ofUInt16?_toUInt16, hnotgt, hlimbs, hcan]

private abbrev rareTestSorts : Array SmtSort := #[.bool, .int, .bv 8]

private abbrev rareTestSyms : Array (SymKind × FunSig) :=
  #[ (.funSym, { args := [], ret := .bool })
   , (.funSym, { args := [], ret := .bv 8 })
   , (.funSym, { args := [], ret := .int }) ]

private abbrev rareTestNodes : Array ValidNodeInfo :=
  #[ { sort := .bool }, { sort := .bool }, { sort := .bool }, { sort := .bool }
   , { sort := .bv 8 }, { sort := .bv 8 }, { sort := .bv 8 }, { sort := .bool }
   , { sort := .int }, { sort := .int, natLit? := some 0 }, { sort := .int }
   , { sort := .bool }, { sort := .bool } ]

private theorem rareTestDag_wf : rareTestDag.Wf := by
  have hpN : validateNodeTable? rareTestDag.prob.pool rareTestDag.prob.lits
      rareTestSorts rareTestSyms rareTestDag.prob.nodes.toList #[] = some rareTestNodes := by
    apply vNode_cons (vNode_symRef rfl rfl)
    apply vNode_cons
      (vNode_inline1 (declSort := .bool) rfl rfl rfl (by decide)
        (by dsimp only [checkOpTypingB]; simp))
    apply vNode_cons
      (vNode_inline1 (declSort := .bool) rfl rfl rfl (by decide)
        (by dsimp only [checkOpTypingB]; simp))
    apply vNode_cons
      (vNode_inline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vNode_cons (vNode_symRef rfl rfl)
    apply vNode_cons (vNode_bvLit0 (w := 8) rfl rfl (by decide))
    apply vNode_cons
      (vNode_inline2 (declSort := .bv 8) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vNode_cons
      (vNode_inline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vNode_cons (vNode_symRef rfl rfl)
    apply vNode_cons (vNode_intPos0 rfl)
    apply vNode_cons
      (vNode_inline2 (declSort := .int) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp))
    apply vNode_cons
      (vNode_inline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vNode_cons
      (vNode_inline0 (declSort := .bool) rfl rfl rfl
        (by dsimp only [checkOpTypingB]; simp))
    rfl
  have hAss : allBoolNodeIdsB rareTestNodes rareTestDag.prob.asserts.toList = true := by
    simp [allBoolNodeIdsB, rareTestNodes, rareTestDag, finalizeTestProb]
  exact checkDagWf_emptyCert_of_tables (by decide) (by decide) rfl rfl hpN hAss rfl

private theorem rareTestDag_resolvedSorts :
    rareTestDag.resolvedSorts = #[.bool, .int, .bv 8] := rfl

private theorem rareTestDag_sortOf (i : Nat) :
    rareTestDag.sortOf i = (#[.bool, .int, .bv 8][i]?).getD .bool := by
  simp [Dag.DagView.sortOf, rareTestDag_resolvedSorts]

private theorem rareTestDag_nodeSort (n : Nat) :
    rareTestDag.nodeSort n =
      if n == 4 || n == 5 || n == 6 then .bv 8
      else if n == 8 || n == 9 || n == 10 then .int
      else .bool := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    unfold Dag.DagView.nodeSort
    simp only [rareTestDag_sortOf]
    simp [Dag.DagView.nodeRec?, rareTestDag, finalizeTestProb, emptyTestCert]
  | n + 13 =>
    have h1 : ¬ (n + 13 < 13) := by omega
    unfold Dag.DagView.nodeSort Dag.DagView.nodeRec?
    simp [rareTestDag, finalizeTestProb, emptyTestCert, h1]

private theorem toRareDagView_rareTestDag :
    toRareDagView rareTestDag =
      { nodeOp := rareTestDag.nodeOpCode
        nodeArgs := fun nid =>
          match rareTestDag.nodeChildren? nid with | some cs => cs.toArray | none => #[]
        nodeBitWidth := fun n => if n == 4 || n == 5 || n == 6 then 8 else 0
        nodeConst := fun n => if n == 5 || n == 9 then some 0 else none
        nodeSort := fun n =>
          if n == 4 || n == 5 || n == 6 then .bv
          else if n == 8 || n == 9 || n == 10 then .int
          else .bool
        nodeSortId := rareTestDag.nodeSortId
        nodeIsNil := rareNodeIsNil rareTestDag } := by
  simp only [toRareDagView]
  congr 1
  · funext n
    unfold Dag.DagView.nodeBitWidth
    rw [rareTestDag_nodeSort n]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
    | n + 13 => simp
  · funext n
    unfold rareNodeConst rareBvLitConst? Dag.DagView.intLitAt?
    simp only [Bind.bind, Option.bind, rareTestDag_nodeSort, rareTestDag_sortOf]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp [Dag.DagView.nodeRec?, Dag.DagView.litsForNode, rareTestDag, finalizeTestProb,
        emptyTestCert, extractLitLimbs?, nonZeroTopLimbB, limbsToNat, bvLitCanonicalB]
      try rfl
    | n + 13 =>
      have h1 : ¬ (n + 13 < 13) := by omega
      simp [Dag.DagView.nodeRec?, rareTestDag, finalizeTestProb, emptyTestCert, h1]
  · funext n
    rw [rareTestDag_nodeSort n]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
    | n + 13 => simp [sortTagOfSmtSort]

private theorem dag_step_boolNotNot (M : Model rareTestDag.sig)
    (env : VarEnv M.R M.U M.D) :
    rareTestDag.holdsNode M 3 env :=
  rareVmExecStep_rom_dag_sound rareTestDag_wf M execRom_sound
    (ruleId := 0) (concl := 3) (prems := #[]) (hints := #[])
    (by decide) (by intro _ hc; cases hc) (by decide) env (by intro _ hc; cases hc)

private theorem dag_rewrite_bvAddZero (M : Model rareTestDag.sig)
    (env : VarEnv M.R M.U M.D) :
    rareTestDag.evalDagNode M 6 env = rareTestDag.evalDagNode M 4 env := by
  refine rareVmExec_dag_sound rareTestDag_wf M (rom := execRomBytes)
    (ruleId := 2) (lhs := 6) (rhs := 4) (prems := #[]) (hints := #[])
    execRom_decode2 tBvAddZero.theoryWf tBvAddZero.sound
    (by decide) (by decide) (by intro _ hc; cases hc)
    ?_ env (by intro _ hc; cases hc)
    (by simp [Dag.DagView.nodeSort, Dag.DagView.nodeRec?, rareTestDag, finalizeTestProb])
  rw [toRareDagView_rareTestDag]
  decide

private theorem dag_rewrite_intSubSelf (M : Model rareTestDag.sig)
    (env : VarEnv M.R M.U M.D) :
    rareTestDag.evalDagNode M 10 env = rareTestDag.evalDagNode M 9 env := by
  refine rareVmExec_dag_sound rareTestDag_wf M (rom := execRomBytes)
    (ruleId := 3) (lhs := 10) (rhs := 9) (prems := #[]) (hints := #[])
    execRom_decode3 tIntSubSelf.theoryWf tIntSubSelf.sound
    (by decide) (by decide) (by intro _ hc; cases hc)
    ?_ env (by intro _ hc; cases hc)
    (by simp [Dag.DagView.nodeSort, Dag.DagView.nodeRec?, rareTestDag, finalizeTestProb])
  rw [toRareDagView_rareTestDag]
  decide

private theorem dag_step_contra_absurd (M : Model rareTestDag.sig)
    (env : VarEnv M.R M.U M.D)
    (h0 : rareTestDag.holdsNode M 0 env) (h1 : rareTestDag.holdsNode M 1 env) :
    rareTestDag.holdsNode M 12 env := by
  refine rareVmExecStep_rom_dag_sound rareTestDag_wf M execRom_sound
    (ruleId := 1) (concl := 12) (prems := #[0, 1]) (hints := #[])
    (by decide)
    (by
      intro c hc
      rw [show (#[0, 1] : Array Nat).toList = [0, 1] from rfl] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide)
    (by decide) env ?_
  intro c hc
  rw [show (#[0, 1] : Array Nat).toList = [0, 1] from rfl] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> assumption

/-! ## 4. Strict `<= std3` Axiom & Firewall Audits -/

#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Dsl.ruleBoolNotNot
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Dsl.ruleBvAddZero
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Dsl.ruleIntSubSelf
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Dsl.encodeVerifiedRom_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Dsl.sampleVerifiedRules_encode_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rule_sound_dag
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.RewriteRule.sound_toRule
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rareVmExecStep_rom_dag_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rareVmExec_dag_sound
#assert_std3 LeanQbeTest.T.Cpc.RareDslTest.tBoolNotNot
#assert_std3 LeanQbeTest.T.Cpc.RareDslTest.tBoolAndContra
#assert_std3 LeanQbeTest.T.Cpc.RareDslTest.tBvAndAllOnesV
#assert_std3 LeanQbeTest.T.Cpc.RareDslTest.tBvZeroExt0
#assert_std3 LeanQbeTest.T.Cpc.RareDslTest.tIntAddZeroV
#assert_std3 LeanQbeTest.T.Cpc.RareDslTest.dag_step_boolNotNot
#assert_std3 LeanQbeTest.T.Cpc.RareDslTest.dag_rewrite_bvAddZero
#assert_std3 LeanQbeTest.T.Cpc.RareDslTest.dag_rewrite_intSubSelf
#assert_std3 LeanQbeTest.T.Cpc.RareDslTest.dag_step_contra_absurd

meta section

open Lean Elab Command
open LeanQbeTest.T.Common.AxiomAudit

run_cmd liftTermElabM do
  checkAllowedAxioms [
    ``LeanQbe.T.Examples.Cpc.Rare.patMatch_patDenotes,
    ``LeanQbe.T.Examples.Cpc.Rare.guardEval_imp_semGuardHolds,
    ``LeanQbe.T.Examples.Cpc.Rare.rule_sound_dag,
    ``LeanQbe.T.Examples.Cpc.Rare.RewriteRule.sound_toRule,
    ``LeanQbe.T.Examples.Cpc.Rare.rareVmExecStep_dag_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.rareVmExecStep_rom_dag_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.rareVmExec_dag_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.Dsl.encodeVerifiedRom_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.Dsl.sampleVerifiedRules_encode_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.Dsl.ruleBoolNotNot,
    ``LeanQbe.T.Examples.Cpc.Rare.Dsl.ruleBvAddZero,
    ``LeanQbe.T.Examples.Cpc.Rare.Dsl.ruleIntAddZero,
    ``LeanQbeTest.T.Cpc.RareDslTest.tBoolNotNot,
    ``LeanQbeTest.T.Cpc.RareDslTest.tBoolAndContra,
    ``LeanQbeTest.T.Cpc.RareDslTest.tBvAndAllOnesV,
    ``LeanQbeTest.T.Cpc.RareDslTest.tBvZeroExt0,
    ``LeanQbeTest.T.Cpc.RareDslTest.tIntAddZeroV,
    ``LeanQbeTest.T.Cpc.RareDslTest.execRom_sound,
    ``LeanQbeTest.T.Cpc.RareDslTest.dag_step_boolNotNot,
    ``LeanQbeTest.T.Cpc.RareDslTest.dag_rewrite_bvAddZero,
    ``LeanQbeTest.T.Cpc.RareDslTest.dag_rewrite_intSubSelf,
    ``LeanQbeTest.T.Cpc.RareDslTest.dag_step_contra_absurd
  ]

run_cmd do
  let env ← getEnv
  for modNm in
      [ `LeanQbe.T.Examples.Cpc.Rare.Pat
      , `LeanQbe.T.Examples.Cpc.Rare.Sem
      , `LeanQbe.T.Examples.Cpc.Rare.Dsl ] do
    let some idx := env.getModuleIdx? modNm
      | throwError "Missing module {modNm}"
    let imps := env.header.moduleData[idx.toNat]!.imports
    for imp in imps do
      let modStr := imp.module.toString
      if imp.isMeta && imp.isExported && modStr != "Init" && !modStr.startsWith "Init." then
        throwError "{modNm} exposes public meta import {imp.module}"
      if imp.isExported && (modStr.endsWith "Tactics" || imp.module == `Lean) then
        throwError "{modNm} publicly imports forbidden meta/tactic module {imp.module}"

end

end LeanQbeTest.T.Cpc.RareDslTest
