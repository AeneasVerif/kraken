/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
import LeanQbe.T.Examples.Cpc.SmtLib2.Model
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.Wf
import LeanQbe.T.Examples.Cpc.Dag.View
import LeanQbe.T.Examples.Cpc.Dag.Typing
import LeanQbe.T.Examples.Cpc.Dag.Eval
import LeanQbe.T.Examples.Cpc.Dag.Sound
import LeanQbe.T.Examples.Cpc.Rare.Pat
import LeanQbe.T.Examples.Cpc.Rare.Bytecode
import LeanQbe.T.Examples.Cpc.Rare.Rom
import LeanQbe.T.Examples.Cpc.Rare.Match
import LeanQbe.T.Examples.Cpc.Rare.Sem
import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Tactics
import LeanQbe.T.Examples.Cpc.Ref.Validate
import LeanQbe.T.Examples.Cpc.Ref.Replay
import LeanQbe.T.Examples.Cpc.Ref.Check
import LeanQbe.T.Examples.Cpc.Ref.Vm
import LeanQbe.T.Examples.Cpc.Rules.Proof
import LeanQbe.T.Examples.Cpc.Rules.RefSound
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.Cpc.Wire.Decode
meta import LeanQbe.T.Examples.Cpc.Wire.Wf
meta import LeanQbe.T.Examples.Cpc.Dag.View
meta import LeanQbe.T.Examples.Cpc.Rare.Pat
meta import LeanQbe.T.Examples.Cpc.Rare.Bytecode
meta import LeanQbe.T.Examples.Cpc.Rare.Rom
meta import LeanQbe.T.Examples.Cpc.Rare.Match
meta import LeanQbe.T.Examples.Cpc.Rare.Sem
meta import LeanQbe.T.Examples.Cpc.Rare.Dsl
meta import LeanQbe.T.Examples.Cpc.Ref.Validate
meta import LeanQbe.T.Examples.Cpc.Ref.Replay
meta import LeanQbe.T.Examples.Cpc.Ref.Check
meta import LeanQbe.T.Examples.Cpc.Ref.Vm
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# `Cpc.RareMatchVmTest`: End-to-End `Rare.Matches`, `match_sound` & `Ref.Vm` Tests (`<= std3`)

Standalone leaf verification suite (`[M6]` private imports only) covering CPC Phase 2 PR 2.3:

1. **Verified 7-Rule `"CPCR"` Execution ROM**: Bool, Equality, Variadic `APPV+LIST`, BitVec,
   Int, `contra`, `eq_resolve`, and `modus_ponens`, certified with `SemRomSound`.
2. **Full End-to-End `CPC1` Refutations (`in0 = PROB ‖ ROM` + `CERT`)**:
   - Bool double-negation refutation via `checkWithRare` & `checkBytesWithRare`.
   - Scoped `PUSH`/`POP` + `StepOp.rare` chain (discharging implication, then modus ponens).
   - Variadic `APPV` + `LIST` hints via `step.args = #[ruleId, hint0, hint1]`.
   - Width-polymorphic BitVec (`bvadd x 0 = x`) and Int (`x - x = 0`) refutations.
   - Composable `checkBytesWithRareAnd`, `execRareRewrite`, and raw-words `rareMatchesWordsB`.
3. **Adversarial Fail-Closed Suite (12 mutations)**: empty args, out-of-range ruleId, wrong hint
   count/values, wrong premise count/order, nonzero flags, corrupted ROM tail, popped-scope
   premise, unclosed scope, sort mismatch, wrong conclusion, missing final `false`.
4. **Kernel `Prob.Unsat` Theorems & `<= std3` Audits**: direct kernel proofs via
   `Ref.checkBytesWithRare_sound`, `Ref.checkWithRare_unsat`, `Ref.rareMatches_sound`,
   `Ref.rareMatchesWords_sound`, `Ref.execRareRewrite_sound`, `#assert_std3`,
   `AxiomAudit.checkAllowedAxioms`, and module-import hygiene checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.RareMatchVmTest

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Ref
open LeanQbe.T.Examples.Cpc.Rules

/-! ## 1. Verified 7-Rule `"CPCR"` Test ROM (`SemRomSound`) -/

rare_rewrite vmRuleBoolNotNot :
  pNot (pNot (pvar 0)) ↦ pvar 0 with [gBool 0]
  by rare_bool

rare_step vmRuleContra :
  [pvar 0, pNot (pvar 0)] ⊢ pFalse with [gBool 0]
  by rare_bool

rare_step vmRuleEqResolve :
  [pvar 0, pEq (pvar 0) (pvar 1)] ⊢ pvar 1 with [gBool 0, gBool 1]
  by rare_bool

rare_rewrite vmRuleBoolAndTrue :
  pAndV [plist 0, pTrue, plist 1] ↦ pAndV [plist 0, plist 1]
  by rare_bool

rare_rewrite vmRuleBvAddZero :
  pBvAdd2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by rare_bv

rare_rewrite vmRuleIntSubSelf :
  pIntSub (pvar 0) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_arith

rare_step vmRuleModusPonens :
  [pvar 0, pImp (pvar 0) (pvar 1)] ⊢ pvar 1 with [gBool 0, gBool 1]
  by rare_bool

/-- 7-rule verified ROM:
- `0`: `not (not x) = x`
- `1`: `x, not x ⊢ false`
- `2`: `x, (x = y) ⊢ y`
- `3`: `and(xs, true, ys) = and(xs, ys)` (2 list variables)
- `4`: `bvadd x 0 = x`
- `5`: `intSub x x = 0`
- `6`: `x, (x → y) ⊢ y` -/
private def vmTestRules : List VerifiedRule :=
  [ toVerifiedRule vmRuleBoolNotNot
  , vmRuleContra
  , vmRuleEqResolve
  , toVerifiedRule vmRuleBoolAndTrue
  , toVerifiedRule vmRuleBvAddZero
  , toVerifiedRule vmRuleIntSubSelf
  , vmRuleModusPonens
  ]

private def vmTestRom : ByteArray :=
  (encodeVerifiedRom vmTestRules).getD ByteArray.empty

/-- Compact 2-rule verified ROM (`0`: `contra`, `1`: `bvadd x 0 = x`) for fast kernel proofs. -/
private def kernelRomRules : List VerifiedRule :=
  [ vmRuleContra
  , toVerifiedRule vmRuleBvAddZero
  ]

private def kernelRom : ByteArray :=
  (encodeVerifiedRom kernelRomRules).getD ByteArray.empty

private theorem kernelRom_encode : encodeVerifiedRom kernelRomRules = some kernelRom := by
  decide

private theorem kernelRom_sound : SemRomSound kernelRom :=
  encodeVerifiedRom_sound kernelRom_encode

/-! ## 2. `CPC1` Problem & Certificate Builders -/

private def mkStep (op : StepOp) (concl : TermId)
    (prems : Array FactId := #[]) (args : Array UInt32 := #[])
    (flags : UInt16 := stepFlagNone) : StepRec :=
  { header := { opc := op.toUInt16, flags, concl,
                nPrem := UInt32.ofNat prems.size, nArg := UInt32.ofNat args.size },
    prems, args }

private def mkRareStep (concl : TermId) (ruleId : UInt32)
    (prems : Array FactId := #[]) (hints : Array UInt32 := #[])
    (flags : UInt16 := stepFlagNone) : StepRec :=
  mkStep .rare concl prems (#[ruleId] ++ hints) flags

private def mkProb (sorts : Array SortRec) (syms : Array SymRec) (nodes : Array NodeRec)
    (pool : Array UInt32 := #[]) (lits : Array UInt64 := #[])
    (asserts : Array TermId := #[]) (lemmas : Array TermId := #[])
    (romBytes : Nat := 0) : Prob :=
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := UInt32.ofNat sorts.size, nSyms := UInt32.ofNat syms.size,
      nNodes := UInt32.ofNat nodes.size, nPool := UInt32.ofNat pool.size,
      nLit := UInt32.ofNat lits.size, nAsserts := UInt32.ofNat asserts.size,
      nLemmas := UInt32.ofNat lemmas.size, nDt := 0, probBytes := 0,
      romBytes := UInt32.ofNat romBytes }
  { header := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes },
    sorts, syms, nodes, pool, lits, asserts, lemmas, dt := #[] }

private def mkCert (steps : Array StepRec) (maxDepth : UInt32 := 4)
    (sortsX : Array SortRec := #[]) (symsX : Array SymRec := #[])
    (nodesX : Array NodeRec := #[]) (poolX : Array UInt32 := #[])
    (litsX : Array UInt64 := #[]) (aux : List UInt8 := []) : Cert :=
  let stepWords : Nat := steps.foldl (fun acc s => acc + 4 + s.prems.size + s.args.size) 0
  let hdr : CertHeader :=
    { magic := certMagic, version := formatVersion,
      nSortsX := UInt32.ofNat sortsX.size, nSymsX := UInt32.ofNat symsX.size,
      nNodesX := UInt32.ofNat nodesX.size, nPoolX := UInt32.ofNat poolX.size,
      nLitX := UInt32.ofNat litsX.size, nSteps := UInt32.ofNat steps.size,
      stepWords := UInt32.ofNat stepWords, maxDepth,
      scratchBytes := 0, auxBytes := UInt32.ofNat aux.length }
  { header := hdr, sortsX, symsX, nodesX, poolX, litsX, steps, aux }

/-- Build `in0 = PROB ‖ ROM` bytes with `prob.header.romBytes = rom.size`. -/
private def mkIn0 (p : Prob) (rom : ByteArray) : List UInt8 :=
  let p' : Prob := { p with header := { p.header with romBytes := UInt32.ofNat rom.size } }
  p'.toBytes ++ rom.toList

private def mkIn0Bytes (p : Prob) (rom : ByteArray) : ByteArray :=
  ByteArray.mk (mkIn0 p rom).toArray

/-! ## 3. Positive End-to-End `CPC1` Refutation Fixtures (`#guard`) -/

/-- Fixture 1 (Bool double-negation): `assert (not (not p))`, `assert (not p)`.
- Nodes in `PROB`: `0=p`, `1=not(p)`, `2=not(not(p))`, `3=false`.
- Nodes in `CERT`: `4=(not(not(p)) = p)`. -/
private def boolDblNegProb : Prob :=
  let sorts := #[{ self := 0, kind := .bool, a := 0, b := 0 }]
  let syms  := #[{ self := 0, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 }]
  let nodes :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 }
     , { a0 := 1, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ]
  mkProb sorts syms nodes #[] #[] #[2, 1] #[] vmTestRom.size

private def boolDblNegCert : Cert :=
  let nodesX :=
    #[ { a0 := 2, a1 := 0, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 } ]
  let steps :=
    #[ mkStep .assume 2 #[] #[0]           -- fact 0: not (not p)
     , mkStep .assume 1 #[] #[1]           -- fact 1: not p
     , mkRareStep 4 0 #[] #[]              -- fact 2: not (not p) = p   (rule 0)
     , mkRareStep 0 2 #[0, 2] #[]          -- fact 3: p                 (rule 2)
     , mkRareStep 3 1 #[3, 1] #[]          -- fact 4: false             (rule 1)
     ]
  mkCert steps 4 #[] #[] nodesX

#guard checkWithRare vmTestRom boolDblNegProb boolDblNegCert
#guard checkBytesWithRare (mkIn0 boolDblNegProb vmTestRom) boolDblNegCert.toBytes
#guard checkByteArraysWithRare (mkIn0Bytes boolDblNegProb vmTestRom) boolDblNegCert.toByteArray

/-- Fixture 2 (Scoped `PUSH`/`POP` + RARE chain): proves `not (not p) → p` inside a `PUSH` scope,
discharges with `POP`, then applies `vmRuleModusPonens` + `vmRuleContra`.
- `CERT.NODEX`: `4=(not(not(p)) = p)`, `5=(not(not(p)) → p)`. -/
private def scopedRareCert : Cert :=
  let nodesX :=
    #[ { a0 := 2, a1 := 0, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 2, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 } ]
  let steps :=
    #[ mkStep .assume 2 #[] #[0]           -- fact 0: not (not p)
     , mkStep .assume 1 #[] #[1]           -- fact 1: not p
     , mkStep .push 2 #[] #[]              -- fact 2: [scope] hyp not (not p)
     , mkRareStep 4 0 #[] #[]              -- fact 3: [scope] not (not p) = p
     , mkRareStep 0 2 #[2, 3] #[]          -- fact 4: [scope] p
     , mkStep .pop 5 #[4] #[]              -- fact 5: (not (not p)) → p
     , mkRareStep 0 6 #[0, 5] #[]          -- fact 6: p (rule 6 modus ponens)
     , mkRareStep 3 1 #[6, 1] #[]          -- fact 7: false (rule 1 contra)
     ]
  mkCert steps 4 #[] #[] nodesX

#guard checkWithRare vmTestRom boolDblNegProb scopedRareCert
#guard checkBytesWithRare (mkIn0 boolDblNegProb vmTestRom) scopedRareCert.toBytes

/-- Fixture 3 (Variadic `APPV` + `LIST` hints): `assert (and p true q)`, `assert (not (and p q))`.
- `PROB.NODE`: `0=p`, `1=q`, `2=true`, `3=false`, `4=and(p,true,q)` (pool `[0,2,1]`),
  `5=and(p,q)` (inline2), `6=not(and(p,q))`.
- `CERT.NODEX`: `7=(and(p,true,q) = and(p,q))`. -/
private def variadicHintsProb : Prob :=
  let sorts := #[{ self := 0, kind := .bool, a := 0, b := 0 }]
  let syms :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 }
     , { self := 1, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 } ]
  let pool := #[0, 2, 1]
  let nodes :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 0 }
     , { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16, ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 3, op := NodeOp.and.toUInt16, ar := .pooled, sortId := 0 }
     , { a0 := 0, a1 := 1, op := NodeOp.and.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 5, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 } ]
  mkProb sorts syms nodes pool #[] #[4, 6] #[] vmTestRom.size

private def variadicHintsCert : Cert :=
  let nodesX :=
    #[ { a0 := 4, a1 := 5, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 } ]
  let steps :=
    #[ mkStep .assume 4 #[] #[0]           -- fact 0: and(p, true, q)
     , mkStep .assume 6 #[] #[1]           -- fact 1: not(and(p, q))
     , mkRareStep 7 3 #[] #[1, 1]          -- fact 2: rule 3 with list hints [1, 1]
     , mkRareStep 5 2 #[0, 2] #[]          -- fact 3: and(p, q)
     , mkRareStep 3 1 #[3, 1] #[]          -- fact 4: false
     ]
  mkCert steps 4 #[] #[] nodesX

#guard checkWithRare vmTestRom variadicHintsProb variadicHintsCert
#guard checkBytesWithRare (mkIn0 variadicHintsProb vmTestRom) variadicHintsCert.toBytes

/-- Fixture 4 (BitVec 8-bit `bvadd x 0 = x`): `assert (not (bvadd x 0#8 = x))`.
- `PROB.SORT`: `0=Bool`, `1=BV8`.
- `PROB.NODE`: `0=x:BV8`, `1=0#8`, `2=bvadd(x, 0#8)`, `3=(bvadd(x, 0#8) = x)`,
  `4=not(3)`, `5=false`. -/
private def bvAddZeroProb : Prob :=
  let sorts :=
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .bv, a := 8, b := 0 } ]
  let syms :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 } ]
  let lits : Array UInt64 := #[0]
  let nodes :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvadd.toUInt16, ar := .inline2, sortId := 1 }
     , { a0 := 2, a1 := 0, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 3, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ]
  mkProb sorts syms nodes #[] lits #[4] #[] vmTestRom.size

private def bvAddZeroCert : Cert :=
  let steps :=
    #[ mkStep .assume 4 #[] #[0]           -- fact 0: not (bvadd x 0#8 = x)
     , mkRareStep 3 4 #[] #[]              -- fact 1: bvadd x 0#8 = x (rule 4)
     , mkRareStep 5 1 #[1, 0] #[]          -- fact 2: false           (rule 1)
     ]
  mkCert steps 4

#guard checkWithRare vmTestRom bvAddZeroProb bvAddZeroCert
#guard checkBytesWithRare (mkIn0 bvAddZeroProb vmTestRom) bvAddZeroCert.toBytes

/-- Fixture 5 (Int arithmetic `x - x = 0`): `assert (not (x - x = 0))`.
- `PROB.SORT`: `0=Bool`, `1=Int`.
- `PROB.NODE`: `0=x:Int`, `1=0:Int` (empty limbs for `intPos 0`), `2=x-x`, `3=(x-x = 0)`,
  `4=not(3)`, `5=false`. -/
private def intSubSelfProb : Prob :=
  let sorts :=
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .int, a := 0, b := 0 } ]
  let syms :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 } ]
  let nodes :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 1 }
     , { a0 := 0, a1 := 0, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 0, op := NodeOp.intSub.toUInt16, ar := .inline2, sortId := 1 }
     , { a0 := 2, a1 := 1, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 3, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ]
  mkProb sorts syms nodes #[] #[] #[4] #[] vmTestRom.size

private def intSubSelfCert : Cert :=
  let steps :=
    #[ mkStep .assume 4 #[] #[0]           -- fact 0: not (x - x = 0)
     , mkRareStep 3 5 #[] #[]              -- fact 1: x - x = 0 (rule 5)
     , mkRareStep 5 1 #[1, 0] #[]          -- fact 2: false     (rule 1)
     ]
  mkCert steps 4

#guard checkWithRare vmTestRom intSubSelfProb intSubSelfCert
#guard checkBytesWithRare (mkIn0 intSubSelfProb vmTestRom) intSubSelfCert.toBytes

-- Fixture 6 (`checkBytesWithRareAnd`, `execRareRewrite`, & `rareMatchesWordsB`).
#guard checkWithRareAnd noExtraRuleChecker vmTestRom bvAddZeroProb bvAddZeroCert
#guard checkBytesWithRareAnd noExtraRuleChecker
  (mkIn0 bvAddZeroProb vmTestRom) bvAddZeroCert.toBytes
#guard checkByteArraysWithRareAnd noExtraRuleChecker
  (mkIn0Bytes bvAddZeroProb vmTestRom) bvAddZeroCert.toByteArray

#guard
  match validateDagTables bvAddZeroProb bvAddZeroCert with
  | some vd => execRareRewrite vd vmTestRom 4 2 0 [] #[]
  | none => false

#guard
  match validateDagTables intSubSelfProb intSubSelfCert with
  | some vd => execRareRewrite vd vmTestRom 5 2 1 [] #[]
  | none => false

private def ruleBvAddZeroWords : List UInt32 :=
  encodeInstrsWords (compileRuleInstrs (toVerifiedRule vmRuleBvAddZero).rule)

#guard rareMatchesWordsB ruleBvAddZeroWords ⟨bvAddZeroProb, stripCertSteps bvAddZeroCert⟩ 3 #[] #[]

/-! ## 4. Adversarial Fail-Closed Tests (12 Mutations — Every One MUST Reject) -/

-- M1: Empty `step.args` (missing `ruleId`)
#guard !checkWithRare vmTestRom bvAddZeroProb
  (mkCert #[mkStep .assume 4 #[] #[0], mkStep .rare 3 #[] #[], mkRareStep 5 1 #[1, 0] #[]] 4)

-- M2: Out-of-range `ruleId` (`99 >= 7`)
#guard !checkWithRare vmTestRom bvAddZeroProb
  (mkCert #[mkStep .assume 4 #[] #[0], mkRareStep 3 99 #[] #[], mkRareStep 5 1 #[1, 0] #[]] 4)

-- M3: Too few list hints for variadic rule 3 (`#[1]` instead of `#[1, 1]`)
#guard !checkWithRare vmTestRom variadicHintsProb
  (mkCert
    #[ mkStep .assume 4 #[] #[0], mkStep .assume 6 #[] #[1],
       mkRareStep 7 3 #[] #[1], mkRareStep 5 2 #[0, 2] #[], mkRareStep 3 1 #[3, 1] #[] ]
    4 #[] #[] #[{ a0 := 4, a1 := 5, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }])

-- M4: Too many list hints for variadic rule 3 (`#[1, 1, 0]`)
#guard !checkWithRare vmTestRom variadicHintsProb
  (mkCert
    #[ mkStep .assume 4 #[] #[0], mkStep .assume 6 #[] #[1],
       mkRareStep 7 3 #[] #[1, 1, 0], mkRareStep 5 2 #[0, 2] #[], mkRareStep 3 1 #[3, 1] #[] ]
    4 #[] #[] #[{ a0 := 4, a1 := 5, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }])

-- M5: Wrong list hint partition for variadic rule 3 (`#[0, 2]` fails to align `true` at index 1)
#guard !checkWithRare vmTestRom variadicHintsProb
  (mkCert
    #[ mkStep .assume 4 #[] #[0], mkStep .assume 6 #[] #[1],
       mkRareStep 7 3 #[] #[0, 2], mkRareStep 5 2 #[0, 2] #[], mkRareStep 3 1 #[3, 1] #[] ]
    4 #[] #[] #[{ a0 := 4, a1 := 5, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }])

-- M6: Swapped premise order in `vmRuleContra` (`#[0, 1]` instead of `#[1, 0]`)
#guard !checkWithRare vmTestRom bvAddZeroProb
  (mkCert #[mkStep .assume 4 #[] #[0], mkRareStep 3 4 #[] #[], mkRareStep 5 1 #[0, 1] #[]] 4)

-- M7: Extra premise passed to 0-premise rule 4
#guard !checkWithRare vmTestRom bvAddZeroProb
  (mkCert #[mkStep .assume 4 #[] #[0], mkRareStep 3 4 #[0] #[], mkRareStep 5 1 #[1, 0] #[]] 4)

-- M8: Non-zero `step.header.flags` on `StepOp.rare`
#guard !checkWithRare vmTestRom bvAddZeroProb
  (mkCert #[mkStep .assume 4 #[] #[0], mkRareStep 3 4 #[] #[] 1, mkRareStep 5 1 #[1, 0] #[]] 4)

-- M9: Empty / corrupted ROM tail in `in0 = PROB ‖ ROM`
#guard !checkBytesWithRare (mkIn0 bvAddZeroProb ByteArray.empty) bvAddZeroCert.toBytes
#guard !checkBytesWithRare (mkIn0 bvAddZeroProb (ByteArray.mk #[0x43, 0x50, 0x43, 0x52]))
  bvAddZeroCert.toBytes

-- M10: Popped-scope premise cited by a `StepOp.rare` step after `POP`
#guard !checkWithRare vmTestRom boolDblNegProb
  (mkCert
    #[ mkStep .assume 2 #[] #[0]
     , mkStep .assume 1 #[] #[1]
     , mkStep .push 2 #[] #[]
     , mkRareStep 4 0 #[] #[]
     , mkRareStep 0 2 #[2, 3] #[]
     , mkStep .pop 5 #[4] #[]
     , mkRareStep 3 1 #[4, 1] #[]          -- INVALID: fact 4 was popped!
     ]
    4 #[] #[]
    #[ { a0 := 2, a1 := 0, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 2, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 } ])

-- M11: Unclosed `PUSH` scope at end of proof
#guard !checkWithRare vmTestRom boolDblNegProb
  (mkCert
    #[ mkStep .assume 1 #[] #[1]
     , mkStep .push 2 #[] #[]
     , mkRareStep 4 0 #[] #[]
     , mkRareStep 0 2 #[1, 2] #[]
     , mkRareStep 3 1 #[3, 0] #[]          -- ends in `false` at depth 1!
     ]
    4 #[] #[] #[{ a0 := 2, a1 := 0, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }])

-- M12: Wrong rule applied across theories (Int rule 5 on BV conclusion 3) & missing final `false`
#guard !checkWithRare vmTestRom bvAddZeroProb
  (mkCert #[mkStep .assume 4 #[] #[0], mkRareStep 3 5 #[] #[], mkRareStep 5 1 #[1, 0] #[]] 4)
#guard !checkWithRare vmTestRom bvAddZeroProb
  (mkCert #[mkStep .assume 4 #[] #[0], mkRareStep 3 4 #[] #[]] 4)

/-! ## 5. Kernel `Prob.Unsat`, `match_sound` & `execRareRewrite_sound` Theorems (`<= std3`) -/

/-- Compact BV8 problem (`romBytes := 0`, zero dependency on `kernelRom` for fast kernel checks). -/
private def bvKernelProb : Prob :=
  let sorts :=
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .bv, a := 8, b := 0 } ]
  let syms :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 } ]
  let lits : Array UInt64 := #[0]
  let nodes :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvadd.toUInt16, ar := .inline2, sortId := 1 }
     , { a0 := 2, a1 := 0, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 3, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ]
  mkProb sorts syms nodes #[] lits #[4] #[] 0

/-- Same BV8 problem with `header.romBytes = kernelRom.size` for `in0 = PROB ‖ ROM` byte checks. -/
private def bvKernelBytesProb : Prob :=
  { bvKernelProb with
    header := { bvKernelProb.header with romBytes := UInt32.ofNat kernelRom.size } }

private def bvKernelCert : Cert :=
  let steps :=
    #[ mkStep .assume 4 #[] #[0]           -- fact 0: not (bvadd x 0#8 = x)
     , mkRareStep 3 1 #[] #[]              -- fact 1: bvadd x 0#8 = x (kernelRom rule 1)
     , mkRareStep 5 0 #[1, 0] #[]          -- fact 2: false           (kernelRom rule 0)
     ]
  mkCert steps 4

#guard checkWithRare kernelRom bvKernelProb bvKernelCert
#guard checkBytesWithRare (bvKernelBytesProb.toBytes ++ kernelRom.data.toList) bvKernelCert.toBytes

private abbrev bvKernelSorts : Array SmtSort := #[.bool, .bv 8]

private abbrev bvKernelSyms : Array (SymKind × FunSig) :=
  #[ (.funSym, { args := [], ret := .bv 8 }) ]

private abbrev bvKernelNodes : Array ValidNodeInfo :=
  #[ { sort := .bv 8 }, { sort := .bv 8 }, { sort := .bv 8 }
   , { sort := .bool }, { sort := .bool }, { sort := .bool } ]

private abbrev bvKernelVd : ValidatedDag :=
  { prob := bvKernelProb
    cert := bvKernelCert
    allSorts := bvKernelSorts
    allSyms := bvKernelSyms
    allNodes := bvKernelNodes }

private abbrev bvKernelBytesVd : ValidatedDag :=
  { prob := bvKernelBytesProb
    cert := bvKernelCert
    allSorts := bvKernelSorts
    allSyms := bvKernelSyms
    allNodes := bvKernelNodes }

private theorem bvKernelProb_wellFramed : bvKernelProb.WellFramed := by
  unfold Prob.WellFramed Prob.wellFramedB
  decide

private theorem bvKernelBytesProb_wellFramed : bvKernelBytesProb.WellFramed := by
  have h := bvKernelProb_wellFramed
  unfold Prob.WellFramed Prob.wellFramedB ProbHeader.headerValid ProbHeader.layout at h ⊢
  simpa [bvKernelBytesProb] using h

private theorem bvKernelCert_wellFramed : bvKernelCert.WellFramed := by
  unfold Cert.WellFramed Cert.wellFramedB
  decide

private theorem vNode_cons {pool lits sorts syms acc r rs info out}
    (h1 : validateNodeRec? pool lits sorts syms acc r = some info)
    (h2 : validateNodeTable? pool lits sorts syms rs (acc.push info) = some out) :
    validateNodeTable? pool lits sorts syms (r :: rs) acc = some out := by
  simp [validateNodeTable?, h1, h2]

private theorem bvKernel_validateNodeTable :
    validateNodeTable? bvKernelProb.pool bvKernelProb.lits bvKernelSorts bvKernelSyms
      bvKernelProb.nodes.toList #[] = some bvKernelNodes := by
  have hlist : bvKernelProb.nodes.toList =
      [ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 1 }
      , { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16, ar := .literal, sortId := 1 }
      , { a0 := 0, a1 := 1, op := NodeOp.bvadd.toUInt16, ar := .inline2, sortId := 1 }
      , { a0 := 2, a1 := 0, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }
      , { a0 := 3, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 }
      , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ] :=
    rfl
  rw [hlist]
  have h0 : validateNodeRec? bvKernelProb.pool bvKernelProb.lits bvKernelSorts bvKernelSyms #[]
      { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 1 } =
      some { sort := .bv 8 } := by
    unfold validateNodeRec?
    simp [NodeOp.ofUInt16?_toUInt16, bvKernelSorts, bvKernelSyms]
    decide
  have h1 : validateNodeRec? bvKernelProb.pool bvKernelProb.lits bvKernelSorts bvKernelSyms
      #[{ sort := .bv 8 }]
      { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16, ar := .literal, sortId := 1 } =
      some { sort := .bv 8 } := by
    unfold validateNodeRec?
    simp [NodeOp.ofUInt16?_toUInt16, bvKernelSorts, bvKernelProb, mkProb,
      extractLitLimbs?, bvLitCanonicalB]
  have h2 : validateNodeRec? bvKernelProb.pool bvKernelProb.lits bvKernelSorts bvKernelSyms
      #[{ sort := .bv 8 }, { sort := .bv 8 }]
      { a0 := 0, a1 := 1, op := NodeOp.bvadd.toUInt16, ar := .inline2, sortId := 1 } =
      some { sort := .bv 8 } := by
    unfold validateNodeRec?
    simp [NodeOp.ofUInt16?_toUInt16, bvKernelSorts]
    dsimp only [isNonOpNodeTag, isBinderNodeOp, checkOpTypingB]
    simp [allEqSort]
  have h3 : validateNodeRec? bvKernelProb.pool bvKernelProb.lits bvKernelSorts bvKernelSyms
      #[{ sort := .bv 8 }, { sort := .bv 8 }, { sort := .bv 8 }]
      { a0 := 2, a1 := 0, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 } =
      some { sort := .bool } := by
    unfold validateNodeRec?
    simp [NodeOp.ofUInt16?_toUInt16, bvKernelSorts]
    dsimp only [isNonOpNodeTag, isBinderNodeOp, checkOpTypingB]
    simp [allEqSort]
  have h4 : validateNodeRec? bvKernelProb.pool bvKernelProb.lits bvKernelSorts bvKernelSyms
      #[{ sort := .bv 8 }, { sort := .bv 8 }, { sort := .bv 8 }, { sort := .bool }]
      { a0 := 3, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 } =
      some { sort := .bool } := by
    unfold validateNodeRec?
    simp [NodeOp.ofUInt16?_toUInt16, bvKernelSorts]
    dsimp only [isNonOpNodeTag, isBinderNodeOp, checkOpTypingB]
    simp
  have h5 : validateNodeRec? bvKernelProb.pool bvKernelProb.lits bvKernelSorts bvKernelSyms
      #[{ sort := .bv 8 }, { sort := .bv 8 }, { sort := .bv 8 }, { sort := .bool },
        { sort := .bool }]
      { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } =
      some { sort := .bool } := by
    unfold validateNodeRec?
    simp [NodeOp.ofUInt16?_toUInt16, bvKernelSorts]
    dsimp only [isNonOpNodeTag, isBinderNodeOp, checkOpTypingB]
    simp
  apply vNode_cons h0
  apply vNode_cons h1
  apply vNode_cons h2
  apply vNode_cons h3
  apply vNode_cons h4
  apply vNode_cons h5
  rfl

private theorem bvKernel_validateProbTables :
    validateProbTables? bvKernelProb = some (bvKernelSorts, bvKernelSyms, bvKernelNodes) := by
  unfold validateProbTables?
  have hwf : bvKernelProb.wellFramedB = true := bvKernelProb_wellFramed
  have hdt : (bvKernelProb.header.nDt != 0) = false := rfl
  simp only [hwf, hdt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    bind, Option.bind]
  have hs : resolveSortTable? bvKernelProb.sorts.toList #[] = some bvKernelSorts := rfl
  have hy : resolveSymTable? bvKernelProb.pool bvKernelSorts bvKernelProb.syms.toList #[] =
      some bvKernelSyms := rfl
  have ha : allBoolNodeIdsB bvKernelNodes bvKernelProb.asserts.toList = true := by
    simp [allBoolNodeIdsB, bvKernelProb, mkProb, bvKernelNodes]
  have hl : allBoolNodeIdsB bvKernelNodes bvKernelProb.lemmas.toList = true := rfl
  simp [hs, hy, bvKernel_validateNodeTable, ha, hl]

private theorem bvKernelBytes_validateProbTables :
    validateProbTables? bvKernelBytesProb = some (bvKernelSorts, bvKernelSyms, bvKernelNodes) := by
  unfold validateProbTables?
  have hwf : bvKernelBytesProb.wellFramedB = true := bvKernelBytesProb_wellFramed
  have hdt : (bvKernelBytesProb.header.nDt != 0) = false := rfl
  simp only [hwf, hdt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    bind, Option.bind]
  have h1 := bvKernel_validateProbTables
  unfold validateProbTables? at h1
  have hwf0 : bvKernelProb.wellFramedB = true := bvKernelProb_wellFramed
  have hdt0 : (bvKernelProb.header.nDt != 0) = false := rfl
  simp only [hwf0, hdt0, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    bind, Option.bind] at h1
  exact h1

private theorem bvKernel_validateDagTables :
    validateDagTables bvKernelProb bvKernelCert = some bvKernelVd := by
  unfold validateDagTables
  have hwfC : bvKernelCert.wellFramedB = true := bvKernelCert_wellFramed
  simp only [hwfC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bvKernel_validateProbTables]
  rfl

private theorem bvKernelBytes_validateDagTables :
    validateDagTables bvKernelBytesProb bvKernelCert = some bvKernelBytesVd := by
  unfold validateDagTables
  have hwfC : bvKernelCert.wellFramedB = true := bvKernelCert_wellFramed
  simp only [hwfC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bvKernelBytes_validateProbTables]
  rfl

private theorem bvKernelDag_resolvedSorts :
    (Dag.DagView.mk bvKernelProb bvKernelCert).resolvedSorts = bvKernelSorts := rfl

private theorem bvKernelDag_nodeSort (n : Nat) :
    (Dag.DagView.mk bvKernelProb bvKernelCert).nodeSort n =
      if n == 0 || n == 1 || n == 2 then .bv 8 else .bool := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    unfold Dag.DagView.nodeSort Dag.DagView.sortOf
    rw [bvKernelDag_resolvedSorts]
    simp [Dag.DagView.nodeRec?, bvKernelProb, mkProb]
  | n + 6 =>
    have h1 : ¬ (n + 6 < 6) := by omega
    unfold Dag.DagView.nodeSort Dag.DagView.nodeRec?
    simp [bvKernelProb, bvKernelCert, mkProb, mkCert, h1]

private abbrev bvKernelRareView : Rare.DagView :=
  { nodeOp := (Dag.DagView.mk bvKernelProb bvKernelCert).nodeOpCode
    nodeArgs := fun nid =>
      match (Dag.DagView.mk bvKernelProb bvKernelCert).nodeChildren? nid with
      | some cs => cs.toArray | none => #[]
    nodeBitWidth := fun n => if n == 0 || n == 1 || n == 2 then 8 else 0
    nodeConst := fun n => if n == 1 then some 0 else none
    nodeSort := fun n => if n == 0 || n == 1 || n == 2 then .bv else .bool
    nodeSortId := (Dag.DagView.mk bvKernelProb bvKernelCert).nodeSortId
    nodeIsNil := rareNodeIsNil ⟨bvKernelProb, bvKernelCert⟩ }

private theorem toRareDagView_bvKernel :
    toRareDagView ⟨bvKernelProb, bvKernelCert⟩ = bvKernelRareView := by
  simp only [toRareDagView, bvKernelRareView]
  congr 1
  · funext n
    unfold Dag.DagView.nodeBitWidth
    rw [bvKernelDag_nodeSort n]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => decide
    | n + 6 => simp
  · funext n
    unfold rareNodeConst rareBvLitConst? Dag.DagView.intLitAt?
    simp only [Bind.bind, Option.bind, bvKernelDag_nodeSort]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp [Dag.DagView.nodeRec?, Dag.DagView.litsForNode, Dag.DagView.sortOf,
        bvKernelProb, mkProb, extractLitLimbs?, nonZeroTopLimbB, limbsToNat, bvLitCanonicalB]
      try rfl
    | n + 6 =>
      have h1 : ¬ (n + 6 < 6) := by omega
      simp [Dag.DagView.nodeRec?, bvKernelProb, bvKernelCert, mkProb, mkCert, h1]
  · funext n
    rw [bvKernelDag_nodeSort n]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => decide
    | n + 6 => simp [sortTagOfSmtSort]

private theorem bvKernel_rareStep1 :
    checkRareStep kernelRom bvKernelVd (mkRareStep 3 1 #[] #[]) [] = true := by
  unfold checkRareStep vdToDagView
  dsimp only [bvKernelVd]
  rw [toRareDagView_bvKernel]
  decide

private theorem bvKernel_rareStep2 :
    checkRareStep kernelRom bvKernelVd (mkRareStep 5 0 #[1, 0] #[]) [3, 4] = true := by
  unfold checkRareStep vdToDagView
  dsimp only [bvKernelVd]
  rw [toRareDagView_bvKernel]
  decide

private theorem bvKernel_replayWithRare :
    replayWithRare kernelRom bvKernelVd = true := by
  let s0 := mkStep .assume 4 #[] #[0]
  let s1 := mkRareStep 3 1 #[] #[]
  let s2 := mkRareStep 5 0 #[1, 0] #[]
  have hsteps : bvKernelVd.cert.steps.toList = [s0, s1, s2] := rfl
  let st1 := RefState.init.pushFact 4 []
  let st2 := st1.pushFact 3 []
  let st3 := st2.pushFact 5 []
  have hst1 : replayStep (checkRareStep kernelRom) bvKernelVd RefState.init s0 = some st1 := by
    unfold replayStep
    have hop : StepOp.ofUInt16? s0.header.opc = some .assume := StepOp.ofUInt16?_toUInt16 .assume
    rw [hop]
    have hfl : (s0.header.flags != stepFlagNone || !s0.frameValidB) = false := by decide
    have hlt : s0.header.concl.toNat < bvKernelVd.allNodes.size := by decide
    have hnb : (bvKernelVd.allNodes[s0.header.concl.toNat].sort != .bool) = false := by
      simp [bvKernelNodes, s0, mkStep]
    have hrp : resolveRefPrems? RefState.init s0.prems.toList = some [] := rfl
    simp only [hfl, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, hnb, hrp]
    decide
  have hst2 : replayStep (checkRareStep kernelRom) bvKernelVd st1 s1 = some st2 := by
    unfold replayStep
    have hop : StepOp.ofUInt16? s1.header.opc = some .rare := StepOp.ofUInt16?_toUInt16 .rare
    rw [hop]
    have hfl : (s1.header.flags != stepFlagNone || !s1.frameValidB) = false := by decide
    have hlt : s1.header.concl.toNat < bvKernelVd.allNodes.size := by decide
    have hnb : (bvKernelVd.allNodes[s1.header.concl.toNat].sort != .bool) = false := by
      simp [bvKernelNodes, s1, mkRareStep, mkStep]
    have hrp : resolveRefPrems? st1 s1.prems.toList = some [] := rfl
    simp only [hfl, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, hnb, hrp]
    rw [bvKernel_rareStep1]
    rfl
  have hst3 : replayStep (checkRareStep kernelRom) bvKernelVd st2 s2 = some st3 := by
    unfold replayStep
    have hop : StepOp.ofUInt16? s2.header.opc = some .rare := StepOp.ofUInt16?_toUInt16 .rare
    rw [hop]
    have hfl : (s2.header.flags != stepFlagNone || !s2.frameValidB) = false := by decide
    have hlt : s2.header.concl.toNat < bvKernelVd.allNodes.size := by decide
    have hnb : (bvKernelVd.allNodes[s2.header.concl.toNat].sort != .bool) = false := by
      simp [bvKernelNodes, s2, mkRareStep, mkStep]
    have hrp : resolveRefPrems? st2 s2.prems.toList = some [3, 4] := rfl
    simp only [hfl, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, hnb, hrp]
    rw [bvKernel_rareStep2]
    rfl
  unfold replayWithRare replayWith
  rw [hsteps]
  dsimp only [replayStepsLoop]
  rw [hst1]
  dsimp only
  rw [hst2]
  dsimp only
  rw [hst3]
  have hfalse : bvKernelVd.isFalseNode 5 = true := by decide
  simpa [st3, st2, st1, RefState.init, RefState.pushFact] using hfalse

private theorem bvKernel_checkWithRare :
    checkWithRare kernelRom bvKernelProb bvKernelCert = true := by
  unfold checkWithRare checkWith
  rw [bvKernel_validateDagTables]
  exact bvKernel_replayWithRare

/-- Kernel proof that `bvKernelProb` is unsatisfiable via `Ref.checkWithRare_unsat`. -/
private theorem bvKernelProb_unsat : bvKernelProb.Wf ∧ bvKernelProb.Unsat :=
  checkWithRare_unsat kernelRom_sound bvKernel_checkWithRare

/-- Kernel proof that `bvKernelBytesProb` is unsatisfiable via byte-level
`Ref.checkBytesWithRare_sound` on `in0 = PROB ‖ ROM` and `CERT` bytes
(`splitIn0_append` + `decodeCert_toBytes`). -/
private theorem bvKernelProb_bytes_unsat : bvKernelBytesProb.Wf ∧ bvKernelBytesProb.Unsat := by
  have hszLt : kernelRom.size < 4294967296 := by decide
  have hromLen : kernelRom.data.toList.length = bvKernelBytesProb.header.romBytes.toNat := by
    have hl : kernelRom.data.toList.length = kernelRom.size := Array.length_toList
    have hm : (UInt32.ofNat kernelRom.size).toNat = kernelRom.size % 4294967296 :=
      UInt32.toNat_ofNat'
    change kernelRom.data.toList.length = (UInt32.ofNat kernelRom.size).toNat
    omega
  have hsp : splitIn0 (bvKernelBytesProb.toBytes ++ kernelRom.data.toList) =
      some (bvKernelBytesProb, kernelRom.data.toList) :=
    splitIn0_append bvKernelBytesProb_wellFramed hromLen
  have hba : ByteArray.mk kernelRom.data.toList.toArray = kernelRom := by
    cases kernelRom with
    | mk arr =>
      exact congrArg ByteArray.mk Array.toArray_toList
  have hrep : replayWithRare kernelRom bvKernelBytesVd = true := bvKernel_replayWithRare
  have hchk : checkBytesWithRare
      (bvKernelBytesProb.toBytes ++ kernelRom.data.toList) bvKernelCert.toBytes = true := by
    unfold checkBytesWithRare validateBytes
    rw [hsp, decodeCert_toBytes bvKernelCert_wellFramed]
    dsimp only
    rw [bvKernelBytes_validateDagTables]
    dsimp only
    rw [hba]
    exact hrep
  rcases checkBytesWithRare_sound hchk with ⟨p, rom, hsp2, hwf, hunsat⟩
  rw [hsp] at hsp2
  simp only [Option.some.injEq, Prod.mk.injEq] at hsp2
  rcases hsp2 with ⟨hp, hrom⟩
  subst hp
  refine ⟨hwf, hunsat ?_⟩
  rw [← hrom, hba]
  exact kernelRom_sound

/-- Direct kernel instantiation of `Ref.execRareRewrite_sound` proving `(bvadd x 0#8) = x`
denotes equal values in every `Model (Rules.dagSig bvKernelProb bvKernelCert)`. -/
private theorem bvKernel_execRewrite_eq (M : Model (Rules.dagSig bvKernelProb bvKernelCert)) :
    Rules.dagEvalTerm bvKernelProb bvKernelCert M 2 =
      Rules.dagEvalTerm bvKernelProb bvKernelCert M 0 := by
  rcases validateDagTables_sound bvKernel_validateDagTables with ⟨_, _, hdag⟩
  have hdec : decodeRomRule kernelRom 1 =
      some (vmRuleBvAddZero.rw.toRule NodeOp.eq.toUInt16) :=
    decodeRomRule_encodeRom kernelRom_encode 1 (by decide) (toVerifiedRule vmRuleBvAddZero).wf
  have hexec : execRareRewrite bvKernelVd kernelRom 1 2 0 [] #[] = true := by
    unfold execRareRewrite vdToDagView
    dsimp only [bvKernelVd]
    rw [toRareDagView_bvKernel]
    decide
  have hsortEq : Rules.dagNodeSort bvKernelProb bvKernelCert (2 : UInt32).toNat =
      Rules.dagNodeSort bvKernelProb bvKernelCert (0 : UInt32).toNat := by
    change (Dag.DagView.mk bvKernelProb bvKernelCert).nodeSort 2 =
      (Dag.DagView.mk bvKernelProb bvKernelCert).nodeSort 0
    rw [bvKernelDag_nodeSort 2, bvKernelDag_nodeSort 0]
    rfl
  exact execRareRewrite_sound (vd := bvKernelVd) (rr := vmRuleBvAddZero.rw)
    hdag hdec vmRuleBvAddZero.theoryWf vmRuleBvAddZero.sound
    hsortEq hexec M (by intro _ hc; cases hc)

/-- Direct kernel instantiation of `Ref.rareMatchesWords_holds` on `bvKernelProb`. -/
private theorem bvKernel_words_holds
    (M : Model (Dag.DagView.mk bvKernelProb (Rules.stripCertSteps bvKernelCert)).sig)
    (env : VarEnv M.R M.U M.D) :
    (Dag.DagView.mk bvKernelProb (Rules.stripCertSteps bvKernelCert)).holdsNode M 3 env := by
  have hwf : (Dag.DagView.mk bvKernelProb (Rules.stripCertSteps bvKernelCert)).Wf := by
    rw [Dag.DagView.wf_iff_validateTables]
    have hcw' : (Rules.stripCertSteps bvKernelCert).wellFramedB = true := by decide
    refine ⟨bvKernelSorts, bvKernelSyms, bvKernelNodes, ?_, rfl⟩
    unfold Dag.DagView.validateTables?
    simp only [hcw', Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind,
      bvKernel_validateProbTables]
    rfl
  have hmatch : RareMatchesWords ruleBvAddZeroWords
      ⟨bvKernelProb, Rules.stripCertSteps bvKernelCert⟩ 3 #[] #[] := by
    unfold RareMatchesWords rareMatchesWordsB
    have hrv : toRareDagView ⟨bvKernelProb, Rules.stripCertSteps bvKernelCert⟩ = bvKernelRareView :=
      toRareDagView_bvKernel
    rw [hrv]
    decide
  have hdw : decodeInstrsWords ruleBvAddZeroWords =
      some (compileRuleInstrs (toVerifiedRule vmRuleBvAddZero).rule) :=
    decodeInstrsWords_encodeInstrsWords _
      (compileRuleInstrs_wordWf (toVerifiedRule vmRuleBvAddZero).wf)
  have hdr : decompileRuleInstrs (compileRuleInstrs (toVerifiedRule vmRuleBvAddZero).rule) =
      some (toVerifiedRule vmRuleBvAddZero).rule :=
    decompileRuleInstrs_compileRuleInstrs _ (toVerifiedRule vmRuleBvAddZero).wf
  exact rareMatchesWords_holds hwf M env hmatch hdw hdr
    (toVerifiedRule vmRuleBvAddZero).theoryWf (toVerifiedRule vmRuleBvAddZero).sound
    (by decide) (by intro _ hc; cases hc) (by intro _ hc; cases hc)

/-! ## 6. Strict `<= std3` Axiom & Module-Hygiene Audits -/

#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rareVmExecStep_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rareVmExec_match_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rareVmExec_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rareVmExec_node_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.rareVmExec_rewrite_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.rareMatches_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.rareMatchesWords_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.rareMatchesWords_holds
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.checkRareStep_refines
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.rareStepRulePred_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.combineExtraRuleChecker_refines
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.combineStepRulePred_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.replayWithRare_proofOk
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.checkWithRare_proofOk
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.checkWithRare_unsat
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.checkWithRareAnd_unsat
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.checkBytesWithRare_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.checkByteArraysWithRare_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.checkBytesWithRareAnd_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.checkByteArraysWithRareAnd_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Ref.execRareRewrite_sound
#assert_std3 LeanQbeTest.T.Cpc.RareMatchVmTest.bvKernelProb_unsat
#assert_std3 LeanQbeTest.T.Cpc.RareMatchVmTest.bvKernelProb_bytes_unsat
#assert_std3 LeanQbeTest.T.Cpc.RareMatchVmTest.bvKernel_execRewrite_eq
#assert_std3 LeanQbeTest.T.Cpc.RareMatchVmTest.bvKernel_words_holds

meta section

open Lean Elab Command
open LeanQbeTest.T.Common.AxiomAudit

run_cmd liftTermElabM do
  checkAllowedAxioms [
    ``LeanQbe.T.Examples.Cpc.Rare.rareVmExecStep_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.rareVmExec_match_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.rareVmExec_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.rareVmExec_node_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.rareVmExec_rewrite_sound,
    ``LeanQbe.T.Examples.Cpc.Ref.rareMatches_sound,
    ``LeanQbe.T.Examples.Cpc.Ref.rareMatchesWords_sound,
    ``LeanQbe.T.Examples.Cpc.Ref.rareMatchesWords_holds,
    ``LeanQbe.T.Examples.Cpc.Ref.checkRareStep_refines,
    ``LeanQbe.T.Examples.Cpc.Ref.rareStepRulePred_sound,
    ``LeanQbe.T.Examples.Cpc.Ref.combineExtraRuleChecker_refines,
    ``LeanQbe.T.Examples.Cpc.Ref.combineStepRulePred_sound,
    ``LeanQbe.T.Examples.Cpc.Ref.replayWithRare_proofOk,
    ``LeanQbe.T.Examples.Cpc.Ref.checkWithRare_proofOk,
    ``LeanQbe.T.Examples.Cpc.Ref.checkWithRare_unsat,
    ``LeanQbe.T.Examples.Cpc.Ref.checkWithRareAnd_unsat,
    ``LeanQbe.T.Examples.Cpc.Ref.checkBytesWithRare_sound,
    ``LeanQbe.T.Examples.Cpc.Ref.checkByteArraysWithRare_sound,
    ``LeanQbe.T.Examples.Cpc.Ref.checkBytesWithRareAnd_sound,
    ``LeanQbe.T.Examples.Cpc.Ref.checkByteArraysWithRareAnd_sound,
    ``LeanQbe.T.Examples.Cpc.Ref.execRareRewrite_sound,
    ``LeanQbeTest.T.Cpc.RareMatchVmTest.bvKernelProb_unsat,
    ``LeanQbeTest.T.Cpc.RareMatchVmTest.bvKernelProb_bytes_unsat,
    ``LeanQbeTest.T.Cpc.RareMatchVmTest.bvKernel_execRewrite_eq,
    ``LeanQbeTest.T.Cpc.RareMatchVmTest.bvKernel_words_holds
  ]

run_cmd do
  let env ← getEnv
  for modNm in [`LeanQbe.T.Examples.Cpc.Rare.Match, `LeanQbe.T.Examples.Cpc.Ref.Vm] do
    let some idx := env.getModuleIdx? modNm
      | throwError "Missing module {modNm}"
    let imps := env.header.moduleData[idx.toNat]!.imports
    for imp in imps do
      let modStr := imp.module.toString
      if imp.isMeta && imp.isExported && modStr != "Init" && !modStr.startsWith "Init." then
        throwError "{modNm} exposes public meta import {imp.module}"
      if modStr.startsWith "LeanQbe.T.Examples.Cpc.Stage1" ||
          modStr.startsWith "LeanQbe.T.Examples.Cpc.Tactic" ||
          modStr.startsWith "Kraken." ||
          modStr.startsWith "LeanQbe.T.Frontend.C0" then
        throwError "{modNm} imports forbidden module {imp.module}"

end

end LeanQbeTest.T.Cpc.RareMatchVmTest
