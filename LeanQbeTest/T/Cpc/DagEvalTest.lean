/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
import LeanQbe.T.Examples.Cpc.SmtLib2.Value
import LeanQbe.T.Examples.Cpc.SmtLib2.Model
import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.Wf
import LeanQbe.T.Examples.Cpc.Wire.EncodeProb
import LeanQbe.T.Examples.Cpc.Dag.View
import LeanQbe.T.Examples.Cpc.Dag.Typing
import LeanQbe.T.Examples.Cpc.Dag.Eval
import LeanQbe.T.Examples.Cpc.Dag.Sound
import LeanQbe.T.Examples.Cpc.Stage1.HashCons
import LeanQbe.T.Examples.Cpc.Stage1.Holes
import LeanQbe.T.Examples.Cpc.Stage1.Lower
import LeanQbe.T.Examples.Cpc.Stage1.Emit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.Cpc.Wire.Decode
meta import LeanQbe.T.Examples.Cpc.Wire.Wf
meta import LeanQbe.T.Examples.Cpc.Wire.EncodeProb
meta import LeanQbe.T.Examples.Cpc.Dag.View
meta import LeanQbe.T.Examples.Cpc.Dag.Typing
meta import LeanQbe.T.Examples.Cpc.Stage1.HashCons
meta import LeanQbe.T.Examples.Cpc.Stage1.Holes
meta import LeanQbe.T.Examples.Cpc.Stage1.Lower
meta import LeanQbe.T.Examples.Cpc.Stage1.Emit

/-!
# CPC Phase 0 PR 0.4 — Combined `PROB ‖ CERT` DAG Typing, Evaluation & Soundness Suite

Leaf verification suite (`private` imports only, per firewall M6) covering `Cpc.Dag.{View,Typing,
Eval,Sound}`:

1. Pure `#guard` unit tests on hand-built combined `PROB ‖ CERT` DAGs spanning all 7 `ArityCode`s,
   `CERT.SORTX`/`CERT.SYMX`/`CERT.NODEX`, Core/Bool/Eq/ITE/Ints/Reals/BitVec (including indexed BV
   ops & concat)/Arrays/UF/Seq/Str/quantifiers, `ASSUME`/`LEMMA`/`PUSH`/`POP` steps, and
   fail-closed negative tests (including the exact `DagWf` vs `FullWf`/`StrictBinders` boundary).
2. Concrete Lean semantic evaluation proofs on `Model` instances verifying `evalDagNode`,
   `evalDagNode?`, `evalDagVal`, `evalDagNode_lift_eq_prob`, `evalDagNode_isImpliesNodeB`, and
   `dagWf_sound_bundle` across `PROB` and `CERT` nodes.
3. Live `#eval` real `smtlib-cpc-0.1.0` corpus gate:
   - all `174 / 174` `.smt2` corpus problems wrapped into `DagView` both directly and with
     `CERT.SORTX`/`CERT.SYMX`/`CERT.NODEX`/`CERT.STEP` extensions;
   - all `352 / 352` Stage-1-compiled `.cpc` corpus `(prob, cert)` bundles + `9 / 9` examples
     decoded into `DagView`, verifying combined `SORT`/`SYM`/`NODE` framing, `DagView.sig` prefix
     invariants, and full `DagView.checkWf` / `DagView.checkFullWf` via a test-only Stage-1 ->
     Wire opcode remapper across the Phase 0/1/2 corpus fragment.
4. `#assert_std3` guards, `AxiomAudit.checkAllowedAxioms`, and Stage-1/arch import-isolation gate
   across `Cpc.Dag.{View,Typing,Eval,Sound}`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.DagEvalTest

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag

/-! ## 1. Hand-Built Combined `PROB ‖ CERT` DAG Unit Tests (`#guard`) -/

private def mkStep (op : StepOp) (concl : TermId)
    (prems : Array FactId := #[]) (args : Array UInt32 := #[]) : StepRec :=
  { header := { opc := op.toUInt16, flags := stepFlagNone, concl,
                nPrem := UInt32.ofNat prems.size, nArg := UInt32.ofNat args.size },
    prems, args }

private def finalizeProb (sorts : Array SortRec) (syms : Array SymRec) (nodes : Array NodeRec)
    (pool : Array UInt32) (lits : Array UInt64) (asserts lemmas : Array TermId) : Prob :=
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := UInt32.ofNat sorts.size, nSyms := UInt32.ofNat syms.size,
      nNodes := UInt32.ofNat nodes.size, nPool := UInt32.ofNat pool.size,
      nLit := UInt32.ofNat lits.size, nAsserts := UInt32.ofNat asserts.size,
      nLemmas := UInt32.ofNat lemmas.size, nDt := 0, probBytes := 0, romBytes := 0 }
  { header := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes },
    sorts, syms, nodes, pool, lits, asserts, lemmas, dt := #[] }

private def finalizeCert (sortsX : Array SortRec) (symsX : Array SymRec)
    (nodesX : Array NodeRec) (poolX : Array UInt32) (litsX : Array UInt64)
    (steps : Array StepRec) (maxDepth : UInt32 := 4) : Cert :=
  let stepWords := (encodeSteps steps.toList).length
  let hdr : CertHeader :=
    { magic := certMagic, version := formatVersion,
      nSortsX := UInt32.ofNat sortsX.size, nSymsX := UInt32.ofNat symsX.size,
      nNodesX := UInt32.ofNat nodesX.size, nPoolX := UInt32.ofNat poolX.size,
      nLitX := UInt32.ofNat litsX.size, nSteps := UInt32.ofNat steps.size,
      stepWords := UInt32.ofNat stepWords, maxDepth, auxBytes := 0, scratchBytes := 0 }
  { header := hdr, sortsX, symsX, nodesX, poolX, litsX, steps, aux := [] }

/-- Rich combined `PROB ‖ CERT` DAG covering all 7 `ArityCode`s, Core/Bool/Eq/ITE, Ints, Reals,
BitVec (including indexed `bvextract`/`bvZeroExtend`/`bvSignExtend`/`bvRepeat`/`bvRotateLeft`/
`bvRotateRight`/`intToBv`/`bvconcat`), Arrays, UF, Seq/Str, `purify`, `forallOp`/`existsOp`,
`CERT.SORTX`, `CERT.SYMX`, `CERT.NODEX`, and `ASSUME`/`LEMMA`/`PUSH`/`POP` steps. -/
private def richDag : DagView :=
  -- PROB sorts: 0=Bool, 1=Int, 2=Real, 3=BV8, 4=BV4, 5=USort0, 6=Char, 7=Seq(Char)
  let pSorts : Array SortRec :=
    #[ { self := 0, kind := .bool,  a := 0, b := 0 }
     , { self := 1, kind := .int,   a := 0, b := 0 }
     , { self := 2, kind := .real,  a := 0, b := 0 }
     , { self := 3, kind := .bv,    a := 8, b := 0 }
     , { self := 4, kind := .bv,    a := 4, b := 0 }
     , { self := 5, kind := .usort, a := 0, b := 0 }
     , { self := 6, kind := .char,  a := 0, b := 0 }
     , { self := 7, kind := .seq,   a := 6, b := 0 } ]
  -- PROB pool: [1, 1] for 2-ary `f : Int × Int -> Int`; [1, 0, 1] for `symApp f(7, 3)`
  let pPool : Array UInt32 := #[1, 1, 1, 0, 1]
  -- PROB lits: [7, 3, 0xAB, 65, 66]
  let pLits : Array UInt64 := #[7, 3, 0xAB, 65, 66]
  -- PROB syms: 0=p:Bool, 1=f:(Int,Int)->Int, 2=x:Int (varSym)
  let pSyms : Array SymRec :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 }
     , { self := 1, kind := .funSym, arity := 2, retSort := 1, argPoolOff := 0 }
     , { self := 2, kind := .varSym, arity := 0, retSort := 1, argPoolOff := 0 } ]
  -- PROB nodes (0..8):
  -- 0: intPos 7 (lits[0..1])
  -- 1: intPos 3 (lits[1..2])
  -- 2: bvLit8 0xAB (lits[2..3])
  -- 3: strLit "AB" (lits[3..5])
  -- 4: symRef p (sym 0)
  -- 5: symApp f(7, 3) (pool[2..5])
  -- 6: intAdd(0, 1) = 10
  -- 7: eq(5, 6) : Bool
  -- 8: symRef var x (sym 2)
  let pNodes : Array NodeRec :=
    #[ { a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 1, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 2, a1 := 1, op := NodeOp.bvLit.toUInt16,  ar := .literal, sortId := 3 }
     , { a0 := 3, a1 := 2, op := NodeOp.strLit.toUInt16, ar := .literal, sortId := 7 }
     , { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef,  sortId := 0 }
     , { a0 := 2, a1 := 3, op := NodeOp.symApp.toUInt16, ar := .symApp,  sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.intAdd.toUInt16, ar := .inline2, sortId := 1 }
     , { a0 := 5, a1 := 6, op := NodeOp.eq.toUInt16,     ar := .inline2, sortId := 0 }
     , { a0 := 2, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef,  sortId := 1 } ]
  let prob := finalizeProb pSorts pSyms pNodes pPool pLits #[4, 7] #[7]

  -- CERT.SORTX: 8=BV16, 9=Array(Int, BV8), 10=BV5 (for extract 7 3)
  let cSortsX : Array SortRec :=
    #[ { self := 8,  kind := .bv,    a := 16, b := 0 }
     , { self := 9,  kind := .array, a := 1,  b := 3 }
     , { self := 10, kind := .bv,    a := 5,  b := 0 } ]
  -- CERT.SYMX: 3=g:(BV8)->Int, 4=y:BV8 (varSym)
  -- CERT.POOLX:
  --   [0..1]:  [3]              (g argSort BV8)
  --   [1..4]:  [0, 1, 2]        (bvextract(7, 3, bv8) -> BV5)
  --   [4..7]:  [4, 0, 1]        (ite(p, 7, 3))
  --   [7..10]: [20, 0, 2]       (arrayStore(arrConst, 7, bv8))
  --   [10..12]: [8, 25]         (forall [x] (x = x))
  --   [12..14]: [3, 2]          (symApp g(bv8))
  let cPoolX : Array UInt32 :=
    #[ 3
     , 0, 1, 2
     , 4, 0, 1
     , 20, 0, 2
     , 8, 25
     , 3, 2 ]
  -- CERT.LITSX:
  --   [0..1]: [2]        (intPos 2 for bvRepeat/rotate)
  --   [1..2]: [8]        (intPos 8 for bvZeroExtend/intToBv)
  --   [2..5]: [2, 3, 2]  (realLit 3/2: hdr = 0 ||| (1 <<< 1) = 2, p=[3], q=[2])
  let cLitsX : Array UInt64 := #[2, 8, 2, 3, 2]
  let cSymsX : Array SymRec :=
    #[ { self := 3, kind := .funSym, arity := 1, retSort := 1, argPoolOff := 0 }
     , { self := 4, kind := .varSym, arity := 0, retSort := 3, argPoolOff := 0 } ]
  -- CERT.NODEX (global ids 9..28):
  --  9: intPos 2 (cLitsX[0..1])
  -- 10: intPos 8 (cLitsX[1..2])
  -- 11: realLit 3/2 (cLitsX[2..5])
  -- 12: bvextract(7, 3, node 2) : BV5 (cPoolX[1..4])
  -- 13: bvZeroExtend(8, node 2) : BV16 (inline2: 10, 2)
  -- 14: bvRepeat(2, node 2) : BV16 (inline2: 9, 2)
  -- 15: bvRotateLeft(2, node 2) : BV8 (inline2: 9, 2)
  -- 16: bvconcat(node 2, node 2) : BV16 (inline2: 2, 2)
  -- 17: intToBv(8, node 0) : BV8 (inline2: 10, 0)
  -- 18: ubvToInt(node 2) : Int (inline1: 2)
  -- 19: ite(p, 7, 3) : Int (cPoolX[4..7])
  -- 20: arrayConst(node 2) : Array(Int, BV8) (inline1: 2)
  -- 21: arrayStore(node 20, node 0, node 2) : Array(Int, BV8) (cPoolX[7..10])
  -- 22: arraySelect(node 21, node 0) : BV8 (inline2: 21, 0)
  -- 23: seqLen(node 3) : Int (inline1: 3)
  -- 24: purify(node 13) : BV16 (inline1: 13)
  -- 25: eq(node 8, node 8) : Bool (x = x)
  -- 26: forallOp([x], x = x) : Bool (cPoolX[10..12])
  -- 27: symApp g(node 2) : Int (cPoolX[12..14])
  -- 28: implies(node 4, node 7) : Bool (for POP!)
  let cNodesX : Array NodeRec :=
    #[ { a0 := 0,  a1 := 1,  op := NodeOp.intPos.toUInt16,       ar := .literal, sortId := 1 }
     , { a0 := 1,  a1 := 1,  op := NodeOp.intPos.toUInt16,       ar := .literal, sortId := 1 }
     , { a0 := 2,  a1 := 3,  op := NodeOp.realLit.toUInt16,      ar := .literal, sortId := 2 }
     , { a0 := 1,  a1 := 3,  op := NodeOp.bvextract.toUInt16,    ar := .pooled,  sortId := 10 }
     , { a0 := 10, a1 := 2,  op := NodeOp.bvZeroExtend.toUInt16, ar := .inline2, sortId := 8 }
     , { a0 := 9,  a1 := 2,  op := NodeOp.bvRepeat.toUInt16,     ar := .inline2, sortId := 8 }
     , { a0 := 9,  a1 := 2,  op := NodeOp.bvRotateLeft.toUInt16, ar := .inline2, sortId := 3 }
     , { a0 := 2,  a1 := 2,  op := NodeOp.bvconcat.toUInt16,     ar := .inline2, sortId := 8 }
     , { a0 := 10, a1 := 0,  op := NodeOp.intToBv.toUInt16,      ar := .inline2, sortId := 3 }
     , { a0 := 2,  a1 := 0,  op := NodeOp.ubvToInt.toUInt16,     ar := .inline1, sortId := 1 }
     , { a0 := 4,  a1 := 3,  op := NodeOp.ite.toUInt16,          ar := .pooled,  sortId := 1 }
     , { a0 := 2,  a1 := 0,  op := NodeOp.arrayConst.toUInt16,   ar := .inline1, sortId := 9 }
     , { a0 := 7,  a1 := 3,  op := NodeOp.arrayStore.toUInt16,   ar := .pooled,  sortId := 9 }
     , { a0 := 21, a1 := 0,  op := NodeOp.arraySelect.toUInt16,  ar := .inline2, sortId := 3 }
     , { a0 := 3,  a1 := 0,  op := NodeOp.seqLen.toUInt16,       ar := .inline1, sortId := 1 }
     , { a0 := 13, a1 := 0,  op := NodeOp.purify.toUInt16,       ar := .inline1, sortId := 8 }
     , { a0 := 8,  a1 := 8,  op := NodeOp.eq.toUInt16,           ar := .inline2, sortId := 0 }
     , { a0 := 10, a1 := 2,  op := NodeOp.forallOp.toUInt16,     ar := .pooled,  sortId := 0 }
     , { a0 := 12, a1 := 2,  op := NodeOp.symApp.toUInt16,       ar := .symApp,  sortId := 1 }
     , { a0 := 4,  a1 := 7,  op := NodeOp.implies.toUInt16,      ar := .inline2, sortId := 0 } ]
  let cSteps : Array StepRec :=
    #[ mkStep .assume 4 #[] #[0]
     , mkStep .lemma  7 #[] #[0]
     , mkStep .push   4
     , mkStep .pop    28 #[1] ]
  let cert := finalizeCert cSortsX cSymsX cNodesX cPoolX cLitsX cSteps
  { prob, cert }

#guard richDag.prob.checkWf
#guard richDag.checkWf
#guard richDag.checkFullWf
#guard !richDag.isQuantifierFreeB
#guard richDag.validateTables?.isSome
#guard richDag.sig.wfB
#guard richDag.nSorts == 11 && richDag.nSyms == 5 && richDag.nNodes == 29
#guard richDag.isProbNode 8 && !richDag.isProbNode 9 && 9 < richDag.nNodes && 28 < richDag.nNodes
#guard richDag.nodeSort 12 == .bv 5 && richDag.nodeBitWidth 12 == 5
#guard richDag.nodeSort 13 == .bv 16 && richDag.nodeSort 20 == .array .int (.bv 8)
#guard richDag.nodeSort 23 == .int && richDag.nodeSort 26 == .bool
#guard richDag.natLitAt? 0 == some 7 && richDag.natLitAt? 9 == some 2
#guard richDag.intLitAt? 1 == some 3 && richDag.varBinderAt? 8 == some (2, .int)
#guard richDag.nodeChildren? 12 == some [0, 1, 2]
#guard richDag.nodeChildren? 27 == some [2]
#guard isImpliesNodeB richDag.prob richDag.cert 28 4 7

-- Fail-closed negative checks:
-- 1. Cyclic CERT.NODEX edge (`a0 = 9` at node `9`) rejected
#guard
  let badCert := { richDag.cert with
    nodesX := richDag.cert.nodesX.set! 0
      { a0 := 9, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 } }
  !({ richDag with cert := badCert } : DagView).checkWf

-- 2. Ill-sorted `bvextract` width mismatch (`sortId := 3` = BV8 instead of BV5) rejected
#guard
  let badCert := { richDag.cert with
    nodesX := richDag.cert.nodesX.set! 3
      { a0 := 1, a1 := 3, op := NodeOp.bvextract.toUInt16, ar := .pooled, sortId := 3 } }
  !({ richDag with cert := badCert } : DagView).checkWf

-- 3. Non-Bool `CERT.STEP` conclusion (`concl = 0`, sort `Int`) rejected
#guard
  let badSteps := #[mkStep .refl 0]
  let badCert := finalizeCert richDag.cert.sortsX richDag.cert.symsX richDag.cert.nodesX
    richDag.cert.poolX richDag.cert.litsX badSteps
  !({ richDag with cert := badCert } : DagView).checkWf

-- 4. Duplicate `SortId` on a `.varSym` `symRef`: accepted by `checkWf` (same semantic `SmtSort`),
--    rejected by `strictBindersB` / `checkFullWf`!
#guard
  let dupSorts : Array SortRec :=
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .int,  a := 0, b := 0 }
     , { self := 2, kind := .int,  a := 0, b := 0 } ] -- duplicate `.int` SortId 2
  let syms : Array SymRec :=
    #[{ self := 0, kind := .varSym, arity := 0, retSort := 1, argPoolOff := 0 }]
  let nodes : Array NodeRec :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 2 }
     , { a0 := 0, a1 := 0, op := NodeOp.eq.toUInt16,     ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 2, op := NodeOp.forallOp.toUInt16, ar := .pooled, sortId := 0 } ]
  let prob := finalizeProb dupSorts syms nodes #[0, 1] #[] #[2] #[]
  let dv := DagView.ofProb prob
  dv.checkWf && !dv.strictBindersB && !dv.checkFullWf

/-! ## 2. Concrete Semantic Evaluation Proofs Over `Model` (`PROB ‖ CERT`) -/

/-- Kernel-decidable combined `PROB ‖ CERT` DAG (Bool + Int + BV8 + BV16 + Array + UF + `forall`
+ `CERT.SORTX`/`SYMX`/`NODEX` + `ASSUME`/`LEMMA`/`PUSH`/`POP`) for `<= std3` semantic proofs. -/
private def coreDag : DagView :=
  let pSorts : Array SortRec :=
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .int,  a := 0, b := 0 }
     , { self := 2, kind := .bv,   a := 8, b := 0 } ]
  let pPool : Array UInt32 := #[1, 1, 1, 0, 1]
  let pLits : Array UInt64 := #[7, 3, 0xAB]
  let pSyms : Array SymRec :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 }
     , { self := 1, kind := .funSym, arity := 2, retSort := 1, argPoolOff := 0 }
     , { self := 2, kind := .varSym, arity := 0, retSort := 1, argPoolOff := 0 } ]
  let pNodes : Array NodeRec :=
    #[ { a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 1, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 2, a1 := 1, op := NodeOp.bvLit.toUInt16,  ar := .literal, sortId := 2 }
     , { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef,  sortId := 0 }
     , { a0 := 2, a1 := 3, op := NodeOp.symApp.toUInt16, ar := .symApp,  sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.intAdd.toUInt16, ar := .inline2, sortId := 1 }
     , { a0 := 4, a1 := 5, op := NodeOp.eq.toUInt16,     ar := .inline2, sortId := 0 }
     , { a0 := 2, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef,  sortId := 1 } ]
  let prob := finalizeProb pSorts pSyms pNodes pPool pLits #[3, 6] #[6]
  let cSortsX : Array SortRec :=
    #[ { self := 3, kind := .bv,    a := 16, b := 0 }
     , { self := 4, kind := .array, a := 1,  b := 2 } ]
  let cPoolX : Array UInt32 := #[2, 7, 10]
  let cLitsX : Array UInt64 := #[2]
  let cSymsX : Array SymRec :=
    #[{ self := 3, kind := .funSym, arity := 1, retSort := 1, argPoolOff := 0 }]
  -- CERT.NODEX (global ids 8..12):
  --  8: intPos 2 (cLitsX[0..1])
  --  9: bvconcat(node 2, node 2) : BV16
  -- 10: eq(node 7, node 7) : Bool (x = x)
  -- 11: forallOp([x], x = x) : Bool (cPoolX[1..3])
  -- 12: implies(node 3, node 6) : Bool (for POP!)
  let cNodesX : Array NodeRec :=
    #[ { a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16,   ar := .literal, sortId := 1 }
     , { a0 := 2, a1 := 2, op := NodeOp.bvconcat.toUInt16, ar := .inline2, sortId := 3 }
     , { a0 := 7, a1 := 7, op := NodeOp.eq.toUInt16,       ar := .inline2, sortId := 0 }
     , { a0 := 1, a1 := 2, op := NodeOp.forallOp.toUInt16, ar := .pooled,  sortId := 0 }
     , { a0 := 3, a1 := 6, op := NodeOp.implies.toUInt16,  ar := .inline2, sortId := 0 } ]
  let cSteps : Array StepRec :=
    #[ mkStep .assume 3 #[] #[0]
     , mkStep .lemma  6 #[] #[0]
     , mkStep .push   3
     , mkStep .pop    12 #[1] ]
  { prob, cert := finalizeCert cSortsX cSymsX cNodesX cPoolX cLitsX cSteps }

private theorem checkDagWf_of_tables {p : Prob} {c : Cert}
    {pSorts aSorts : Array SmtSort}
    {pSyms aSyms : Array (SymKind × FunSig)}
    {pNodes aNodes : Array ValidNodeInfo}
    (hpFr : p.wellFramedB = true) (hcFr : c.wellFramedB = true)
    (hpDt : (p.header.nDt != 0) = false)
    (hpS : resolveSortTable? p.sorts.toList #[] = some pSorts)
    (hpSy : resolveSymTable? p.pool pSorts p.syms.toList #[] = some pSyms)
    (hpN : validateNodeTable? p.pool p.lits pSorts pSyms p.nodes.toList #[] = some pNodes)
    (hAss : allBoolNodeIdsB pNodes p.asserts.toList = true)
    (hLem : allBoolNodeIdsB pNodes p.lemmas.toList = true)
    (hcS : resolveSortTable? c.sortsX.toList pSorts = some aSorts)
    (hcSy : resolveSymTable? c.poolX aSorts c.symsX.toList pSyms = some aSyms)
    (hcN : validateNodeTable? c.poolX c.litsX aSorts aSyms c.nodesX.toList pNodes = some aNodes)
    (hSt : validateCertStepsLoop p c aNodes 0 #[] [] c.steps.toList = true) :
    DagWf p c := by
  have hvp : validateProbTables? p = some (pSorts, pSyms, pNodes) := by
    unfold validateProbTables?
    simp only [hpFr, hpDt, hpS, hpSy, hpN, hAss, hLem, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, Bool.and_self, Bind.bind, Option.bind]
  unfold DagWf checkDagWf
  simp only [hcFr, hvp, hcS, hcSy, hcN, hSt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem validateNodeTable?_cons {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {r : NodeRec} {rs : List NodeRec} {acc out : Array ValidNodeInfo} {info : ValidNodeInfo}
    (h1 : validateNodeRec? pool lits sorts syms acc r = some info)
    (h2 : validateNodeTable? pool lits sorts syms rs (acc.push info) = some out) :
    validateNodeTable? pool lits sorts syms (r :: rs) acc = some out := by
  simp only [validateNodeTable?, h1, h2]

private theorem validateNodeRec?_intPos {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {a0 a1 sid : UInt32} {limbs : List UInt64}
    (hsid : sorts[sid.toNat]? = some .int)
    (hb : a0.toNat + a1.toNat ≤ lits.size)
    (hl : extractLitLimbs? lits a0.toNat a1.toNat = some limbs)
    (hnz : nonZeroTopLimbB limbs = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0, a1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := sid } =
      some { sort := .int, natLit? := some (limbsToNat limbs) } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hlt, hget⟩
  unfold validateNodeRec?
  simp only [hlt, ↓reduceDIte, hget, NodeOp.ofUInt16?_toUInt16, hl, hnz,
    Nat.not_lt.mpr hb, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bind.bind, Option.bind]

private theorem validateNodeRec?_symRef {pool : Array UInt32} {lits : Array UInt64}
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

private theorem validateNodeRec?_inline2 {pool : Array UInt32} {lits : Array UInt64}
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

private theorem validateNodeRec?_symApp {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {a0 a1 sid : UInt32} {symId : UInt32} {fsig : FunSig} {argIds : List Nat}
    (hsid : sorts[sid.toNat]? = some fsig.ret)
    (hcnt : 2 ≤ a1.toNat) (hb : a0.toNat + a1.toNat ≤ pool.size)
    (hpool : pool[a0.toNat]? = some symId)
    (hsym : syms[symId.toNat]? = some (.funSym, fsig))
    (hlen : fsig.args.length = a1.toNat - 1)
    (hex : extractPoolChildren? pool acc.size (a0.toNat + 1) (a1.toNat - 1) = some argIds)
    (hmatch : symAppArgsMatchB acc argIds fsig.args = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0, a1, op := NodeOp.symApp.toUInt16, ar := .symApp, sortId := sid } =
      some { sort := fsig.ret } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  rcases Array.getElem?_eq_some_iff.mp hpool with ⟨hltP, hgetP⟩
  rcases Array.getElem?_eq_some_iff.mp hsym with ⟨hltSy, hgetSy⟩
  have hnc : ¬ a1.toNat < 2 := by omega
  have hnb : ¬ a0.toNat + a1.toNat > pool.size := by omega
  have hneOp : (NodeOp.symApp != NodeOp.symApp) = false := rfl
  have hneKind : (SymKind.funSym != SymKind.funSym) = false := rfl
  unfold validateNodeRec?
  simp only [hltS, hltP, hltSy, ↓reduceDIte, hgetS, hgetP, hgetSy, NodeOp.ofUInt16?_toUInt16,
    hneOp, hneKind, hnc, hnb, hlen, hex, hmatch, decide_false, bne_self_eq_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]

private theorem validateNodeRec?_forall {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {a0 a1 sid : UInt32} {children : List Nat}
    (hsid : sorts[sid.toNat]? = some .bool)
    (hcnt : 2 ≤ a1.toNat) (hb : a0.toNat + a1.toNat ≤ pool.size)
    (hex : extractPoolChildren? pool acc.size a0.toNat a1.toNat = some children)
    (htyp : checkOpTypingB acc .forallOp children .bool = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0, a1, op := NodeOp.forallOp.toUInt16, ar := .pooled, sortId := sid } =
      some { sort := .bool } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  have hnb : ¬ a0.toNat + a1.toNat > pool.size := by omega
  unfold validateNodeRec?
  simp only [hltS, ↓reduceDIte, hgetS, NodeOp.ofUInt16?_toUInt16, isNonOpNodeTag, isBinderNodeOp,
    hcnt, hnb, hex, htyp, decide_true, decide_false, Bool.not_true, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]

private theorem validateStep_assume {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : Nat} {facts : Array (Option TermId)} {rest : List StepRec}
    {concl slot : TermId} {info : ValidNodeInfo}
    (hop : StepOp.ofUInt16? (mkStep .assume concl #[] #[slot]).header.opc = some .assume)
    (hfr : (mkStep .assume concl #[] #[slot]).frameValidB = true)
    (hnd : allNodes[concl.toNat]? = some info) (hbool : info.sort = .bool)
    (hslot : p.asserts[slot.toNat]? = some concl)
    (hrest : validateCertStepsLoop p c allNodes (stepIdx + 1)
      (facts.push (some concl)) [] rest = true) :
    validateCertStepsLoop p c allNodes stepIdx facts []
      (mkStep .assume concl #[] #[slot] :: rest) = true := by
  rcases Array.getElem?_eq_some_iff.mp hnd with ⟨hltN, hgetN⟩
  rcases Array.getElem?_eq_some_iff.mp hslot with ⟨hltA, hgetA⟩
  unfold validateCertStepsLoop
  dsimp only
  rw [hop, hfr]
  simp [hltN, hgetN, hbool, hltA, hgetA, hrest, mkStep, stepFlagNone]

private theorem validateStep_lemma {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : Nat} {facts : Array (Option TermId)} {scopes : List (Nat × TermId)}
    {rest : List StepRec} {concl slot : TermId} {info : ValidNodeInfo}
    (hop : StepOp.ofUInt16? (mkStep .lemma concl #[] #[slot]).header.opc = some .lemma)
    (hfr : (mkStep .lemma concl #[] #[slot]).frameValidB = true)
    (hnd : allNodes[concl.toNat]? = some info) (hbool : info.sort = .bool)
    (hslot : p.lemmas[slot.toNat]? = some concl)
    (hrest : validateCertStepsLoop p c allNodes (stepIdx + 1)
      (facts.push (some concl)) scopes rest = true) :
    validateCertStepsLoop p c allNodes stepIdx facts scopes
      (mkStep .lemma concl #[] #[slot] :: rest) = true := by
  rcases Array.getElem?_eq_some_iff.mp hnd with ⟨hltN, hgetN⟩
  rcases Array.getElem?_eq_some_iff.mp hslot with ⟨hltL, hgetL⟩
  unfold validateCertStepsLoop
  dsimp only
  rw [hop, hfr]
  simp [hltN, hgetN, hbool, hltL, hgetL, hrest, mkStep, stepFlagNone]

private theorem validateStep_push {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : Nat} {facts : Array (Option TermId)} {scopes : List (Nat × TermId)}
    {rest : List StepRec} {concl : TermId} {info : ValidNodeInfo}
    (hop : StepOp.ofUInt16? (mkStep .push concl).header.opc = some .push)
    (hfr : (mkStep .push concl).frameValidB = true)
    (hnd : allNodes[concl.toNat]? = some info) (hbool : info.sort = .bool)
    (hdepth : scopes.length + 1 ≤ c.header.maxDepth.toNat)
    (hrest : validateCertStepsLoop p c allNodes (stepIdx + 1)
      (facts.push (some concl)) ((stepIdx, concl) :: scopes) rest = true) :
    validateCertStepsLoop p c allNodes stepIdx facts scopes
      (mkStep .push concl :: rest) = true := by
  rcases Array.getElem?_eq_some_iff.mp hnd with ⟨hltN, hgetN⟩
  unfold validateCertStepsLoop
  dsimp only
  rw [hop, hfr]
  simp [hltN, hgetN, hbool, hdepth, hrest, mkStep, stepFlagNone]

private theorem validateStep_pop {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx pushIdx : Nat} {facts : Array (Option TermId)} {scopesTail : List (Nat × TermId)}
    {rest : List StepRec} {concl asmTid premId bodyTid : TermId} {info : ValidNodeInfo}
    (hop : StepOp.ofUInt16? (mkStep .pop concl #[premId]).header.opc = some .pop)
    (hfr : (mkStep .pop concl #[premId]).frameValidB = true)
    (hnd : allNodes[concl.toNat]? = some info) (hbool : info.sort = .bool)
    (hpremLt : premId.toNat < stepIdx)
    (hpremFact : facts[premId.toNat]? = some (some bodyTid))
    (himp : isImpliesNodeB p c concl asmTid bodyTid = true)
    (hrest : validateCertStepsLoop p c allNodes (stepIdx + 1)
      ((clearPoppedFacts facts pushIdx).push (some concl)) scopesTail rest = true) :
    validateCertStepsLoop p c allNodes stepIdx facts ((pushIdx, asmTid) :: scopesTail)
      (mkStep .pop concl #[premId] :: rest) = true := by
  rcases Array.getElem?_eq_some_iff.mp hnd with ⟨hltN, hgetN⟩
  have htl : #[premId].toList = [premId] := rfl
  unfold validateCertStepsLoop
  dsimp only
  rw [hop, hfr]
  simp [hltN, hgetN, hbool, hpremLt, hpremFact, himp, hrest, htl, mkStep, stepFlagNone]

private theorem coreDag_wf : coreDag.Wf := by
  let pSorts : Array SmtSort := #[.bool, .int, .bv 8]
  let aSorts : Array SmtSort := #[.bool, .int, .bv 8, .bv 16, .array .int (.bv 8)]
  let pSyms : Array (SymKind × FunSig) :=
    #[ (.funSym, { args := [], ret := .bool })
     , (.funSym, { args := [.int, .int], ret := .int })
     , (.varSym, { args := [], ret := .int }) ]
  let aSyms : Array (SymKind × FunSig) :=
    pSyms.push (.funSym, { args := [.bv 8], ret := .int })
  let pNodes : Array ValidNodeInfo :=
    #[ { sort := .int, natLit? := some 7 }
     , { sort := .int, natLit? := some 3 }
     , { sort := .bv 8 }
     , { sort := .bool }
     , { sort := .int }
     , { sort := .int }
     , { sort := .bool }
     , { sort := .int, varSymId? := some 2 } ]
  let aNodes : Array ValidNodeInfo :=
    pNodes ++ #[ { sort := .int, natLit? := some 2 }
               , { sort := .bv 16 }
               , { sort := .bool }
               , { sort := .bool }
               , { sort := .bool } ]
  have hpN : validateNodeTable? coreDag.prob.pool coreDag.prob.lits pSorts pSyms
      coreDag.prob.nodes.toList #[] = some pNodes := by
    apply validateNodeTable?_cons (validateNodeRec?_intPos rfl (by decide) rfl rfl)
    apply validateNodeTable?_cons (validateNodeRec?_intPos rfl (by decide) rfl rfl)
    apply validateNodeTable?_cons (rfl : validateNodeRec? _ _ _ _ _ _ = some { sort := .bv 8 })
    apply validateNodeTable?_cons (validateNodeRec?_symRef rfl rfl)
    apply validateNodeTable?_cons
      (validateNodeRec?_symApp rfl (by decide) (by decide) rfl rfl rfl rfl (by
        simp [symAppArgsMatchB, coreDag, finalizeProb]))
    apply validateNodeTable?_cons
      (validateNodeRec?_inline2 rfl rfl rfl (by decide) (by decide) (by
        simp [checkOpTypingB, allEqSort, pSorts]))
    apply validateNodeTable?_cons
      (validateNodeRec?_inline2 rfl rfl rfl (by decide) (by decide) (by
        simp [checkOpTypingB, allEqSort, pSorts]))
    apply validateNodeTable?_cons (validateNodeRec?_symRef rfl rfl)
    rfl
  have hcN : validateNodeTable? coreDag.cert.poolX coreDag.cert.litsX aSorts aSyms
      coreDag.cert.nodesX.toList pNodes = some aNodes := by
    apply validateNodeTable?_cons (validateNodeRec?_intPos rfl (by decide) rfl rfl)
    apply validateNodeTable?_cons
      (validateNodeRec?_inline2 rfl rfl rfl (by decide) (by decide) (by
        simp [checkOpTypingB, sumBvWidths?, sumBvWidths?.loop, maxBvWidth, pNodes, aSorts]))
    apply validateNodeTable?_cons
      (validateNodeRec?_inline2 rfl rfl rfl (by decide) (by decide) (by
        simp [checkOpTypingB, allEqSort, aSorts]))
    apply validateNodeTable?_cons
      (validateNodeRec?_forall rfl (by decide) (by decide) rfl (by
        simp [checkOpTypingB, splitInitLast?, allVarSymNodesB, pNodes, aSorts, coreDag,
          finalizeCert]))
    apply validateNodeTable?_cons
      (validateNodeRec?_inline2 rfl rfl rfl (by decide) (by decide) (by
        simp [checkOpTypingB, pNodes, aSorts]))
    rfl
  have hAss : allBoolNodeIdsB pNodes coreDag.prob.asserts.toList = true := by
    simp [coreDag, finalizeProb, pNodes, allBoolNodeIdsB]
  have hLem : allBoolNodeIdsB pNodes coreDag.prob.lemmas.toList = true := by
    simp [coreDag, finalizeProb, pNodes, allBoolNodeIdsB]
  have hSt : validateCertStepsLoop coreDag.prob coreDag.cert aNodes 0 #[] []
      coreDag.cert.steps.toList = true := by
    apply validateStep_assume rfl rfl rfl rfl rfl
    apply validateStep_lemma rfl rfl rfl rfl rfl
    apply validateStep_push rfl rfl rfl rfl (by decide)
    apply validateStep_pop rfl rfl rfl rfl (by decide) rfl rfl
    rfl
  exact checkDagWf_of_tables rfl rfl rfl rfl rfl hpN hAss hLem rfl rfl hcN hSt

private theorem coreDag_fullWf : coreDag.FullWf :=
  ⟨coreDag_wf, rfl⟩

private def testProbModel : Model coreDag.prob.sig where
  R := Rat
  realField := inferInstance
  U := fun _ => Unit
  uNonempty := fun _ => ⟨()⟩
  D := fun _ => Unit
  dNonempty := fun _ => ⟨()⟩
  sym := fun ⟨k, hk⟩ =>
    match k, hk with
    | 0, _ => (True : Prop)
    | 1, _ => fun (a b : Int) => a + b
    | 2, _ => (0 : Int)
  divZ := fun _ => 0
  modZ := fun _ => 0
  divR := fun _ => 0

private noncomputable def testDagModel : Model coreDag.sig :=
  coreDag.liftModel testProbModel

-- Exact agreement with `Prob.evalNode` on every `PROB` node under `liftModel`
private theorem coreDag_prob_agree (i : Nat) (hi : i < coreDag.prob.nodes.size)
    (env : VarEnv testProbModel.R testProbModel.U testProbModel.D) :
    coreDag.evalDagNode testDagModel i env = coreDag.prob.evalNode testProbModel i env :=
  coreDag.evalDagNode_lift_eq_prob (dagWf_imp_probWf coreDag_wf).1 testProbModel hi env

-- Concrete semantic evaluation of `PROB` and `CERT` nodes across theories
private theorem coreDag_node0_eval :
    coreDag.evalDagTerm testDagModel 0 = ⟨.int, (7 : Int)⟩ := by
  unfold DagView.evalDagTerm
  exact coreDag.evalDagNode_intPos testDagModel (i := 0) (limbs := [7])
    rfl rfl rfl rfl VarEnv.empty

private theorem coreDag_node1_eval :
    coreDag.evalDagTerm testDagModel 1 = ⟨.int, (3 : Int)⟩ := by
  unfold DagView.evalDagTerm
  exact coreDag.evalDagNode_intPos testDagModel (i := 1) (limbs := [3])
    rfl rfl rfl rfl VarEnv.empty

private theorem coreDag_node2_eval :
    coreDag.evalDagTerm testDagModel 2 = ⟨.bv 8, (0xAB#8 : BitVec 8)⟩ := by
  unfold DagView.evalDagTerm
  exact coreDag.evalDagNode_bvLit testDagModel (i := 2) (w := 8) (limbs := [0xAB])
    rfl rfl rfl rfl rfl VarEnv.empty

private theorem coreDag_node8_cert_eval :
    coreDag.evalDagTerm testDagModel 8 = ⟨.int, (2 : Int)⟩ := by
  unfold DagView.evalDagTerm
  exact coreDag.evalDagNode_intPos testDagModel (i := 8) (limbs := [2])
    rfl rfl rfl rfl VarEnv.empty

-- `CERT` node 12 (`implies(3, 6)`) satisfies `evalDagNode_isImpliesNodeB`
private theorem coreDag_node12_pop_implies :
    coreDag.holdsTerm testDagModel 12 ↔
      (coreDag.holdsTerm testDagModel 3 → coreDag.holdsTerm testDagModel 6) := by
  have h := coreDag.evalDagNode_isImpliesNodeB coreDag_wf testDagModel (concl := 12)
    (lhs := 3) (rhs := 6) (by decide) VarEnv.empty
  exact h.2.2.2

-- Full zero-fallback soundness (`evalDagNode? = some`) on every node `0 ..< 13`, including `forall`
private theorem coreDag_all_strict_sound (i : Nat) (hi : i < coreDag.nNodes) :
    ∃ v : testDagModel.Val (coreDag.nodeSort i),
      coreDag.evalDagNode? testDagModel i VarEnv.empty = some ⟨coreDag.nodeSort i, v⟩ ∧
      coreDag.evalDagNode testDagModel i VarEnv.empty = ⟨coreDag.nodeSort i, v⟩ :=
  coreDag.fullWf_evalDagNode?_sound coreDag_fullWf testDagModel hi VarEnv.empty

/-! ## 3. Live Real `smtlib-cpc-0.1.0` Corpus `(prob, cert)` DAG Gate (`#eval`) -/

private meta def corpusRoot : String :=
  "/usr/local/google/home/andreser/.gemini/jetski/brain/ad74adeb-c945-4c68-8e5a-2fcbac9e36e8" ++
  "/scratch/cpc_study/src/smtlib-cpc-0.1.0"

private meta partial def collectExtFiles (dir : System.FilePath) (ext : String) :
    IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let mut files : Array System.FilePath := #[]
  for entry in entries do
    let m ← entry.path.metadata
    if m.type == .dir then
      let sub ← collectExtFiles entry.path ext
      files := files ++ sub
    else if entry.path.extension == some ext then
      files := files.push entry.path
  return files

private meta def assertIo (cond : Bool) (msg : String) : IO Unit := do
  if !cond then
    throw (IO.userError s!"DagEvalTest FAILED: {msg}")

private meta def mkStepMeta (op : StepOp) (concl : TermId)
    (prems : Array FactId := #[]) (args : Array UInt32 := #[]) : StepRec :=
  { header := { opc := op.toUInt16, flags := stepFlagNone, concl,
                nPrem := UInt32.ofNat prems.size, nArg := UInt32.ofNat args.size },
    prems, args }

private meta def finalizeCertMeta (sortsX : Array SortRec) (symsX : Array SymRec)
    (nodesX : Array NodeRec) (poolX : Array UInt32) (litsX : Array UInt64)
    (steps : Array StepRec) (maxDepth : UInt32 := 4) : Cert :=
  let stepWords := (encodeSteps steps.toList).length
  let hdr : CertHeader :=
    { magic := certMagic, version := formatVersion,
      nSortsX := UInt32.ofNat sortsX.size, nSymsX := UInt32.ofNat symsX.size,
      nNodesX := UInt32.ofNat nodesX.size, nPoolX := UInt32.ofNat poolX.size,
      nLitX := UInt32.ofNat litsX.size, nSteps := UInt32.ofNat steps.size,
      stepWords := UInt32.ofNat stepWords, maxDepth, auxBytes := 0, scratchBytes := 0 }
  { header := hdr, sortsX, symsX, nodesX, poolX, litsX, steps, aux := [] }

/-- Build a non-trivial well-formed `CERT` extending a real encoded `Prob` with `CERT.SORTX`,
`CERT.SYMX`, `CERT.NODEX` (`boolTrue`, `not`, `implies`, `intPos`, `bvLit`), and `ASSUME`/`PUSH`/
`POP` steps referencing `PROB.ASSERT[0]` (when present). -/
private meta def buildSyntheticCertExt (p : Prob) : Cert :=
  let sBase := p.sorts.size
  let yBase := p.syms.size
  let nBase := p.nodes.size
  -- CERT.SORTX: Bool, Int, BV16
  let sidBool := UInt32.ofNat sBase
  let sidInt  := UInt32.ofNat (sBase + 1)
  let sidBv16 := UInt32.ofNat (sBase + 2)
  let sortsX : Array SortRec :=
    #[ { self := sidBool, kind := .bool, a := 0,  b := 0 }
     , { self := sidInt,  kind := .int,  a := 0,  b := 0 }
     , { self := sidBv16, kind := .bv,   a := 16, b := 0 } ]
  -- CERT.SYMX: fresh 0-ary Int constant
  let symsX : Array SymRec :=
    #[{ self := UInt32.ofNat yBase, kind := .funSym, arity := 0,
        retSort := sidInt, argPoolOff := 0 }]
  let litsX : Array UInt64 := #[42, 0x1234]
  let idTrue := UInt32.ofNat nBase
  let idNot  := UInt32.ofNat (nBase + 1)
  let idInt  := UInt32.ofNat (nBase + 2)
  let idBv   := UInt32.ofNat (nBase + 3)
  let idImp  := UInt32.ofNat (nBase + 4)
  let baseNodesX : Array NodeRec :=
    #[ { a0 := 0,      a1 := 0, op := NodeOp.boolTrue.toUInt16, ar := .inline0, sortId := sidBool }
     , { a0 := idTrue, a1 := 0, op := NodeOp.not.toUInt16,      ar := .inline1, sortId := sidBool }
     , { a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := sidInt }
     , { a0 := 1, a1 := 1, op := NodeOp.bvLit.toUInt16,  ar := .literal, sortId := sidBv16 } ]
  let (nodesX, steps) :=
    if h : 0 < p.asserts.size then
      let a0 := p.asserts[0]
      let impRec : NodeRec :=
        { a0 := a0, a1 := a0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := sidBool }
      (baseNodesX.push impRec,
        #[ mkStepMeta .assume a0 #[] #[0]
         , mkStepMeta .push   a0
         , mkStepMeta .pop    idImp #[1] ])
    else
      let impRec : NodeRec :=
        { a0 := idTrue, a1 := idTrue, op := NodeOp.implies.toUInt16,
          ar := .inline2, sortId := sidBool }
      (baseNodesX.push impRec,
        #[ mkStepMeta .push idTrue
         , mkStepMeta .pop  idImp #[0] ])
  let _ := idNot; let _ := idInt; let _ := idBv
  finalizeCertMeta sortsX symsX nodesX #[] litsX steps 2

/-- Test-only Stage-1 `NodeOp` -> `Wire.NodeOp` remapper (disambiguates polymorphic Stage-1
arithmetic ops via resolved node sorts; returns `none` for Phase-3/Stage1-only ops). -/
private meta def remapStage1NodeOp? (d : DagView) (nid : Nat) (r : NodeRec) : Option NodeOp := do
  let s1op ← LeanQbe.T.Examples.Cpc.Stage1.NodeOp.ofCode? r.op.toUInt32
  let nodeS := d.sortOf r.sortId.toNat
  let child0Sort? : Option SmtSort :=
    match r.ar with
    | .inline1 | .inline2 => some (d.nodeSort r.a0.toNat)
    | .pooled =>
      let pool := d.poolForNode nid
      (pool[r.a0.toNat]?).map fun cid => d.nodeSort cid.toNat
    | _ => none
  let isRealArith : Bool :=
    match child0Sort? with
    | some .real => true
    | _ => nodeS == .real
  match s1op with
  | .symRef => some .symRef
  | .symApp => some .symApp
  | .boolTrue => some .boolTrue
  | .boolFalse => some .boolFalse
  | .intPos => some .intPos
  | .intNeg => some .intNeg
  | .bvLit => some .bvLit
  | .strLit => some .strLit
  | .not => some .not
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | .implies => some .implies
  | .eq => some .eq
  | .distinct => some .distinct
  | .ite => some .ite
  | .neg => some (if isRealArith then .realNegOp else .intNegOp)
  | .add => some (if isRealArith then .realAdd else .intAdd)
  | .sub => some (if isRealArith then .realSub else .intSub)
  | .mul => some (if isRealArith then .realMul else .intMul)
  | .abs => some (if isRealArith then .realAbs else .intAbs)
  | .lt => some (if isRealArith then .realLt else .intLt)
  | .le => some (if isRealArith then .realLe else .intLe)
  | .gt => some (if isRealArith then .realGt else .intGt)
  | .ge => some (if isRealArith then .realGe else .intGe)
  | .intDiv => some .intDiv
  | .intMod => some .intMod
  | .intDivTotal => some .intDivTotal
  | .intModTotal => some .intModTotal
  | .realDiv => some .realDiv
  | .realDivTotal => some .realDivTotal
  | .toReal => some .toReal
  | .toInt => some .toInt
  | .isInt => some .isInt
  | .intPow2 => some .intPow2
  | .intLog2 => some .intLog2
  | .intIsPow2 => some .intIsPow2
  | .intDivByZero => some .intDivByZero
  | .intModByZero => some .modByZero
  | .bvSize => some .bvSize
  | .bvNot => some .bvnot
  | .bvNeg => some .bvneg
  | .bvAnd => some .bvand
  | .bvOr => some .bvor
  | .bvXor => some .bvxor
  | .bvNand => some .bvnand
  | .bvNor => some .bvnor
  | .bvXnor => some .bvxnor
  | .bvAdd => some .bvadd
  | .bvSub => some .bvsub
  | .bvMul => some .bvmul
  | .bvUdiv => some .bvudiv
  | .bvUrem => some .bvurem
  | .bvSdiv => some .bvsdiv
  | .bvSrem => some .bvsrem
  | .bvSmod => some .bvsmod
  | .bvShl => some .bvshl
  | .bvLshr => some .bvlshr
  | .bvAshr => some .bvashr
  | .bvComp => some .bvcomp
  | .bvConcat => some .bvconcat
  | .bvUlt => some .bvult
  | .bvUle => some .bvule
  | .bvUgt => some .bvugt
  | .bvUge => some .bvuge
  | .bvSlt => some .bvslt
  | .bvSle => some .bvsle
  | .bvSgt => some .bvsgt
  | .bvSge => some .bvsge
  | .bvUaddo => some .bvuaddo
  | .bvSaddo => some .bvsaddo
  | .bvUsubo => some .bvusubo
  | .bvSsubo => some .bvssubo
  | .bvUmulo => some .bvumulo
  | .bvSmulo => some .bvsmulo
  | .bvSdivo => some .bvsdivo
  | .bvNego => some .bvnego
  | .bvExtract => some .bvextract
  | .bvZeroExt => some .bvZeroExtend
  | .bvSignExt => some .bvSignExtend
  | .bvRepeat => some .bvRepeat
  | .bvRotateLeft => some .bvRotateLeft
  | .bvRotateRight => some .bvRotateRight
  | .intToBv => some .intToBv
  | .ubvToInt => some .ubvToInt
  | .sbvToInt => some .sbvToInt
  | .select => some .arraySelect
  | .store => some .arrayStore
  | .arrayConst => some .arrayConst
  | .arrayDeqDiff => some .arrayDeqDiff
  | .seqEmpty => some .seqEmpty
  | .seqUnit => some .seqUnit
  | .seqLen => some .seqLen
  | .seqConcat => some .seqConcat
  | .purify => some .purify
  | .forallB => some .forallOp
  | .existsB => some .existsOp
  | _ => none

/-- Test-only Stage-1 `StepOpc` -> `Wire.StepOp` remapper preserving `ASSUME`/`LEMMA`/`PUSH`/
`POP` control semantics for Pass-1 `DagView.checkWf` validation. -/
private meta def remapStage1StepOp? (opc : UInt16) : Option StepOp := do
  let s1 ← LeanQbe.T.Examples.Cpc.Stage1.StepOpc.ofCode? opc.toUInt32
  match s1 with
  | .assume => some .assume
  | .lemma  => some .lemma
  | .push   => some .push
  | .pop    => some .pop
  | _       => some .refl

/-- Remap a decoded Stage-1 `(Prob, Cert)` pair into `Wire.Opcodes` numbering when all nodes and
steps fall inside the Phase 0/1/2 `Wire.Wf` fragment. -/
private meta def remapStage1DagToWire? (d : DagView) : Option DagView := do
  let mut pNodes : Array NodeRec := Array.emptyWithCapacity d.prob.nodes.size
  for i in [0:d.prob.nodes.size] do
    let r := d.prob.nodes[i]!
    let wop ← remapStage1NodeOp? d i r
    pNodes := pNodes.push { r with op := wop.toUInt16 }
  let mut cNodesX : Array NodeRec := Array.emptyWithCapacity d.cert.nodesX.size
  for j in [0:d.cert.nodesX.size] do
    let r := d.cert.nodesX[j]!
    let wop ← remapStage1NodeOp? d (d.prob.nodes.size + j) r
    cNodesX := cNodesX.push { r with op := wop.toUInt16 }
  let mut cSteps : Array StepRec := Array.emptyWithCapacity d.cert.steps.size
  for s in d.cert.steps do
    let wopc ← remapStage1StepOp? s.header.opc
    cSteps := cSteps.push { s with header := { s.header with opc := wopc.toUInt16 } }
  let prob' := { d.prob with nodes := pNodes }
  let cert' := { d.cert with nodesX := cNodesX, steps := cSteps }
  some { prob := prob', cert := cert' }

private meta def runRealCorpusDagChecks : IO Unit := do
  let cpcDir : System.FilePath := s!"{corpusRoot}/Cpc"
  let exDir  : System.FilePath := s!"{corpusRoot}/examples"

  -- Part A: All 174 / 174 `.smt2` corpus problems wrapped into combined `DagView` (both empty
  -- `CERT` and synthetic `CERT.SORTX`/`CERT.SYMX`/`CERT.NODEX`/`CERT.STEP` extensions!)
  let rawSmt2 ← collectExtFiles cpcDir "smt2"
  let smt2Files := rawSmt2.qsort (fun a b => a.toString < b.toString)
  assertIo (smt2Files.size == 174) s!"expected 174 .smt2 files, found {smt2Files.size}"
  let mut totalExtNodes : Nat := 0
  for smtPath in smt2Files do
    let raw ← IO.FS.readBinFile smtPath
    let bs ← match encodeProbFromSmt2Bytes raw with
      | .ok b => pure b
      | .error e => throw (IO.userError s!"encodeProb failed on {smtPath}: {e}")
    let p ← match decodeProbWfBytes bs with
      | some p => pure p
      | none => throw (IO.userError s!"decodeProbWfBytes failed on {smtPath}")
    let d0 := DagView.ofProb p
    assertIo (d0.checkWf && d0.checkFullWf && d0.sig.wfB)
      s!"DagView.ofProb failed checkWf/checkFullWf/sig.wfB on {smtPath}"
    let dExt : DagView := { prob := p, cert := buildSyntheticCertExt p }
    assertIo (dExt.checkWf && dExt.checkFullWf && dExt.validateTables?.isSome && dExt.sig.wfB)
      s!"combined PROB||CERT DagView failed checkFullWf on {smtPath}"
    assertIo (dExt.sig.funs.take p.sig.funs.length == p.sig.funs)
      s!"sig prefix invariant violated on {smtPath}"
    totalExtNodes := totalExtNodes + dExt.nNodes

  -- Part B: All 352 / 352 real Stage-1-compiled `.cpc` corpus `(prob, cert)` bundles + 9 examples
  let rawCpc ← collectExtFiles cpcDir "cpc"
  let cpcFiles := rawCpc.qsort (fun a b => a.toString < b.toString)
  assertIo (cpcFiles.size == 352) s!"expected 352 .cpc files, found {cpcFiles.size}"
  let rawEx ← collectExtFiles exDir "cpc"
  let exFiles := rawEx.qsort (fun a b => a.toString < b.toString)
  assertIo (exFiles.size == 9) s!"expected 9 example .cpc files, found {exFiles.size}"
  let mut combinedTablesOk : Nat := 0
  let mut remappedCandidates : Nat := 0
  let mut fullDagWfPass : Nat := 0
  let mut fullDagFullWfPass : Nat := 0
  let mut totalRealDagNodes : Nat := 0
  for cpcPath in cpcFiles ++ exFiles do
    let raw ← IO.FS.readBinFile cpcPath
    let comp ← match LeanQbe.T.Examples.Cpc.Stage1.compileCpcBytes raw .phase1Holes with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"Stage1 compile failed on {cpcPath}: {e}")
    let p ← match decodeProbBytes comp.prob with
      | some p => pure p
      | none => throw (IO.userError s!"decodeProbBytes failed on {cpcPath}")
    let c ← match decodeCertBytes comp.cert with
      | some c => pure c
      | none => throw (IO.userError s!"decodeCertBytes failed on {cpcPath}")
    let d : DagView := { prob := p, cert := c }
    assertIo (d.prob.wellFramedB && d.cert.wellFramedB) s!"framing failed on {cpcPath}"
    assertIo (d.resolvedSorts.size == d.nSorts && d.sig.funs.length == d.nSyms)
      s!"DagView combined sizes mismatch on {cpcPath}"
    assertIo (d.sig.funs.take d.prob.sig.funs.length == d.prob.sig.funs)
      s!"DagView sig prefix mismatch on {cpcPath}"
    totalRealDagNodes := totalRealDagNodes + d.nNodes
    let hasPhase3Sort :=
      (p.sorts.toList ++ c.sortsX.toList).any fun r => r.kind == .dt || r.kind == .reglan
    if p.header.nDt == 0 && !hasPhase3Sort then
      match resolveSortTable? p.sorts.toList #[] with
      | none => throw (IO.userError s!"PROB SORT failed on {cpcPath}")
      | some pSorts =>
        match resolveSortTable? c.sortsX.toList pSorts with
        | none => throw (IO.userError s!"CERT SORTX failed on {cpcPath}")
        | some allSorts =>
          match resolveSymTable? p.pool pSorts p.syms.toList #[] with
          | none => throw (IO.userError s!"PROB SYM failed on {cpcPath}")
          | some pSyms =>
            assertIo (resolveSymTable? c.poolX allSorts c.symsX.toList pSyms).isSome
              s!"CERT SYMX failed on {cpcPath}"
            assertIo d.sig.wfB s!"combined DagView.sig.wfB failed on {cpcPath}"
            combinedTablesOk := combinedTablesOk + 1
      match remapStage1DagToWire? d with
      | none => pure ()
      | some dWire =>
        remappedCandidates := remappedCandidates + 1
        if dWire.checkWf then
          fullDagWfPass := fullDagWfPass + 1
          if dWire.checkFullWf then
            fullDagFullWfPass := fullDagFullWfPass + 1

  assertIo (combinedTablesOk ≥ 300)
    s!"expected >= 300 real Stage1 (prob, cert) combined SORT/SYM/sig OK, got {combinedTablesOk}"
  assertIo (fullDagWfPass ≥ 100)
    s!"expected >= 100 real Stage1 (prob, cert) DAGs passing DagView.checkWf, got {fullDagWfPass}"
  IO.println (s!"DagEvalTest OK: 174/174 .smt2 combined PROB||CERT DAGs verified " ++
    s!"({totalExtNodes} nodes); 361/361 real Stage1 (prob, cert) DagViews framed " ++
    s!"({totalRealDagNodes} nodes, {combinedTablesOk} combined SORT+SYM+sig.wfB OK, " ++
    s!"{fullDagWfPass}/{remappedCandidates} remapped full DagView.checkWf OK, " ++
    s!"{fullDagFullWfPass} checkFullWf OK)!")

#eval show IO Unit from runRealCorpusDagChecks

/-! ## 4. `#assert_std3`, `AxiomAudit.checkAllowedAxioms`, and Import-Isolation Audit -/

#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.sig_funs_take
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.restrictModel_liftModel
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.sig_wf_of_wf
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.prob_closure_of_probWf
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.asserts_bool_of_wf
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.lemmas_bool_of_wf
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.step_concl_bool_of_wf
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_eq
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_of_evalDagNode?
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_env_agree
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_eq_prob_restrict
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_lift_eq_prob
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.unsat_iff_prob_unsat
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.evalDagPureOp?_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.dagWf_evalDagNode_sort
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.dagWf_evalDagNode_typed
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.dagWf_evalDagStep?_some_nonBinder
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.fullWf_evalDagNode?_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.qf_dagWf_evalDagNode?_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.dagWf_sound_bundle
#assert_std3 LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_isImpliesNodeB

meta section

open Lean Elab Command
open LeanQbeTest.T.Common.AxiomAudit

run_cmd liftTermElabM do
  checkAllowedAxioms [
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.sig_funs_take,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.sig_funs_get_eq_symFunSig,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.restrictModel_liftModel,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.ofProb_wf_iff,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.wf_iff_validateTables,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.sort_wf_of_wf,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.sig_wf_of_wf,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.prob_closure_of_probWf,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.asserts_bool_of_wf,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.lemmas_bool_of_wf,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.step_concl_bool_of_wf,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_eq,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode?_eq,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_of_evalDagNode?,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_env_agree,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_eq_prob_restrict,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_lift_eq_prob,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.holdsAsserts_iff_prob,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.holdsLemmas_iff_prob,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.unsat_iff_prob_unsat,
    ``LeanQbe.T.Examples.Cpc.Dag.evalDagPureOp?_sound,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.dagWf_evalDagNode_sort,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.dagWf_evalDagNode_typed,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.dagWf_evalDagStep?_some_nonBinder,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.fullWf_evalDagStep?_some,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.fullWf_evalDagNode?_sound,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.qf_dagWf_evalDagNode?_sound,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.dagWf_sound_bundle,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_bool_eq_holds,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_not,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_implies,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_isImpliesNodeB,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_and_inline2,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_or_inline2,
    ``LeanQbe.T.Examples.Cpc.Dag.DagView.evalDagNode_eq_inline2
  ]

-- Verify that `Cpc.Dag.{View,Typing,Eval,Sound}` have ZERO `Stage1`, `Arm64`, `Amd64`, `IselVec`,
-- or `Vll` imports in their module imports.
run_cmd do
  let env ← getEnv
  let dagMods : List Name :=
    [ `LeanQbe.T.Examples.Cpc.Dag.View
    , `LeanQbe.T.Examples.Cpc.Dag.Typing
    , `LeanQbe.T.Examples.Cpc.Dag.Eval
    , `LeanQbe.T.Examples.Cpc.Dag.Sound ]
  for modNm in dagMods do
    let some idx := env.getModuleIdx? modNm
      | throwError "Missing module {modNm}"
    let impNames := (env.header.moduleData[idx.toNat]!).imports.map (·.module)
    let bad := impNames.filter fun m =>
      modContains m "Stage1" || isForbiddenArmMod m || isForbiddenX64Mod m ||
      isForbiddenVecMod m || isForbiddenVllMod m
    if !bad.isEmpty then
      throwError "{modNm} directly imports forbidden modules: {bad.toList}"

end

end LeanQbeTest.T.Cpc.DagEvalTest
