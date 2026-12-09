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
import LeanQbe.T.Examples.Cpc.Wire.EncodeProb
import LeanQbe.T.Examples.Cpc.Rules.Proof
import LeanQbe.T.Examples.Cpc.Outer.Lep
import LeanQbe.T.Examples.Cpc.Ref.Validate
import LeanQbe.T.Examples.Cpc.Ref.Replay
import LeanQbe.T.Examples.Cpc.Ref.Check
import LeanQbe.T.Examples.Cpc.Rules.RefSound
import LeanQbe.T.Examples.Cpc.Stage1.Holes
import LeanQbe.T.Examples.Cpc.Stage1.Emit
import LeanQbe.T.Native.Std3Guard
import Init.Omega
meta import Lean
meta import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
meta import LeanQbe.T.Examples.Cpc.SmtLib2.Model
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.Cpc.Wire.Decode
meta import LeanQbe.T.Examples.Cpc.Wire.Wf
meta import LeanQbe.T.Examples.Cpc.Wire.EncodeProb
meta import LeanQbe.T.Examples.Cpc.Rules.Proof
meta import LeanQbe.T.Examples.Cpc.Outer.Lep
meta import LeanQbe.T.Examples.Cpc.Ref.Validate
meta import LeanQbe.T.Examples.Cpc.Ref.Replay
meta import LeanQbe.T.Examples.Cpc.Ref.Check
meta import LeanQbe.T.Examples.Cpc.Rules.RefSound
meta import LeanQbe.T.Examples.Cpc.Stage1.Holes
meta import LeanQbe.T.Examples.Cpc.Stage1.Emit
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# CPC Phase 0 PR 0.7 — `ProofOk`, LEP `unsat_of_lemmas`, & `Ref` Checker Verification Suite

End-to-end verification of `Cpc.Rules.Proof`, `Cpc.Outer.Lep`, `Cpc.Ref.{Validate,Replay,Check}`,
and `Cpc.Rules.RefSound`:
1. Pure `#guard` positive & negative control-opcode replay tests (`ASSUME`, `LEMMA`, single &
   nested `PUSH`/`POP`, outer-scope premise survival, fail-closed popped-premise rejection,
   depth-0 `ASSUME`, `maxDepth` overflow, non-`implies` `POP`, non-control opcode rejection,
   malformed wire rejection, and deep 64-nested amortized-`O(1)` scope unwinding).
2. Direct `<= std3` kernel theorem instantiations of `ProofOk_unsat`, `Outer.unsat_of_lemmas`,
   `Outer.unsat_of_implied_lemmas`, `Outer.unsat_of_lemma_chain`, `Rules.refCheck_sound`, and
   `Rules.refCheckBytes_sound` proving concrete SMT-LIB 2.6 unsatisfiability.
3. Live `#eval` real `smtlib-cpc-0.1.0` corpus gate:
   - `174 / 174` `.smt2` problems pass canonical `Ref.validateProb` & `Ref.validateDagTables`;
   - `352 / 352` `.cpc` proofs + `9 / 9` `examples/*.cpc` compiled by Stage-1 (in both
     `.controlOnlyHoles` and `.phase1Holes` modes) pass `Ref.validateStructuralBytes` Pass-1 +
     control-scope validation.
4. Strict `#assert_std3` guards across all headline theorems (`<= std3`, `0` unsafe, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.RefProofTest

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rules
open LeanQbe.T.Examples.Cpc.Outer
open LeanQbe.T.Examples.Cpc.Ref
open LeanQbe.T.Native.Std3Guard

/-! ## 1. Pure `#guard` Control-Opcode Replay & Fail-Closed Tests -/

private def mkStep (op : StepOp) (concl : TermId)
    (prems : Array FactId := #[]) (args : Array UInt32 := #[])
    (flags : UInt16 := stepFlagNone) : StepRec :=
  { header := { opc := op.toUInt16, flags, concl,
                nPrem := UInt32.ofNat prems.size, nArg := UInt32.ofNat args.size },
    prems, args }

private def mkProb (sorts : Array SortRec) (syms : Array SymRec) (nodes : Array NodeRec)
    (pool : Array UInt32 := #[]) (lits : Array UInt64 := #[])
    (asserts : Array TermId := #[]) (lemmas : Array TermId := #[]) : Prob :=
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := UInt32.ofNat sorts.size, nSyms := UInt32.ofNat syms.size,
      nNodes := UInt32.ofNat nodes.size, nPool := UInt32.ofNat pool.size,
      nLit := UInt32.ofNat lits.size, nAsserts := UInt32.ofNat asserts.size,
      nLemmas := UInt32.ofNat lemmas.size, nDt := 0, probBytes := 0, romBytes := 0 }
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

/-- Base Boolean problem:
- `sorts[0] = Bool`
- `syms[0] = p : Bool`, `syms[1] = q : Bool`
- `nodes[0] = p`, `nodes[1] = q`, `nodes[2] = false`, `nodes[3] = (not p)`
- `asserts = #[2, 0]` (`asserts[0] = false`, `asserts[1] = p`)
- `lemmas = #[2, 1]` (`lemmas[0] = false`, `lemmas[1] = q`) -/
private def baseBoolProb : Prob :=
  let sorts := #[{ self := 0, kind := .bool, a := 0, b := 0 }]
  let syms :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 }
     , { self := 1, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 } ]
  let nodes :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 0 }
     , { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 } ]
  mkProb sorts syms nodes #[] #[] #[2, 0] #[2, 1]

/-- P1: Direct `ASSUME(0) -> false` refutation. -/
private def certDirectAssume : Cert :=
  mkCert #[mkStep .assume 2 #[] #[0]] 0

/-- P2: Direct `LEMMA(0) -> false` refutation. -/
private def certDirectLemma : Cert :=
  mkCert #[mkStep .lemma 2 #[] #[0]] 0

/-- P3: Single `PUSH(p) -> POP([0]) -> (=> p p)` (in `CERT.NODEX`) then `ASSUME(0) -> false`. -/
private def certSingleScope : Cert :=
  let nodesX := #[{ a0 := 0, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }]
  mkCert
    #[ mkStep .push 0
     , mkStep .pop 4 #[0]
     , mkStep .assume 2 #[] #[0] ]
    1 #[] #[] nodesX

/-- P4: Nested `PUSH(p) -> PUSH(q) -> POP([1]) -> (=> q q) -> POP([2]) -> (=> p (=> q q))`,
then `ASSUME(0) -> false`, with both `implies` terms in `CERT.NODEX` (`4` and `5`). -/
private def certNestedScopes : Cert :=
  let nodesX :=
    #[ { a0 := 1, a1 := 1, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 4, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 } ]
  mkCert
    #[ mkStep .push 0
     , mkStep .push 1
     , mkStep .pop 4 #[1]
     , mkStep .pop 5 #[2]
     , mkStep .assume 2 #[] #[0] ]
    2 #[] #[] nodesX

/-- P5: Outer premise `ASSUME(1) -> p` (fact 0) cited inside depth-2 nested scope AND surviving
after inner `POP`, plus `LEMMA(1) -> q` inside open scope. -/
private def certOuterSurvives : Cert :=
  -- nodesX[0]=4: (=> q p), nodesX[1]=5: (=> p p), nodesX[2]=6: (=> p q)
  let nodesX :=
    #[ { a0 := 1, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 1, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 } ]
  mkCert
    #[ mkStep .assume 0 #[] #[1]  -- fact 0: p (depth 0)
     , mkStep .push 0             -- fact 1: p (depth 1)
     , mkStep .push 1             -- fact 2: q (depth 2)
     , mkStep .pop 4 #[0]         -- fact 3: (=> q p) citing outer fact 0! (depth 1)
     , mkStep .pop 5 #[0]         -- fact 4: (=> p p) outer fact 0 still live! (depth 0)
     , mkStep .push 0             -- fact 5: p (depth 1)
     , mkStep .lemma 1 #[] #[1]   -- fact 6: q (LEMMA allowed inside scope!)
     , mkStep .pop 6 #[6]         -- fact 7: (=> p q) (depth 0)
     , mkStep .lemma 2 #[] #[0] ] -- fact 8: false
    2 #[] #[] nodesX

/-- P6: Synthetic deep nesting (`depth = 64`) verifying amortized-`O(1)` `unwindLiveFacts`. -/
private def certDeepNested (d : Nat) : Cert :=
  let nodesX := #[{ a0 := 0, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }]
  let pushes := Array.ofFn (n := d) fun _ => mkStep .push 0
  let pops := Array.ofFn (n := d) fun i =>
    -- At pop `i`, the innermost still-open push was at step `d - 1 - i`
    mkStep .pop 4 #[UInt32.ofNat (d - 1 - i.val)]
  let steps := (pushes ++ pops).push (mkStep .assume 2 #[] #[0])
  mkCert steps (UInt32.ofNat d) #[] #[] nodesX

-- Positive control-opcode `#guard` checks (decoded & serialized bytes + trailing ROM)
#guard check baseBoolProb certDirectAssume == true
#guard check baseBoolProb certDirectLemma == true
#guard check baseBoolProb certSingleScope == true
#guard check baseBoolProb certNestedScopes == true
#guard check baseBoolProb certOuterSurvives == true
#guard check baseBoolProb (certDeepNested 64) == true
#guard
  let rom := ByteArray.mk #[0x43, 0x50, 0x43, 0x52, 1, 0, 0, 0]
  let pWithRom : Prob := { baseBoolProb with header := { baseBoolProb.header with romBytes := 8 } }
  checkByteArrays (pWithRom.toByteArray ++ rom) certNestedScopes.toByteArray == true
#guard checkByteArrays baseBoolProb.toByteArray certOuterSurvives.toByteArray == true

-- N1: Popped-premise citation rejected (single `PUSH`/`POP`)
#guard
  let nodesX := #[{ a0 := 0, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }]
  let bad := mkCert
    #[ mkStep .push 0             -- fact 0 (pushed)
     , mkStep .pop 4 #[0]         -- fact 1 (pops fact 0!)
     , mkStep .push 0             -- fact 2
     , mkStep .pop 4 #[0]         -- ILLEGAL: cites popped fact 0!
     , mkStep .assume 2 #[] #[0] ]
    2 #[] #[] nodesX
  check baseBoolProb bad == false

-- N2: Popped-premise citation rejected (nested `PUSH`/`PUSH`/`POP`/`POP`)
#guard
  let nodesX :=
    #[ { a0 := 1, a1 := 1, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 1, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 } ]
  let bad := mkCert
    #[ mkStep .push 0             -- fact 0: p
     , mkStep .push 1             -- fact 1: q (inner)
     , mkStep .pop 4 #[1]         -- fact 2: (=> q q), pops fact 1!
     , mkStep .pop 5 #[1]         -- ILLEGAL: cites popped inner fact 1!
     , mkStep .assume 2 #[] #[0] ]
    2 #[] #[] nodesX
  check baseBoolProb bad == false

-- N3: Forward / self premise citation rejected
#guard
  let nodesX := #[{ a0 := 0, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }]
  let bad := mkCert
    #[ mkStep .push 0
     , mkStep .pop 4 #[1]         -- ILLEGAL: self-reference fact 1 at step 1!
     , mkStep .assume 2 #[] #[0] ]
    2 #[] #[] nodesX
  check baseBoolProb bad == false

-- N4: `ASSUME` inside open `PUSH` scope rejected (depth > 0)
#guard
  let nodesX := #[{ a0 := 0, a1 := 2, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }]
  let bad := mkCert
    #[ mkStep .push 0
     , mkStep .assume 2 #[] #[0]  -- ILLEGAL: ASSUME at depth 1!
     , mkStep .pop 4 #[1]
     , mkStep .assume 2 #[] #[0] ]
    2 #[] #[] nodesX
  check baseBoolProb bad == false

-- N5: Unclosed `PUSH` at end of certificate rejected
#guard
  let bad := mkCert #[mkStep .push 0, mkStep .lemma 2 #[] #[0]] 2
  check baseBoolProb bad == false

-- N6: `POP` on empty scope stack rejected
#guard
  let nodesX := #[{ a0 := 0, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }]
  let bad := mkCert #[mkStep .assume 0 #[] #[1], mkStep .pop 4 #[0], mkStep .assume 2 #[] #[0]]
    2 #[] #[] nodesX
  check baseBoolProb bad == false

-- N7: `POP` with non-`implies` or wrong-child conclusion rejected
#guard
  let nodesX :=
    #[ { a0 := 1, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.and.toUInt16, ar := .inline2, sortId := 0 } ]
  let badWrongLhs := mkCert
    #[mkStep .push 0, mkStep .pop 4 #[0], mkStep .assume 2 #[] #[0]] 2 #[] #[] nodesX
  let badNotImp := mkCert
    #[mkStep .push 0, mkStep .pop 5 #[0], mkStep .assume 2 #[] #[0]] 2 #[] #[] nodesX
  check baseBoolProb badWrongLhs == false && check baseBoolProb badNotImp == false

-- N8: `PUSH` exceeding `maxDepth` rejected
#guard
  let bad := { certNestedScopes with header := { certNestedScopes.header with maxDepth := 1 } }
  check baseBoolProb bad == false

-- N9: Last step is not `boolFalse`, or empty steps, rejected
#guard
  let badNotFalse := mkCert #[mkStep .assume 0 #[] #[1]] 0
  let badEmpty := mkCert #[] 0
  check baseBoolProb badNotFalse == false && check baseBoolProb badEmpty == false

-- N10: Non-control opcode (e.g. `contra`) rejected fail-closed by Phase-0 `Ref.check`
#guard
  let badContra := mkCert
    #[ mkStep .assume 0 #[] #[1]
     , mkStep .contra 2 #[0] ] 0
  check baseBoolProb badContra == false

-- N11: Out-of-bounds `ASSERT`/`LEMMA` slot, mismatched conclusion, bad flags, bad bytes rejected
#guard
  let badSlotA := mkCert #[mkStep .assume 2 #[] #[9]] 0
  let badSlotL := mkCert #[mkStep .lemma 2 #[] #[9]] 0
  let badConcl := mkCert #[mkStep .assume 2 #[] #[1]] 0
  let badFlags := mkCert #[mkStep .assume 2 #[] #[0] 1] 0
  let badTrunc := ByteArray.mk (certDirectAssume.toByteArray.data.pop)
  check baseBoolProb badSlotA == false &&
  check baseBoolProb badSlotL == false &&
  check baseBoolProb badConcl == false &&
  check baseBoolProb badFlags == false &&
  checkByteArrays baseBoolProb.toByteArray badTrunc == false

/-! ## 2. Direct `<= std3` Theorem Instantiations (`ProofOk_unsat`, `unsat_of_lemmas`) -/

private theorem symKind_fun_fun : (SymKind.funSym == .funSym) = true := rfl
private theorem symKind_fun_var : (SymKind.funSym == .varSym) = false := rfl
private theorem nodeOp_symRef_bne : (NodeOp.symRef != .symRef) = false := rfl
private theorem arityCode_inline0_beq : (ArityCode.inline0 == .inline0) = true := rfl
private theorem arityCode_inline2_beq : (ArityCode.inline2 == .inline2) = true := rfl
private theorem stepOp_assume_ne0 : StepOp.assume.toUInt16 ≠ 0 := by decide
private theorem stepOp_lemma_ne0 : StepOp.lemma.toUInt16 ≠ 0 := by decide
private theorem stepOp_push_ne0 : StepOp.push.toUInt16 ≠ 0 := by decide
private theorem stepOp_pop_ne0 : StepOp.pop.toUInt16 ≠ 0 := by decide

private theorem checkOpTypingB_boolTrue (acc : Array ValidNodeInfo) :
    checkOpTypingB acc .boolTrue [] .bool = true := by
  dsimp only [checkOpTypingB]; simp

private theorem checkOpTypingB_boolFalse (acc : Array ValidNodeInfo) :
    checkOpTypingB acc .boolFalse [] .bool = true := by
  dsimp only [checkOpTypingB]; simp

private theorem checkOpTypingB_not_eq (acc : Array ValidNodeInfo) (c : Nat) :
    checkOpTypingB acc .not [c] .bool =
      ((if h : c < acc.size then acc[c].sort else .bool) == .bool) := by
  dsimp only [checkOpTypingB]; simp

private theorem checkOpTypingB_implies_eq (acc : Array ValidNodeInfo) (a b : Nat) :
    checkOpTypingB acc .implies [a, b] .bool =
      ((if h : a < acc.size then acc[a].sort else .bool) == .bool &&
       (if h : b < acc.size then acc[b].sort else .bool) == .bool) := by
  dsimp only [checkOpTypingB]; simp

private theorem unwind_step1 :
    unwindLiveFacts 1 #[some (0 : TermId), some 1] #[0, 1] = (#[some 0, none], #[0]) := by
  rw [unwindLiveFacts_pop_eq (n := 1) _ _ _ rfl (by decide)]
  change unwindLiveFacts 1 #[some (0 : TermId), none] #[0] = _
  exact unwindLiveFacts_stop_eq (n := 0) _ _ _ rfl (by decide)

private theorem unwind_step2 :
    unwindLiveFacts 0 #[some (0 : TermId), none, some 4] #[0, 2] = (#[none, none, none], #[]) := by
  rw [unwindLiveFacts_pop_eq (n := 1) _ _ _ rfl (by decide)]
  change unwindLiveFacts 0 #[some (0 : TermId), none, none] #[0] = _
  rw [unwindLiveFacts_pop_eq (n := 0) _ _ _ rfl (by decide)]
  change unwindLiveFacts 0 #[none, none, none] #[] = _
  exact unwindLiveFacts_nil 0 _

private theorem check_baseBool_nested : check baseBoolProb certNestedScopes = true := by
  have hwfC : certNestedScopes.wellFramedB = true := by decide
  have hwfP : baseBoolProb.wellFramedB = true := by decide
  unfold check checkWith validateDagTables validateProbTables?
  simp only [hwfC, hwfP, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  simp [baseBoolProb, certNestedScopes, mkProb, mkCert, mkStep, StepRec.frameValidB,
    resolveSortTable?, resolveSortRec?, resolveSymTable?, resolveSymRec?, resolvePoolSorts?,
    validateNodeTable?, validateNodeRec?, checkOpTypingB_boolFalse, checkOpTypingB_not_eq,
    checkOpTypingB_implies_eq, allBoolNodeIdsB,
    replayWith, replayStepsLoop, replayStep, resolveRefPrems?,
    RefState.init, RefState.pushFact, ValidatedDag.isImpliesNode, ValidatedDag.isFalseNode,
    ValidatedDag.nodeRec?, NodeOp.ofUInt16?_toUInt16, StepOp.ofUInt16?_toUInt16,
    stepOp_assume_ne0, stepOp_push_ne0, stepOp_pop_ne0,
    isNonOpNodeTag, isBinderNodeOp, SymRec.arityValid,
    symKind_fun_fun, symKind_fun_var, nodeOp_symRef_bne,
    arityCode_inline2_beq, unwind_step1, unwind_step2]
  decide

/-- End-to-end kernel proof of `baseBoolProb.Unsat` via `refCheck_sound` on nested `PUSH`/`POP`. -/
theorem baseBoolProb_nested_wf_unsat : baseBoolProb.Wf ∧ baseBoolProb.Unsat :=
  refCheck_sound check_baseBool_nested

private theorem check_baseBool_nested_bytes :
    checkBytes baseBoolProb.toBytes certNestedScopes.toBytes = true := by
  have hwf : baseBoolProb.WellFramed := Prob.wellFramed_of_wf baseBoolProb_nested_wf_unsat.1
  have hcw : certNestedScopes.WellFramed := by
    show certNestedScopes.wellFramedB = true
    decide
  have hsp : splitIn0 baseBoolProb.toBytes = some (baseBoolProb, []) := by
    have h1 := splitIn0_append (p := baseBoolProb) (rom := []) hwf (by decide)
    simpa using h1
  have hdc : decodeCert certNestedScopes.toBytes = some certNestedScopes :=
    decodeCert_toBytes hcw
  unfold checkBytes checkBytesWith validateBytes
  rw [hsp, hdc]
  dsimp only
  cases hvd : validateDagTables baseBoolProb certNestedScopes with
  | none =>
    have hc := check_baseBool_nested
    simp [check, checkWith, hvd] at hc
  | some vd =>
    have hc := check_baseBool_nested
    simpa [check, checkWith, hvd] using hc

/-- End-to-end byte-level kernel proof via `refCheckBytes_sound` (`<= std3`). -/
theorem baseBoolProb_bytes_unsat :
    ∃ p rom, splitIn0 baseBoolProb.toBytes = some (p, rom) ∧ p.Wf ∧ p.Unsat :=
  refCheckBytes_sound check_baseBool_nested_bytes

/-- Concrete LEP problem: `asserts = #[p, (not p)]`, `lemmas = #[false]`.
The inner control-only `CPC1` refutation discharges `Unsat(asserts ∪ lemmas)` via `LEMMA(0)`,
and the outer verified Lean proof discharges `lemmas[0]` under `asserts`, yielding
`Prob.AssertsUnsat lepSampleProb` (`<= std3`)! -/
private def lepSampleProb : Prob :=
  let sorts := #[{ self := 0, kind := .bool, a := 0, b := 0 }]
  let syms := #[{ self := 0, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 }]
  let nodes :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ]
  mkProb sorts syms nodes #[] #[] #[0, 1] #[2]

private def lepSampleCert : Cert :=
  mkCert #[mkStep .lemma 2 #[] #[0]] 0

private theorem check_lepSample : check lepSampleProb lepSampleCert = true := by
  have hwfC : lepSampleCert.wellFramedB = true := by decide
  have hwfP : lepSampleProb.wellFramedB = true := by decide
  unfold check checkWith validateDagTables validateProbTables?
  simp only [hwfC, hwfP, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  simp [lepSampleProb, lepSampleCert, mkProb, mkCert, mkStep, StepRec.frameValidB,
    resolveSortTable?, resolveSortRec?, resolveSymTable?, resolveSymRec?, resolvePoolSorts?,
    validateNodeTable?, validateNodeRec?, checkOpTypingB_boolFalse, checkOpTypingB_not_eq,
    allBoolNodeIdsB,
    replayWith, replayStepsLoop, replayStep, resolveRefPrems?,
    RefState.init, RefState.pushFact, ValidatedDag.isFalseNode, ValidatedDag.nodeRec?,
    NodeOp.ofUInt16?_toUInt16, StepOp.ofUInt16?_toUInt16, stepOp_lemma_ne0,
    isNonOpNodeTag, isBinderNodeOp, SymRec.arityValid,
    symKind_fun_fun, symKind_fun_var, nodeOp_symRef_bne, arityCode_inline0_beq]

private theorem lepSample_inner_proofOk : ProofOk noExtraRule lepSampleProb lepSampleCert :=
  refCheck_proofOk check_lepSample

private theorem lepSample_asserts_unsat_via_chain :
    Prob.AssertsUnsat lepSampleProb := by
  apply proofOk_assertsUnsat_of_lemma_chain noExtraRule_sound lepSample_inner_proofOk
  intro k hk
  have hk0 : k = 0 := by simp [lepSampleProb, mkProb] at hk; omega
  subst hk0
  refine ⟨by simp [lepSampleProb, mkProb], fun M hA _ => ?_⟩
  have h0 : dynHolds (lepSampleProb.evalTerm M 0) := (hA 0 (by decide)).2
  have h1 : dynHolds (lepSampleProb.evalTerm M 1) := (hA 1 (by decide)).2
  unfold Prob.evalTerm at h0 h1
  change dynHolds (lepSampleProb.evalNode M 0 VarEnv.empty) at h0
  change dynHolds (lepSampleProb.evalNode M 1 VarEnv.empty) at h1
  have hU0 : (0 : UInt32).toNat = 0 := rfl
  have hNode0 : lepSampleProb.nodes[0]? =
      some { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 0 } := rfl
  have hNode1 : lepSampleProb.nodes[1]? =
      some { a0 := 0, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 } := rfl
  have hEv0Tag : (lepSampleProb.evalNode M 0 VarEnv.empty).1 = .bool := by
    rw [Prob.evalNode_eq lepSampleProb M 0 VarEnv.empty]
    unfold evalNodeStep
    simp only [hNode0, bind, Option.bind, NodeOp.ofUInt16?_toUInt16, hU0]
    have hSym0 : lepSampleProb.syms[0]'(by decide) =
        { self := 0, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 } := rfl
    have hSz : (0 : Nat) < lepSampleProb.syms.size := by decide
    have h0Bne : ((0 : UInt32) != 0) = false := rfl
    simp only [nodeOp_symRef_bne, h0Bne, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hSz, ↓reduceDIte, hSym0, symKind_fun_var, symKind_fun_fun]
    cases castDynArgs? (lepSampleProb.sig.funs.get ⟨(0 : UInt32).toNat, by decide⟩).args [] <;> rfl
  cases hEv0 : lepSampleProb.evalNode M 0 VarEnv.empty with
  | mk σ0 v0 =>
    rw [hEv0] at hEv0Tag h0
    dsimp only at hEv0Tag
    subst hEv0Tag
    rw [Prob.evalNode_eq lepSampleProb M 1 VarEnv.empty] at h1
    unfold evalNodeStep at h1
    simp only [hNode1, bind, Option.bind, NodeOp.ofUInt16?_toUInt16, hU0] at h1
    have h01 : (0 : Nat) < 1 := by decide
    simp only [h01, ↓reduceDIte, hEv0] at h1
    unfold evalPureOp? evalTheoryOp? at h1
    simp only [castDynList?, castDynVal?, ↓reduceDIte, Ops.Core.smtNot] at h1
    dsimp only [Option.getD, dynHolds] at h0 h1
    exact False.elim (h1 h0)

/-- Also directly exercise `Outer.unsat_of_lemmas` on a globally valid lemma (`true`). -/
private def lepValidLemmaProb : Prob :=
  let sorts := #[{ self := 0, kind := .bool, a := 0, b := 0 }]
  let nodes :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16, ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ]
  mkProb sorts #[] nodes #[] #[] #[1] #[0]

private theorem check_lepValidLemma :
    check lepValidLemmaProb (mkCert #[mkStep .assume 1 #[] #[0]] 0) = true := by
  have hwfC : (mkCert #[mkStep .assume 1 #[] #[0]] 0).wellFramedB = true := by decide
  have hwfP : lepValidLemmaProb.wellFramedB = true := by decide
  unfold check checkWith validateDagTables validateProbTables?
  simp only [hwfC, hwfP, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  simp [lepValidLemmaProb, mkProb, mkCert, mkStep, StepRec.frameValidB,
    resolveSortTable?, resolveSortRec?, resolveSymTable?,
    validateNodeTable?, validateNodeRec?, checkOpTypingB_boolTrue, checkOpTypingB_boolFalse,
    allBoolNodeIdsB,
    replayWith, replayStepsLoop, replayStep, resolveRefPrems?,
    RefState.init, RefState.pushFact, ValidatedDag.isFalseNode, ValidatedDag.nodeRec?,
    NodeOp.ofUInt16?_toUInt16, StepOp.ofUInt16?_toUInt16, stepOp_assume_ne0,
    isNonOpNodeTag, isBinderNodeOp, arityCode_inline0_beq]

private theorem lepValidLemma_asserts_unsat :
    Prob.AssertsUnsat lepValidLemmaProb := by
  apply unsat_of_lemmas lepValidLemmaProb
  · exact (refCheck_sound check_lepValidLemma).2
  · intro M tid hmem
    have ht0 : tid = 0 := by simpa [lepValidLemmaProb, mkProb] using hmem
    subst ht0
    refine ⟨by decide, ?_⟩
    unfold Prob.evalTerm
    change dynHolds (lepValidLemmaProb.evalNode M 0 VarEnv.empty)
    rw [Prob.evalNode_eq lepValidLemmaProb M 0 VarEnv.empty]
    unfold evalNodeStep
    have hNode0 : lepValidLemmaProb.nodes[0]? =
        some { a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16, ar := .inline0, sortId := 0 } :=
      rfl
    simp only [hNode0, bind, Option.bind, NodeOp.ofUInt16?_toUInt16]
    unfold evalPureOp? evalTheoryOp?
    dsimp only [Option.getD, dynHolds]

/-! ## 3. Live Real `smtlib-cpc-0.1.0` Corpus Pass-1 & Control-Scope Validation (`#eval`) -/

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
    throw (IO.userError s!"RefProofTest FAILED: {msg}")

private meta def runRealCorpusValidation : IO Unit := do
  let cpcDir : System.FilePath := s!"{corpusRoot}/Cpc"
  let exDir  : System.FilePath := s!"{corpusRoot}/examples"

  -- Part A: Canonical Pass-1 `Ref.validateProb` & `Ref.validateDagTables` on all 174 `.smt2` files
  let rawSmt2 ← collectExtFiles cpcDir "smt2"
  let smt2Files := rawSmt2.qsort (fun a b => a.toString < b.toString)
  assertIo (smt2Files.size == 174)
    s!"expected 174 .smt2 files under Cpc/, found {smt2Files.size}"
  let emptyCert : Cert :=
    { header := { magic := certMagic, version := formatVersion,
                  nSortsX := 0, nSymsX := 0, nNodesX := 0, nPoolX := 0, nLitX := 0,
                  nSteps := 0, stepWords := 0, maxDepth := 0, scratchBytes := 0, auxBytes := 0 },
      sortsX := #[], symsX := #[], nodesX := #[], poolX := #[], litsX := #[],
      steps := #[], aux := [] }
  for smtPath in smt2Files do
    let raw ← IO.FS.readBinFile smtPath
    let bs ←
      match encodeProbFromSmt2Bytes raw with
      | .ok b => pure b
      | .error e => throw (IO.userError s!"encodeProb failed on {smtPath}: {e}")
    let p ←
      match decodeProbBytes bs with
      | some p => pure p
      | none => throw (IO.userError s!"decodeProbBytes failed on {smtPath}")
    assertIo (validateProb p).isSome s!"Ref.validateProb failed on {smtPath}"
    assertIo (validateDagTables p emptyCert).isSome
      s!"Ref.validateDagTables failed on {smtPath}"

  -- Part B: Stage-1 `CPC1` Pass-1 & control-scope validation on all 352/352 corpus `.cpc` proofs
  -- (`controlOnlyHoles` AND `phase1Holes`) + all 9/9 `examples/*.cpc` proofs!
  let rawCpc ← collectExtFiles cpcDir "cpc"
  let cpcFiles := rawCpc.qsort (fun a b => a.toString < b.toString)
  assertIo (cpcFiles.size == 352)
    s!"expected 352 .cpc files under Cpc/, found {cpcFiles.size}"
  let mut maxSeenDepth : Nat := 0
  let mut totalControlSteps : Nat := 0
  for cpcPath in cpcFiles do
    let raw ← IO.FS.readBinFile cpcPath
    -- B1: `.controlOnlyHoles` (Phase 0.7 pure control + LEMMA-hole mode!)
    let compCtrl ←
      match LeanQbe.T.Examples.Cpc.Stage1.compileCpcBytes raw .controlOnlyHoles with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"Stage1 controlOnlyHoles failed on {cpcPath}: {e}")
    let sumCtrl ←
      match validateStructuralBytes compCtrl.in0 compCtrl.cert with
      | some s => pure s
      | none => throw (IO.userError s!"validateStructuralBytes (ctrl) failed on {cpcPath}")
    -- Confirm EVERY step in `.controlOnlyHoles` is strictly a control opcode (`1..4`)
    let decCtrl ←
      match decodeCertBytes compCtrl.cert with
      | some c => pure c
      | none => throw (IO.userError s!"decodeCertBytes failed on {cpcPath}")
    let allCtrl := decCtrl.steps.all fun st =>
      st.header.opc == StepOp.assume.toUInt16 ||
      st.header.opc == StepOp.lemma.toUInt16 ||
      st.header.opc == StepOp.push.toUInt16 ||
      st.header.opc == StepOp.pop.toUInt16
    assertIo allCtrl s!"non-control opcode found in controlOnlyHoles bundle {cpcPath}"
    totalControlSteps := totalControlSteps + sumCtrl.nSteps
    if sumCtrl.maxDepth > maxSeenDepth then maxSeenDepth := sumCtrl.maxDepth
    -- B2: `.phase1Holes`
    let compP1 ←
      match LeanQbe.T.Examples.Cpc.Stage1.compileCpcBytes raw .phase1Holes with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"Stage1 phase1Holes failed on {cpcPath}: {e}")
    assertIo (validateStructuralBytes compP1.in0 compP1.cert).isSome
      s!"validateStructuralBytes (phase1Holes) failed on {cpcPath}"
    if compP1.nLemmas == 0 then
      if let some p1 := decodeProbBytes compP1.prob then
        if let some c1 := decodeCertBytes compP1.cert then
          if p1.nodes.all (fun nr => (NodeOp.ofUInt16? nr.op).isSome) &&
              c1.nodesX.all (fun nr => (NodeOp.ofUInt16? nr.op).isSome) then
            assertIo (decodeProbWfBytes compP1.prob).isSome
              s!"canonical decodeProbWfBytes failed on hole-free Stage1 bundle {cpcPath}"
            assertIo (validateDagTables p1 c1).isSome
              s!"canonical Ref.validateDagTables failed on hole-free Stage1 bundle {cpcPath}"

  assertIo (maxSeenDepth ≥ 16)
    s!"expected nested scopes of depth >= 16 across corpus, saw maxDepth={maxSeenDepth}"

  -- Part C: All 9/9 `examples/*.cpc` proofs pass `validateStructuralBytes`
  let rawEx ← collectExtFiles exDir "cpc"
  let exFiles := rawEx.qsort (fun a b => a.toString < b.toString)
  assertIo (exFiles.size == 9)
    s!"expected 9 examples/*.cpc files, found {exFiles.size}"
  for exPath in exFiles do
    let raw ← IO.FS.readBinFile exPath
    let compCtrl ←
      match LeanQbe.T.Examples.Cpc.Stage1.compileCpcBytes raw .controlOnlyHoles with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"Stage1 controlOnlyHoles failed on {exPath}: {e}")
    assertIo (validateStructuralBytes compCtrl.in0 compCtrl.cert).isSome
      s!"validateStructuralBytes failed on {exPath}"

  IO.println (s!"RefProofTest OK: {smt2Files.size}/174 .smt2 canonical Ref.validateProb+Dag; " ++
    s!"{cpcFiles.size}/352 corpus .cpc + {exFiles.size}/9 examples Stage-1 CPC1 pass-1 & " ++
    s!"control-scope validated ({totalControlSteps} control steps, maxDepth={maxSeenDepth})!")

#eval show IO Unit from runRealCorpusValidation

/-! ## 4. Strict `#assert_std3` Kernel Axiom & Purity Guards (`<= std3`, `0` unsafe, `0` sorry) -/

#assert_std3 LeanQbe.T.Examples.Cpc.Rules.dagTablesWf_probWf
#assert_std3 LeanQbe.T.Examples.Cpc.Rules.dagSig_funs_take
#assert_std3 LeanQbe.T.Examples.Cpc.Rules.dagEvalNode_sort
#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbe.T.Examples.Cpc.Rules.dagEvalNode_prob_eq,
  ``LeanQbe.T.Examples.Cpc.Rules.dagHolds_false_elim,
  ``LeanQbe.T.Examples.Cpc.Rules.dagHolds_implies_of,
  ``LeanQbe.T.Examples.Cpc.Rules.stepOk_preserves_inv,
  ``LeanQbe.T.Examples.Cpc.Rules.stepsOk_preserves_inv,
  ``LeanQbe.T.Examples.Cpc.Rules.ProofOk_probWf, ``LeanQbe.T.Examples.Cpc.Rules.ProofOk_unsat,
  ``LeanQbe.T.Examples.Cpc.Rules.ProofOk_control_unsat,
  ``LeanQbe.T.Examples.Cpc.Outer.unsat_of_lemmas,
  ``LeanQbe.T.Examples.Cpc.Outer.unsat_of_implied_lemmas,
  ``LeanQbe.T.Examples.Cpc.Outer.unsat_iff_assertsUnsat_of_lemmas_empty,
  ``LeanQbe.T.Examples.Cpc.Outer.unsat_of_lemmas_each,
  ``LeanQbe.T.Examples.Cpc.Outer.unsat_of_lemma_chain,
  ``LeanQbe.T.Examples.Cpc.Outer.proofOk_assertsUnsat_of_lemmas,
  ``LeanQbe.T.Examples.Cpc.Outer.proofOk_assertsUnsat_of_lemma_chain,
  ``LeanQbe.T.Examples.Cpc.Rules.validateProb_wf,
  ``LeanQbe.T.Examples.Cpc.Rules.validateDagTables_sound,
  ``LeanQbe.T.Examples.Cpc.Rules.validateBytes_sound,
  ``LeanQbe.T.Examples.Cpc.Rules.unwindLiveFacts_spec,
  ``LeanQbe.T.Examples.Cpc.Rules.replayStep_sound,
  ``LeanQbe.T.Examples.Cpc.Rules.replayStepsLoop_sound,
  ``LeanQbe.T.Examples.Cpc.Rules.replayWith_proofOk,
  ``LeanQbe.T.Examples.Cpc.Rules.refCheckWith_proofOk,
  ``LeanQbe.T.Examples.Cpc.Rules.refCheckWith_unsat,
  ``LeanQbe.T.Examples.Cpc.Rules.refCheck_proofOk,
  ``LeanQbe.T.Examples.Cpc.Rules.refCheck_sound,
  ``LeanQbe.T.Examples.Cpc.Rules.refCheckBytesWith_sound,
  ``LeanQbe.T.Examples.Cpc.Rules.refCheckBytes_sound,
  ``LeanQbe.T.Examples.Cpc.Rules.refCheckByteArrays_sound, ``baseBoolProb_nested_wf_unsat,
  ``baseBoolProb_bytes_unsat, ``lepSample_asserts_unsat_via_chain,
  ``lepValidLemma_asserts_unsat]

end LeanQbeTest.T.Cpc.RefProofTest
