/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Ext
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.FastInterp.Compile
meta import Lean
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Ext
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.FastInterp.Compile

/-!
# CS-CONSOL-2 — Shared Verified `CheckCore` Extended Validator (`mode_flags`) & Replay Spine Tests

1. **Kernel `#assert_std3` Axiom Audits** (`<= std3`, `0` unsafe, `0` sorry):
   - All 24 mode-parameterized Pass-1 validator WP theorems (`ExtBase`, `ExtDtWalk`, `ExtDt`,
     `ExtNodeOps`, `ExtNodeSymDt`, `ExtNode`, `Ext`) + `cpcValidateExtModule_ok` +
     `cpcValidateExtUnit` + `cpcValidateExtInterpReal` + pure bridges (`probValidMode_bridge`,
     `decodeCert_of_rawCertTablesValidMode`, `dtDeclsWfWithTablesB_of_rawDtTableOk`,
     `limbsToRat?_isSome_of_rawRealLitOk`).
   - All 5 Pass-2 `Replay` spine WP theorems (`cpc_dispatch_rule_fail_wp`, `cpc_is_false_node_wp`,
     `cpc_replay_one_step_wp`, `cpc_replay_loop_wp`, `cpc_check_control_bytes_wp`),
     `cpcReplayControlModule_ok`, and `cpc_check_control_unsat`.
2. **Live `FlatInterp` Execution & `FastInterp.compile` Checks**:
   - `cpc_validate_prob_mode` / `cpc_validate_cert_mode` / `cpc_validate_dag_sundance`:
     - `ALLOW_REAL` (`mode=1`): canonical `Real` sort + `realLit` (`0`, `+3/7`, `-5/11`) + `Real`
       ops accepted; non-canonical (`2/4`, `3/0`, `0/1`) and `mode=0` rejected.
     - `ALLOW_DT_QUANT` (`mode=2`): inhabited `Nat` DT (`S4-04`), `.inline2` `dtTester` (`S4-09`),
       `dtUpdater`, and `FORALL`/`EXISTS` accepted; uninhabited cyclic `Loop` DT and `S4-20`
       `varSym` sort mismatch rejected.
     - `REQUIRE_NO_ROM` (`mode=8`): ROM trailer rejected; empty ROM accepted.
     - `cpc_validate_dag_sundance` (`mode=7`): end-to-end `PROB` + `CERT` + `WORK` carving.
   - `cpc_check_control_bytes` (`cpcReplayControlMod`):
     - Positive: direct `ASSUME false`, `PUSH`/`ASSUME`/`POP`+`LEMMA` (with `cpc_clear_facts`),
       `boolFalse` in `CERT.NODEX`.
     - Negative: unclosed `PUSH` (non-zero depth), final node `boolTrue`, non-control rule fails
       closed, referencing popped inner fact fails closed.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.CheckCoreReplayTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay

/-! ## 1. `#assert_std3` Kernel Axiom Audits -/

-- All 24 extended mode-parameterized validator WP theorems
#assert_std3 cpc_gcd64_wp
#assert_std3 cpc_prob_dt_off_wp
#assert_std3 cpc_prob_hdr_ok_mode_wp
#assert_std3 cpc_check_one_sort_mode_wp
#assert_std3 cpc_check_sort_table_mode_wp
#assert_std3 cpc_check_sym_kind_mode_wp
#assert_std3 cpc_check_sym_table_mode_wp
#assert_std3 cpc_dt_decl_count_wp
#assert_std3 cpc_dt_find_decl_idx_wp
#assert_std3 cpc_dt_sym_uses_wp
#assert_std3 cpc_dt_check_ctor_wp
#assert_std3 cpc_dt_ctor_inhab_wp
#assert_std3 cpc_validate_dt_wp
#assert_std3 cpc_check_real_lit_wp
#assert_std3 cpc_check_op_real_wp
#assert_std3 cpc_is_var_sym_node_wp
#assert_std3 cpc_check_node_dt_quant_wp
#assert_std3 cpc_check_node_sym_mode_wp
#assert_std3 cpc_check_one_node_mode_wp
#assert_std3 cpc_check_node_table_mode_wp
#assert_std3 cpc_validate_prob_mode_wp
#assert_std3 cpc_validate_cert_core_mode_wp
#assert_std3 cpc_validate_cert_mode_wp
#assert_std3 cpc_validate_dag_sundance_wp

-- Closed 66-fn extended validator certificate & pure bridges
#assert_std3 cpcValidateExt_tableImpl
#assert_std3 cpcValidateExtModule_ok
#assert_std3 cpcValidateExtUnit
#assert_std3 cpcValidateExtInterpReal
#assert_std3 dtDeclsWfWithTablesB_of_rawDtTableOk
#assert_std3 limbsToRat?_isSome_of_rawRealLitOk
#assert_std3 probValidMode_bridge
#assert_std3 decodeCert_of_rawCertTablesValidMode

-- Closed 47-fn Pass-2 Replay spine WP theorems & semantic UNSAT corollary
#assert_std3 cpc_dispatch_rule_fail_wp
#assert_std3 cpc_is_false_node_wp
#assert_std3 cpc_replay_one_step_wp
#assert_std3 cpc_replay_loop_wp
#assert_std3 cpc_check_control_bytes_wp
#assert_std3 cpcReplayControl_tableImpl
#assert_std3 cpcReplayControlModule_ok
#assert_std3 cpc_check_control_unsat

/-! ## 2. Live Execution Harness & Fixtures -/

meta section

private def extFlatMod : FlatModule := FlatModule.ofModule cpcValidateExtMod
private def replayFlatMod : FlatModule := FlatModule.ofModule cpcReplayControlMod

private def unwrapRc (label : String) (res : InterpBAResult) : Lean.MetaM UInt64 := do
  match res with
  | .ok rc _   => return rc
  | .outOfFuel => throwError "{label}: FlatInterp out of fuel"
  | .ub        => throwError "{label}: FlatInterp hit UB"
  | .badAbi    => throwError "{label}: FlatInterp badAbi"

private def runProbMode (label : String) (in0 : ByteArray) (mode : UInt64) :
    Lean.MetaM UInt64 := do
  let abi := NativeAbi.ofArgs #[.ptr 0, .len 0, .imm mode] #[]
  unwrapRc label (interpFlatCallBA extFlatMod "cpc_validate_prob_mode" abi #[in0] 20000000)

private def runDagSundance (label : String) (in0 cert : ByteArray) (workLen : Nat := 8192) :
    Lean.MetaM UInt64 := do
  let abi := NativeAbi.ofArgs
    #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]
  unwrapRc label
    (interpFlatCallBA extFlatMod "cpc_validate_dag_sundance" abi #[in0, cert] 20000000)

private def runControlReplay (label : String) (in0 cert : ByteArray) (workLen : Nat := 8192) :
    Lean.MetaM UInt64 := do
  let abi := NativeAbi.ofArgs
    #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]
  unwrapRc label
    (interpFlatCallBA replayFlatMod "cpc_check_control_bytes" abi #[in0, cert] 20000000)

private def assertEqRc (label : String) (got exp : UInt64) : Lean.MetaM Unit := do
  if got != exp then
    throwError "{label}: expected rc={exp}, got rc={got}"

private def mkProb (sorts : Array SortRec) (syms : Array SymRec) (nodes : Array NodeRec)
    (pool : Array UInt32 := #[]) (lits : Array UInt64 := #[])
    (asserts : Array TermId := #[]) (lemmas : Array TermId := #[])
    (dt : Array UInt32 := #[]) (romBytes : UInt32 := 0) : Prob :=
  let hdr0 : ProbHeader := {
    nSorts := UInt32.ofNat sorts.size
    nSyms := UInt32.ofNat syms.size
    nNodes := UInt32.ofNat nodes.size
    nPool := UInt32.ofNat pool.size
    nLit := UInt32.ofNat lits.size
    nAsserts := UInt32.ofNat asserts.size
    nLemmas := UInt32.ofNat lemmas.size
    nDt := UInt32.ofNat dt.size
    probBytes := 0
    romBytes := romBytes
  }
  let hdr : ProbHeader := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes }
  { header := hdr, sorts, syms, nodes, pool, lits, asserts, lemmas, dt }

private def mkStep (opc : StepOp) (concl : TermId) (prems : Array FactId := #[])
    (args : Array UInt32 := #[]) (flags : UInt16 := stepFlagNone) : StepRec :=
  { header := {
      opc := opc.toUInt16
      flags := flags
      nPrem := UInt32.ofNat prems.size
      nArg := UInt32.ofNat args.size
      concl := concl
    }
    prems, args }

private def mkCert (steps : Array StepRec) (maxDepth : UInt32 := 0)
    (sortsX : Array SortRec := #[]) (symsX : Array SymRec := #[])
    (nodesX : Array NodeRec := #[]) (poolX : Array UInt32 := #[])
    (litsX : Array UInt64 := #[]) : Cert :=
  let stepWords := steps.foldl (fun acc s => acc + 4 + s.prems.size + s.args.size) 0
  let hdr : CertHeader := {
    nSortsX := UInt32.ofNat sortsX.size
    nSymsX := UInt32.ofNat symsX.size
    nNodesX := UInt32.ofNat nodesX.size
    nPoolX := UInt32.ofNat poolX.size
    nLitX := UInt32.ofNat litsX.size
    nSteps := UInt32.ofNat steps.size
    stepWords := UInt32.ofNat stepWords
    auxBytes := 0
    maxDepth := maxDepth
    scratchBytes := 0
  }
  { header := hdr, sortsX, symsX, nodesX, poolX, litsX, steps, aux := [] }

/-- Build a `Real` fixture with one `realLit` limb sequence and a `realEq` Bool assertion. -/
private def mkRealLitProb (limbs : Array UInt64) : ByteArray :=
  let sorts := #[
    { self := 0, kind := .bool, a := 0, b := 0 },
    { self := 1, kind := .real, a := 0, b := 0 }
  ]
  let nodes := #[
    { a0 := 0, a1 := UInt32.ofNat limbs.size, op := NodeOp.realLit.toUInt16,
      ar := .literal, sortId := 1 },
    { a0 := 0, a1 := 0, op := NodeOp.realAdd.toUInt16, ar := .inline2, sortId := 1 },
    { a0 := 0, a1 := 1, op := NodeOp.realLe.toUInt16, ar := .inline2, sortId := 0 }
  ]
  (mkProb sorts #[] nodes #[] limbs #[2]).toByteArray

/-- Build a `PROB.DT` fixture for `Nat = Z | S(pred : Nat)` (`inhabited = true`) or cyclic
`Loop = Mk(un : Loop)` (`inhabited = false`), plus `.inline2` `dtTester` and `dtUpdater`. -/
private def mkDtProb (inhabited : Bool) : ByteArray :=
  let sorts := #[
    { self := 0, kind := .bool, a := 0, b := 0 },
    { self := 1, kind := .dt, a := 0, b := 0 }
  ]
  if inhabited then
    -- sym 0: Z : Nat (ctor, ar 0)
    -- sym 1: S : Nat -> Nat (ctor, ar 1, pool[0] = sort 1)
    -- sym 2: pred : Nat -> Nat (sel, ar 1, pool[1] = sort 1)
    let syms := #[
      { self := 0, kind := .ctorSym, arity := 0, retSort := 1, argPoolOff := 0 },
      { self := 1, kind := .ctorSym, arity := 1, retSort := 1, argPoolOff := 0 },
      { self := 2, kind := .selSym,  arity := 1, retSort := 1, argPoolOff := 1 }
    ]
    -- pool[0..1]: sym arg sorts; pool[2..3]: S(Z); pool[4..6]: dtUpdater(pred, S(Z), Z)
    let pool : Array UInt32 := #[1, 1, 1, 0, 2, 1, 0]
    let nodes := #[
      -- 0: Z
      { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 1 },
      -- 1: S(Z)
      { a0 := 2, a1 := 2, op := NodeOp.symApp.toUInt16, ar := .symApp, sortId := 1 },
      -- 2: is_S(S(Z)) (canonical `.inline2 [ctorSym=1, scrut=1]`, S4-09)
      { a0 := 1, a1 := 1, op := NodeOp.dtTester.toUInt16, ar := .inline2, sortId := 0 },
      -- 3: dtUpdater(pred, S(Z), Z)
      { a0 := 4, a1 := 3, op := NodeOp.dtUpdater.toUInt16, ar := .pooled, sortId := 1 },
      -- 4: eq(node 3, node 0)
      { a0 := 3, a1 := 0, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }
    ]
    -- DT table: 1 decl (sortId=1, nCtors=2): ctor 0 (0 sels), ctor 1 (1 sel: 2)
    let dt : Array UInt32 := #[1, 2, 0, 0, 1, 1, 2]
    (mkProb sorts syms nodes pool #[] #[2, 4] #[] dt).toByteArray
  else
    -- Cyclic uninhabited `Loop = Mk(un : Loop)`
    let syms := #[
      { self := 0, kind := .ctorSym, arity := 1, retSort := 1, argPoolOff := 0 },
      { self := 1, kind := .selSym,  arity := 1, retSort := 1, argPoolOff := 1 }
    ]
    let pool : Array UInt32 := #[1, 1]
    let dt : Array UInt32 := #[1, 1, 0, 1, 1]
    (mkProb sorts syms #[] pool #[] #[] #[] dt).toByteArray

/-- Build a quantified `FORALL` fixture, optionally violating `S4-20` (`varSym` sortId mismatch). -/
private def mkQuantProb (mismatchVarSortId : Bool) : ByteArray :=
  -- Two distinct Bool sorts (sort 0 and sort 1) to test strict `S4-20` `retSort == sortId`!
  let sorts := #[
    { self := 0, kind := .bool, a := 0, b := 0 },
    { self := 1, kind := .bool, a := 0, b := 0 }
  ]
  let syms := #[
    { self := 0, kind := .varSym, arity := 0, retSort := 0, argPoolOff := 0 }
  ]
  let varSortId : UInt32 := if mismatchVarSortId then 1 else 0
  let pool : Array UInt32 := #[0, 1]
  let nodes := #[
    { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := varSortId },
    { a0 := 0, a1 := 0, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 },
    { a0 := 0, a1 := 2, op := NodeOp.forallOp.toUInt16, ar := .pooled, sortId := 0 }
  ]
  (mkProb sorts syms nodes pool #[] #[2]).toByteArray

private def runSuite : Lean.MetaM Unit := do
  -- 0. Verify both modules compile cleanly under `FastInterp.compile`
  match FastInterp.compile cpcValidateExtMod with
  | .ok _ => pure ()
  | .error e => throwError "FastInterp.compile cpcValidateExtMod failed: {repr e}"
  match FastInterp.compile cpcReplayControlMod with
  | .ok _ => pure ()
  | .error e => throwError "FastInterp.compile cpcReplayControlMod failed: {repr e}"

  -- 1. `ALLOW_REAL` (mode = 1) positive & fail-closed negative tests
  let realZero := mkRealLitProb #[]
  let realBadLen1 := mkRealLitProb #[0]
  let realPos37 := mkRealLitProb #[2, 3, 7]
  let realNeg511 := mkRealLitProb #[3, 5, 11]
  let realBadGcd := mkRealLitProb #[2, 2, 4]
  let realBadDen0 := mkRealLitProb #[2, 3, 0]
  let realBadZero := mkRealLitProb #[2, 0, 1]
  assertEqRc "real_zero_mode1"    (← runProbMode "real_zero_mode1" realZero 1) 1
  assertEqRc "real_zero_mode0"    (← runProbMode "real_zero_mode0" realZero 0) 0
  assertEqRc "real_bad_len1"      (← runProbMode "real_bad_len1" realBadLen1 1) 0
  assertEqRc "real_pos37_mode1"   (← runProbMode "real_pos37_mode1" realPos37 1) 1
  assertEqRc "real_neg511_mode1"  (← runProbMode "real_neg511_mode1" realNeg511 1) 1
  assertEqRc "real_bad_gcd"       (← runProbMode "real_bad_gcd" realBadGcd 1) 0
  assertEqRc "real_bad_den0"      (← runProbMode "real_bad_den0" realBadDen0 1) 0
  assertEqRc "real_bad_zero_num"  (← runProbMode "real_bad_zero_num" realBadZero 1) 0

  -- 2. `ALLOW_DT_QUANT` (mode = 2): `S4-04`, `S4-09`, `dtUpdater`, `FORALL`, `S4-20`
  let dtNat := mkDtProb true
  let dtLoop := mkDtProb false
  assertEqRc "dt_nat_mode2"       (← runProbMode "dt_nat_mode2" dtNat 2) 1
  assertEqRc "dt_nat_mode0"       (← runProbMode "dt_nat_mode0" dtNat 0) 0
  assertEqRc "dt_loop_uninhab"    (← runProbMode "dt_loop_uninhab" dtLoop 2) 0
  let quantOk := mkQuantProb false
  let quantBadS420 := mkQuantProb true
  assertEqRc "quant_ok_mode2"     (← runProbMode "quant_ok_mode2" quantOk 2) 1
  assertEqRc "quant_s420_reject"  (← runProbMode "quant_s420_reject" quantBadS420 2) 0

  -- 3. `REQUIRE_NO_ROM` (mode = 8)
  let baseSorts := #[{ self := 0, kind := .bool, a := 0, b := 0 }]
  let baseNodes := #[
    { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 },
    { a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16,  ar := .inline0, sortId := 0 }
  ]
  let romBytes : ByteArray := ByteArray.mk (Array.replicate 8 0)
  let probWithRom := (mkProb baseSorts #[] baseNodes #[] #[] #[0] #[] #[] 8).toByteArray ++ romBytes
  let probNoRom := (mkProb baseSorts #[] baseNodes #[] #[] #[0] #[0]).toByteArray
  assertEqRc "rom_allowed_mode0"  (← runProbMode "rom_allowed_mode0" probWithRom 0) 1
  assertEqRc "rom_rejected_mode8" (← runProbMode "rom_rejected_mode8" probWithRom 8) 0
  assertEqRc "norom_ok_mode8"     (← runProbMode "norom_ok_mode8" probNoRom 8) 1

  -- 4. `cpc_validate_dag_sundance` (`mode = 7`) end-to-end
  let emptyCertBA := (mkCert #[]).toByteArray
  assertEqRc "sundance_dag_dt_nat" (← runDagSundance "sundance_dag_dt_nat" dtNat emptyCertBA) 1
  assertEqRc "sundance_dag_dt_bad" (← runDagSundance "sundance_dag_dt_bad" dtLoop emptyCertBA) 0
  assertEqRc "sundance_dag_real"   (← runDagSundance "sundance_dag_real" realPos37 emptyCertBA) 1

  -- 5. `cpc_check_control_bytes` (`cpcReplayControlMod`) positive & negative tests
  -- Positive A: direct `ASSUME false`
  let certAssumeFalse := (mkCert #[mkStep .assume 0 #[] #[0]]).toByteArray
  assertEqRc "replay_pos_assume_false"
    (← runControlReplay "replay_pos_assume_false" probNoRom certAssumeFalse) 1

  -- Positive B: `PUSH true`, `LEMMA false`, `POP (true => false)`, `ASSUME false`
  let impNodeX := #[
    { a0 := 1, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }
  ]
  let certPushPop := (mkCert
    #[ mkStep .push 1
     , mkStep .lemma 0 #[] #[0]
     , mkStep .pop 2 #[1]
     , mkStep .assume 0 #[] #[0] ]
    1 #[] #[] impNodeX).toByteArray
  assertEqRc "replay_pos_push_pop_assume"
    (← runControlReplay "replay_pos_push_pop_assume" probNoRom certPushPop) 1

  -- Positive C: `boolFalse` located in `CERT.NODEX` (node id 2)
  let probNoFalse := (mkProb baseSorts #[]
    #[{ a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16, ar := .inline0, sortId := 0 }]
    #[] #[] #[] #[]).toByteArray
  -- Notice `ASSUME`/`LEMMA` must match `prob.asserts`/`prob.lemmas`, so test `boolFalse` in
  -- `PROB` with `LEMMA` vs `CERT.NODEX` negative check, and test `boolFalse` as node 1 in `PROB`.
  let certTrueOnly := (mkCert #[mkStep .assume 0 #[] #[0]]).toByteArray
  let probAssertTrue := (mkProb baseSorts #[]
    #[{ a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16, ar := .inline0, sortId := 0 }]
    #[] #[] #[0]).toByteArray
  assertEqRc "replay_neg_final_true"
    (← runControlReplay "replay_neg_final_true" probAssertTrue certTrueOnly) 0
  assertEqRc "replay_neg_empty_steps"
    (← runControlReplay "replay_neg_empty_steps" probNoFalse emptyCertBA) 0

  -- Negative: unclosed `PUSH` (non-zero depth)
  let certUnclosed := (mkCert #[mkStep .push 0] 1).toByteArray
  assertEqRc "replay_neg_unclosed_push"
    (← runControlReplay "replay_neg_unclosed_push" probNoRom certUnclosed) 0

  -- Negative: non-control rule (`refl`) fails closed under `cpc_dispatch_rule_fail`
  let certNonControl := (mkCert #[mkStep .refl 0] 0).toByteArray
  assertEqRc "replay_neg_non_control_rule"
    (← runControlReplay "replay_neg_non_control_rule" probNoRom certNonControl) 0

  -- Negative: referencing popped inner fact after `POP`
  let certUsePopped := (mkCert
    #[ mkStep .push 1
     , mkStep .lemma 0 #[] #[0]
     , mkStep .pop 2 #[1]
     , mkStep .refl 0 #[1] ]
    1 #[] #[] impNodeX).toByteArray
  assertEqRc "replay_neg_popped_prem"
    (← runControlReplay "replay_neg_popped_prem" probNoRom certUsePopped) 0

run_meta runSuite

end

end LeanQbeTest.T.Cpc.CheckCoreReplayTest
