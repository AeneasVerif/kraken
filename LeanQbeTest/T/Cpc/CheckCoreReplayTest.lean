/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Ext
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.FastInterp.Compile
meta import Lean
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Ext
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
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
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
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
#assert_std3 certTablesValidMode_bridge
#assert_std3 rawDagCtx_of_rawCertTablesValidMode
#assert_std3 checkOpTypingB_of_rawOpCore_ext
#assert_std3 checkOpTypingB_of_rawOpArrayOk

-- Closed 47-fn Pass-2 Replay spine WP theorems & semantic UNSAT corollary
#assert_std3 cpc_dispatch_rule_fail_wp
#assert_std3 cpc_is_false_node_wp
#assert_std3 cpc_replay_one_step_wp
#assert_std3 cpc_replay_loop_wp
#assert_std3 cpc_check_control_bytes_wp
#assert_std3 cpcReplayControl_tableImpl
#assert_std3 cpcReplayControlModule_ok
#assert_std3 cpc_check_control_unsat

-- CS-CONSOL-3 / SUN-CC-3: Closed 384-fn `checkCoreExtMod` (`210` linked sub-checkers + `174`
-- CheckCore fns) WP theorems, `ModuleOk`, `QbeUnit`, `InterpRealization`, & `Unsat` / `UnsatDt`
#assert_std3 sharedSubCheckers_ok
#assert_std3 cpc_check_tseitin_wp
#assert_std3 cpc_check_dt_quant_wp
#assert_std3 cpc_check_sub_cc_wp
#assert_std3 cpc_lin_scale_const_wp
#assert_std3 cpc_lin_const_den_wp
#assert_std3 cpc_lin_expr_lcm_wp
#assert_std3 cpc_match_lfk_atom_wp
#assert_std3 cpc_check_sub_lfk_wp
#assert_std3 cpc_check_sub_lia_bb_wp
#assert_std3 cpc_check_sub_bvp_wp
#assert_std3 cpc_check_sub_lrat_wp
#assert_std3 cpc_check_sub_ac_wp
#assert_std3 cpc_check_sub_crp_wp
#assert_std3 cpc_check_sub_lia_cutsat_wp
#assert_std3 cpc_bv_lower_verify_wp
#assert_std3 cpc_check_sub_art_wp
#assert_std3 cpcSubArt_tableImpl
#assert_std3 subBundle_rawSubArt_sound
#assert_std3 cpc_check_sub_dispatch_wp
#assert_std3 cpc_dispatch_rule_wp
#assert_std3 cpc_arr_or_has_lit_wp
#assert_std3 cpc_arr_justify_eq_wp
#assert_std3 cpc_arr_eq_or_just_wp
#assert_std3 cpc_arr_find_pos_eq_wp
#assert_std3 cpc_arr_verify_row1_dir_wp
#assert_std3 cpc_arr_check_row1_wp
#assert_std3 cpc_arr_match_row2_dir_wp
#assert_std3 cpc_arr_try_row2_lit_wp
#assert_std3 cpc_arr_find_row2_cand_wp
#assert_std3 cpc_arr_verify_row2_wp
#assert_std3 cpc_arr_try_ext_lit_wp
#assert_std3 cpc_arr_find_ext_cand_wp
#assert_std3 cpc_arr_verify_ext_wp
#assert_std3 cpc_check_array_wp
#assert_std3 cpcRulesArray_tableImpl
#assert_std3 subBundle_rawArray_sound
#assert_std3 rawArrayStepOk_sound
#assert_std3 rawArrayStepOk_soundDt
#assert_std3 cpc_replay_one_step_ext_wp
#assert_std3 cpc_replay_loop_ext_wp
#assert_std3 cpc_check_phase1_core_bytes_wp
#assert_std3 cpc_check_sundance_core_bytes_wp
#assert_std3 checkCoreExtModule_ok
#assert_std3 checkCoreExtUnit
#assert_std3 checkCoreExtInterpReal
#assert_std3 rawTseitinStepOk_sound
#assert_std3 rawTseitinStepOk_soundDt
#assert_std3 rawDtQuantStepOk_soundDt
#assert_std3 rawSubDispatchStepOk_sound
#assert_std3 rawSubDispatchStepOk_soundDt
#assert_std3 rawPhase1CoreRuleOk_sound
#assert_std3 rawCheckCoreRuleOk_soundDt
#assert_std3 unsat_of_rawProofOk_phase1
#assert_std3 unsatDt_of_rawProofOkExt
#assert_std3 cpc_check_phase1_core_bytes_unsat
#assert_std3 cpc_check_sundance_core_bytes_unsatDt

/-! ## 2. Live Execution Harness & Fixtures -/

meta section

private def extFlatMod : FlatModule := FlatModule.ofModule cpcValidateExtMod
private def replayFlatMod : FlatModule := FlatModule.ofModule cpcReplayControlMod
private def coreExtFlatMod : FlatModule := FlatModule.ofModule checkCoreExtMod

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

private def runPhase1Core (label : String) (in0 cert : ByteArray) (workLen : Nat := 65536) :
    Lean.MetaM UInt64 := do
  let abi := NativeAbi.ofArgs
    #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]
  unwrapRc label
    (interpFlatCallBA coreExtFlatMod "cpc_check_phase1_core_bytes" abi #[in0, cert] 40000000)

private def runSundanceCore (label : String) (in0 cert : ByteArray) (workLen : Nat := 65536) :
    Lean.MetaM UInt64 := do
  let abi := NativeAbi.ofArgs
    #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]
  unwrapRc label
    (interpFlatCallBA coreExtFlatMod "cpc_check_sundance_core_bytes" abi #[in0, cert] 40000000)

private def pushU32sLE (ws : Array UInt32) : List UInt8 :=
  ws.toList.flatMap u32ToBytesLE

private def pushU64sLE (ws : Array UInt64) : List UInt8 :=
  ws.toList.flatMap u64ToBytesLE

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
    (litsX : Array UInt64 := #[]) (aux : List UInt8 := []) : Cert :=
  let stepWords := steps.foldl (fun acc s => acc + 4 + s.prems.size + s.args.size) 0
  let hdr : CertHeader := {
    nSortsX := UInt32.ofNat sortsX.size
    nSymsX := UInt32.ofNat symsX.size
    nNodesX := UInt32.ofNat nodesX.size
    nPoolX := UInt32.ofNat poolX.size
    nLitX := UInt32.ofNat litsX.size
    nSteps := UInt32.ofNat steps.size
    stepWords := UInt32.ofNat stepWords
    auxBytes := UInt32.ofNat aux.length
    maxDepth := maxDepth
    scratchBytes := 0
  }
  { header := hdr, sortsX, symsX, nodesX, poolX, litsX, steps, aux }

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

/-- Colliding array sorts: sort 2 = `(Array Int Bool)`, sort 3 = `(Array Int Int)` (both pack to
`(4 << 32) | 1`), sort 4 = `(Array (Array Int Bool) (Array Int Int))`,
sort 5 = `(Array Int (Array Int Int))`. -/
private def arrCollSorts : Array SortRec := #[
  { self := 0, kind := .bool,  a := 0, b := 0 },
  { self := 1, kind := .int,   a := 0, b := 0 },
  { self := 2, kind := .array, a := 1, b := 0 },
  { self := 3, kind := .array, a := 1, b := 1 },
  { self := 4, kind := .array, a := 2, b := 3 },
  { self := 5, kind := .array, a := 1, b := 3 }
]

private def runArraySuite : Lean.MetaM Unit := do
  -- Positive Theory of Arrays fixture exercising `CPC_SORT_ARRAY`, `ARRAY_SELECT` (0x0080),
  -- `ARRAY_STORE` (0x0081), `ARRAY_CONST` (0x0082), `ARRAY_DEQ_DIFF` (0x0094), and polymorphic
  -- `ITE`, `PURIFY`, `EQ`, `DISTINCT`, `SYM_REF`, `SYM_APP`.
  let posSyms : Array SymRec := #[
    { self := 0, kind := .funSym, arity := 0, retSort := 2, argPoolOff := 0 },
    { self := 1, kind := .funSym, arity := 0, retSort := 3, argPoolOff := 0 },
    { self := 2, kind := .funSym, arity := 1, retSort := 0, argPoolOff := 0 },
    { self := 3, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 }
  ]
  -- pool[0]: sym 2 dom=2; pool[1..3]: store(1, 3, 3); pool[4..6]: ite(2, 0, 5); pool[7..8]: f(0)
  let posPool : Array UInt32 := #[2,  1, 3, 3,  2, 0, 5,  2, 0]
  let posNodes : Array NodeRec := #[
    { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,       ar := .symRef,  sortId := 2 },
    { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16,       ar := .symRef,  sortId := 3 },
    { a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16,     ar := .inline0, sortId := 0 },
    { a0 := 3, a1 := 0, op := NodeOp.symRef.toUInt16,       ar := .symRef,  sortId := 1 },
    { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16,    ar := .inline0, sortId := 0 },
    { a0 := 2, a1 := 0, op := NodeOp.arrayConst.toUInt16,   ar := .inline1, sortId := 2 },
    { a0 := 0, a1 := 3, op := NodeOp.arraySelect.toUInt16,  ar := .inline2, sortId := 0 },
    { a0 := 1, a1 := 3, op := NodeOp.arrayStore.toUInt16,   ar := .pooled,  sortId := 3 },
    { a0 := 1, a1 := 7, op := NodeOp.arrayDeqDiff.toUInt16, ar := .inline2, sortId := 1 },
    { a0 := 4, a1 := 3, op := NodeOp.ite.toUInt16,          ar := .pooled,  sortId := 2 },
    { a0 := 9, a1 := 0, op := NodeOp.purify.toUInt16,       ar := .inline1, sortId := 2 },
    { a0 := 0, a1 := 10, op := NodeOp.eq.toUInt16,          ar := .inline2, sortId := 0 },
    { a0 := 1, a1 := 7, op := NodeOp.distinct.toUInt16,     ar := .inline2, sortId := 0 },
    { a0 := 7, a1 := 2, op := NodeOp.symApp.toUInt16,       ar := .symApp,  sortId := 0 }
  ]
  let arrPosProb :=
    (mkProb arrCollSorts posSyms posNodes posPool #[] #[4, 6, 11, 12, 13]).toByteArray
  let emptyCertBA := (mkCert #[]).toByteArray
  assertEqRc "arr_pos_mode4"     (← runProbMode "arr_pos_mode4" arrPosProb 4) 1
  assertEqRc "arr_pos_mode7"     (← runProbMode "arr_pos_mode7" arrPosProb 7) 1
  assertEqRc "arr_reject_mode3"  (← runProbMode "arr_reject_mode3" arrPosProb 3) 0
  assertEqRc "arr_reject_mode0"  (← runProbMode "arr_reject_mode0" arrPosProb 0) 0
  assertEqRc "arr_pos_dag_sun"   (← runDagSundance "arr_pos_dag_sun" arrPosProb emptyCertBA) 1
  let certAssume4 := (mkCert #[mkStep .assume 4 #[] #[0]]).toByteArray
  assertEqRc "arr_pos_core_sun"  (← runSundanceCore "arr_pos_core_sun" arrPosProb certAssume4) 1
  assertEqRc "arr_rej_core_p1"   (← runPhase1Core "arr_rej_core_p1" arrPosProb certAssume4) 0

  -- Array sorts & ops in `CERT.SORTX` / `CERT.NODEX`
  let certArrX := (mkCert #[mkStep .assume 4 #[] #[0]] 0
    #[{ self := 6, kind := .array, a := 0, b := 2 }]
    #[]
    #[{ a0 := 0, a1 := 0, op := NodeOp.arrayConst.toUInt16,
        ar := .inline1, sortId := 6 }]).toByteArray
  assertEqRc "arr_pos_cert_x"    (← runDagSundance "arr_pos_cert_x" arrPosProb certArrX) 1

  -- Negative `cpc_sort_pack` collision suite: `(Array Int Bool)` (2) vs `(Array Int Int)` (3)
  let baseSyms : Array SymRec := #[
    { self := 0, kind := .funSym, arity := 0, retSort := 2, argPoolOff := 0 },
    { self := 1, kind := .funSym, arity := 0, retSort := 3, argPoolOff := 0 },
    { self := 2, kind := .funSym, arity := 1, retSort := 0, argPoolOff := 0 },
    { self := 3, kind := .funSym, arity := 1, retSort := 2, argPoolOff := 1 },
    { self := 4, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 },
    { self := 5, kind := .funSym, arity := 0, retSort := 4, argPoolOff := 0 }
  ]
  -- Nodes 0..4 shared across collision fixtures:
  -- 0: a_ib (sort 2), 1: a_ii (sort 3), 2: true (sort 0), 3: i0 (sort 1), 4: a_nest (sort 4)
  let base5 : Array NodeRec := #[
    { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,   ar := .symRef,  sortId := 2 },
    { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16,   ar := .symRef,  sortId := 3 },
    { a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16, ar := .inline0, sortId := 0 },
    { a0 := 4, a1 := 0, op := NodeOp.symRef.toUInt16,   ar := .symRef,  sortId := 1 },
    { a0 := 5, a1 := 0, op := NodeOp.symRef.toUInt16,   ar := .symRef,  sortId := 4 }
  ]
  let mkCollProb (extraNodes : Array NodeRec) (extraPool : Array UInt32 := #[]) : ByteArray :=
    (mkProb arrCollSorts baseSyms (base5 ++ extraNodes) (#[2, 1] ++ extraPool)).toByteArray

  -- 1. `EQ` collision (`a_ib = a_ii`)
  let pCollEq := mkCollProb
    #[{ a0 := 0, a1 := 1, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }]
  assertEqRc "neg_arr_coll_eq" (← runProbMode "neg_arr_coll_eq" pCollEq 7) 0

  -- 2. `DISTINCT` inline2 & pooled collisions
  let pCollDist2 := mkCollProb
    #[{ a0 := 0, a1 := 1, op := NodeOp.distinct.toUInt16, ar := .inline2, sortId := 0 }]
  let pCollDistP := mkCollProb
    #[{ a0 := 2, a1 := 3, op := NodeOp.distinct.toUInt16, ar := .pooled, sortId := 0 }] #[0, 0, 1]
  assertEqRc "neg_arr_coll_dist2" (← runProbMode "neg_arr_coll_dist2" pCollDist2 7) 0
  assertEqRc "neg_arr_coll_distP" (← runProbMode "neg_arr_coll_distP" pCollDistP 7) 0

  -- 3. `ITE` branch & return sort collisions
  let pCollIteBr := mkCollProb
    #[{ a0 := 2, a1 := 3, op := NodeOp.ite.toUInt16, ar := .pooled, sortId := 2 }] #[2, 0, 1]
  let pCollIteRet := mkCollProb
    #[{ a0 := 2, a1 := 3, op := NodeOp.ite.toUInt16, ar := .pooled, sortId := 2 }] #[2, 1, 1]
  assertEqRc "neg_arr_coll_ite_br"  (← runProbMode "neg_arr_coll_ite_br" pCollIteBr 7) 0
  assertEqRc "neg_arr_coll_ite_ret" (← runProbMode "neg_arr_coll_ite_ret" pCollIteRet 7) 0

  -- 4. `PURIFY` sort collision (`purify(a_ii)` declared as sort 2)
  let pCollPur := mkCollProb
    #[{ a0 := 1, a1 := 0, op := NodeOp.purify.toUInt16, ar := .inline1, sortId := 2 }]
  assertEqRc "neg_arr_coll_purify" (← runProbMode "neg_arr_coll_purify" pCollPur 7) 0

  -- 5. `SYM_REF` sort collision (`sym 0 : sort 2` referenced with `sortId = 3`)
  let pCollSymRef := mkCollProb
    #[{ a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 3 }]
  assertEqRc "neg_arr_coll_sym_ref" (← runProbMode "neg_arr_coll_sym_ref" pCollSymRef 7) 0

  -- 6. `SYM_APP` arg & return sort collisions
  let pCollAppArg := mkCollProb
    #[{ a0 := 2, a1 := 2, op := NodeOp.symApp.toUInt16, ar := .symApp, sortId := 0 }] #[2, 1]
  let pCollAppRet := mkCollProb
    #[{ a0 := 2, a1 := 2, op := NodeOp.symApp.toUInt16, ar := .symApp, sortId := 3 }] #[3, 3]
  assertEqRc "neg_arr_coll_sym_app_arg" (← runProbMode "neg_arr_coll_sym_app_arg" pCollAppArg 7) 0
  assertEqRc "neg_arr_coll_sym_app_ret" (← runProbMode "neg_arr_coll_sym_app_ret" pCollAppRet 7) 0

  -- 7. `ARRAY_SELECT`, `ARRAY_STORE`, `ARRAY_CONST`, `ARRAY_DEQ_DIFF` collisions
  let pCollSelIdx := mkCollProb
    #[{ a0 := 4, a1 := 1, op := NodeOp.arraySelect.toUInt16, ar := .inline2, sortId := 3 }]
  let pCollSelRet := mkCollProb
    #[{ a0 := 4, a1 := 0, op := NodeOp.arraySelect.toUInt16, ar := .inline2, sortId := 2 }]
  let pCollStoSelf := mkCollProb
    #[{ a0 := 2, a1 := 3, op := NodeOp.arrayStore.toUInt16, ar := .pooled, sortId := 3 }] #[0, 3, 2]
  let pCollStoVal := mkCollProb
    #[{ a0 := 2, a1 := 3, op := NodeOp.arrayStore.toUInt16, ar := .pooled, sortId := 4 }] #[4, 0, 0]
  let pCollConst := mkCollProb
    #[{ a0 := 0, a1 := 0, op := NodeOp.arrayConst.toUInt16, ar := .inline1, sortId := 5 }]
  let pCollDeq := mkCollProb
    #[{ a0 := 0, a1 := 1, op := NodeOp.arrayDeqDiff.toUInt16, ar := .inline2, sortId := 1 }]
  assertEqRc "neg_arr_coll_sel_idx"  (← runProbMode "neg_arr_coll_sel_idx" pCollSelIdx 7) 0
  assertEqRc "neg_arr_coll_sel_ret"  (← runProbMode "neg_arr_coll_sel_ret" pCollSelRet 7) 0
  assertEqRc "neg_arr_coll_sto_self" (← runProbMode "neg_arr_coll_sto_self" pCollStoSelf 7) 0
  assertEqRc "neg_arr_coll_sto_val"  (← runProbMode "neg_arr_coll_sto_val" pCollStoVal 7) 0
  assertEqRc "neg_arr_coll_const"    (← runProbMode "neg_arr_coll_const" pCollConst 7) 0
  assertEqRc "neg_arr_coll_deq"      (← runProbMode "neg_arr_coll_deq" pCollDeq 7) 0

  -- 8. Datatype + Array: `Box = MkBox(sel : (Array Int Bool))` positive, cyclic `LoopArr`
  --    uninhabited via array-unwrap, `DT_CTOR` collision, and `DT_UPDATER` collision!
  let dtArrSorts : Array SortRec := #[
    { self := 0, kind := .bool,  a := 0, b := 0 },
    { self := 1, kind := .int,   a := 0, b := 0 },
    { self := 2, kind := .array, a := 1, b := 0 },
    { self := 3, kind := .array, a := 1, b := 1 },
    { self := 4, kind := .dt,    a := 0, b := 0 }
  ]
  let mkBoxSyms (selRet : UInt32) : Array SymRec := #[
    { self := 0, kind := .ctorSym, arity := 1, retSort := 4, argPoolOff := 0 },
    { self := 1, kind := .selSym,  arity := 1, retSort := selRet, argPoolOff := 1 },
    { self := 2, kind := .funSym,  arity := 0, retSort := 2, argPoolOff := 0 },
    { self := 3, kind := .funSym,  arity := 0, retSort := 3, argPoolOff := 0 }
  ]
  let boxDtWords : Array UInt32 := #[4, 1, 0, 1, 1]
  -- pool[0]=2 (MkBox dom), pool[1]=4 (sel dom), pool[2..3]=MkBox(node 0),
  -- pool[4..6]=dtUpdater(sel=1, box=node 2, newVal)
  let mkBoxProb (selRet newValNode : UInt32) : ByteArray :=
    let pool : Array UInt32 := #[2, 4,  0, 0,  1, 2, newValNode]
    let nodes : Array NodeRec := #[
      { a0 := 2, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef, sortId := 2 },
      { a0 := 3, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef, sortId := 3 },
      { a0 := 2, a1 := 2, op := NodeOp.symApp.toUInt16,    ar := .symApp, sortId := 4 },
      { a0 := 4, a1 := 3, op := NodeOp.dtUpdater.toUInt16, ar := .pooled, sortId := 4 }
    ]
    (mkProb dtArrSorts (mkBoxSyms selRet) nodes pool #[] #[] #[] boxDtWords).toByteArray
  assertEqRc "pos_dt_arr_upd"       (← runProbMode "pos_dt_arr_upd" (mkBoxProb 2 0) 7) 1
  assertEqRc "neg_dt_ctor_arr_coll" (← runProbMode "neg_dt_ctor_arr_coll" (mkBoxProb 3 0) 7) 0
  assertEqRc "neg_dt_upd_arr_coll"  (← runProbMode "neg_dt_upd_arr_coll" (mkBoxProb 2 1) 7) 0

  -- Uninhabited `LoopArr = MkLoop(sel : (Array Int LoopArr))` rejected by array-unwrap in `S4-04`
  let loopArrSorts : Array SortRec := #[
    { self := 0, kind := .int,   a := 0, b := 0 },
    { self := 1, kind := .dt,    a := 0, b := 0 },
    { self := 2, kind := .array, a := 0, b := 1 }
  ]
  let loopArrSyms : Array SymRec := #[
    { self := 0, kind := .ctorSym, arity := 1, retSort := 1, argPoolOff := 0 },
    { self := 1, kind := .selSym,  arity := 1, retSort := 2, argPoolOff := 1 }
  ]
  let pLoopArr :=
    (mkProb loopArrSorts loopArrSyms #[] #[2, 1] #[] #[] #[] #[1, 1, 0, 1, 1]).toByteArray
  assertEqRc "neg_dt_loop_arr_uninhab" (← runProbMode "neg_dt_loop_arr_uninhab" pLoopArr 7) 0

  -- 9. Quantifier `INSTANTIATE` (`cpc_check_subst_iter`) array sort-pack collision test
  let qArrSyms : Array SymRec := #[
    { self := 0, kind := .varSym, arity := 0, retSort := 2, argPoolOff := 0 },
    { self := 1, kind := .funSym, arity := 0, retSort := 2, argPoolOff := 0 },
    { self := 2, kind := .funSym, arity := 0, retSort := 3, argPoolOff := 0 }
  ]
  let qArrNodes : Array NodeRec := #[
    { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 2 },
    { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 2 },
    { a0 := 2, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 3 },
    { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 },
    { a0 := 0, a1 := 0, op := NodeOp.eq.toUInt16,        ar := .inline2, sortId := 0 },
    { a0 := 4, a1 := 3, op := NodeOp.and.toUInt16,       ar := .inline2, sortId := 0 },
    { a0 := 0, a1 := 2, op := NodeOp.forallOp.toUInt16,  ar := .pooled,  sortId := 0 }
  ]
  let qArrProb := (mkProb arrCollSorts qArrSyms qArrNodes #[0, 5] #[] #[6]).toByteArray
  let mkQCert (targ : UInt32) : ByteArray :=
    (mkCert
      #[ mkStep .assume      6 #[] #[0]
       , mkStep .instantiate 8 #[0] #[targ]
       , mkStep .cnfAndPos   3 #[1] #[1] ]
      0 #[] #[]
      #[ { a0 := targ, a1 := targ, op := NodeOp.eq.toUInt16,  ar := .inline2, sortId := 0 }
       , { a0 := 7,    a1 := 3,    op := NodeOp.and.toUInt16,
           ar := .inline2, sortId := 0 } ]).toByteArray
  assertEqRc "pos_quant_inst_arr_ib"
    (← runSundanceCore "pos_quant_inst_arr_ib" qArrProb (mkQCert 1)) 1
  assertEqRc "neg_quant_inst_arr_ii"
    (← runSundanceCore "neg_quant_inst_arr_ii" qArrProb (mkQCert 2)) 0

  -- 10. SUN-CC-5b: End-to-end `cpc_check_sundance_core_bytes` Theory of Arrays
  --     rules `0x00B0..0x00B3`
  let arrRuleSorts : Array SortRec := #[
    { self := 0, kind := .bool,  a := 0, b := 0 },
    { self := 1, kind := .int,   a := 0, b := 0 },
    { self := 2, kind := .array, a := 1, b := 1 }
  ]
  let arrRuleSyms : Array SymRec := #[
    { self := 0, kind := .funSym, arity := 0, retSort := 2, argPoolOff := 0 },
    { self := 1, kind := .funSym, arity := 0, retSort := 2, argPoolOff := 0 },
    { self := 2, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 },
    { self := 3, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 },
    { self := 4, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 }
  ]
  -- Nodes 0..25:
  -- 0:a1, 1:a2, 2:i, 3:j, 4:v, 5:store(a1,i,v), 6:sel_w=select(5,j), 7:sel_r=select(a1,j),
  -- 8:const(v), 9:sel_cst=select(8,i), 10:select(a1,i), 11:select(a2,j),
  -- 12:k=deqDiff(a1,a2), 13:select(a1,k), 14:select(a2,k),
  -- 15:(i=j), 16:(i!=j), 17:(a1=a2), 18:(a1!=a2),
  -- 19:(sel_w!=v), 20:(sel_cst!=v), 21:(10!=11), 22:(sel_w!=sel_r), 23:(13=14), 24:false,
  -- 25:bad_k=deqDiff(a1,a1)
  let arrRuleNodes : Array NodeRec := #[
    { a0 := 0,  a1 := 0,  op := NodeOp.symRef.toUInt16,       ar := .symRef,  sortId := 2 },
    { a0 := 1,  a1 := 0,  op := NodeOp.symRef.toUInt16,       ar := .symRef,  sortId := 2 },
    { a0 := 2,  a1 := 0,  op := NodeOp.symRef.toUInt16,       ar := .symRef,  sortId := 1 },
    { a0 := 3,  a1 := 0,  op := NodeOp.symRef.toUInt16,       ar := .symRef,  sortId := 1 },
    { a0 := 4,  a1 := 0,  op := NodeOp.symRef.toUInt16,       ar := .symRef,  sortId := 1 },
    { a0 := 0,  a1 := 3,  op := NodeOp.arrayStore.toUInt16,   ar := .pooled,  sortId := 2 },
    { a0 := 5,  a1 := 3,  op := NodeOp.arraySelect.toUInt16,  ar := .inline2, sortId := 1 },
    { a0 := 0,  a1 := 3,  op := NodeOp.arraySelect.toUInt16,  ar := .inline2, sortId := 1 },
    { a0 := 4,  a1 := 0,  op := NodeOp.arrayConst.toUInt16,   ar := .inline1, sortId := 2 },
    { a0 := 8,  a1 := 2,  op := NodeOp.arraySelect.toUInt16,  ar := .inline2, sortId := 1 },
    { a0 := 0,  a1 := 2,  op := NodeOp.arraySelect.toUInt16,  ar := .inline2, sortId := 1 },
    { a0 := 1,  a1 := 3,  op := NodeOp.arraySelect.toUInt16,  ar := .inline2, sortId := 1 },
    { a0 := 0,  a1 := 1,  op := NodeOp.arrayDeqDiff.toUInt16, ar := .inline2, sortId := 1 },
    { a0 := 0,  a1 := 12, op := NodeOp.arraySelect.toUInt16,  ar := .inline2, sortId := 1 },
    { a0 := 1,  a1 := 12, op := NodeOp.arraySelect.toUInt16,  ar := .inline2, sortId := 1 },
    { a0 := 2,  a1 := 3,  op := NodeOp.eq.toUInt16,           ar := .inline2, sortId := 0 },
    { a0 := 2,  a1 := 3,  op := NodeOp.distinct.toUInt16,     ar := .inline2, sortId := 0 },
    { a0 := 0,  a1 := 1,  op := NodeOp.eq.toUInt16,           ar := .inline2, sortId := 0 },
    { a0 := 0,  a1 := 1,  op := NodeOp.distinct.toUInt16,     ar := .inline2, sortId := 0 },
    { a0 := 6,  a1 := 4,  op := NodeOp.distinct.toUInt16,     ar := .inline2, sortId := 0 },
    { a0 := 9,  a1 := 4,  op := NodeOp.distinct.toUInt16,     ar := .inline2, sortId := 0 },
    { a0 := 10, a1 := 11, op := NodeOp.distinct.toUInt16,     ar := .inline2, sortId := 0 },
    { a0 := 6,  a1 := 7,  op := NodeOp.distinct.toUInt16,     ar := .inline2, sortId := 0 },
    { a0 := 13, a1 := 14, op := NodeOp.eq.toUInt16,           ar := .inline2, sortId := 0 },
    { a0 := 0,  a1 := 0,  op := NodeOp.boolFalse.toUInt16,    ar := .inline0, sortId := 0 },
    { a0 := 0,  a1 := 0,  op := NodeOp.arrayDeqDiff.toUInt16, ar := .inline2, sortId := 1 }
  ]
  let mkArrRuleProb (asserts : Array UInt32) : ByteArray :=
    (mkProb arrRuleSorts arrRuleSyms arrRuleNodes #[0, 2, 4] #[] asserts).toByteArray
  let mkCc2Aux (lhs rhs : UInt32) : List UInt8 :=
    pushU32sLE #[0x31304343, 2, 1, 1, 0, 0,  0, lhs, 0, 0,  0, rhs, 0, 0,  0, 1,  0, 1] ++
    pushU32sLE #[lhs, rhs]

  -- 10A. `0x00B2` (`arraysReadOverWrite1`): ROW1, `constArray` collapse, & `select` congruence
  let pRow1 := mkArrRuleProb #[15, 19]
  let row1NodeX : Array NodeRec := #[
    { a0 := 6, a1 := 4, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }
  ]
  let cRow1Ok := (mkCert
    #[ mkStep .assume               15 #[] #[0]
     , mkStep .assume               19 #[] #[1]
     , mkStep .arraysReadOverWrite1 26 #[0]
     , mkStep .subCc                24 #[1, 2] #[0, 72, 72, 2] ]
    0 #[] #[] row1NodeX #[] #[] (mkCc2Aux 6 4)).toByteArray
  let cRow1NoPrem := (mkCert
    #[ mkStep .assume               15 #[] #[0]
     , mkStep .assume               19 #[] #[1]
     , mkStep .arraysReadOverWrite1 26 #[]
     , mkStep .subCc                24 #[1, 2] #[0, 72, 72, 2] ]
    0 #[] #[] row1NodeX #[] #[] (mkCc2Aux 6 4)).toByteArray
  assertEqRc "pos_arr_rule_row1"
    (← runSundanceCore "pos_arr_rule_row1" pRow1 cRow1Ok) 1
  assertEqRc "neg_arr_rule_row1_no_prem"
    (← runSundanceCore "neg_arr_rule_row1_no_prem" pRow1 cRow1NoPrem) 0
  assertEqRc "neg_arr_rule_row1_phase1"
    (← runPhase1Core "neg_arr_rule_row1_phase1" pRow1 cRow1Ok) 0

  let pConstRead := mkArrRuleProb #[20]
  let cConstRead := (mkCert
    #[ mkStep .assume               20 #[] #[0]
     , mkStep .arraysReadOverWrite1 26 #[]
     , mkStep .subCc                24 #[0, 1] #[0, 72, 72, 2] ]
    0 #[] #[]
    #[{ a0 := 9, a1 := 4, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }]
    #[] #[] (mkCc2Aux 9 4)).toByteArray
  assertEqRc "pos_arr_rule_const_read"
    (← runSundanceCore "pos_arr_rule_const_read" pConstRead cConstRead) 1

  let pSelCong := mkArrRuleProb #[17, 15, 21]
  let cSelCong := (mkCert
    #[ mkStep .assume               17 #[] #[0]
     , mkStep .assume               15 #[] #[1]
     , mkStep .assume               21 #[] #[2]
     , mkStep .arraysReadOverWrite1 26 #[0, 1]
     , mkStep .subCc                24 #[2, 3] #[0, 72, 72, 2] ]
    0 #[] #[]
    #[{ a0 := 10, a1 := 11, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }]
    #[] #[] (mkCc2Aux 10 11)).toByteArray
  assertEqRc "pos_arr_rule_select_cong"
    (← runSundanceCore "pos_arr_rule_select_cong" pSelCong cSelCong) 1

  -- `store` 3-child pooled congruence + cross-sort `constArray` collision rejection
  let pStoreCong := (mkProb arrRuleSorts arrRuleSyms
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,     ar := .symRef,  sortId := 2 }
     , { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16,     ar := .symRef,  sortId := 2 }
     , { a0 := 2, a1 := 0, op := NodeOp.symRef.toUInt16,     ar := .symRef,  sortId := 1 }
     , { a0 := 3, a1 := 0, op := NodeOp.symRef.toUInt16,     ar := .symRef,  sortId := 1 }
     , { a0 := 4, a1 := 0, op := NodeOp.symRef.toUInt16,     ar := .symRef,  sortId := 1 }
     , { a0 := 0, a1 := 3, op := NodeOp.arrayStore.toUInt16, ar := .pooled,  sortId := 2 }
     , { a0 := 3, a1 := 3, op := NodeOp.arrayStore.toUInt16, ar := .pooled,  sortId := 2 }
     , { a0 := 0, a1 := 1, op := NodeOp.eq.toUInt16,         ar := .inline2, sortId := 0 }
     , { a0 := 2, a1 := 3, op := NodeOp.eq.toUInt16,         ar := .inline2, sortId := 0 }
     , { a0 := 5, a1 := 6, op := NodeOp.distinct.toUInt16,   ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16,  ar := .inline0, sortId := 0 } ]
    #[0, 2, 4, 1, 3, 4] #[] #[7, 8, 9]).toByteArray
  let cStoreCong := (mkCert
    #[ mkStep .assume               7  #[]     #[0]
     , mkStep .assume               8  #[]     #[1]
     , mkStep .assume               9  #[]     #[2]
     , mkStep .arraysReadOverWrite1 11 #[0, 1]
     , mkStep .subCc                10 #[2, 3] #[0, 72, 72, 2] ]
    0 #[] #[]
    #[{ a0 := 5, a1 := 6, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }]
    #[] #[] (mkCc2Aux 5 6)).toByteArray
  assertEqRc "pos_arr_rule_store_cong"
    (← runSundanceCore "pos_arr_rule_store_cong" pStoreCong cStoreCong) 1

  let pConstColl := (mkProb
    #[ { self := 0, kind := .bool,  a := 0, b := 0 }
     , { self := 1, kind := .int,   a := 0, b := 0 }
     , { self := 2, kind := .array, a := 1, b := 1 }
     , { self := 3, kind := .array, a := 0, b := 1 } ]
    #[{ self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 }]
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,     ar := .symRef,  sortId := 1 }
     , { a0 := 0, a1 := 0, op := NodeOp.arrayConst.toUInt16, ar := .inline1, sortId := 2 }
     , { a0 := 0, a1 := 0, op := NodeOp.arrayConst.toUInt16, ar := .inline1, sortId := 3 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16,  ar := .inline0, sortId := 0 } ]
    #[] #[] #[3]).toByteArray
  let cConstColl := (mkCert
    #[ mkStep .arraysReadOverWrite1 4 #[]
     , mkStep .assume               3 #[] #[0] ]
    0 #[] #[]
    #[{ a0 := 1, a1 := 2, op := NodeOp.eq.toUInt16, ar := .inline2, sortId := 0 }]).toByteArray
  assertEqRc "neg_arr_rule_const_sort_coll"
    (← runSundanceCore "neg_arr_rule_const_sort_coll" pConstColl cConstColl) 0

  -- 10B. `0x00B0` (`arraysReadOverWrite` / ROW2): premise-unit, `IMPLIES`, & clausal `OR`
  let pRow2 := mkArrRuleProb #[16, 22]
  let row2NodeX : Array NodeRec := #[
    { a0 := 6,  a1 := 7,  op := NodeOp.eq.toUInt16,      ar := .inline2, sortId := 0 },
    { a0 := 16, a1 := 26, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 },
    { a0 := 15, a1 := 26, op := NodeOp.or.toUInt16,      ar := .inline2, sortId := 0 },
    { a0 := 15, a1 := 26, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }
  ]
  let cRow2Ok := (mkCert
    #[ mkStep .arraysReadOverWrite 27 #[]
     , mkStep .arraysReadOverWrite 28 #[]
     , mkStep .assume              16 #[] #[0]
     , mkStep .assume              22 #[] #[1]
     , mkStep .arraysReadOverWrite 26 #[2]
     , mkStep .subCc               24 #[3, 4] #[0, 72, 72, 2] ]
    0 #[] #[] row2NodeX #[] #[] (mkCc2Aux 6 7)).toByteArray
  let cRow2BadImp := (mkCert
    #[ mkStep .arraysReadOverWrite 29 #[]
     , mkStep .assume              16 #[] #[0]
     , mkStep .assume              22 #[] #[1]
     , mkStep .arraysReadOverWrite 26 #[1]
     , mkStep .subCc               24 #[2, 3] #[0, 72, 72, 2] ]
    0 #[] #[] row2NodeX #[] #[] (mkCc2Aux 6 7)).toByteArray
  let cRow2BadFlags := (mkCert
    #[ mkStep .assume              16 #[] #[0]
     , mkStep .assume              22 #[] #[1]
     , mkStep .arraysReadOverWrite 26 #[0] #[] 1
     , mkStep .subCc               24 #[1, 2] #[0, 72, 72, 2] ]
    0 #[] #[] row2NodeX #[] #[] (mkCc2Aux 6 7)).toByteArray
  assertEqRc "pos_arr_rule_row2_all_forms"
    (← runSundanceCore "pos_arr_rule_row2_all_forms" pRow2 cRow2Ok) 1
  assertEqRc "neg_arr_rule_row2_bad_imp"
    (← runSundanceCore "neg_arr_rule_row2_bad_imp" pRow2 cRow2BadImp) 0
  assertEqRc "neg_arr_rule_row2_flags1"
    (← runSundanceCore "neg_arr_rule_row2_flags1" pRow2 cRow2BadFlags) 0

  -- 10C. `0x00B1` (`arraysReadOverWriteContra`): `sel_w != sel_r |- i = j` & `IMPLIES`
  let cRowContra := (mkCert
    #[ mkStep .arraysReadOverWriteContra 26 #[]
     , mkStep .assume                    22 #[] #[1]
     , mkStep .assume                    16 #[] #[0]
     , mkStep .arraysReadOverWriteContra 15 #[1]
     , mkStep .subCc                     24 #[2, 3] #[0, 72, 72, 2] ]
    0 #[] #[]
    #[{ a0 := 22, a1 := 15, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }]
    #[] #[] (mkCc2Aux 2 3)).toByteArray
  assertEqRc "pos_arr_rule_row_contra"
    (← runSundanceCore "pos_arr_rule_row_contra" pRow2 cRowContra) 1

  -- 10D. `0x00B3` (`arraysExt`): `a1 != a2 |- select(a1, k) != select(a2, k)`, clausal `OR`,
  --      & negative wrong-Skolem witness `deqDiff(a1, a1)` rejection
  let pExt := mkArrRuleProb #[18, 23]
  let extNodeX : Array NodeRec := #[
    { a0 := 23, a1 := 0,  op := NodeOp.not.toUInt16,         ar := .inline1, sortId := 0 },
    { a0 := 17, a1 := 26, op := NodeOp.or.toUInt16,          ar := .inline2, sortId := 0 },
    { a0 := 0,  a1 := 25, op := NodeOp.arraySelect.toUInt16, ar := .inline2, sortId := 1 },
    { a0 := 1,  a1 := 25, op := NodeOp.arraySelect.toUInt16, ar := .inline2, sortId := 1 },
    { a0 := 28, a1 := 29, op := NodeOp.distinct.toUInt16,    ar := .inline2, sortId := 0 }
  ]
  let cExtOk := (mkCert
    #[ mkStep .arraysExt 27 #[]
     , mkStep .assume    18 #[] #[0]
     , mkStep .assume    23 #[] #[1]
     , mkStep .arraysExt 26 #[1]
     , mkStep .subCc     24 #[2, 3] #[0, 72, 72, 2] ]
    0 #[] #[] extNodeX #[] #[] (mkCc2Aux 13 14)).toByteArray
  let cExtBadSkolem := (mkCert
    #[ mkStep .assume    18 #[] #[0]
     , mkStep .assume    23 #[] #[1]
     , mkStep .arraysExt 30 #[0]
     , mkStep .arraysExt 26 #[0]
     , mkStep .subCc     24 #[1, 3] #[0, 72, 72, 2] ]
    0 #[] #[] extNodeX #[] #[] (mkCc2Aux 13 14)).toByteArray
  assertEqRc "pos_arr_rule_ext"
    (← runSundanceCore "pos_arr_rule_ext" pExt cExtOk) 1
  assertEqRc "neg_arr_rule_ext_skolem"
    (← runSundanceCore "neg_arr_rule_ext_skolem" pExt cExtBadSkolem) 0

private def runSuite : Lean.MetaM Unit := do
  -- 0. Verify all three closed modules compile cleanly under `FastInterp.compile`
  match FastInterp.compile cpcValidateExtMod with
  | .ok _ => pure ()
  | .error e => throwError "FastInterp.compile cpcValidateExtMod failed: {repr e}"
  match FastInterp.compile cpcReplayControlMod with
  | .ok _ => pure ()
  | .error e => throwError "FastInterp.compile cpcReplayControlMod failed: {repr e}"
  match FastInterp.compile checkCoreExtMod with
  | .ok _ => pure ()
  | .error e => throwError "FastInterp.compile checkCoreExtMod failed: {repr e}"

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

  -- 6. CS-CONSOL-3: `checkCoreExtMod` (`292` fns) live `cpc_check_phase1_core_bytes` &
  --    `cpc_check_sundance_core_bytes` execution tests
  -- 6A. O(1) premise-driven `cnfAndPos` (`0x0040`) projecting `false` from `ASSUME (true && false)`
  let probAndTF := (mkProb baseSorts #[]
    #[ { a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16,  ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 1, op := NodeOp.and.toUInt16,       ar := .inline2, sortId := 0 } ]
    #[] #[] #[2]).toByteArray
  let certAndPosOk := (mkCert
    #[ mkStep .assume 2 #[] #[0]
     , mkStep .cnfAndPos 1 #[0] #[1] ]).toByteArray
  let certAndPosBadIdx := (mkCert
    #[ mkStep .assume 2 #[] #[0]
     , mkStep .cnfAndPos 1 #[0] #[0] ]).toByteArray
  assertEqRc "core_phase1_cnf_and_pos_ok"
    (← runPhase1Core "core_phase1_cnf_and_pos_ok" probAndTF certAndPosOk) 1
  assertEqRc "core_sundance_cnf_and_pos_ok"
    (← runSundanceCore "core_sundance_cnf_and_pos_ok" probAndTF certAndPosOk) 1
  assertEqRc "core_phase1_cnf_and_pos_bad_idx"
    (← runPhase1Core "core_phase1_cnf_and_pos_bad_idx" probAndTF certAndPosBadIdx) 0

  -- 6B. `S4-03` opcode disambiguation: `subBvp` (`0x0085`) accepts 64-bit `"BVP1"` Nullstellensatz
  --     refutation of `1#64 = 0#64`, while `subArt` (`0x0088`) rejects the exact same `"BVP1"` AUX!
  let bvSorts := #[
    { self := 0, kind := .bool, a := 0,  b := 0 },
    { self := 1, kind := .bv,   a := 64, b := 0 }
  ]
  let probBv10 := (mkProb bvSorts #[]
    #[ { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 1, a1 := 1, op := NodeOp.bvLit.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.eq.toUInt16,    ar := .inline2, sortId := 0 } ]
    #[] #[1, 0] #[2]).toByteArray
  let bvpAux : List UInt8 :=
    pushU64sLE #[0x31505642, 64, 1, 0, 0, 1, 1, 1, 0, 0] ++
    pushU64sLE #[1, 1, 0, 0] ++
    pushU32sLE #[0]
  let falseNodeX := #[
    { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 }
  ]
  let certSubBvpOk := (mkCert
    #[ mkStep .assume 2 #[] #[0]
     , mkStep .subBvp 3 #[0] #[0, 80, 80, 32] ]
    0 #[] #[] falseNodeX #[] #[] bvpAux).toByteArray
  let certSubArtS403 := (mkCert
    #[ mkStep .assume 2 #[] #[0]
     , mkStep .subArt 3 #[0] #[0, 80, 80, 32] ]
    0 #[] #[] falseNodeX #[] #[] bvpAux).toByteArray
  assertEqRc "core_phase1_sub_bvp_ok"
    (← runPhase1Core "core_phase1_sub_bvp_ok" probBv10 certSubBvpOk) 1
  assertEqRc "core_sundance_sub_bvp_ok"
    (← runSundanceCore "core_sundance_sub_bvp_ok" probBv10 certSubBvpOk) 1
  assertEqRc "core_phase1_sub_art_s403_reject"
    (← runPhase1Core "core_phase1_sub_art_s403_reject" probBv10 certSubArtS403) 0
  assertEqRc "core_sundance_sub_art_s403_reject"
    (← runSundanceCore "core_sundance_sub_art_s403_reject" probBv10 certSubArtS403) 0

  -- 6C. `subAc` (`0x0081`) + `subCc` (`0x0082`) refuting `(x + y) != (y + x)` into `CERT.NODEX`
  let intSorts := #[
    { self := 0, kind := .bool, a := 0, b := 0 },
    { self := 1, kind := .int,  a := 0, b := 0 }
  ]
  let xySyms := #[
    { self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 },
    { self := 1, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 }
  ]
  let probAcCc := (mkProb intSorts xySyms
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,   ar := .symRef,  sortId := 1 }
     , { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16,   ar := .symRef,  sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.intAdd.toUInt16,   ar := .inline2, sortId := 1 }
     , { a0 := 1, a1 := 0, op := NodeOp.intAdd.toUInt16,   ar := .inline2, sortId := 1 }
     , { a0 := 2, a1 := 3, op := NodeOp.distinct.toUInt16, ar := .inline2, sortId := 0 } ]
    #[] #[] #[4]).toByteArray
  let acCcAux : List UInt8 :=
    pushU32sLE #[0x31304341, 0, 1, 0, 3, 0, 1, 0x80000000, 3, 1, 0, 0x80000000] ++
    pushU32sLE #[NodeOp.intAdd.toUInt16.toUInt32, 0, 1] ++
    pushU32sLE #[0x31304343, 2, 1, 1, 0, 0,  0, 2, 0, 0,  0, 3, 0, 0,  0, 1,  0, 1] ++
    pushU32sLE #[2, 3]
  let acCcNodesX := #[
    { a0 := 2, a1 := 3, op := NodeOp.eq.toUInt16,        ar := .inline2, sortId := 0 },
    { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 }
  ]
  let certAcCc := (mkCert
    #[ mkStep .assume 4 #[] #[0]
     , mkStep .subAc  5 #[] #[0, 48, 48, 2]
     , mkStep .subCc  6 #[0, 1] #[60, 72, 132, 2] ]
    0 #[] #[] acCcNodesX #[] #[] acCcAux).toByteArray
  assertEqRc "core_phase1_ac_cc_ok"
    (← runPhase1Core "core_phase1_ac_cc_ok" probAcCc certAcCc) 1

  -- 6D. Sundance-only rules: `dtClash` (`0x00D2`), `instantiate` (`0x00C0`), & `subCrp`
  --     (`0x0086`, `flags = 1` `Int`) accepted in Sundance mode and rejected in Phase 1!
  let dtClashProb := (mkProb
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .dt,   a := 0, b := 0 } ]
    #[ { self := 0, kind := .ctorSym, arity := 0, retSort := 1, argPoolOff := 0 }
     , { self := 1, kind := .ctorSym, arity := 1, retSort := 1, argPoolOff := 0 }
     , { self := 2, kind := .selSym,  arity := 1, retSort := 1, argPoolOff := 1 } ]
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef,  sortId := 1 }
     , { a0 := 2, a1 := 2, op := NodeOp.symApp.toUInt16, ar := .symApp,  sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.eq.toUInt16,     ar := .inline2, sortId := 0 } ]
    #[1, 1, 1, 0] #[] #[2] #[] #[1, 2, 0, 0, 1, 1, 2]).toByteArray
  let dtCcAux : List UInt8 :=
    pushU32sLE #[0x31304343, 2, 1, 1, 0, 0,  0, 0, 0, 0,  0, 1, 0, 0,  0, 1,  0, 1] ++
    pushU32sLE #[0, 1]
  let dtClashCert := (mkCert
    #[ mkStep .assume  2 #[] #[0]
     , mkStep .dtClash 3
     , mkStep .subCc   4 #[0, 1] #[0, 72, 72, 2] ]
    0 #[] #[]
    #[ { a0 := 2, a1 := 0, op := NodeOp.not.toUInt16,       ar := .inline1, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ]
    #[] #[] dtCcAux).toByteArray
  assertEqRc "core_sundance_dt_clash_ok"
    (← runSundanceCore "core_sundance_dt_clash_ok" dtClashProb dtClashCert) 1
  assertEqRc "core_phase1_dt_clash_reject"
    (← runPhase1Core "core_phase1_dt_clash_reject" dtClashProb dtClashCert) 0

  let quantInstProb := (mkProb baseSorts
    #[ { self := 0, kind := .varSym, arity := 0, retSort := 0, argPoolOff := 0 } ]
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16,  ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 1, op := NodeOp.and.toUInt16,       ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 2, op := NodeOp.forallOp.toUInt16,  ar := .pooled,  sortId := 0 } ]
    #[0, 3] #[] #[4]).toByteArray
  let quantInstCert := (mkCert
    #[ mkStep .assume      4 #[] #[0]
     , mkStep .instantiate 5 #[0] #[2]
     , mkStep .cnfAndPos   1 #[1] #[1] ]
    0 #[] #[]
    #[ { a0 := 2, a1 := 1, op := NodeOp.and.toUInt16, ar := .inline2, sortId := 0 } ]).toByteArray
  assertEqRc "core_sundance_quant_inst_ok"
    (← runSundanceCore "core_sundance_quant_inst_ok" quantInstProb quantInstCert) 1
  assertEqRc "core_phase1_quant_inst_reject"
    (← runPhase1Core "core_phase1_quant_inst_reject" quantInstProb quantInstCert) 0

  let probCrpInt := (mkProb intSorts
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 } ]
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,   ar := .symRef,  sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16,   ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 0, op := NodeOp.intAdd.toUInt16,   ar := .inline2, sortId := 1 }
     , { a0 := 1, a1 := 0, op := NodeOp.intMul.toUInt16,   ar := .inline2, sortId := 1 }
     , { a0 := 2, a1 := 3, op := NodeOp.distinct.toUInt16, ar := .inline2, sortId := 0 } ]
    #[] #[2] #[4]).toByteArray
  let crpIntAux : List UInt8 :=
    pushU64sLE #[0x31505243, 2,  3, 0, 0, 2,  3, 0x201, 0, 5] ++
    pushU32sLE #[0x00010000, 0]
  let certCrpInt := (mkCert
    #[ mkStep .assume 4 #[] #[0]
     , mkStep .subCrp 5 #[0] #[0, 80, 0, 0] 1 ]
    0 #[] #[] falseNodeX #[] #[] crpIntAux).toByteArray
  assertEqRc "core_sundance_crp_int_flags1_ok"
    (← runSundanceCore "core_sundance_crp_int_flags1_ok" probCrpInt certCrpInt) 1
  assertEqRc "core_phase1_crp_int_flags1_reject"
    (← runPhase1Core "core_phase1_crp_int_flags1_reject" probCrpInt certCrpInt) 0

  -- 6E. SUN-CC-3: General 47-op `StepOp.subArt` (`0x0088`, `flags = 0`, 32-bit `"BVP1"` + binary
  --     `LRAT`) positive (`bv_coi_mark` -> `bv_dimacs_write` -> `lrat_check_bytes` + purified
  --     `bvudiv` by zero into `CERT.NODEX`) and fail-closed negative tests across BOTH modes!
  let pad8Bs (bs : List UInt8) : List UInt8 :=
    let rem := bs.length % 8
    if rem == 0 then bs else bs ++ List.replicate (8 - rem) 0
  let mkBvp1_32 (vars : Array (UInt32 × UInt32)) (cwords : Array UInt32)
      (nodes : Array (UInt32 × UInt32 × UInt32 × UInt32 × UInt32)) (root : UInt32) : List UInt8 :=
    let hdr : Array UInt32 :=
      #[0x31505642, 1, UInt32.ofNat vars.size, UInt32.ofNat nodes.size,
        UInt32.ofNat cwords.size, root, 0, 0]
    let varWs := vars.foldl (fun acc (i, w) => acc ++ #[i, w]) #[]
    let nodeWs := nodes.foldl (fun acc (o, w, a, b, c) => acc ++ #[o, w, a, b, c]) #[]
    pushU32sLE (hdr ++ varWs ++ cwords ++ nodeWs)
  let mkSubArtAux (progBs : List UInt8) (vmap tmap : Array UInt32)
      (lratBs : List UInt8) : List UInt8 × UInt32 × UInt32 :=
    let progPad := pad8Bs progBs
    let tailRaw := pushU32sLE
      (#[UInt32.ofNat vmap.size, UInt32.ofNat tmap.size, 0, UInt32.ofNat lratBs.length] ++
        vmap ++ tmap)
    let tailPadLen := (pad8Bs tailRaw).length
    let lratOff := progPad.length + tailPadLen
    let tailWs :=
      #[UInt32.ofNat vmap.size, UInt32.ofNat tmap.size,
        UInt32.ofNat lratOff, UInt32.ofNat lratBs.length] ++ vmap ++ tmap
    (progPad ++ pad8Bs (pushU32sLE tailWs) ++ pad8Bs lratBs, 0, UInt32.ofNat progBs.length)

  -- Positive 1: Symbolic 1-bit `bvand(x, y) = 1#1` ∧ `x = 0#1` -> `false` (in `CERT.NODEX`),
  -- exercising `bv_coi_mark` -> `bv_dimacs_write` -> `lrat_check_bytes`
  let bv1Sorts := #[
    { self := 0, kind := .bool, a := 0, b := 0 },
    { self := 1, kind := .bv,   a := 1, b := 0 }
  ]
  let bv1Syms := #[
    { self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 },
    { self := 1, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 }
  ]
  let probArtLrat := (mkProb bv1Sorts bv1Syms
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef,  sortId := 1 }
     , { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef,  sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvand.toUInt16,  ar := .inline2, sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16,  ar := .literal, sortId := 1 }
     , { a0 := 1, a1 := 1, op := NodeOp.bvLit.toUInt16,  ar := .literal, sortId := 1 }
     , { a0 := 2, a1 := 3, op := NodeOp.eq.toUInt16,     ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 4, op := NodeOp.eq.toUInt16,     ar := .inline2, sortId := 0 } ]
    #[] #[1, 0] #[5, 6]).toByteArray
  let bvpArtLrat := mkBvp1_32 #[(0, 1), (1, 1)] #[1, 0]
    #[ (0, 1, 0, 0, 0)
     , (0, 1, 1, 0, 0)
     , (3, 1, 0, 1, 0)
     , (1, 1, 0, 1, 0)
     , (1, 1, 1, 1, 0)
     , (22, 1, 2, 3, 0)
     , (22, 1, 0, 4, 0)
     , (27, 1, 5, 6, 0) ] 7
  let lratGood : List UInt8 := [0x61, 16, 0, 14, 8, 10, 2, 0]
  let lratBad  : List UInt8 := [0x61, 16, 0, 14, 0]
  let (auxArtOk, poOk, plOk) :=
    mkSubArtAux bvpArtLrat #[0, 1] #[0, 1, 2, 3, 4, 5, 6, 0xFFFFFFFF] lratGood
  let (auxArtBadLrat, poBad, plBad) :=
    mkSubArtAux bvpArtLrat #[0, 1] #[0, 1, 2, 3, 4, 5, 6, 0xFFFFFFFF] lratBad
  let certArtLratOk := (mkCert
    #[ mkStep .assume 5 #[] #[0]
     , mkStep .assume 6 #[] #[1]
     , mkStep .subArt 7 #[0, 1] #[poOk, plOk] ]
    0 #[] #[] falseNodeX #[] #[] auxArtOk).toByteArray
  let certArtBadLrat := (mkCert
    #[ mkStep .assume 5 #[] #[0]
     , mkStep .assume 6 #[] #[1]
     , mkStep .subArt 7 #[0, 1] #[poBad, plBad] ]
    0 #[] #[] falseNodeX #[] #[] auxArtBadLrat).toByteArray
  let certArtMissingPrem := (mkCert
    #[ mkStep .assume 5 #[] #[0]
     , mkStep .assume 6 #[] #[1]
     , mkStep .subArt 7 #[0] #[poOk, plOk] ]
    0 #[] #[] falseNodeX #[] #[] auxArtOk).toByteArray
  let certArtBadFlags := (mkCert
    #[ mkStep .assume 5 #[] #[0]
     , mkStep .assume 6 #[] #[1]
     , mkStep .subArt 7 #[0, 1] #[poOk, plOk] 1 ]
    0 #[] #[] falseNodeX #[] #[] auxArtOk).toByteArray
  assertEqRc "core_phase1_sub_art_lrat_ok"
    (← runPhase1Core "core_phase1_sub_art_lrat_ok" probArtLrat certArtLratOk) 1
  assertEqRc "core_sundance_sub_art_lrat_ok"
    (← runSundanceCore "core_sundance_sub_art_lrat_ok" probArtLrat certArtLratOk) 1
  assertEqRc "core_phase1_sub_art_bad_lrat_reject"
    (← runPhase1Core "core_phase1_sub_art_bad_lrat_reject" probArtLrat certArtBadLrat) 0
  assertEqRc "core_sundance_sub_art_bad_lrat_reject"
    (← runSundanceCore "core_sundance_sub_art_bad_lrat_reject" probArtLrat certArtBadLrat) 0
  assertEqRc "core_phase1_sub_art_missing_prem_reject"
    (← runPhase1Core "core_phase1_sub_art_missing_prem_reject" probArtLrat certArtMissingPrem) 0
  assertEqRc "core_sundance_sub_art_bad_flags_reject"
    (← runSundanceCore "core_sundance_sub_art_bad_flags_reject" probArtLrat certArtBadFlags) 0

  -- Positive 2: SMT-LIB 2.6 total `bvudiv(x, 0#4) != 15#4` purified def-conj (`root_lit == 0u`)
  let bv4Sorts := #[
    { self := 0, kind := .bool, a := 0, b := 0 },
    { self := 1, kind := .bv,   a := 4, b := 0 }
  ]
  let bv4Syms := #[
    { self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 }
  ]
  let probArtUdiv := (mkProb bv4Sorts bv4Syms
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef,  sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16,  ar := .literal, sortId := 1 }
     , { a0 := 1, a1 := 1, op := NodeOp.bvLit.toUInt16,  ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvudiv.toUInt16, ar := .inline2, sortId := 1 }
     , { a0 := 3, a1 := 2, op := NodeOp.eq.toUInt16,     ar := .inline2, sortId := 0 }
     , { a0 := 4, a1 := 0, op := NodeOp.not.toUInt16,    ar := .inline1, sortId := 0 } ]
    #[] #[0, 15] #[5]).toByteArray
  let bvpArtUdiv := mkBvp1_32 #[(0, 4), (1, 4)] #[0, 15]
    #[ (0, 4, 0, 0, 0)
     , (1, 4, 0, 1, 0)
     , (1, 4, 1, 1, 0)
     , (0, 4, 1, 0, 0)
     , (22, 1, 3, 2, 0)
     , (26, 1, 4, 0, 0)
     , (10, 4, 1, 0, 0)
     , (22, 1, 1, 1, 0)
     , (22, 1, 3, 6, 0)
     , (8, 4, 0, 1, 0)
     , (22, 1, 3, 9, 0)
     , (31, 1, 7, 8, 10)
     , (27, 1, 5, 11, 0) ] 12
  let (auxArtUdiv, poUdiv, plUdiv) :=
    mkSubArtAux bvpArtUdiv #[0, 3] #[0, 1, 2, 3, 4, 5, 0xFFFFFFFF] []
  let certArtUdiv := (mkCert
    #[ mkStep .assume 5 #[] #[0]
     , mkStep .subArt 6 #[0] #[poUdiv, plUdiv] ]
    0 #[] #[] falseNodeX #[] #[] auxArtUdiv).toByteArray
  assertEqRc "core_phase1_sub_art_udiv_defconj_ok"
    (← runPhase1Core "core_phase1_sub_art_udiv_defconj_ok" probArtUdiv certArtUdiv) 1
  assertEqRc "core_sundance_sub_art_udiv_defconj_ok"
    (← runSundanceCore "core_sundance_sub_art_udiv_defconj_ok" probArtUdiv certArtUdiv) 1

  -- 7. SUN-CC-5a: Theory of Arrays Pass-1 validation & `cpc_sort_pack` collision guards
  runArraySuite

/-- Regression tests for RC-3 (`SUB_LRAT` mode 4 `OR(INLINE2)` Tseitin-mapped right spine),
RC-8 (canonical multi-limb `REAL_LIT` accept/reject), and RC-9 (fractional `REAL_LIT` + `REAL_MUL`
+ GCD-normalized `SUB_LFK` scaling). -/
private def runRc3Rc8Rc9Suite : Lean.MetaM Unit := do
  -- RC-8: Canonical & non-canonical multi-limb `REAL_LIT` (`a1 > 3`)
  let realMlPosNum := mkRealLitProb #[4, 137, 512, 8]
  let realMlNegNum := mkRealLitProb #[5, 137, 512, 8]
  let realMlPosDen := mkRealLitProb #[2, 3, 1, 1]
  let realMlBadGcdNum := mkRealLitProb #[4, 136, 512, 8]
  let realMlBadGcdDen := mkRealLitProb #[2, 3, 2, 1]
  let realMlBadZeroTopNum := mkRealLitProb #[4, 137, 0, 8]
  let realMlBadZeroTopDen := mkRealLitProb #[2, 3, 1, 0]
  assertEqRc "rc8_ml_pos_num"
    (← runProbMode "rc8_ml_pos_num" realMlPosNum 1) 1
  assertEqRc "rc8_ml_neg_num"
    (← runProbMode "rc8_ml_neg_num" realMlNegNum 1) 1
  assertEqRc "rc8_ml_pos_den"
    (← runProbMode "rc8_ml_pos_den" realMlPosDen 1) 1
  assertEqRc "rc8_ml_bad_gcd_num"
    (← runProbMode "rc8_ml_bad_gcd_num" realMlBadGcdNum 1) 0
  assertEqRc "rc8_ml_bad_gcd_den"
    (← runProbMode "rc8_ml_bad_gcd_den" realMlBadGcdDen 1) 0
  assertEqRc "rc8_ml_bad_zero_top_num"
    (← runProbMode "rc8_ml_bad_zero_top_num" realMlBadZeroTopNum 1) 0
  assertEqRc "rc8_ml_bad_zero_top_den"
    (← runProbMode "rc8_ml_bad_zero_top_den" realMlBadZeroTopDen 1) 0

  -- RC-3: `SUB_LRAT` mode 4 `OR(INLINE2)` Tseitin-mapped right-spine entailment
  let baseSorts := #[{ self := 0, kind := .bool, a := 0, b := 0 }]
  let rc3Syms : Array SymRec := #[
    { self := 0, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 },
    { self := 1, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 },
    { self := 2, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 }
  ]
  -- Nodes: 0:p0, 1:p1, 2:p2, 3:or1=OR(p1,p2), 4:or0=OR(p0,or1), 5:!p0, 6:!or1, 7:false
  let rc3Nodes : Array NodeRec := #[
    { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 0 },
    { a0 := 1, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 0 },
    { a0 := 2, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 0 },
    { a0 := 1, a1 := 2, op := NodeOp.or.toUInt16,        ar := .inline2, sortId := 0 },
    { a0 := 0, a1 := 3, op := NodeOp.or.toUInt16,        ar := .inline2, sortId := 0 },
    { a0 := 0, a1 := 0, op := NodeOp.not.toUInt16,       ar := .inline1, sortId := 0 },
    { a0 := 3, a1 := 0, op := NodeOp.not.toUInt16,       ar := .inline1, sortId := 0 },
    { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 }
  ]
  let rc3Prob := (mkProb baseSorts rc3Syms rc3Nodes #[] #[] #[4, 5, 6]).toByteArray
  -- LitMap maps var 1 -> node 0 (p0), var 2 -> node 3 (or1 = OR(p1, p2) INLINE2!)
  let rc3Lm : List UInt8 := pushU32sLE #[1, 0, 2, 3]
  let rc3Dim : List UInt8 := "p cnf 2 3\n1 2 0\n-1 0\n-2 0\n".toUTF8.toList
  let rc3Lrat : List UInt8 := [0x61, 8, 0, 4, 6, 2, 0]
  let rc3DimOff : UInt32 := UInt32.ofNat rc3Lm.length
  let rc3LratOff : UInt32 := UInt32.ofNat (rc3Lm.length + rc3Dim.length)
  let rc3Aux : List UInt8 := rc3Lm ++ rc3Dim ++ rc3Lrat
  let rc3CertOk := (mkCert
    #[ mkStep .assume 4 #[] #[0]
     , mkStep .assume 5 #[] #[1]
     , mkStep .assume 6 #[] #[2]
     , mkStep .subLrat 7 #[0, 1, 2]
         #[0, 2, rc3DimOff, UInt32.ofNat rc3Dim.length, rc3LratOff, UInt32.ofNat rc3Lrat.length] ]
    0 #[] #[] #[] #[] #[] rc3Aux).toByteArray
  let rc3CertMissingPrem := (mkCert
    #[ mkStep .assume 4 #[] #[0]
     , mkStep .assume 5 #[] #[1]
     , mkStep .assume 6 #[] #[2]
     , mkStep .subLrat 7 #[0, 1]
         #[0, 2, rc3DimOff, UInt32.ofNat rc3Dim.length, rc3LratOff, UInt32.ofNat rc3Lrat.length] ]
    0 #[] #[] #[] #[] #[] rc3Aux).toByteArray
  assertEqRc "rc3_lrat_or_right_spine_sun"
    (← runSundanceCore "rc3_lrat_or_right_spine_sun" rc3Prob rc3CertOk) 1
  assertEqRc "rc3_lrat_or_right_spine_p1"
    (← runPhase1Core "rc3_lrat_or_right_spine_p1" rc3Prob rc3CertOk) 1
  assertEqRc "rc3_lrat_missing_prem_rej"
    (← runSundanceCore "rc3_lrat_missing_prem_rej" rc3Prob rc3CertMissingPrem) 0

  -- RC-9: `SUB_LFK` on `Real` atoms with fractional `REAL_LIT` (`1/2`), `REAL_MUL`, & GCD norm
  let realSorts : Array SortRec := #[
    { self := 0, kind := .bool, a := 0, b := 0 },
    { self := 1, kind := .real, a := 0, b := 0 }
  ]
  let realXSyms : Array SymRec := #[
    { self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 }
  ]
  -- 9A. `x <= 1/2` /\ `1 <= x` -> `false` (scale = 2 clears 1/2 -> `2*x - 1 <= 0`)
  -- Lits: [0..2]: 1/2 = [2, 1, 2]; [3..5]: 1/1 = [2, 1, 1]
  let rc9ProbA := (mkProb realSorts realXSyms
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 1 }
     , { a0 := 0, a1 := 3, op := NodeOp.realLit.toUInt16,   ar := .literal, sortId := 1 }
     , { a0 := 3, a1 := 3, op := NodeOp.realLit.toUInt16,   ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.realLe.toUInt16,    ar := .inline2, sortId := 0 }
     , { a0 := 2, a1 := 0, op := NodeOp.realLe.toUInt16,    ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ]
    #[] #[2, 1, 2,  2, 1, 1] #[3, 4]).toByteArray
  let u64Neg (k : Nat) : UInt64 := UInt64.ofNat (2 ^ 64 - k)
  let mkLfkAux (hyps : Array UInt64) (weights : Array UInt64) (xTid : UInt32) :
      List UInt8 × UInt32 × UInt32 × UInt32 × UInt32 :=
    let lpBs := pushU64sLE hyps
    let lcBs := pushU64sLE (#[UInt64.ofNat weights.size, 0] ++ weights)
    let vmBs := pushU32sLE #[1, 0, xTid]
    (lpBs ++ lcBs ++ vmBs, 0, UInt32.ofNat lpBs.length,
     UInt32.ofNat lpBs.length, UInt32.ofNat lcBs.length)
  let pack64 (lo hi sh : UInt64) : UInt64 := lo ||| (hi <<< sh)
  -- Hyp0 (le, 2): -1 + 2*x <= 0; Hyp1 (le, 2): 1 - x <= 0; Hyp2 (lt, 1): -1 < 0; weights [1, 2, 1]
  let rc9HypsOk : Array UInt64 := #[
    pack64 0x314B464C 2 32, pack64 3 5 32,
    pack64 0 2 8, 0, u64Neg 1, 1, 2,
    pack64 0 2 8, 0, 1, 1, u64Neg 1,
    pack64 1 1 8, 0, u64Neg 1
  ]
  let (rc9AuxOk, lpO, lpL, lcO, lcL) := mkLfkAux rc9HypsOk #[1, 2, 1] 0
  let rc9CertOk := (mkCert
    #[ mkStep .assume 3 #[] #[0]
     , mkStep .assume 4 #[] #[1]
     , mkStep .subLfk 5 #[0, 1] #[lpO, lpL, lcO, lcL] ]
    0 #[] #[] #[] #[] #[] rc9AuxOk).toByteArray
  -- Negative: wrong scale hyp0 claims `-1 + x <= 0` instead of `-1 + 2*x <= 0`
  let rc9HypsBad : Array UInt64 := #[
    pack64 0x314B464C 2 32, pack64 3 5 32,
    pack64 0 2 8, 0, u64Neg 1, 1, 1,
    pack64 0 2 8, 0, 1, 1, u64Neg 1,
    pack64 1 1 8, 0, u64Neg 1
  ]
  let (rc9AuxBad, lpOb, lpLb, lcOb, lcLb) := mkLfkAux rc9HypsBad #[1, 1, 0] 0
  let rc9CertBad := (mkCert
    #[ mkStep .assume 3 #[] #[0]
     , mkStep .assume 4 #[] #[1]
     , mkStep .subLfk 5 #[0, 1] #[lpOb, lpLb, lcOb, lcLb] ]
    0 #[] #[] #[] #[] #[] rc9AuxBad).toByteArray
  assertEqRc "rc9_lfk_frac_half_ok"
    (← runSundanceCore "rc9_lfk_frac_half_ok" rc9ProbA rc9CertOk) 1
  assertEqRc "rc9_lfk_frac_wrong_scale_rej"
    (← runSundanceCore "rc9_lfk_frac_wrong_scale_rej" rc9ProbA rc9CertBad) 0

  -- 9B. `REAL_MUL` fractional cancellation + GCD normalization: `x <= (-14 * 1/2)` /\ `-6 <= x`
  -- Lits: [0..2]: -14 = [3, 14, 1]; [3..5]: 1/2 = [2, 1, 2]; [6..8]: -6 = [3, 6, 1]
  let rc9ProbB := (mkProb realSorts realXSyms
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 1 }
     , { a0 := 0, a1 := 3, op := NodeOp.realLit.toUInt16,   ar := .literal, sortId := 1 }
     , { a0 := 3, a1 := 3, op := NodeOp.realLit.toUInt16,   ar := .literal, sortId := 1 }
     , { a0 := 1, a1 := 2, op := NodeOp.realMul.toUInt16,   ar := .inline2, sortId := 1 }
     , { a0 := 6, a1 := 3, op := NodeOp.realLit.toUInt16,   ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 3, op := NodeOp.realLe.toUInt16,    ar := .inline2, sortId := 0 }
     , { a0 := 4, a1 := 0, op := NodeOp.realLe.toUInt16,    ar := .inline2, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ]
    #[] #[3, 14, 1,  2, 1, 2,  3, 6, 1] #[5, 6]).toByteArray
  -- Raw scale = 2 -> `acc = [14, 2]`, GCD divides by g = 2 -> `[7, 1]` (`7 + x <= 0`)!
  -- Hyp0: 7 + x <= 0; Hyp1: -6 - x <= 0; Hyp2: -1 < 0; weights [1, 1, 1]
  let rc9HypsMul : Array UInt64 := #[
    pack64 0x314B464C 2 32, pack64 3 5 32,
    pack64 0 2 8, 0, 7, 1, 1,
    pack64 0 2 8, 0, u64Neg 6, 1, u64Neg 1,
    pack64 1 1 8, 0, u64Neg 1
  ]
  let (rc9AuxMul, lpOm, lpLm, lcOm, lcLm) := mkLfkAux rc9HypsMul #[1, 1, 1] 0
  let rc9CertMul := (mkCert
    #[ mkStep .assume 5 #[] #[0]
     , mkStep .assume 6 #[] #[1]
     , mkStep .subLfk 7 #[0, 1] #[lpOm, lpLm, lcOm, lcLm] ]
    0 #[] #[] #[] #[] #[] rc9AuxMul).toByteArray
  assertEqRc "rc9_lfk_frac_mul_gcd_ok"
    (← runSundanceCore "rc9_lfk_frac_mul_gcd_ok" rc9ProbB rc9CertMul) 1

run_meta do
  runSuite
  runRc3Rc8Rc9Suite

end

end LeanQbeTest.T.Cpc.CheckCoreReplayTest
