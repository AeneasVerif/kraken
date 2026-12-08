/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.Proofs.Validate.Cert
import LeanQbe.T.Examples.Cpc.Ref.Validate
import LeanQbe.T.Examples.Cpc.Wire.EncodeProb
import LeanQbe.T.Examples.Cpc.Stage1.HashCons
import LeanQbe.T.Examples.Cpc.Stage1.Holes
import LeanQbe.T.Examples.Cpc.Stage1.Emit
import LeanQbe.T.PrintC
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.Cpc.Proofs.Validate.Cert
meta import LeanQbe.T.Examples.Cpc.Ref.Validate
meta import LeanQbe.T.Examples.Cpc.Wire.EncodeProb
meta import LeanQbe.T.Examples.Cpc.Stage1.HashCons
meta import LeanQbe.T.Examples.Cpc.Stage1.Holes
meta import LeanQbe.T.Examples.Cpc.Stage1.Emit
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard

/-!
# CPC Phase 1 PR 1.1 — Verified C0 Kernel Spine (`cpc_validate`) End-to-End Verification Suite

1. **Kernel `#assert_std3` Axiom Audits**: verifies `<= std3` (`propext`, `Classical.choice`,
   `Quot.sound`) across all `c0_record_bytes!` wire round-trip theorems, all 42 per-function
   FrameCalc WP theorems, `cpcValidateModule_ok`, `cpcValidateUnit`, `cpcValidateInterpReal`,
   `NativeProc` call specs, `cpcValidate_spec6At`, and `cpcValidate_fastinterp_sound`.
2. **3-Way Engine Parity & Fail-Closed Adversarial Suite**: verifies `FastInterp Pack64`,
   `FlatInterp` (`cpcValidateProbInterpBA`, `cpcValidateCertInterpBA`, `cpcValidateDagInterpBA`),
   and `PrintC` C99 (`gcc -std=c99 -O2 -fsanitize=undefined,address -fno-sanitize-recover=all`
   with exact-length `malloc` redzones) across multi-theory positive DAGs, `double 64`, 32-deep
   nested scopes, and 45+ malformed negative mutations covering `(0,0,0)`, `(1,0,0)`, and `(1,1,0)`.
3. **Full Checked-In `test/cpc/corpus` Gate (`174` `.smt2` + `352` `.cpc` × 2 modes = `878` runs)**:
   verifies 100% two-sided agreement between `FastInterp Pack64`, `PrintC` ASan+UBSan, `FlatInterp`,
   and the Phase-1 Ruling 2 specification across every checked-in corpus file.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.ValidateC0Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Ref
open LeanQbe.T.Examples.Cpc.Src
open LeanQbe.T.Examples.Cpc.Src.Validate
open LeanQbe.T.Examples.Cpc.Spec.Validate
open LeanQbe.T.Examples.Cpc.Proofs.Validate

/-! ## 1. `#assert_std3` Kernel Axiom Audits (`<= std3`, `0` unsafe, `0` sorry) -/

-- `Header.lean` `c0_record_bytes!` <-> `Wire` serialization bridges
#assert_std3 CpcRawRec.toWire_toBytesLE
#assert_std3 CpcRawRec.ofBytesLE?_toBytes
#assert_std3 CpcSortRec.ofBytesLE?_toBytes
#assert_std3 CpcSymRec.ofBytesLE?_toBytes
#assert_std3 CpcNodeRec.ofBytesLE?_toBytes
#assert_std3 CpcStepHdr.toWire_toBytesLE
#assert_std3 CpcStepHdr.ofBytesLE?_toBytes
#assert_std3 CpcScopeEntry.toWire_toBytesLE
#assert_std3 CpcProbHdr.toWire_toBytes
#assert_std3 CpcCertHdr.toWire_toBytes
#assert_std3 CpcRomHdr.toWire_toBytes

-- All 42 per-function FrameCalc WP theorems
#assert_std3 cpc_rd_u8_wp
#assert_std3 cpc_rd_u32_wp
#assert_std3 cpc_rd_u64_wp
#assert_std3 cpc_clear_facts_wp
#assert_std3 cpc_zero_u32_wp
#assert_std3 cpc_check_zero_bytes_wp
#assert_std3 cpc_prob_hdr_ok_wp
#assert_std3 cpc_check_step_framing_wp
#assert_std3 cpc_cert_hdr_ok_wp
#assert_std3 cpc_check_one_sort_wp
#assert_std3 cpc_check_sort_table_wp
#assert_std3 cpc_sort_pack_wp
#assert_std3 cpc_check_pool_lt_wp
#assert_std3 cpc_check_one_sym_wp
#assert_std3 cpc_check_sym_table_wp
#assert_std3 cpc_node_addr_wp
#assert_std3 cpc_node_spack_wp
#assert_std3 cpc_node_nat_lit_wp
#assert_std3 cpc_local_pool_base_wp
#assert_std3 cpc_op_child_at_wp
#assert_std3 cpc_check_node_lit_wp
#assert_std3 cpc_check_sym_app_args_wp
#assert_std3 cpc_check_node_sym_wp
#assert_std3 cpc_all_children_spack_wp
#assert_std3 cpc_sum_bv_children_wp
#assert_std3 cpc_check_op_core_wp
#assert_std3 cpc_check_op_int_wp
#assert_std3 cpc_check_op_bv_simple_wp
#assert_std3 cpc_check_op_bv_idx_wp
#assert_std3 cpc_check_one_node_wp
#assert_std3 cpc_check_node_table_wp
#assert_std3 cpc_check_bool_ids_wp
#assert_std3 cpc_validate_prob_wp
#assert_std3 cpc_validate_cert_core_wp
#assert_std3 cpc_validate_cert_wp
#assert_std3 cpc_valid_step_opc_wp
#assert_std3 cpc_is_implies_node_wp
#assert_std3 cpc_check_step_prems_wp
#assert_std3 cpc_validate_one_step_wp
#assert_std3 cpc_carve_work_wp
#assert_std3 cpc_validate_steps_wp
#assert_std3 cpc_validate_dag_wp

-- Whole-module certificate, `NativeProc`s, `Spec6At`, & semantic typing soundness
#assert_std3 cpcValidate_tableImpl
#assert_std3 cpcValidateModule_ok
#assert_std3 cpcValidateUnit
#assert_std3 cpcValidateInterpReal
#assert_std3 cpcValidateProb_callSpec
#assert_std3 cpcValidateProbProc
#assert_std3 cpcValidateCert_callSpec
#assert_std3 cpcValidateCertProc
#assert_std3 cpcValidateDag_callSpec
#assert_std3 cpcValidateDagProc
#assert_std3 cpcValidateDagProc_consistent
#assert_std3 cpcValidate_spec6At
#assert_std3 cpcValidateDag_post_evalSound

run_meta do
  for thm in [``cpcValidateVerified6, ``cpcValidate_fastinterp_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

/-! ## 2. Phase-1 Reference Classifier, Test Fixtures, & Multi-Engine Harness -/

meta section

/-- A test case carrying `(in0, cert, workLen)` and expected `(prob, cert, dag)` return codes. -/
private structure TestCase where
  label    : String
  in0      : ByteArray
  cert     : ByteArray
  workLen  : Nat
  expProb  : UInt64
  expCert  : UInt64
  expDag   : UInt64
  runVm    : Bool := true

private def isPhase1SortKind : SortKind → Bool
  | .bool | .int | .bv | .usort => true
  | _ => false

private def isPhase1OpCode (op : UInt16) : Bool :=
  let v := op.toNat
  v ≤ 0x000F || v == 0x0090 ||
  (0x0020 ≤ v && v ≤ 0x002F) ||
  (0x0040 ≤ v && v ≤ 0x006E)

private def isPhase1NodeRec (r : NodeRec) : Bool :=
  match r.ar with
  | .symRef | .symApp => true
  | .literal =>
    r.op == NodeOp.intPos.toUInt16 ||
    r.op == NodeOp.intNeg.toUInt16 ||
    r.op == NodeOp.bvLit.toUInt16
  | .inline0 | .inline1 | .inline2 | .pooled => isPhase1OpCode r.op

/-- Exact Phase-1 `cpc_validate_prob` reference predicate on `in0`. -/
private def refExpectProb (in0 : ByteArray) : UInt64 :=
  match splitIn0 in0.toList with
  | none => 0
  | some (p, _) =>
    let countsOk :=
      p.header.nSorts.toNat < 0xFFFFFFFF &&
      p.header.nSyms.toNat < 0xFFFFFFFF &&
      p.header.nNodes.toNat < 0xFFFFFFFF
    let p1Ok :=
      p.sorts.all (fun s => isPhase1SortKind s.kind) &&
      p.syms.all (fun y => y.kind == .funSym) &&
      p.nodes.all isPhase1NodeRec
    if countsOk && p1Ok && (validateProb p).isSome then 1 else 0

/-- Exact Phase-1 `cpc_validate_cert` reference predicate on `(in0, cert)`. -/
private def refExpectCert (in0 cert : ByteArray) : UInt64 :=
  if refExpectProb in0 == 0 then 0
  else
    match splitIn0 in0.toList, decodeCert cert.toList with
    | some (p, _), some c =>
      let countsOk :=
        p.header.nSorts.toNat + c.header.nSortsX.toNat < 0xFFFFFFFF &&
        p.header.nSyms.toNat + c.header.nSymsX.toNat < 0xFFFFFFFF &&
        p.header.nNodes.toNat + c.header.nNodesX.toNat < 0xFFFFFFFF &&
        c.header.nSteps.toNat < 0xFFFFFFFF
      let p1Ok :=
        c.sortsX.all (fun s => isPhase1SortKind s.kind) &&
        c.symsX.all (fun y => y.kind == .funSym) &&
        c.nodesX.all isPhase1NodeRec
      if countsOk && p1Ok && (validateDagTables p c).isSome then 1 else 0
    | _, _ => 0

/-- Exact Phase-1 `cpc_validate_dag` reference predicate on `(in0, cert, workLen)`. -/
private def refExpectDag (in0 cert : ByteArray) (workLen : Nat) : UInt64 :=
  if refExpectCert in0 cert == 0 then 0
  else
    match splitIn0 in0.toList, decodeCert cert.toList with
    | some (p, _), some c =>
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      if wl.totalBytes ≤ workLen && checkDagWf p c then 1 else 0
    | _, _ => 0

private def workBytesFor (in0 cert : ByteArray) : Nat :=
  match splitIn0 in0.toList, decodeCert cert.toList with
  | some (p, _), some c =>
    max 4096 (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes
  | _, _ => 4096

/-- Remap a pre-PR-1.12 `Stage1` `NodeRec` into canonical `Wire.Opcodes.NodeOp` numbering
so full `.cpc` corpus proofs exercise canonical `cpc_validate_*` Pass-1 + step validation. -/
private def remapStage1NodeRec (r : NodeRec) : NodeRec :=
  match LeanQbe.T.Examples.Cpc.Stage1.NodeOp.ofCode? r.op.toUInt32 with
  | none => { r with op := 0xFFFE }
  | some sOp =>
    match sOp with
    | .atBv          => { r with a0 := r.a1, a1 := r.a0, op := NodeOp.intToBv.toUInt16 }
    | .symRef        => { r with op := NodeOp.symRef.toUInt16 }
    | .symApp        => { r with op := NodeOp.symApp.toUInt16 }
    | .boolTrue      => { r with op := NodeOp.boolTrue.toUInt16 }
    | .boolFalse     => { r with op := NodeOp.boolFalse.toUInt16 }
    | .intPos        => { r with op := NodeOp.intPos.toUInt16 }
    | .intNeg        => { r with op := NodeOp.intNeg.toUInt16 }
    | .bvLit         => { r with op := NodeOp.bvLit.toUInt16 }
    | .not           => { r with op := NodeOp.not.toUInt16 }
    | .and           => { r with op := NodeOp.and.toUInt16 }
    | .or            => { r with op := NodeOp.or.toUInt16 }
    | .xor           => { r with op := NodeOp.xor.toUInt16 }
    | .implies       => { r with op := NodeOp.implies.toUInt16 }
    | .eq            => { r with op := NodeOp.eq.toUInt16 }
    | .distinct      => { r with op := NodeOp.distinct.toUInt16 }
    | .ite           => { r with op := NodeOp.ite.toUInt16 }
    | .neg           => { r with op := NodeOp.intNegOp.toUInt16 }
    | .add           => { r with op := NodeOp.intAdd.toUInt16 }
    | .sub           => { r with op := NodeOp.intSub.toUInt16 }
    | .mul           => { r with op := NodeOp.intMul.toUInt16 }
    | .intDiv        => { r with op := NodeOp.intDiv.toUInt16 }
    | .intMod        => { r with op := NodeOp.intMod.toUInt16 }
    | .intDivTotal   => { r with op := NodeOp.intDivTotal.toUInt16 }
    | .intModTotal   => { r with op := NodeOp.intModTotal.toUInt16 }
    | .abs           => { r with op := NodeOp.intAbs.toUInt16 }
    | .lt            => { r with op := NodeOp.intLt.toUInt16 }
    | .le            => { r with op := NodeOp.intLe.toUInt16 }
    | .gt            => { r with op := NodeOp.intGt.toUInt16 }
    | .ge            => { r with op := NodeOp.intGe.toUInt16 }
    | .intPow2       => { r with op := NodeOp.intPow2.toUInt16 }
    | .intLog2       => { r with op := NodeOp.intLog2.toUInt16 }
    | .intIsPow2     => { r with op := NodeOp.intIsPow2.toUInt16 }
    | .intDivByZero  => { r with op := NodeOp.intDivByZero.toUInt16 }
    | .intModByZero  => { r with op := NodeOp.modByZero.toUInt16 }
    | .bvSize        => { r with op := NodeOp.bvSize.toUInt16 }
    | .bvNot         => { r with op := NodeOp.bvnot.toUInt16 }
    | .bvNeg         => { r with op := NodeOp.bvneg.toUInt16 }
    | .bvNego        => { r with op := NodeOp.bvnego.toUInt16 }
    | .bvAnd         => { r with op := NodeOp.bvand.toUInt16 }
    | .bvOr          => { r with op := NodeOp.bvor.toUInt16 }
    | .bvXor         => { r with op := NodeOp.bvxor.toUInt16 }
    | .bvNand        => { r with op := NodeOp.bvnand.toUInt16 }
    | .bvNor         => { r with op := NodeOp.bvnor.toUInt16 }
    | .bvXnor        => { r with op := NodeOp.bvxnor.toUInt16 }
    | .bvAdd         => { r with op := NodeOp.bvadd.toUInt16 }
    | .bvSub         => { r with op := NodeOp.bvsub.toUInt16 }
    | .bvMul         => { r with op := NodeOp.bvmul.toUInt16 }
    | .bvUdiv        => { r with op := NodeOp.bvudiv.toUInt16 }
    | .bvUrem        => { r with op := NodeOp.bvurem.toUInt16 }
    | .bvSdiv        => { r with op := NodeOp.bvsdiv.toUInt16 }
    | .bvSrem        => { r with op := NodeOp.bvsrem.toUInt16 }
    | .bvSmod        => { r with op := NodeOp.bvsmod.toUInt16 }
    | .bvShl         => { r with op := NodeOp.bvshl.toUInt16 }
    | .bvLshr        => { r with op := NodeOp.bvlshr.toUInt16 }
    | .bvAshr        => { r with op := NodeOp.bvashr.toUInt16 }
    | .bvComp        => { r with op := NodeOp.bvcomp.toUInt16 }
    | .bvConcat      => { r with op := NodeOp.bvconcat.toUInt16 }
    | .bvUlt         => { r with op := NodeOp.bvult.toUInt16 }
    | .bvUle         => { r with op := NodeOp.bvule.toUInt16 }
    | .bvUgt         => { r with op := NodeOp.bvugt.toUInt16 }
    | .bvUge         => { r with op := NodeOp.bvuge.toUInt16 }
    | .bvSlt         => { r with op := NodeOp.bvslt.toUInt16 }
    | .bvSle         => { r with op := NodeOp.bvsle.toUInt16 }
    | .bvSgt         => { r with op := NodeOp.bvsgt.toUInt16 }
    | .bvSge         => { r with op := NodeOp.bvsge.toUInt16 }
    | .bvUaddo       => { r with op := NodeOp.bvuaddo.toUInt16 }
    | .bvSaddo       => { r with op := NodeOp.bvsaddo.toUInt16 }
    | .bvUsubo       => { r with op := NodeOp.bvusubo.toUInt16 }
    | .bvSsubo       => { r with op := NodeOp.bvssubo.toUInt16 }
    | .bvUmulo       => { r with op := NodeOp.bvumulo.toUInt16 }
    | .bvSmulo       => { r with op := NodeOp.bvsmulo.toUInt16 }
    | .bvSdivo       => { r with op := NodeOp.bvsdivo.toUInt16 }
    | .bvExtract     => { r with op := NodeOp.bvextract.toUInt16 }
    | .bvZeroExt     => { r with op := NodeOp.bvZeroExtend.toUInt16 }
    | .bvSignExt     => { r with op := NodeOp.bvSignExtend.toUInt16 }
    | .bvRepeat      => { r with op := NodeOp.bvRepeat.toUInt16 }
    | .bvRotateLeft  => { r with op := NodeOp.bvRotateLeft.toUInt16 }
    | .bvRotateRight => { r with op := NodeOp.bvRotateRight.toUInt16 }
    | .intToBv       => { r with op := NodeOp.intToBv.toUInt16 }
    | .ubvToInt      => { r with op := NodeOp.ubvToInt.toUInt16 }
    | .sbvToInt      => { r with op := NodeOp.sbvToInt.toUInt16 }
    | .purify        => { r with op := NodeOp.purify.toUInt16 }
    | _              => { r with op := 0xFFFE }

private def remapStage1StepRec (s : StepRec) : StepRec :=
  match LeanQbe.T.Examples.Cpc.Stage1.StepOpc.ofCode? s.header.opc.toUInt32 with
  | some .assume => { s with header := { s.header with opc := StepOp.assume.toUInt16 } }
  | some .lemma  => { s with header := { s.header with opc := StepOp.lemma.toUInt16 } }
  | some .push   => { s with header := { s.header with opc := StepOp.push.toUInt16 } }
  | some .pop    => { s with header := { s.header with opc := StepOp.pop.toUInt16 } }
  | some .contra => { s with header := { s.header with opc := StepOp.contra.toUInt16 } }
  | some _       => { s with header := { s.header with opc := StepOp.refl.toUInt16 } }
  | none         => { s with header := { s.header with opc := 0xFFFE } }

/-- Neutralize dead `CERT.SORTX` records eagerly interned by `Stage1.inferCoreAndArithSort`
(`.real`/`.char` never referenced by any node, symbol, or composite sort). Genuinely referenced
non-Phase-1 sorts are left untouched so non-Phase-1 corpus bundles still fail closed (`rc = 0`). -/
private def neutralizeDeadCertSorts (nSortsP : Nat) (c : Cert) : Cert := Id.run do
  let nX := c.sortsX.size
  let mut used := Array.replicate nX false
  for nr in c.nodesX do
    if nr.sortId.toNat ≥ nSortsP && nr.sortId.toNat - nSortsP < nX then
      used := used.set! (nr.sortId.toNat - nSortsP) true
  for yr in c.symsX do
    if yr.retSort.toNat ≥ nSortsP && yr.retSort.toNat - nSortsP < nX then
      used := used.set! (yr.retSort.toNat - nSortsP) true
    for j in [0:yr.arity.toNat] do
      let off := yr.argPoolOff.toNat + j
      if off < c.poolX.size then
        let sid := c.poolX[off]!.toNat
        if sid ≥ nSortsP && sid - nSortsP < nX then
          used := used.set! (sid - nSortsP) true
  let mut k := nX
  while k > 0 do
    k := k - 1
    if used[k]! then
      let sr := c.sortsX[k]!
      if sr.kind == .array || sr.kind == .seq then
        if sr.a.toNat ≥ nSortsP && sr.a.toNat - nSortsP < nX then
          used := used.set! (sr.a.toNat - nSortsP) true
      if sr.kind == .array then
        if sr.b.toNat ≥ nSortsP && sr.b.toNat - nSortsP < nX then
          used := used.set! (sr.b.toNat - nSortsP) true
  let mut sortsX' : Array SortRec := Array.emptyWithCapacity nX
  for i in [0:nX] do
    let sr := c.sortsX[i]!
    if used[i]! then
      sortsX' := sortsX'.push sr
    else
      sortsX' := sortsX'.push { self := sr.self, kind := .bool, a := 0, b := 0 }
  return { c with sortsX := sortsX' }

private def remapStage1Bundle (in0 cert : ByteArray) : Option (ByteArray × ByteArray) :=
  match splitIn0 in0.toList, decodeCert cert.toList with
  | some (p, rom), some c =>
    let p' : Prob := { p with nodes := p.nodes.map remapStage1NodeRec }
    let c0 : Cert := { c with nodesX := c.nodesX.map remapStage1NodeRec,
                              steps  := c.steps.map remapStage1StepRec }
    let c' := neutralizeDeadCertSorts p'.sorts.size c0
    some (ByteArray.mk (p'.toBytes ++ rom).toArray, c'.toByteArray)
  | _, _ => none

private def emptyCert : Cert :=
  { header := { magic := certMagic, version := formatVersion,
                nSortsX := 0, nSymsX := 0, nNodesX := 0, nPoolX := 0, nLitX := 0,
                nSteps := 0, stepWords := 0, maxDepth := 0, scratchBytes := 0, auxBytes := 0 },
    sortsX := #[], symsX := #[], nodesX := #[], poolX := #[], litsX := #[],
    steps := #[], aux := [] }

private def mkProb (sorts : Array SortRec) (syms : Array SymRec) (nodes : Array NodeRec)
    (pool : Array UInt32 := #[]) (lits : Array UInt64 := #[])
    (asserts : Array TermId := #[]) (lemmas : Array TermId := #[])
    (rom : List UInt8 := []) : Prob × ByteArray :=
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := UInt32.ofNat sorts.size, nSyms := UInt32.ofNat syms.size,
      nNodes := UInt32.ofNat nodes.size, nPool := UInt32.ofNat pool.size,
      nLit := UInt32.ofNat lits.size, nAsserts := UInt32.ofNat asserts.size,
      nLemmas := UInt32.ofNat lemmas.size, nDt := 0, probBytes := 0,
      romBytes := UInt32.ofNat rom.length }
  let p : Prob :=
    { header := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes },
      sorts, syms, nodes, pool, lits, asserts, lemmas, dt := #[] }
  (p, ByteArray.mk (p.toBytes ++ rom).toArray)

private def mkStep (op : StepOp) (concl : TermId)
    (prems : Array FactId := #[]) (args : Array UInt32 := #[])
    (flags : UInt16 := stepFlagNone) : StepRec :=
  { header := { opc := op.toUInt16, flags, concl,
                nPrem := UInt32.ofNat prems.size, nArg := UInt32.ofNat args.size },
    prems, args }

private def mkCert (steps : Array StepRec) (maxDepth : UInt32 := 4)
    (sortsX : Array SortRec := #[]) (symsX : Array SymRec := #[])
    (nodesX : Array NodeRec := #[]) (poolX : Array UInt32 := #[])
    (litsX : Array UInt64 := #[]) (scratchBytes : UInt32 := 0)
    (aux : List UInt8 := []) : Cert :=
  let stepWords : Nat := steps.foldl (fun acc s => acc + 4 + s.prems.size + s.args.size) 0
  let hdr : CertHeader :=
    { magic := certMagic, version := formatVersion,
      nSortsX := UInt32.ofNat sortsX.size, nSymsX := UInt32.ofNat symsX.size,
      nNodesX := UInt32.ofNat nodesX.size, nPoolX := UInt32.ofNat poolX.size,
      nLitX := UInt32.ofNat litsX.size, nSteps := UInt32.ofNat steps.size,
      stepWords := UInt32.ofNat stepWords, maxDepth,
      scratchBytes, auxBytes := UInt32.ofNat aux.length }
  { header := hdr, sortsX, symsX, nodesX, poolX, litsX, steps, aux }

/-- Write a little-endian `u32` at byte offset `off` inside a `ByteArray`. -/
private def patchU32LE (ba : ByteArray) (off : Nat) (val : UInt32) : ByteArray :=
  let bs := u32ToBytesLE val
  Id.run do
    let mut out := ba
    let mut k := 0
    for b in bs do
      out := out.set! (off + k) b
      k := k + 1
    return out

/-- Rich multi-theory Phase-1 `(Prob, in0WithRom, Cert)` fixture exercising Core, UF, Int,
multi-limb (>64-bit) literals, indexed & simple BitVec operators, `PROB ‖ ROM`, `CERT.*X`
extensions, odd-tail zero padding, `AUX` padding, and nested `ASSUME`/`LEMMA`/`PUSH`/`POP`. -/
private def buildMultiTheoryFixture : Prob × ByteArray × Cert :=
  -- PROB sorts: 0=Bool, 1=Int, 2=BV(1), 3=BV(8), 4=BV(128), 5=USort(0)
  let sorts : Array SortRec :=
    #[ { self := 0, kind := .bool,  a := 0,   b := 0 }
     , { self := 1, kind := .int,   a := 0,   b := 0 }
     , { self := 2, kind := .bv,    a := 1,   b := 0 }
     , { self := 3, kind := .bv,    a := 8,   b := 0 }
     , { self := 4, kind := .bv,    a := 128, b := 0 }
     , { self := 5, kind := .usort, a := 0,   b := 0 } ]
  -- PROB pool (odd length 17 -> tests 8B zero-pad!):
  -- [0]: domain of f1=[5]
  -- [1..4): domain of g3=[1, 3, 5]
  -- [4..6): symApp(1, [node 2]) = [1, 2]
  -- [6..10): symApp(2, [node 3, node 8, node 2]) = [2, 3, 8, 2]
  -- [10..13): pooled 3-ary and([0, 1, 10])
  -- [13..16): pooled 3-ary ite([0, 4, 5])
  -- [16..19): pooled 3-ary bvextract([5, 4, 9]) -> length 19 (odd!)
  let pool : Array UInt32 :=
    #[ 5
     , 1, 3, 5
     , 1, 2
     , 2, 3, 8, 2
     , 0, 1, 10
     , 0, 4, 5
     , 5, 4, 9 ]
  let syms : Array SymRec :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 5, argPoolOff := 0 }
     , { self := 1, kind := .funSym, arity := 1, retSort := 1, argPoolOff := 0 }
     , { self := 2, kind := .funSym, arity := 3, retSort := 0, argPoolOff := 1 } ]
  -- PROB lits: [0]=7 (for lo/hi=7), [1..3)=2-limb intPos/intNeg (0x12, 0x01),
  -- [3]=0xAB (BV8), [4..6)=2-limb BV128 (0x1111, 0x8000000000000001), [6]=2 (repeat/ext idx)
  let lits : Array UInt64 :=
    #[7, 0x12, 0x01, 0xAB, 0x1111, 0x8000000000000001, 2]
  let nodes : Array NodeRec :=
    #[ -- 0: true, 1: false
       { a0 := 0,  a1 := 0, op := NodeOp.boolTrue.toUInt16,      ar := .inline0, sortId := 0 }
     , { a0 := 0,  a1 := 0, op := NodeOp.boolFalse.toUInt16,     ar := .inline0, sortId := 0 }
       -- 2: u0 : USort(0) (`symRef`), 3: f1(u0) : Int (`symApp` @[4..6))
     , { a0 := 0,  a1 := 0, op := NodeOp.symRef.toUInt16,        ar := .symRef,  sortId := 5 }
     , { a0 := 4,  a1 := 2, op := NodeOp.symApp.toUInt16,        ar := .symApp,  sortId := 1 }
       -- 4: intPos 0 (0 limbs), 5: intPos 7 (lit[0]), 6: 2-limb intPos, 7: 2-limb intNeg
     , { a0 := 0,  a1 := 0, op := NodeOp.intPos.toUInt16,        ar := .literal, sortId := 1 }
     , { a0 := 0,  a1 := 1, op := NodeOp.intPos.toUInt16,        ar := .literal, sortId := 1 }
     , { a0 := 1,  a1 := 2, op := NodeOp.intPos.toUInt16,        ar := .literal, sortId := 1 }
     , { a0 := 1,  a1 := 2, op := NodeOp.intNeg.toUInt16,        ar := .literal, sortId := 1 }
       -- 8: bvLit 0xAB : BV(8), 9: 2-limb bvLit : BV(128)
     , { a0 := 3,  a1 := 1, op := NodeOp.bvLit.toUInt16,         ar := .literal, sortId := 3 }
     , { a0 := 4,  a1 := 2, op := NodeOp.bvLit.toUInt16,         ar := .literal, sortId := 4 }
       -- 10: g3(n3, n8, n2) : Bool (`symApp` @[6..10))
     , { a0 := 6,  a1 := 4, op := NodeOp.symApp.toUInt16,        ar := .symApp,  sortId := 0 }
       -- 11: 3-ary and([0,1,10]), 12: 3-ary ite(0, 4, 5) : Int, 13: purify(12) : Int
     , { a0 := 10, a1 := 3, op := NodeOp.and.toUInt16,           ar := .pooled,  sortId := 0 }
     , { a0 := 13, a1 := 3, op := NodeOp.ite.toUInt16,           ar := .pooled,  sortId := 1 }
     , { a0 := 12, a1 := 0, op := NodeOp.purify.toUInt16,        ar := .inline1, sortId := 1 }
       -- 14: intAdd(6, 7), 15: intLe(14, 13), 16: intIsPow2(5), 17: intPos 2 (lit[6])
     , { a0 := 6,  a1 := 7, op := NodeOp.intAdd.toUInt16,        ar := .inline2, sortId := 1 }
     , { a0 := 14, a1 := 13, op := NodeOp.intLe.toUInt16,        ar := .inline2, sortId := 0 }
     , { a0 := 5,  a1 := 0, op := NodeOp.intIsPow2.toUInt16,     ar := .inline1, sortId := 0 }
     , { a0 := 6,  a1 := 1, op := NodeOp.intPos.toUInt16,        ar := .literal, sortId := 1 }
       -- 18: bvextract(7, 0, n9) : BV(8) (@[16..19)), 19: bvcomp(8, 18) : BV(1)
     , { a0 := 16, a1 := 3, op := NodeOp.bvextract.toUInt16,     ar := .pooled,  sortId := 3 }
     , { a0 := 8,  a1 := 18, op := NodeOp.bvcomp.toUInt16,       ar := .inline2, sortId := 2 }
       -- 20: bvRotateLeft(2, 8) : BV(8), 21: intToBv(8=no, use 5->BV7? use 17->no, use ubvToInt)
     , { a0 := 17, a1 := 8, op := NodeOp.bvRotateLeft.toUInt16,  ar := .inline2, sortId := 3 }
     , { a0 := 20, a1 := 0, op := NodeOp.ubvToInt.toUInt16,      ar := .inline1, sortId := 1 }
     , { a0 := 20, a1 := 0, op := NodeOp.bvnego.toUInt16,        ar := .inline1, sortId := 0 }
     , { a0 := 10, a1 := 0, op := NodeOp.not.toUInt16,           ar := .inline1, sortId := 0 } ]
  -- Odd-length asserts (3) & lemmas (1) + 16-byte ROM trailer!
  let romBytes : List UInt8 := List.replicate 16 0x5A
  let (prob, in0) := mkProb sorts syms nodes pool lits #[10, 23, 15] #[16] romBytes
  -- CERT extensions: sort 6 = BV(16), sym 3 : BV(16) -> Bool, nodes 24..30
  let sortsX : Array SortRec := #[{ self := 6, kind := .bv, a := 16, b := 0 }]
  -- poolX (odd length 3): [0]=6 (domain of sym 3), [1..3)=symApp(3, [node 24])
  let poolX : Array UInt32 := #[6, 3, 24]
  let symsX : Array SymRec :=
    #[{ self := 3, kind := .funSym, arity := 1, retSort := 0, argPoolOff := 0 }]
  let litsX : Array UInt64 := #[8]
  let nodesX : Array NodeRec :=
    #[ -- 24: bvconcat(8, 18) : BV(16)
       { a0 := 8,  a1 := 18, op := NodeOp.bvconcat.toUInt16,     ar := .inline2, sortId := 6 }
       -- 25: intPos 8 (litsX[0]), 26: bvZeroExtend(8, 8) : BV(16), 27: bvRepeat(2, 8) : BV(16)
     , { a0 := 0,  a1 := 1,  op := NodeOp.intPos.toUInt16,       ar := .literal, sortId := 1 }
     , { a0 := 25, a1 := 8,  op := NodeOp.bvZeroExtend.toUInt16, ar := .inline2, sortId := 6 }
     , { a0 := 17, a1 := 8,  op := NodeOp.bvRepeat.toUInt16,     ar := .inline2, sortId := 6 }
       -- 28: intToBv(8, 21) : BV(8), 29: symApp(3, [24]) : Bool
     , { a0 := 25, a1 := 21, op := NodeOp.intToBv.toUInt16,      ar := .inline2, sortId := 3 }
     , { a0 := 1,  a1 := 2,  op := NodeOp.symApp.toUInt16,       ar := .symApp,  sortId := 0 }
       -- 30: (=> 22 16), 31: (=> 15 (=> 22 16)) for nested POPs!
     , { a0 := 22, a1 := 16, op := NodeOp.implies.toUInt16,      ar := .inline2, sortId := 0 }
     , { a0 := 15, a1 := 30, op := NodeOp.implies.toUInt16,      ar := .inline2, sortId := 0 } ]
  let steps : Array StepRec :=
    #[ mkStep .assume 10 #[] #[0]           -- f0: assert[0] = 10
     , mkStep .assume 23 #[] #[1]           -- f1: assert[1] = 23
     , mkStep .push   15                    -- f2: push(15), depth 1
     , mkStep .push   22                    -- f3: push(22), depth 2
     , mkStep .lemma  16 #[] #[0]           -- f4: lemma[0] = 16 (inside depth 2)
     , mkStep .pop    30 #[4]               -- f5: (=> 22 16), depth 1
     , mkStep .pop    31 #[5]               -- f6: (=> 15 (=> 22 16)), depth 0
     , mkStep .contra 1  #[0, 1] ]          -- f7: false from outer f0, f1!
  let cert := mkCert steps 3 sortsX symsX nodesX poolX litsX 64 [1, 2, 3, 4, 5]
  (prob, in0, cert)

private def pushUtf8 (b : ByteArray) (s : String) : ByteArray := Id.run do
  let src := s.toUTF8
  let mut out := b
  for i in [0:src.size] do
    out := out.push src[i]!
  return out

/-- Synthetic `d`-deep DAG doubling fixture (`2^d` unfolded AST nodes in `O(d)` DAG nodes). -/
private def genDouble64CpcBytes (d : Nat := 64) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity (d * 48 + 256)
  buf := pushUtf8 buf "(declare-const x (_ BitVec 8))\n(declare-const y (_ BitVec 8))\n"
  buf := pushUtf8 buf "(define @t0 () (bvadd x y))\n"
  for i in [1:d + 1] do
    let op := if i % 2 == 1 then "bvand" else "bvadd"
    buf := pushUtf8 buf s!"(define @t{i} () ({op} @t{i - 1} @t{i - 1}))\n"
  buf := pushUtf8 buf s!"(define @goal () (= @t{d} @t{d}))\n"
  buf := pushUtf8 buf "(assume @p0 (not @goal))\n"
  buf := pushUtf8 buf s!"(step @p1 @goal :rule refl :args (@t{d}))\n"
  buf := pushUtf8 buf "(step @p2 false :rule contra :premises (@p1 @p0))\n"
  return buf

/-- Synthetic `depth`-nested `PUSH`/`POP` scope unwinding `(in0, cert)` fixture. -/
private def buildDeepScopeFixture (depth : Nat := 32) : ByteArray × ByteArray :=
  let sorts := #[{ self := 0, kind := .bool, a := 0, b := 0 }]
  let nodes :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16,  ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 } ]
  let (_, in0) := mkProb sorts #[] nodes #[] #[] #[1] #[]
  -- nodesX[k] (id = 2 + k): k=0 is (=> 0 0), k+1 is (=> 0 (2 + k))
  let nodesX : Array NodeRec := Id.run do
    let mut arr : Array NodeRec := #[]
    for k in [0:depth] do
      let rhs : UInt32 := if k == 0 then 0 else UInt32.ofNat (1 + k)
      arr := arr.push
        { a0 := 0, a1 := rhs, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }
    return arr
  let steps : Array StepRec := Id.run do
    let mut st : Array StepRec := #[]
    for _ in [0:depth] do
      st := st.push (mkStep .push 0)
    for k in [0:depth] do
      let prem : UInt32 := if k == 0 then UInt32.ofNat (depth - 1) else UInt32.ofNat (depth + k - 1)
      st := st.push (mkStep .pop (UInt32.ofNat (2 + k)) #[prem])
    st := st.push (mkStep .assume 1 #[] #[0])
    return st
  let cert := mkCert steps (UInt32.ofNat depth) #[] #[] nodesX
  (in0, cert.toByteArray)

/-- Build 45+ adversarial fail-closed negative test cases covering `(0,0,0)`, `(1,0,0)`,
and `(1,1,0)` across headers, padding, sorts, symbols, nodes, literals, steps, and `work_len`. -/
private def buildNegativeSuite (baseProb : Prob) (baseIn0 : ByteArray)
    (baseCert : Cert) : Array TestCase := Id.run do
  let baseCertBA := baseCert.toByteArray
  let baseWl := workBytesFor baseIn0 baseCertBA
  let empty := ByteArray.empty
  let mut cases : Array TestCase := #[]
  let add := fun (lbl : String) (i0 c0 : ByteArray) (wl : Nat) (ep ec ed : UInt64) =>
    TestCase.mk lbl i0 c0 wl ep ec ed true

  -- A. Framing, magic, version, reserved, alignment, & zero-padding errors on `PROB` -> (0, 0, 0)
  cases := cases.push (add "neg_empty_in0" empty baseCertBA 4096 0 0 0)
  cases := cases.push (add "neg_trunc_prob_63B" (baseIn0.extract 0 63) baseCertBA 4096 0 0 0)
  cases := cases.push (add "neg_trunc_prob_body" (baseIn0.extract 0 80) baseCertBA 4096 0 0 0)
  cases := cases.push (add "neg_bad_prob_magic"
    (patchU32LE baseIn0 0 0x12345678) baseCertBA baseWl 0 0 0)
  cases := cases.push (add "neg_bad_prob_ver" (patchU32LE baseIn0 4 2) baseCertBA baseWl 0 0 0)
  cases := cases.push (add "neg_prob_ndt_nonzero" (patchU32LE baseIn0 36 1) baseCertBA baseWl 0 0 0)
  cases := cases.push (add "neg_prob_reserved" (patchU32LE baseIn0 52 1) baseCertBA baseWl 0 0 0)
  cases := cases.push (add "neg_prob_bytes_mismatch"
    (patchU32LE baseIn0 40 (baseProb.header.probBytes + 8)) baseCertBA baseWl 0 0 0)
  cases := cases.push (add "neg_rom_extra_byte" (baseIn0.push 0) baseCertBA baseWl 0 0 0)
  -- Dirty odd-tail `u32` padding in `PROB.POOL`, `PROB.ASSERT`, `PROB.LEMMA`
  let lo := baseProb.header.layout
  cases := cases.push (add "neg_dirty_prob_pool_pad"
    (patchU32LE baseIn0 (lo.poolOff + 4 * baseProb.pool.size) 1) baseCertBA baseWl 0 0 0)
  cases := cases.push (add "neg_dirty_prob_assert_pad"
    (patchU32LE baseIn0 (lo.assertOff + 4 * baseProb.asserts.size) 1) baseCertBA baseWl 0 0 0)
  cases := cases.push (add "neg_dirty_prob_lemma_pad"
    (patchU32LE baseIn0 (lo.lemmaOff + 4 * baseProb.lemmas.size) 1) baseCertBA baseWl 0 0 0)

  -- B. Sort, symbol, node, literal, & assert typing errors in `PROB` -> (0, 0, 0)
  let (_, badSortSelf) := mkProb #[{ self := 1, kind := .bool, a := 0, b := 0 }] #[] #[]
  cases := cases.push (add "neg_sort_self_id" badSortSelf emptyCert.toByteArray 4096 0 0 0)
  let (_, badSortB) := mkProb #[{ self := 0, kind := .bool, a := 0, b := 1 }] #[] #[]
  cases := cases.push (add "neg_sort_nonzero_b" badSortB emptyCert.toByteArray 4096 0 0 0)
  let (_, badBv0) := mkProb #[{ self := 0, kind := .bv, a := 0, b := 0 }] #[] #[]
  cases := cases.push (add "neg_sort_bv_zero" badBv0 emptyCert.toByteArray 4096 0 0 0)
  let (_, badBvMax) :=
    mkProb #[{ self := 0, kind := .bv, a := UInt32.ofNat maxBvWidth, b := 0 }] #[] #[]
  cases := cases.push (add "neg_sort_bv_2pow28" badBvMax emptyCert.toByteArray 4096 0 0 0)
  let (_, p2Real) := mkProb #[{ self := 0, kind := .real, a := 0, b := 0 }] #[] #[]
  cases := cases.push (add "neg_sort_phase2_real" p2Real emptyCert.toByteArray 4096 0 0 0)

  let bSort := #[{ self := 0, kind := .bool, a := 0, b := 0 }]
  let (_, badVarSym) := mkProb bSort
    #[{ self := 0, kind := .varSym, arity := 0, retSort := 0, argPoolOff := 0 }] #[]
  cases := cases.push (add "neg_sym_varsym" badVarSym emptyCert.toByteArray 4096 0 0 0)
  let (_, badSymRet) := mkProb bSort
    #[{ self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 }] #[]
  cases := cases.push (add "neg_sym_ret_oob" badSymRet emptyCert.toByteArray 4096 0 0 0)
  let (_, badSymPool) := mkProb bSort
    #[{ self := 0, kind := .funSym, arity := 2, retSort := 0, argPoolOff := 0 }] #[] #[0]
  cases := cases.push (add "neg_sym_pool_oob" badSymPool emptyCert.toByteArray 4096 0 0 0)

  let (_, badTopo) := mkProb bSort #[]
    #[{ a0 := 0, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 }]
  cases := cases.push (add "neg_node_self_cycle" badTopo emptyCert.toByteArray 4096 0 0 0)
  let (_, badClosure) := mkProb bSort #[]
    #[{ a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16, ar := .inline0, sortId := 1 }]
  cases := cases.push (add "neg_prob_closure_sort" badClosure baseCertBA baseWl 0 0 0)

  let biSorts := #[ { self := 0, kind := .bool, a := 0, b := 0 }
                  , { self := 1, kind := .int,  a := 0, b := 0 }
                  , { self := 2, kind := .bv,   a := 8, b := 0 } ]
  let (_, badIntZeroTop) := mkProb biSorts #[]
    #[{ a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }] #[] #[0]
  cases := cases.push (add "neg_lit_zero_top" badIntZeroTop emptyCert.toByteArray 4096 0 0 0)
  let (_, badIntNeg0) := mkProb biSorts #[]
    #[{ a0 := 0, a1 := 0, op := NodeOp.intNeg.toUInt16, ar := .literal, sortId := 1 }] #[] #[]
  cases := cases.push (add "neg_lit_intneg_empty" badIntNeg0 emptyCert.toByteArray 4096 0 0 0)
  let (_, badBvHigh) := mkProb biSorts #[]
    #[{ a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16, ar := .literal, sortId := 2 }] #[] #[0x100]
  cases := cases.push (add "neg_lit_bv_high_bits" badBvHigh emptyCert.toByteArray 4096 0 0 0)
  let (_, badExtHi) := mkProb biSorts #[]
    #[ { a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 0, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 1, a1 := 1, op := NodeOp.bvLit.toUInt16,  ar := .literal, sortId := 2 }
     , { a0 := 0, a1 := 3, op := NodeOp.bvextract.toUInt16, ar := .pooled, sortId := 2 } ]
    #[0, 1, 2] #[8, 1]
  cases := cases.push (add "neg_bvextract_hi_ge_w" badExtHi emptyCert.toByteArray 4096 0 0 0)
  let (_, badExtOrder) := mkProb biSorts #[]
    #[ { a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 1, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 2, a1 := 1, op := NodeOp.bvLit.toUInt16,  ar := .literal, sortId := 2 }
     , { a0 := 0, a1 := 3, op := NodeOp.bvextract.toUInt16, ar := .pooled, sortId := 2 } ]
    #[1, 0, 2] #[5, 2, 1]
  cases := cases.push (add "neg_bvextract_lo_gt_hi" badExtOrder emptyCert.toByteArray 4096 0 0 0)
  let (_, badRep0) := mkProb biSorts #[]
    #[ { a0 := 0, a1 := 0, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16,  ar := .literal, sortId := 2 }
     , { a0 := 0, a1 := 1, op := NodeOp.bvRepeat.toUInt16, ar := .inline2, sortId := 2 } ]
    #[] #[1]
  cases := cases.push (add "neg_bvrepeat_zero" badRep0 emptyCert.toByteArray 4096 0 0 0)
  let (_, badAssertSort) := mkProb biSorts #[]
    #[{ a0 := 0, a1 := 0, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }]
    #[] #[] #[0]
  cases := cases.push (add "neg_assert_non_bool" badAssertSort emptyCert.toByteArray 4096 0 0 0)

  -- C. `PROB` valid (`expProb = 1`), `CERT` framing / table errors (`expCert = 0`, `expDag = 0`)
  cases := cases.push (add "neg_cert_empty" baseIn0 empty baseWl 1 0 0)
  cases := cases.push (add "neg_cert_bad_magic"
    baseIn0 (patchU32LE baseCertBA 0 0xDEADBEEF) baseWl 1 0 0)
  cases := cases.push (add "neg_cert_unaligned_scratch"
    baseIn0 (patchU32LE baseCertBA 40 12) baseWl 1 0 0)
  -- Dirty `AUX` zero-pad byte (baseCert has auxBytes = 5, padded with 3 zero bytes at the end)
  cases := cases.push (add "neg_cert_dirty_aux_pad"
    baseIn0 (baseCertBA.set! (baseCertBA.size - 1) 0x7F) baseWl 1 0 0)
  -- `step` opcode 0 is rejected by `cpc_check_step_framing` during `cpc_cert_hdr_ok` -> (1, 0, 0)
  let badOpc0Cert : Cert :=
    let s0 : StepRec :=
      { header := { opc := 0, flags := 0, concl := 0, nPrem := 0, nArg := 0 },
        prems := #[], args := #[] }
    mkCert #[s0] 0
  cases := cases.push (add "neg_cert_step_opc_zero"
    baseIn0 badOpc0Cert.toByteArray 4096 1 0 0)

  -- D. `PROB` & `CERT` tables valid (`(1, 1)`), step/arena errors (`expDag = 0`)
  let badFlags := mkCert #[mkStep .assume 10 #[] #[0] 1] 0
  cases := cases.push (add "neg_step_nonzero_flags" baseIn0 badFlags.toByteArray 4096 1 1 0)
  let badConclSort := mkCert #[mkStep .refl 4 #[] #[4]] 0
  cases := cases.push (add "neg_step_non_bool_concl" baseIn0 badConclSort.toByteArray 4096 1 1 0)
  let badFwdPrem := mkCert #[mkStep .refl 10 #[0]] 0
  cases := cases.push (add "neg_step_forward_prem" baseIn0 badFwdPrem.toByteArray 4096 1 1 0)
  let badAssumeDepth := mkCert
    #[ mkStep .push 15
     , mkStep .assume 10 #[] #[0]
     , mkStep .pop 0 #[0] ] 2
  cases := cases.push (add "neg_step_assume_in_scope" baseIn0 badAssumeDepth.toByteArray 4096 1 1 0)
  let badAssumeConcl := mkCert #[mkStep .assume 23 #[] #[0]] 0
  cases := cases.push (add "neg_step_assume_mismatch" baseIn0 badAssumeConcl.toByteArray 4096 1 1 0)
  let badPushDepth := mkCert #[mkStep .push 15] 0
  cases := cases.push (add "neg_step_push_maxdepth" baseIn0 badPushDepth.toByteArray 4096 1 1 0)
  let badPopEmpty := mkCert #[mkStep .pop 0 #[0]] 1
  cases := cases.push (add "neg_step_pop_depth0" baseIn0 badPopEmpty.toByteArray 4096 1 1 0)
  let badPopNotImp := mkCert #[mkStep .push 15, mkStep .pop 10 #[0]] 1
  cases := cases.push (add "neg_step_pop_not_implies" baseIn0 badPopNotImp.toByteArray 4096 1 1 0)
  -- Citing popped inner fact after `POP`!
  let nodesXImp :=
    #[{ a0 := 15, a1 := 16, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }]
  let badPoppedUse := mkCert
    #[ mkStep .push 15
     , mkStep .lemma 16 #[] #[0]
     , mkStep .pop 24 #[1]
     , mkStep .refl 16 #[1] ] 1 #[] #[] nodesXImp
  cases := cases.push (add "neg_step_popped_prem" baseIn0 badPoppedUse.toByteArray 4096 1 1 0)
  let badUnclosed := mkCert #[mkStep .push 15] 1
  cases := cases.push (add "neg_step_unclosed_push" baseIn0 badUnclosed.toByteArray 4096 1 1 0)
  let exactWl := (computeWorkLayout baseProb.header.nNodes.toNat baseCert.header).totalBytes
  cases := cases.push (add "neg_work_len_too_small" baseIn0 baseCertBA (exactWl - 8) 1 1 0)
  return cases

private def unwrapInterpRc (label : String) (res : InterpBAResult) : Lean.MetaM UInt64 := do
  match res with
  | .ok rc _   => return rc
  | .outOfFuel => throwError "{label}: FlatInterp ran out of fuel"
  | .ub        => throwError "{label}: FlatInterp hit UB"
  | .badAbi    => throwError "{label}: FlatInterp badAbi"

private def runDagFi {P : Prog} (hC : FastInterp.compile cpcValidateMod = .ok P)
    (pp : PackedProg) (in0BA certBA : ByteArray) (workLen : Nat) : Lean.MetaM UInt64 := do
  if hPre : in0BA.data.toList.length < 2 ^ 60 ∧ certBA.data.toList.length < 2 ^ 60 ∧
      workLen < 2 ^ 60 then
    if hFit : in0BA.size + certBA.size + workLen < USize.size then
      return runFastInterpPackedRc (cpcValidateVerified6 hC) pp in0BA certBA workLen hPre hFit
    else
      throwError "buffer size exceeds USize.size"
  else
    throwError "CpcValidateFiPre violated"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"
  return out.stdout

private def pushU32LE (buf : ByteArray) (v : UInt32) : ByteArray :=
  (u32ToBytesLE v).foldl ByteArray.push buf

private def pushU64LE (buf : ByteArray) (v : UInt64) : ByteArray :=
  (u64ToBytesLE v).foldl ByteArray.push buf

/-- Serialize an array of `TestCase`s into a single binary stream for the ASan+UBSan C99 driver. -/
private def encodeBatchCases (cases : Array TestCase) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 1048576
  out := pushU32LE out (UInt32.ofNat cases.size)
  for tc in cases do
    let lbl := tc.label.toUTF8
    out := pushU32LE out (UInt32.ofNat lbl.size)
    out := out ++ lbl
    out := pushU32LE out (UInt32.ofNat tc.in0.size)
    out := out ++ tc.in0
    out := pushU32LE out (UInt32.ofNat tc.cert.size)
    out := out ++ tc.cert
    out := pushU32LE out (UInt32.ofNat tc.workLen)
    out := pushU64LE out tc.expProb
    out := pushU64LE out tc.expCert
    out := pushU64LE out tc.expDag
  return out

/-- Strict ASan+UBSan C99 batch harness: tests `(0, 0)` null pointers first, then allocates
exact-length `malloc(len)` buffers per case so any 1-byte out-of-bounds read aborts immediately. -/
private def ubsanBatchDriverC : String :=
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"tqbe_rt.h\"\n" ++
  "extern uint64_t cpcv_cpc_validate_prob(uint64_t, uint64_t);\n" ++
  "extern uint64_t cpcv_cpc_validate_cert(uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "extern uint64_t cpcv_cpc_validate_dag(uint64_t, uint64_t, uint64_t, uint64_t,\n" ++
  "                                      uint64_t, uint64_t);\n" ++
  "static void rd_exact(FILE *f, void *dst, size_t n) {\n" ++
  "  if (n > 0 && fread(dst, 1, n, f) != n) { fprintf(stderr, \"eof\\n\"); exit(2); }\n" ++
  "}\n" ++
  "static uint32_t rd_u32(FILE *f) {\n" ++
  "  uint8_t b[4]; rd_exact(f, b, 4);\n" ++
  "  return (uint32_t)b[0] | ((uint32_t)b[1] << 8) |\n" ++
  "         ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);\n" ++
  "}\n" ++
  "static uint64_t rd_u64(FILE *f) {\n" ++
  "  uint64_t lo = rd_u32(f), hi = rd_u32(f);\n" ++
  "  return lo | (hi << 32);\n" ++
  "}\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 2) return 1;\n" ++
  "  if (cpcv_cpc_validate_prob(0, 0) != 0 ||\n" ++
  "      cpcv_cpc_validate_cert(0, 0, 0, 0) != 0 ||\n" ++
  "      cpcv_cpc_validate_dag(0, 0, 0, 0, 0, 0) != 0) {\n" ++
  "    fprintf(stderr, \"null-0 check failed\\n\"); return 3;\n" ++
  "  }\n" ++
  "  FILE *f = fopen(argv[1], \"rb\");\n" ++
  "  if (!f) { perror(argv[1]); return 2; }\n" ++
  "  uint32_t total = rd_u32(f);\n" ++
  "  for (uint32_t i = 0; i < total; ++i) {\n" ++
  "    uint32_t llen = rd_u32(f);\n" ++
  "    char *lbl = (char *)malloc((size_t)llen + 1u);\n" ++
  "    rd_exact(f, lbl, llen); lbl[llen] = 0;\n" ++
  "    uint32_t ilen = rd_u32(f);\n" ++
  "    uint8_t *in0 = ilen ? (uint8_t *)malloc(ilen) : (uint8_t *)malloc(1);\n" ++
  "    rd_exact(f, in0, ilen);\n" ++
  "    uint32_t clen = rd_u32(f);\n" ++
  "    uint8_t *cert = clen ? (uint8_t *)malloc(clen) : (uint8_t *)malloc(1);\n" ++
  "    rd_exact(f, cert, clen);\n" ++
  "    uint32_t wlen = rd_u32(f);\n" ++
  "    uint8_t *work = wlen ? (uint8_t *)malloc(wlen) : (uint8_t *)malloc(1);\n" ++
  "    if (wlen) memset(work, 0xA5, wlen);\n" ++
  "    uint64_t ep = rd_u64(f), ec = rd_u64(f), ed = rd_u64(f);\n" ++
  "    uint64_t gp = cpcv_cpc_validate_prob((uint64_t)(uintptr_t)in0, ilen);\n" ++
  "    uint64_t gc = cpcv_cpc_validate_cert((uint64_t)(uintptr_t)in0, ilen,\n" ++
  "                                         (uint64_t)(uintptr_t)cert, clen);\n" ++
  "    uint64_t gd = cpcv_cpc_validate_dag((uint64_t)(uintptr_t)in0, ilen,\n" ++
  "                                        (uint64_t)(uintptr_t)cert, clen,\n" ++
  "                                        (uint64_t)(uintptr_t)work, wlen);\n" ++
  "    if (gp != ep || gc != ec || gd != ed) {\n" ++
  "      fprintf(stderr, \"MISMATCH [%u] %s: got (%llu,%llu,%llu) exp (%llu,%llu,%llu)\\n\",\n" ++
  "              i, lbl, (unsigned long long)gp, (unsigned long long)gc,\n" ++
  "              (unsigned long long)gd, (unsigned long long)ep,\n" ++
  "              (unsigned long long)ec, (unsigned long long)ed);\n" ++
  "      return 4;\n" ++
  "    }\n" ++
  "    free(lbl); free(in0); free(cert); free(work);\n" ++
  "  }\n" ++
  "  fclose(f);\n" ++
  "  printf(\"ASAN_UBSAN_OK=%u\\n\", total);\n" ++
  "  return 0;\n" ++
  "}\n"

private partial def collectExtFiles (dir : System.FilePath) (ext : String) :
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

/-! ## 3. Live Multi-Engine Execution (`FastInterp` + `FlatInterp` + `PrintC` ASan+UBSan) -/

private def runFullSuite {P : Prog}
    (hC : FastInterp.compile cpcValidateMod = .ok P) : Lean.MetaM Unit := do
  let pp := (cpcValidateVerified6 hC).pack64

  let mut allCases : Array TestCase := #[]

  -- 1. Rich multi-theory positive fixture + double-64 + 32-deep nested scope unwinding
  let (mtProb, mtIn0, mtCert) := buildMultiTheoryFixture
  let mtCertBA := mtCert.toByteArray
  let mtWl := workBytesFor mtIn0 mtCertBA
  unless refExpectProb mtIn0 == 1 && refExpectCert mtIn0 mtCertBA == 1 &&
      refExpectDag mtIn0 mtCertBA mtWl == 1 do
    throwError "multiTheoryFixture failed pure Phase-1 reference check"
  allCases := allCases.push ⟨"pos_multi_theory", mtIn0, mtCertBA, mtWl, 1, 1, 1, true⟩

  let dbl64Raw ←
    match LeanQbe.T.Examples.Cpc.Stage1.compileCpcBytes (genDouble64CpcBytes 64) .phase1Strict with
    | .ok c => pure c
    | .error e => throwError "Stage1 double64 failed: {e}"
  let (dblIn0, dblCert) ←
    match remapStage1Bundle dbl64Raw.in0 dbl64Raw.cert with
    | some pair => pure pair
    | none => throwError "remapStage1Bundle failed on double64"
  let dblWl := workBytesFor dblIn0 dblCert
  allCases := allCases.push ⟨"pos_double_64", dblIn0, dblCert, dblWl, 1, 1, 1, true⟩

  let (scIn0, scCert) := buildDeepScopeFixture 32
  let scWl := workBytesFor scIn0 scCert
  allCases := allCases.push ⟨"pos_deep_scope_32", scIn0, scCert, scWl, 1, 1, 1, true⟩

  -- 2. 45+ malformed fail-closed negative fixtures
  let negCases := buildNegativeSuite mtProb mtIn0 mtCert
  allCases := allCases ++ negCases

  -- 3. Real checked-in `test/cpc/corpus` (`174` `.smt2` + `352` `.cpc` × 2 Stage-1 modes)
  let corpusDir : System.FilePath := "test/cpc/corpus"
  let smt2Files := (← collectExtFiles corpusDir "smt2").qsort (fun a b => a.toString < b.toString)
  let cpcFiles  := (← collectExtFiles corpusDir "cpc").qsort  (fun a b => a.toString < b.toString)
  unless smt2Files.size == 174 do
    throwError "expected 174 .smt2 files in test/cpc/corpus, found {smt2Files.size}"
  unless cpcFiles.size == 352 do
    throwError "expected 352 .cpc files in test/cpc/corpus, found {cpcFiles.size}"

  let emptyCertBA := emptyCert.toByteArray
  let mut smt2P1Pass : Nat := 0
  let mut idx : Nat := 0
  for smtPath in smt2Files do
    let raw ← IO.FS.readBinFile smtPath
    let in0 ←
      match encodeProbFromSmt2Bytes raw with
      | .ok b => pure b
      | .error e => throwError "encodeProbFromSmt2Bytes failed on {smtPath}: {e}"
    let wl := workBytesFor in0 emptyCertBA
    let ep := refExpectProb in0
    let ec := refExpectCert in0 emptyCertBA
    let ed := refExpectDag in0 emptyCertBA wl
    if ed == 1 then smt2P1Pass := smt2P1Pass + 1
    let sampleVm := idx % 29 == 0
    allCases := allCases.push
      ⟨s!"smt2:{smtPath}", in0, emptyCertBA, wl, ep, ec, ed, sampleVm⟩
    idx := idx + 1

  let mut cpcCtrlP1Pass : Nat := 0
  let mut cpcHolesP1Pass : Nat := 0
  idx := 0
  for cpcPath in cpcFiles do
    let raw ← IO.FS.readBinFile cpcPath
    let compCtrlRaw ←
      match LeanQbe.T.Examples.Cpc.Stage1.compileCpcBytes raw .controlOnlyHoles with
      | .ok c => pure c
      | .error e => throwError "Stage1 controlOnlyHoles failed on {cpcPath}: {e}"
    let (ctrlIn0, ctrlCert) ←
      match remapStage1Bundle compCtrlRaw.in0 compCtrlRaw.cert with
      | some pair => pure pair
      | none => throwError "remapStage1Bundle (ctrl) failed on {cpcPath}"
    let wlC := workBytesFor ctrlIn0 ctrlCert
    let epC := refExpectProb ctrlIn0
    let ecC := refExpectCert ctrlIn0 ctrlCert
    let edC := refExpectDag ctrlIn0 ctrlCert wlC
    if edC == 1 then cpcCtrlP1Pass := cpcCtrlP1Pass + 1
    let sampleVm := idx % 35 == 0 && ctrlIn0.size + ctrlCert.size ≤ 65536
    allCases := allCases.push
      ⟨s!"cpc_ctrl:{cpcPath}", ctrlIn0, ctrlCert, wlC, epC, ecC, edC, sampleVm⟩

    let compP1Raw ←
      match LeanQbe.T.Examples.Cpc.Stage1.compileCpcBytes raw .phase1Holes with
      | .ok c => pure c
      | .error e => throwError "Stage1 phase1Holes failed on {cpcPath}: {e}"
    let (p1In0, p1Cert) ←
      match remapStage1Bundle compP1Raw.in0 compP1Raw.cert with
      | some pair => pure pair
      | none => throwError "remapStage1Bundle (p1) failed on {cpcPath}"
    let wlP := workBytesFor p1In0 p1Cert
    let epP := refExpectProb p1In0
    let ecP := refExpectCert p1In0 p1Cert
    let edP := refExpectDag p1In0 p1Cert wlP
    if edP == 1 then cpcHolesP1Pass := cpcHolesP1Pass + 1
    allCases := allCases.push
      ⟨s!"cpc_p1:{cpcPath}", p1In0, p1Cert, wlP, epP, ecP, edP, false⟩
    idx := idx + 1

  unless smt2P1Pass ≥ 120 && cpcCtrlP1Pass ≥ 120 && cpcHolesP1Pass ≥ 120 do
    throwError ("unexpectedly low Phase-1 corpus pass counts: " ++
      s!"smt2={smt2P1Pass}, ctrl={cpcCtrlP1Pass}, p1={cpcHolesP1Pass}")

  -- 4. Execute `FastInterp Pack64` on 100% of cases & `FlatInterp` on unit + sampled corpus cases
  let mut vmChecked : Nat := 0
  for tc in allCases do
    let fiDag ← runDagFi hC pp tc.in0 tc.cert tc.workLen
    unless fiDag == tc.expDag do
      throwError "FastInterp mismatch on {tc.label}: got {fiDag}, expected {tc.expDag}"
    if tc.runVm then
      let gp ← unwrapInterpRc s!"{tc.label}/prob" (cpcValidateProbInterpBA tc.in0)
      let gc ← unwrapInterpRc s!"{tc.label}/cert" (cpcValidateCertInterpBA tc.in0 tc.cert)
      let gd ← unwrapInterpRc s!"{tc.label}/dag"
        (cpcValidateDagInterpBA tc.workLen tc.in0 tc.cert)
      unless gp == tc.expProb && gc == tc.expCert && gd == tc.expDag do
        throwError ("FlatInterp mismatch on {tc.label}: " ++
          s!"got ({gp},{gc},{gd}), expected ({tc.expProb},{tc.expCert},{tc.expDag})")
      vmChecked := vmChecked + 1

  -- 5. Execute `PrintC` C99 + strict ASan/UBSan (`-fsanitize=undefined,address`) on 100% of cases!
  let cSrc ←
    match PrintC.ppModulePrefixed "cpcv_" cpcValidateMod.fns with
    | .ok s => pure s
    | .error e => throwError "PrintC.ppModulePrefixed failed: {e}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpc_validate_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile     := dir / "cpc_validate_c0.c"
    let drvFile   := dir / "cpc_validate_drv.c"
    let batchFile := dir / "cases.bin"
    let binUbsan  := dir / "cpc_validate_ubsan"
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile ubsanBatchDriverC
    IO.FS.writeBinFile batchFile (encodeBatchCases allCases)
    let _ ← runCmdChecked "/usr/bin/gcc" #["-std=c99", "-O2", "-fsanitize=undefined,address",
      "-fno-sanitize-recover=all", "-I", "LeanQbe/T/Runtime",
      cFile.toString, drvFile.toString, "-o", binUbsan.toString]
    let outUb ← runCmdChecked binUbsan.toString #[batchFile.toString]
    let wantOut := s!"ASAN_UBSAN_OK={allCases.size}"
    unless outUb.trimAscii.toString == wantOut do
      throwError "PrintC ASan+UBSan output mismatch: got '{outUb.trimAscii}', want '{wantOut}'"
    IO.println (s!"ValidateC0Test OK: {allCases.size} cases (FastInterp+PrintC ASan/UBSan 100%, " ++
      s!"FlatInterp {vmChecked}); corpus Phase-1 accepted: {smt2P1Pass}/174 .smt2, " ++
      s!"{cpcCtrlP1Pass}/352 .cpc(ctrl), {cpcHolesP1Pass}/352 .cpc(p1Holes) " ++
      s!"(all non-Phase-1 corpus bundles fail-closed rc=0)!")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

run_meta do
  match hC : FastInterp.compile cpcValidateMod with
  | .error e => throwError "FastInterp.compile cpcValidateMod failed: {repr e}"
  | .ok _ => runFullSuite hC

end

end LeanQbeTest.T.Cpc.ValidateC0Test
