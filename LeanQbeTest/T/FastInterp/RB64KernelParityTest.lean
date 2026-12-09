/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.RB64.KernelParityLemmas
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64Float64
import LeanQbe.T.FastInterp.Pack64Float64RB64
import LeanQbe.T.FastInterp.Pack64Float64LegacyLemmas
import LeanQbe.T.FastInterp.Pack64Float64RB64Lemmas
import LeanQbe.T.FastInterp.Pack64Float64Lemmas
import LeanQbe.T.FastInterp.Pack64NatDiv
import LeanQbe.T.FastInterp.Pack64NatGcd
import LeanQbe.T.FastInterp.Pack64NatGcdLemmas
import LeanQbe.T.FastInterp.AddMulKernel
import LeanQbe.T.FastInterp.LimbKernel
import LeanQbe.T.FastInterp.NatDivKernel
import LeanQbe.T.Examples.Kissat.Src.Float64
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.Cec.KissatLink
import LeanQbe.T.Examples.FastInterp.BenchCollatz
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.AriscaFi
import LeanQbe.T.Examples.FastInterp.KissatFi
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.BvFi
import LeanQbe.T.Examples.FastInterp.CecFi
import LeanQbe.T.Examples.FastInterp.SolverFiPrepass
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
import LeanQbe.T.Examples.UnionFind
import LeanQbe.T.LeanLCNF.LcnfC0Rt
import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64Float64
meta import LeanQbe.T.FastInterp.Pack64Float64RB64
meta import LeanQbe.T.FastInterp.Pack64NatDiv
meta import LeanQbe.T.FastInterp.Pack64NatGcd
meta import LeanQbe.T.FastInterp.AddMulKernel
meta import LeanQbe.T.FastInterp.LimbKernel
meta import LeanQbe.T.FastInterp.NatDivKernel
meta import LeanQbe.T.Examples.Kissat.Src.Float64
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Cec.KissatLink
meta import LeanQbe.T.Examples.FastInterp.BenchCollatz
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.FastInterp.AriscaFi
meta import LeanQbe.T.Examples.FastInterp.KissatFi
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.Examples.FastInterp.BvFi
meta import LeanQbe.T.Examples.FastInterp.CecFi
meta import LeanQbe.T.Examples.FastInterp.SolverFiPrepass
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbe.T.Examples.UnionFind
meta import LeanQbe.T.LeanLCNF.LcnfC0Rt
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum

/-!
# RB64-PR4 Verified Kernel-Template Parity Tests (`RB64KernelParityTest`)

Validates exact kernel-template parity for the production RB64 pipeline
(`QbeToRB64.compileModulePar ≫ RB64.compileVMPar`) against post-FI-ROAD-6b `Pack64.checkPacked`
(`verifySuperDead` + `pp.dirtyOk = true`):
1. Compile-time `<= std3` axiom audits across `Pack64Float64RB64`, `Pack64Float64LegacyLemmas`,
   `Pack64Float64RB64Lemmas`, `Pack64Float64Lemmas`, `Pack64NatGcd*`, and `RB64.KernelParityLemmas`.
2. `Float64` (`subop = 8`) RB64 exact-template hits, tamper rejection, and bit-exact `AVM.run`
   parity across IEEE-754 edge cases (`f64u_add` & `f64u_mul`).
3. `bnDivModCanonCode` (`op 129`) exact-template validation against post-6b `checkPacked`
   (`verifySuperDead`) plus `BigNumGmp` `checkNatDivStructural` parity.
4. `bnNatGcdCanon0..6` (`subop = 5`), `AddMul` (`subop = 9`), and `LimbKernel` (`op 128`) exact
   parity across `BigNumGmp` (`bignumFiOptMod`, `bignumFiMod`) and `LcnfC0BigNum` (`rtR0R1Mod`).
5. Full 8-suite kernel census parity (`Collatz`, `UnionFind`, `LRAT`, `BigNum`, `Arisca`,
   `Bitblast`, `Cec`, `Kissat`): identical `op 128`/`129`/`130` subop `0..9` counts,
   `verifySuperDead == true`, `checkPacked == true`, `dirtyOk == true`, and `cold <= legacy`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.RB64KernelParityTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.FastInterp.QbeToRB64
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.LeanLCNF

/-! ## 1. Compile-Time Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.FastInterp.checkF64uAddCanonRB64_sound
#assert_std3 LeanQbe.T.FastInterp.checkF64uMulCanonRB64_sound
#assert_std3 LeanQbe.T.FastInterp.checkFloat64Canon_cases
#assert_std3 LeanQbe.T.FastInterp.checkFloat64Canon_meta
#assert_std3 LeanQbe.T.FastInterp.checkFloat64CanonLegacy_avm_returns_any
#assert_std3 LeanQbe.T.FastInterp.checkFloat64CanonRB64_avm_returns_any
#assert_std3 LeanQbe.T.FastInterp.checkFloat64CanonRB64_avm_exact
#assert_std3 LeanQbe.T.FastInterp.checkFloat64Canon_avm_exact
#assert_std3 LeanQbe.T.FastInterp.checkCodeSegRelocCallEquiv_sound
#assert_std3 LeanQbe.T.FastInterp.checkBnNatGcdCanon_sound
#assert_std3 LeanQbe.T.FastInterp.bnNatGcdAt_of_checkBnNatGcdCanon
#assert_std3 LeanQbe.T.FastInterp.RB64.float64Add_rb64_kernelTemplateExact
#assert_std3 LeanQbe.T.FastInterp.RB64.float64Mul_rb64_kernelTemplateExact
#assert_std3 LeanQbe.T.FastInterp.RB64.float64_unified_kernelTemplateExact
#assert_std3 LeanQbe.T.FastInterp.RB64.natGcd_rb64_closure_transfer

/-- info:
'LeanQbe.T.FastInterp.stepPackFloat64_refines'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackFloat64_refines

/-- info:
'LeanQbe.T.FastInterp.stepPackNatGcd_refines'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackNatGcd_refines

/-- info:
'LeanQbe.T.FastInterp.RB64.compiledProg_kernelCheckPackedCompat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.compiledProg_kernelCheckPackedCompat

/-- info:
'LeanQbe.T.FastInterp.RB64.kernelCheckPackedCompat_verifySuperDead'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.kernelCheckPackedCompat_verifySuperDead

/-- info:
'LeanQbe.T.FastInterp.RB64.kernelCheckPackedCompat_float64_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.kernelCheckPackedCompat_float64_exact

/-- info:
'LeanQbe.T.FastInterp.RB64.kernelCheckPackedCompat_natGcd_canon'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.kernelCheckPackedCompat_natGcd_canon

/-- info:
'LeanQbe.T.FastInterp.RB64.kernelCheckPackedCompat_natDiv_canon'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.kernelCheckPackedCompat_natDiv_canon

/-! ## 2. Shared Census & Execution Helpers -/

private meta def countSubops (ks : Array StdKernelEntry) : List Nat :=
  (List.range 10).map fun s =>
    ks.foldl (fun acc e => if e.desc.subop.toNat == s then acc + 1 else acc) 0

private meta def countOpcode (pp : PackedProg) (op : UInt8) : Nat := Id.run do
  let mut c := 0
  let n := pp.words.size / 8
  for i in [:n] do
    if pp.words.get! (i * 8) == op then c := c + 1
  return c

private meta def compileLegacyPack (M : Module) : Option (FastInterp.Prog × PackedProg) :=
  match FastInterp.compilePar M with
  | .error _ => none
  | .ok P0 =>
    let P := FastInterp.fusePar (FastInterp.slotAllocPar P0)
    some (P, FastInterp.packProg P)

private meta def compileRB64Pack (M : Module) : Option (FastInterp.Prog × PackedProg) :=
  match QbeToRB64.compileModulePar M with
  | .error _ => none
  | .ok R =>
    match RB64.compileVMPar R with
    | .error _ => none
    | .ok cp => if cp.isReady then some (cp.optLir, cp.packed) else none

private meta def suiteParityOk (M : Module) (expOp128 expOp130 expF64 expNatGcd expAddMul : Nat) :
    Bool :=
  match compileLegacyPack M, compileRB64Pack M with
  | some (pFi, ppFi), some (pRb, ppRb) =>
    let subsFi := countSubops ppFi.stdKernels
    let subsRb := countSubops ppRb.stdKernels
    let op128Fi := countOpcode ppFi 128
    let op128Rb := countOpcode ppRb 128
    let op129Fi := countOpcode ppFi 129
    let op129Rb := countOpcode ppRb 129
    let op130Fi := countOpcode ppFi 130
    let op130Rb := countOpcode ppRb 130
    FastInterp.checkPacked pFi ppFi && ppFi.dirtyOk &&
    FastInterp.checkPacked pRb ppRb && FastInterp.verifySuperDead pRb ppRb && ppRb.dirtyOk &&
    op128Rb == op128Fi && op128Rb == expOp128 &&
    op129Rb == op129Fi &&
    op130Rb == op130Fi && op130Rb == expOp130 &&
    subsRb == subsFi &&
    subsRb.getD 5 0 == expNatGcd &&
    subsRb.getD 8 0 == expF64 &&
    subsRb.getD 9 0 == expAddMul &&
    ppRb.cold.size ≤ ppFi.cold.size
  | _, _ => false

private meta def checkNatDivStructural (P : FastInterp.Prog) : Bool :=
  match P.findFn "bn_divmod" with
  | none => false
  | some fnIdx =>
    match P.fns[fnIdx]? with
    | none => false
    | some fn =>
      let sl := extractSlice P.code fn
      sliceHasNoCalls sl && checkBnDivModSlice P fnIdx sl && checkEntryArgsLive P fnIdx 6

private meta def runAVMEmpty (P : FastInterp.Prog) (entrySym : String) (args : List UInt64) :
    Option (List UInt64) :=
  match P.findFn entrySym with
  | none => none
  | some idx =>
    match P.fns[idx]? with
    | none => none
    | some fn =>
      let f0 := AVM.initFrame fn.numSlots.toNat args
      let m0 : Mem 64 := Std.ExtHashMap.emptyWithCapacity 0
      match AVM.run P 5000000 ⟨fn.entry.toNat, f0, fn.retCount.toNat, m0, []⟩ with
      | .done rs _ => some rs
      | _ => none

/-! ## 3. Exact `Float64` RB64 Template Hits, Tamper Rejection & IEEE-754 Parity -/

#guard
  let f64Mod : Module := fiPrepassNoInl { fns := Float64.fns, externs := [], exits := [] }
  match compileRB64Pack f64Mod with
  | none => false
  | some (P, pp) =>
    let nAddRB := (List.range P.fns.size).countP (checkF64uAddCanonRB64 P)
    let nMulRB := (List.range P.fns.size).countP (checkF64uMulCanonRB64 P)
    let nSub8 := (countSubops pp.stdKernels).getD 8 0
    let tamperReject :=
      match pp.stdKernels.findIdx? (fun e => e.desc.subop == 8) with
      | none => false
      | some idx =>
        if h : idx < pp.stdKernels.size then
          let ent := pp.stdKernels[idx]
          let flipped : StdKernelDesc := match ent.desc with
            | .float64 .add => .float64 .mul
            | _ => .float64 .add
          let bad := { pp with stdKernels := pp.stdKernels.set idx ⟨ent.fnIdx, flipped⟩ h }
          !(FastInterp.checkPacked P bad)
        else false
    let pairs : List (UInt64 × UInt64) := [
      (0x0000000000000000, 0x0000000000000000),
      (0x0000000000000000, 0x3ff0000000000000),
      (0x3ff0000000000000, 0x3ff0000000000000),
      (0x3ff0000000000000, 0x4000000000000000),
      (0x3ff8000000000000, 0x4004000000000000),
      (0x0000000000000001, 0x0000000000000001),
      (0x000fffffffffffff, 0x0000000000000001),
      (0x3ff0000000000000, 0x3ca0000000000000),
      (0x3ff0000000000001, 0x3ca0000000000000),
      (0x7fefffffffffffff, 0x7fefffffffffffff),
      (0x7fefffffffffffff, 0x4000000000000000),
      (0x4024000000000000, 0x3fb999999999999a)
    ]
    let addOk := pairs.all fun (a, b) =>
      runAVMEmpty P "f64u_add" [a, b] == some [f64uAdd a b]
    let mulOk := pairs.all fun (a, b) =>
      runAVMEmpty P "f64u_mul" [a, b] == some [f64uMul a b]
    FastInterp.checkPacked P pp && FastInterp.verifySuperDead P pp && pp.dirtyOk &&
      nAddRB == 1 && nMulRB == 1 && nSub8 == 2 &&
      countOpcode pp 130 == 2 && tamperReject && addOk && mulOk

/-! ## 4. Exact `bnDivModCanonCode` (`op 129`) Post-6b `checkPacked` Hit & Tamper Rejection -/

#guard
  let P : FastInterp.Prog := {
    code := bnDivModCanonCode
    fns := #[{ entry := 0, codeLen := 85, arity := 6, retCount := 0, numSlots := 17 }]
    fnNames := #["bn_divmod"]
  }
  let pp := FastInterp.packProg P
  let badWords := if h : 0 < pp.words.size then pp.words.set 0 254 h else pp.words
  let bad := { pp with words := badWords }
  P.wf && progClosed P && checkBnDivModCanon P 0 &&
    findBnDivModFns P == #[0] &&
    countOpcode pp 129 == 1 &&
    FastInterp.checkPacked P pp && FastInterp.verifySuperDead P pp && pp.dirtyOk &&
    !(FastInterp.checkPacked P bad)

/-! ## 5. `BigNumGmp` & `LcnfC0BigNum` Exact Parity (`NatGcd`, `AddMul`, `Limb`, `NatDiv`) -/

-- `bignumFiOptMod` (BigNum suite / BigNumGmp): 5/5 Limb (op 128), 1/1 NatGcd (subop 5),
-- 10/10 AddMul (subop 9), 24/24 Mem (subop 0) = 35/35 op 130 + `checkNatDivStructural`!
#guard
  suiteParityOk bignumFiOptMod 5 35 0 1 10 &&
  match compileRB64Pack bignumFiOptMod with
  | none => false
  | some (P, pp) =>
    let ngFns := findBnNatGcdFns P
    let tamperNatGcd :=
      match pp.stdKernels.findIdx? (fun e => e.desc.subop == 5) with
      | none => false
      | some idx =>
        if h : idx < pp.stdKernels.size then
          let ent := pp.stdKernels[idx]
          let bad := { pp with stdKernels := pp.stdKernels.set idx ⟨ent.fnIdx, .float64 .add⟩ h }
          !(FastInterp.checkPacked P bad)
        else false
    ngFns.size == 1 && checkNatDivStructural P &&
      (recognizeProgAddMul P).size == 10 && tamperNatGcd

-- `bignumFiMod` (`fiPrepassNoInl`): 5/5 Limb, 10/10 AddMul, 23/23 op 130 + `checkNatDivStructural`.
#guard
  let m := fiPrepassNoInl bignumFiMod
  suiteParityOk m 5 23 0 0 10 &&
  match compileRB64Pack m with
  | some (P, _) => checkNatDivStructural P
  | none => false

-- `LcnfC0BigNum` (`rtR0R1Mod` raw and `fiPrepassNoInl`): 5/5 Limb + 10/10 AddMul + 20/20 op 130.
#guard
  let rtR0R1Mod : Module :=
    { fns := rtR0_fns ++ rtR1_fns, externs := [], exits := ["lcnf_panic"] }
  suiteParityOk rtR0R1Mod 5 10 0 0 0 &&
  suiteParityOk (fiPrepassNoInl rtR0R1Mod) 5 20 0 0 10

/-! ## 6. Full 8-Suite Kernel Census Parity Against Post-6b `checkPacked` (`verifySuperDead`) -/

-- Collatz & UnionFind
#guard
  let ufMod : Module :=
    { fns := LeanQbe.T.Examples.UnionFind.ufFns, externs := [], exits := [] }
  suiteParityOk (fiPrepassNoInl collatzFiMod) 0 0 0 0 0 &&
  suiteParityOk (fiPrepassNoInl ufMod) 0 0 0 0 0

-- LRAT (`InlinePolicy.b5`) & Arisca (`ariscaFiPlan`)
#guard
  let lratMod := fiPrepassPar (policyToInlPlan InlinePolicy.b5 lratBytesModule) lratBytesModule
  let ariscaMod := fiPrepassPar ariscaFiPlan ariscaFiMod
  suiteParityOk lratMod 0 25 0 0 0 &&
  suiteParityOk ariscaMod 0 40 0 0 0

-- Kissat (`kissatFiPlan`): 2/2 Float64 (`subop 8`), 188/188 op 130!
#guard
  suiteParityOk (fiPrepassPar kissatFiPlan kissatFiMod) 0 188 2 0 0

-- Bitblast (`stageBvMod`) & Cec (`stageCecMod`): 2/2 Float64 (`subop 8`), 202/202 op 130 each!
#guard
  let bvMod : Module :=
    let kInl := LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
      LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan.fullPlan
    let kb : Module := {
      fns := kInl.fns ++ LeanQbe.T.Examples.Bitblast.Src.Full.bitblastModule.fns
      externs := []
      exits := []
    }
    let m0 := bvFiModOf kb
    let plan := mergeInlPlan (policyToInlPlan (InlinePolicy.const 40) m0)
      [("bv_dimacs_write", ["bv_write_lit"])]
    fiPrepassPar plan m0
  let cecMod : Module :=
    let m0 := cecFiModOf LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinkedMod
    fiPrepassPar (policyToInlPlan (InlinePolicy.const 40) m0) m0
  suiteParityOk bvMod 0 202 2 0 0 &&
  suiteParityOk cecMod 0 202 2 0 0

end LeanQbeTest.T.FastInterp.RB64KernelParityTest
