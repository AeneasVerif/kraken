/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeAttest
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
public import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectFlat
import LeanQbeTest.T.GrindDirectLinarith.Real
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeAttest
meta import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
meta import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectFlat
meta import LeanQbeTest.T.GrindDirectLinarith.Real
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unconditional Attested `LFK1-Direct` Open-Term Refutation (`AttestGrindDirectTest`)

Discharges `hObs : lfkDirectPost ...` **live** via `LeanQbe.Attest.runExec` against the closed
x86-64 `lfkDirectReal : Realization byteSem lfkDirectFlatUnit` (`0` certificates from Lean,
`0` explicit `hObs` hypotheses), producing `test_lfk_direct_open_term_attested` over arbitrary
`[IntModule α] [OrderedAdd α]` with axioms restricted to `std3` + the narrow `_native_obs`
(or `_interp_obs` on non-x86-64 / W^X fallback) observation axiom.
-/

set_option autoImplicit false

namespace AttestGrindDirectTest

open Lean.Grind Lean.Grind.Linarith
open LeanQbe.T LeanQbe.T.Native LeanQbe.Attest
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.WasmHost
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect

set_option maxRecDepth 8192 in
/-- Pre-proved first-order `TFlat` `opsDet` certificate for `lfkDirectFlatUnit` (`O(1)` lookup). -/
@[qbe_ops_det lfkDirectFlatUnit] public theorem lfkDirectFlatUnit_opsDet :
    lfkDirectFlatUnit.mod.opsDet = true :=
  qbeUnit_opsDet_of_flatFns lfkDirectFlatUnit lfkDirectFlat.flatFns rfl rfl

private abbrev cycle3Words : List (BitVec 64) :=
  [BitVec.ofNat 64 (lfkMagic + 3 * 2 ^ 32), BitVec.ofNat 64 (3 + 9 * 2 ^ 32),
   BitVec.ofNat 64 (0 + 3 * 256), 0#64, 3#64, 1#64, 18446744073709551614#64,
     2#64, 18446744073709551615#64,
   BitVec.ofNat 64 (0 + 3 * 256), 1#64, 3#64, 2#64, 18446744073709551614#64,
     0#64, 18446744073709551615#64,
   BitVec.ofNat 64 (1 + 3 * 256), 2#64, 3#64, 0#64, 18446744073709551614#64,
     1#64, 18446744073709551615#64]

private abbrev sampleDirectProbSB : SizedBytes :=
  ⟨184, streamOf (cycle3Words ++ [1#64])⟩

private abbrev emptySB : SizedBytes := ⟨0, 1⟩

private meta def cycle3ProbBA : ByteArray :=
  encodeLfkProb 3
    [ ⟨.le, [⟨0, 3⟩, ⟨1, -2⟩, ⟨2, -1⟩]⟩,
      ⟨.le, [⟨1, 3⟩, ⟨2, -2⟩, ⟨0, -1⟩]⟩,
      ⟨.lt, [⟨2, 3⟩, ⟨0, -2⟩, ⟨1, -1⟩]⟩ ]

private meta def cycle3SatBA : ByteArray :=
  encodeLfkProb 3
    [ ⟨.le, [⟨0, 3⟩, ⟨1, -2⟩, ⟨2, -1⟩]⟩,
      ⟨.le, [⟨1, 3⟩, ⟨2, -2⟩, ⟨0, -1⟩]⟩,
      ⟨.le, [⟨2, 3⟩, ⟨0, -2⟩, ⟨1, -1⟩]⟩ ]

syntax (name := execLfkDirectCycle3) "exec_lfk_direct_cycle3" : tactic

public meta section
open Lean Meta Elab Tactic in
@[tactic execLfkDirectCycle3] def elabExecLfkDirectCycle3 : Tactic := fun _ => do
  let wl := lfkDirectWorkBytes 3 1
  let procE := mkApp (mkConst ``lfkDirectFlatProc) (mkNatLit wl)
  let (res, hPost) ← runExec procE #[cycle3ProbBA, ByteArray.empty]
  unless res.rc == 1 do
    throwError "exec_lfk_direct_cycle3: expected rc=1, got {res.rc}"
  let goal ← getMainGoal
  let ty ← inferType hPost
  unless ← isDefEq (← goal.getType) ty do
    throwError "exec_lfk_direct_cycle3: proof type{indentExpr ty}\ndoes not match goal"
  goal.assign hPost
end

/-- Unconditional zero-`hObs` `LFK1-Direct` open-term refutation over arbitrary `[IntModule α]`:
executes `lfkDirectFlatProc` live via `LeanQbe.Attest.runExec` on `lfkDirectReal` (zero
certificate from Lean, zero `hObs` hypothesis) and bridges to `False` via `lfk_direct_unsat_sound`
and `hypsHoldK`. -/
public theorem test_lfk_direct_open_term_attested {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (x0 x1 x2 : α)
    (h0 : (3 : Int) • x0 ≤ (2 : Int) • x1 + x2)
    (h1 : (3 : Int) • x1 ≤ (2 : Int) • x2 + x0)
    (h2 : (3 : Int) • x2 < (2 : Int) • x0 + x1) : False := by
  have hObs : lfkDirectPost (sizedInputs #[sampleDirectProbSB, emptySB])
      { rc := 1#64, outs := sizedOutputs #[] } := by
    exec_lfk_direct_cycle3
  let ctx : Context α := .branch 1 (.leaf x0) (.branch 2 (.leaf x1) (.leaf x2))
  refine lfk_direct_unsat_sound hObs rfl ctx ?_
  show (3 : Int) • x0 + ((-2 : Int) • x1 + ((-1 : Int) • x2 + 0)) ≤ 0 ∧
       (3 : Int) • x1 + ((-2 : Int) • x2 + ((-1 : Int) • x0 + 0)) ≤ 0 ∧
       (3 : Int) • x2 + ((-2 : Int) • x0 + ((-1 : Int) • x1 + 0)) < 0 ∧ True
  exact ⟨lfk_norm_le_3_2_1 h0, lfk_norm_le_3_2_1 h1, lfk_norm_lt_3_2_1 h2, trivial⟩

#print axioms test_lfk_direct_open_term_attested

meta section
open Lean Meta Elab LeanQbe.Native

run_meta do
  let wxMode := (← IO.getEnv "LEANQBE_EXPECT_WX_FALLBACK").isSome
  let onHost := hostArch? == some .x86_64
  let env ← getEnv
  let found := findNativeRealization? env ``lfkDirectFlatUnit .x86_64
  unless found == some ``LeanQbeTest.T.GrindDirectLinarith.Real.lfkDirectReal do
    throwError "expected findNativeRealization? = lfkDirectReal, got {found}"

  let vk ← isVerifiedKernelMode
  let axs ← collectAxioms ``test_lfk_direct_open_term_attested
  if vk then
    for ax in axs do
      unless allowedStd3Axioms.contains ax do
        throwError "unexpected axiom outside std3: {ax} (all: {axs})"
    unless (← loadedImages) == 0 do
      throwError "expected loadedImages=0 under in-kernel Qbe3Wp JIT, got {← loadedImages}"
  else
    let isNatObs (n : Name) : Bool :=
      (n.toString.splitOn "_native_obs").length > 1 &&
      (n.toString.splitOn "_native_obs_unpinned").length == 1
    let isIntObs (n : Name) : Bool :=
      (n.toString.splitOn "_interp_obs").length > 1
    let obsAxs := axs.filter fun n => isNatObs n || isIntObs n
    unless obsAxs.size == 1 do
      throwError "expected exactly 1 narrow observation axiom, got {obsAxs} (all: {axs})"
    for ax in axs do
      unless allowedStd3Axioms.contains ax || obsAxs.contains ax do
        throwError "unexpected axiom outside std3 + obs: {ax}"
    let some ax := obsAxs[0]? | throwError "missing observation axiom"
    let some ci := env.find? ax | throwError "{ax}: missing axiom"
    unless ci.isAxiom do throwError "{ax}: expected axiom"
    if onHost && !wxMode then
      unless isNatObs ax do throwError "expected _native_obs on x86-64 host, got {axs}"
      unless ci.type.getAppFn.isConstOf ``CodeImage.Returns do
        throwError "{ax}: expected CodeImage.Returns, got {ci.type}"
      unless (← loadedImages) == 1 do
        throwError "expected loadedImages=1 on native x86-64 run, got {← loadedImages}"
    else
      unless isIntObs ax do throwError "expected _interp_obs fallback, got {axs}"
      let (``Eq, #[_, lhs, _]) := ci.type.getAppFnArgs
        | throwError "{ax}: expected Eq interp observation axiom, got {ci.type}"
      unless lhs.getAppFn.isConstOf ``interpFlatNatResult do
        throwError "{ax}: expected interpFlatNatResult LHS, got {lhs}"
      unless (← loadedImages) == 0 do
        throwError "expected loadedImages=0 on interp fallback, got {← loadedImages}"

  -- Negative SAT probe (0 axioms minted): replacing `<` with `≤` must reject (`rc = 0`).
  let wl := lfkDirectWorkBytes 3 1
  let procE := mkApp (mkConst ``lfkDirectFlatProc) (mkNatLit wl)
  let satRes ← probeExec procE #[cycle3SatBA, ByteArray.empty]
  unless satRes.rc == 0 do
    throwError "SAT cycle3 must be rejected (rc=0), got rc={satRes.rc}"

  logInfo m!"AttestGrindDirectTest: PASS (vk={vk}, onHost={onHost}, wxMode={wxMode}, \
    loadedImages={← loadedImages})"

end

end AttestGrindDirectTest
