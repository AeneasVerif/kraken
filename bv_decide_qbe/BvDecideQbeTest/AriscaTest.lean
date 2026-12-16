module

public import BvDecideQbe
public import BvDecideQbe.AriscaRunExec
public import BvDecideQbe.FFI
public import BvDecideQbe.Encode
public import BvDecideQbe.Prover
public import BvDecideQbe.Cegar
public import BvDecideQbeTest.TestCommon
public meta import LeanQbeAttest
public meta import BvDecideQbe.AriscaRunExec
public meta import BvDecideQbe.BvSolveRunExec
public meta import BvDecideQbe.FFI
public meta import BvDecideQbe.Encode
public meta import BvDecideQbe.Prover
public meta import BvDecideQbe.Cegar
public meta import BvDecideQbeTest.TestCommon

/-!
# End-to-End `runExec`-Backed ARiSCA Integration & Safety Suite (`BvDecideQbeTest.AriscaTest`)

Verifies the `LeanQbe.Attest.runExec` (`shippedAriscaWasmUnit`) ARiSCA stack in-process (`0`
`@[extern]` ARiSCA shims):
1. `mul_comm`, `mba_mul`, and radix-4 `booth4` proved via
   `bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf` routed through
   `LeanQbe.Attest.runExec` on `shippedAriscaWasmUnit`, with strict axiom audits
   (`<= std3 + LeanQbeAttest`, ZERO `_leanqbe.bv_solve.ax`), scaling through 32/64-bit miters
   whenever a host `@[native_realization]` (`shippedAriscaRealX64`) is registered.
2. `set_option bv_decide_qbe.arisca true` ambient toggle & side-condition hypothesis soundness.
3. Repeated-call `LeanQbe.Attest` `Code.load` / `FlatModule` cache reuse (`loadedImages` stable,
   `0` reload churn across repeated calls).
4. Fast nonequivalent design bailout (`simCex` `< 2 s` CEX + ARiSCA internal `sim_finds_cex`
   via `probeExec` with `0` axioms).
5. Tier capping by `maxWorkBytes` and fail-closed rejection on malformed `BVP1` & non-miters.
-/

set_option autoImplicit false
set_option Elab.async false

public section

namespace BvDecideQbeTest.AriscaTest

open BvDecideQbe

/-! ## 1. Pure-BitVec Hardware Radix-4 Booth Multiplier (`booth4Mul`) -/

/-- Sign-extend bit `k` of `b` into an all-0s / all-1s `BitVec w` mask (pure `BVExpr`). -/
@[inline] def bitMask {w : Nat} (b : BitVec w) (k : Nat) : BitVec w :=
  BitVec.signExtend w (BitVec.extractLsb' k 1 b)

/-- One hardware radix-4 Booth partial-product step from all-0s/all-1s bit masks `(b1, b0, m1)`. -/
@[inline] def booth4Step {w : Nat} (a b1 b0 m1 : BitVec w) (shift : Nat) : BitVec w :=
  let oneMask := b0 ^^^ m1
  let twoMask := (b1 ^^^ b0) &&& (~~~oneMask)
  let mag := (a &&& oneMask) ||| ((a <<< 1) &&& twoMask)
  let pp := (mag ^^^ b1) + (b1 &&& 1#w)
  pp <<< shift

/-- Unrolled radix-4 Booth multiplier over `k` 2-bit digit groups (`2 * k = w`). -/
def booth4Loop {w : Nat} (a b : BitVec w) (k : Nat) : BitVec w :=
  Nat.rec (0#w)
    (fun j ih =>
      let m1 := if j == 0 then 0#w else bitMask b (2 * j - 1)
      let b0 := bitMask b (2 * j)
      let b1 := bitMask b (2 * j + 1)
      ih + booth4Step a b1 b0 m1 (2 * j))
    k

/-- Radix-4 Booth multiplier for even width `w` (`booth4Mul a b = a * b`). -/
def booth4Mul {w : Nat} (a b : BitVec w) : BitVec w :=
  booth4Loop a b (w / 2)

/-! ## 2. Tactic End-to-End Theorems (`runExec` in both `.native` and `.interp` modes) -/

theorem mul_comm_8 (a b : BitVec 8) : a * b = b * a := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem mul_comm_16 (a b : BitVec 16) : a * b = b * a := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem mba_mul_8 (a b c : BitVec 8) :
    ((a ^^^ b) + 2#8 * (a &&& b)) * c = a * c + b * c := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem booth4_8 (a b : BitVec 8) : booth4Mul a b = a * b := by
  simp only [booth4Mul, booth4Loop, booth4Step, bitMask]
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

section AmbientOptionTest
set_option bv_decide_qbe.arisca true

theorem mul_comm_16_ambient (a b : BitVec 16) : a * b = b * a := by
  bv_decide_qbe (ariscaProbeMs := some 0) -acNf

/-- Hypothesis-guarded goal must not drop side conditions when `arisca` is active. -/
theorem hyp_guarded_mul_16 (a b : BitVec 16) (h : a = 1#16) : a * b = b := by
  bv_decide_qbe -acNf

end AmbientOptionTest

end BvDecideQbeTest.AriscaTest

end

meta section

namespace BvDecideQbeTest.AriscaTest

open Lean
open Lean.Meta
open Lean.Meta.Tactic.BVDecide
open Std.Tactic.BVDecide
open BvDecideQbe
open BvDecideQbe.AriscaRunExecBridge
open BvDecideQbe.AriscaRunExec
open BvDecideQbeTest.TestCommon

/-! ## 3. Programmatic `runExec` / `probeExec`, Image-Cache Reuse, Bailout & Rejection Tests -/

private def mkMulCommExpr (w : Nat) : BVLogicalExpr :=
  let a : BVExpr w := .var 0
  let b : BVExpr w := .var 1
  .not (.literal (.bin (.bin a .mul b) .eq (.bin b .mul a)))

private def mkAddCommExpr (w : Nat) : BVLogicalExpr :=
  let a : BVExpr w := .var 0
  let b : BVExpr w := .var 1
  .not (.literal (.bin (.bin a .add b) .eq (.bin b .add a)))

private def mkBuggyMulExpr (w : Nat) : BVLogicalExpr :=
  let a : BVExpr w := .var 0
  let b : BVExpr w := .var 1
  .not (.literal (.bin (.bin a .mul b) .eq (.bin (.bin b .mul a) .add (.const (1#w)))))

private def encodeBytes! (label : String) (e : BVLogicalExpr) : IO ByteArray := do
  let some enc := BvDecideQbe.encode e
    | throw (IO.userError s!"{label}: BVP1 encode failed")
  return enc.bytes

private def runMetaGoal (prop : Expr) (qbeCtx : QbeContext) :
    MetaM (Except CounterExample CegarResult) := do
  let mvar ← mkFreshExprMVar prop
  let tacticCtx := mkQbeTacticContext { acNf := false }
  withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
    withAriscaRunExecHook ariscaRunExecProverHook <|
      runPlainGrindM <| bvDecideQbe' (.mvarIdTarget mvar.mvarId!) tacticCtx qbeCtx

private def assertUsesAttestNotBvSolve (thmName : Name) : CoreM Unit := do
  assertOnlyAttestOrStd3Axioms thmName
  let axs ← collectAxioms thmName
  let hasAttestAx := axs.any fun nm =>
    let s := nm.toString
    s.contains "_interp_obs" || s.contains "_native_obs"
  assertTrue s!"{thmName}: must use LeanQbeAttest observation axiom (not rfl/acNf)" hasAttestAx

private def runAllCore : CoreM Unit := do
  let hasNat ← MetaM.run' hostHasNativeAriscaRealization
  -- 1. Axiom audit across all universal ARiSCA theorems
  --    (0 `_leanqbe.bv_solve.ax` conclusion axioms; strictly `<= std3 + LeanQbeAttest`).
  let thms : Array Name := #[
    ``mul_comm_8, ``mul_comm_16, ``mba_mul_8, ``booth4_8, ``mul_comm_16_ambient
  ]
  let allAxs ← collectAxiomsBatch (thms.push ``hyp_guarded_mul_16)
  for i in [:thms.size] do
    let nm := thms[i]!
    let axs := allAxs[i]!
    checkAttestOrStd3AxiomList nm axs
    let hasAttestAx := axs.any fun a =>
      let s := a.toString
      s.contains "_interp_obs" || s.contains "_native_obs"
    assertTrue s!"{nm}: must use LeanQbeAttest observation axiom (not rfl/acNf)" hasAttestAx
  checkAttestOrStd3AxiomList ``hyp_guarded_mul_16 allAxs[thms.size]!

  -- 2. Repeated-call `probeExec` & `Code.load` image cache reuse (0 reload churn, 0 axioms)
  MetaM.run' do
    resetAriscaStats
    let pAdd8 ← encodeBytes! "add8" (mkAddCommExpr 8)
    let pMul8 ← encodeBytes! "mul8" (mkMulCommExpr 8)
    let pMul16 ← encodeBytes! "mul16" (mkMulCommExpr 16)

    let attBeforeProbe := countAttestObsAxioms (← getEnv)
    let (ok1, _, att1) ← solveBVBytesAriscaWithStats pMul8
    assertTrue s!"reuse call 1 (mul8) accepted (att={att1})" ok1
    let imgsAfter1 ← LeanQbe.Attest.loadedImages
    for (lbl, prog) in #[("mul8_2", pMul8), ("mul16", pMul16), ("add8", pAdd8)] do
      let (ok, _, _) ← solveBVBytesAriscaWithStats prog
      assertTrue s!"reuse call {lbl} accepted" ok
    if hasNat then
      let pMul32 ← encodeBytes! "mul32" (mkMulCommExpr 32)
      let pMul64 ← encodeBytes! "mul64" (mkMulCommExpr 64)
      assertTrue "native probeExec mul_comm_32 accepted" (← solveBVBytesArisca pMul32)
      assertTrue "native probeExec mul_comm_64 accepted" (← solveBVBytesArisca pMul64)
    let imgsAfterAll ← LeanQbe.Attest.loadedImages
    assertTrue s!"Code.load image cache reused across ARiSCA calls ({imgsAfter1} == {imgsAfterAll})"
      (imgsAfter1 == imgsAfterAll)
    let stReuse ← getAriscaStats
    assertTrue s!"accepts >= 4 (got {stReuse.accepts})" (stReuse.accepts >= 4)
    assertTrue "probeExec calls minted 0 attest axioms"
      (countAttestObsAxioms (← getEnv) == attBeforeProbe)

    -- 3. Tier capping by QbeContext.maxWorkBytes
    let cap64 : UInt64 := 64 * 1024 * 1024
    let tiers64 := cappedAriscaTiers cap64
    assertTrue "cappedAriscaTiers(64MiB) non-empty" (!tiers64.isEmpty)
    for t in tiers64 do
      assertTrue s!"tier memCap <= 64MiB ({t.memCapBytes})" (t.memCapBytes <= cap64)
      assertTrue s!"tier work <= 64MiB ({t.workBytes})" (t.workBytes <= cap64)
    let (okCap, workCapUsed, _) ← solveBVBytesAriscaWithStats pMul8 (32 * 1024 * 1024)
    assertTrue s!"32MiB-capped mul8 accepted (work={workCapUsed})"
      (okCap && workCapUsed <= 32 * 1024 * 1024)

    -- 4. Non-equivalent design fast bailout (simCex + ARiSCA internal sim_finds_cex)
    let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let badMul64Prop ← withLocalDeclD `a bv64Ty fun a =>
      withLocalDeclD `b bv64Ty fun b => do
        let ab ← mkAppM ``HMul.hMul #[a, b]
        let ba ← mkAppM ``HMul.hMul #[b, a]
        let one64 ← mkAppOptM ``OfNat.ofNat #[some bv64Ty, some (mkNatLit 1), none]
        let rhs ← mkAppM ``HAdd.hAdd #[ba, one64]
        mkForallFVars #[a, b] (← mkEq ab rhs)
    let axBefore := countBvSolveAxioms (← getEnv)
    let attestBefore := countAttestObsAxioms (← getEnv)
    let callsBefore := (← getAriscaStats).calls
    let t0 ← IO.monoNanosNow
    let resBad ← runMetaGoal badMul64Prop {
      acNf := false
      features := { arisca := true, ariscaProbeMs := 0, simCex := true }
    }
    let dtMs := (← IO.monoNanosNow) - t0
    match resBad with
    | .error cex =>
      assertTrue "nonequiv 64-bit mul CEX non-empty" (!cex.equations.isEmpty)
    | .ok _ => throwError "nonequiv 64-bit mul unexpectedly proved UNSAT"
    assertTrue "nonequiv 64-bit mul emitted 0 bv_solve axioms"
      (countBvSolveAxioms (← getEnv) == axBefore)
    assertTrue "nonequiv 64-bit mul emitted 0 attest axioms"
      (countAttestObsAxioms (← getEnv) == attestBefore)
    assertTrue s!"simCex fast bailout skipped ARiSCA ({(← getAriscaStats).calls} == {callsBefore})"
      ((← getAriscaStats).calls == callsBefore)
    assertTrue s!"simCex fast bailout < 2000 ms (got {dtMs / 1000000} ms)"
      (dtMs < 2000 * 1000000)

    -- Side-condition soundness: false goal with hypothesis must NOT be accepted by ARiSCA
    let bv16Ty := mkApp (mkConst ``BitVec) (mkNatLit 16)
    let badHypProp ← withLocalDeclD `a bv16Ty fun a =>
      withLocalDeclD `b bv16Ty fun b => do
        let zero16 ← mkAppOptM ``OfNat.ofNat #[some bv16Ty, some (mkNatLit 0), none]
        let hTy ← mkEq a zero16
        withLocalDeclD `h hTy fun _ => do
          let ab ← mkAppM ``HMul.hMul #[a, b]
          mkForallFVars #[a, b] (← mkArrow hTy (← mkEq ab b))
    let resBadHyp ← runMetaGoal badHypProp {
      acNf := false
      features := { arisca := true, ariscaProbeMs := 0, simCex := false }
    }
    assertTrue "false hyp-guarded goal returns counterexample" (!resBadHyp.isOk)

    -- Direct `probeExec` nonequivalent bailout (internal Wasm `sim_finds_cex`) + recovery
    let pBad16 ← encodeBytes! "bad16" (mkBuggyMulExpr 16)
    let badOk16 ← solveBVBytesArisca pBad16 (64 * 1024 * 1024)
    assertTrue "probeExec rejects buggy mul16" (!badOk16)
    if hasNat then
      let pBad64 ← encodeBytes! "bad64" (mkBuggyMulExpr 64)
      assertTrue "native probeExec rejects buggy mul64"
        (!(← solveBVBytesArisca pBad64 (64 * 1024 * 1024)))
    let (okFailReused, _, _) ← solveBVBytesAriscaWithStats pMul16 (64 * 1024 * 1024)
    assertTrue "post-bailout solveBVBytesAriscaWithStats recovers on mul16" okFailReused
    assertTrue "image cache unchanged across bailout & recovery"
      ((← LeanQbe.Attest.loadedImages) == imgsAfterAll)

    -- 5. Invalid BVP1 & non-miter rejection
    assertTrue "bad magic rejected"
      (!(← solveBVBytesArisca (ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF])))
    assertTrue "solveBVProgArisca rejects bad magic"
      ((← solveBVProgArisca [0xDEADBEEF]).isNone)
    let nonMiter : BVLogicalExpr := .literal (.bin (.var 0 : BVExpr 8) .ult (.var 1 : BVExpr 8))
    let some nonMiterWords := BvDecideQbe.encodeWords nonMiter
      | throwError "encode nonMiter failed"
    assertTrue "solveBVProgArisca rejects non-miter"
      ((← solveBVProgArisca nonMiterWords).isNone)

  IO.println
    s!"AriscaTest: ALL PASSED (native={hasNat}, mul_comm+mba_mul+booth4, runExec/probeExec)"

#eval withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) runAllCore

end BvDecideQbeTest.AriscaTest

end
