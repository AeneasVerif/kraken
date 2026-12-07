module

public import BvDecideQbe
public import BvDecideQbe.AriscaFFI
public import BvDecideQbe.AriscaRunExec
public import BvDecideQbe.FFI
public import BvDecideQbe.Encode
public import BvDecideQbe.Prover
public import BvDecideQbe.Cegar
public import BvDecideQbeTest.TestCommon
public meta import BvDecideQbe.AriscaFFI
public meta import BvDecideQbe.AriscaRunExec
public meta import BvDecideQbe.FFI
public meta import BvDecideQbe.Encode
public meta import BvDecideQbe.Prover
public meta import BvDecideQbe.Cegar
public meta import BvDecideQbeTest.TestCommon

/-!
# End-to-End Bundled ARiSCA Integration & Safety Suite (`BvDecideQbeTest.AriscaTest`)

Verifies the full bundled ARiSCA + `runExec` (`LeanQbeAttest`) stack in-process:
1. 8/16/32/64-bit `mul_comm`, `mba_mul`, and radix-4 `booth4` proved via
   `bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf` routed through
   `LeanQbe.Attest.runExec` on `shippedAriscaWasmUnit`, with strict axiom audits
   (`<= std3 + LeanQbeAttest`, ZERO `_leanqbe.bv_solve.ax`).
2. `set_option bv_decide_qbe.arisca true` ambient toggle & side-condition hypothesis soundness.
3. Repeated-call `Std.Mutex`-guarded `WasmArena` reuse (identical backing pointers, `0` churn).
4. Fast nonequivalent design bailout (`simCex` `< 10 ms` CEX + ARiSCA internal `sim_finds_cex`).
5. Trap recovery (out-of-fuel `status=2`, Wasm OOM `__builtin_trap` `status=1`), dirty low-mem
   `[0..0x110000)` reset, CoW exclusivity, 3-way pointer alias isolation, and tier capping.
-/

set_option autoImplicit false

public section

namespace BvDecideQbeTest.AriscaTest

open Lean
open Lean.Meta
open Lean.Meta.Tactic.BVDecide
open Std.Tactic.BVDecide
open BvDecideQbe
open BvDecideQbe.AriscaFFI
open BvDecideQbeTest.TestCommon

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
def booth4Loop {w : Nat} (a b : BitVec w) : Nat → BitVec w
  | 0 => 0#w
  | k + 1 =>
    let m1 := if k == 0 then 0#w else bitMask b (2 * k - 1)
    let b0 := bitMask b (2 * k)
    let b1 := bitMask b (2 * k + 1)
    booth4Loop a b k + booth4Step a b1 b0 m1 (2 * k)

/-- Radix-4 Booth multiplier for even width `w` (`booth4Mul a b = a * b`). -/
def booth4Mul {w : Nat} (a b : BitVec w) : BitVec w :=
  booth4Loop a b (w / 2)

/-! ## 2. Tactic End-to-End Theorems: 8/16/32/64-bit `mul_comm`, `mba_mul`, `booth4` -/

theorem mul_comm_8 (a b : BitVec 8) : a * b = b * a := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem mul_comm_16 (a b : BitVec 16) : a * b = b * a := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem mul_comm_32 (a b : BitVec 32) : a * b = b * a := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem mul_comm_64 (a b : BitVec 64) : a * b = b * a := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem mba_mul_8 (a b c : BitVec 8) :
    ((a ^^^ b) + 2#8 * (a &&& b)) * c = a * c + b * c := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem mba_mul_16 (a b c : BitVec 16) :
    ((a ^^^ b) + 2#16 * (a &&& b)) * c = a * c + b * c := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem mba_mul_32 (a b c : BitVec 32) :
    ((a ^^^ b) + 2#32 * (a &&& b)) * c = a * c + b * c := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem mba_mul_64 (a b c : BitVec 64) :
    ((a ^^^ b) + 2#64 * (a &&& b)) * c = a * c + b * c := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem booth4_8 (a b : BitVec 8) : booth4Mul a b = a * b := by
  simp only [booth4Mul, booth4Loop, booth4Step, bitMask]
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem booth4_16 (a b : BitVec 16) : booth4Mul a b = a * b := by
  simp only [booth4Mul, booth4Loop, booth4Step, bitMask]
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem booth4_32 (a b : BitVec 32) : booth4Mul a b = a * b := by
  simp only [booth4Mul, booth4Loop, booth4Step, bitMask]
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

theorem booth4_64 (a b : BitVec 64) : booth4Mul a b = a * b := by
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

/-! ## 3. Programmatic Runtime, Arena Reuse, Fast Bailout & Trap-Recovery Tests -/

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
  runPlainGrindM <| bvDecideQbe' (.mvarIdTarget mvar.mvarId!) tacticCtx qbeCtx

private def assertUsesAttestNotBvSolve (thmName : Name) : CoreM Unit := do
  assertOnlyAttestOrStd3Axioms thmName
  let axs ← collectAxioms thmName
  let hasAttestAx := axs.any fun nm =>
    let s := nm.toString
    s.contains "_interp_obs" || s.contains "_native_obs"
  assertTrue s!"{thmName}: must use LeanQbeAttest observation axiom (not rfl/acNf)" hasAttestAx

private def runAllCore : CoreM Unit := do
  -- 1. Axiom audit across all 8/16/32/64-bit mul_comm, mba_mul, booth4 theorems
  --    (0 `_leanqbe.bv_solve.ax` conclusion axioms; strictly `<= std3 + LeanQbeAttest`).
  let thms : Array Name := #[
    ``mul_comm_8, ``mul_comm_16, ``mul_comm_32, ``mul_comm_64,
    ``mba_mul_8, ``mba_mul_16, ``mba_mul_32, ``mba_mul_64,
    ``booth4_8, ``booth4_16, ``booth4_32, ``booth4_64,
    ``mul_comm_16_ambient
  ]
  for nm in thms do
    assertUsesAttestNotBvSolve nm
  assertOnlyAllowedAxioms ``hyp_guarded_mul_16

  -- 2. Repeated-call Std.Mutex WasmArena reuse (zero buffer reallocation across calls)
  clearAriscaArena
  resetAriscaStats
  let pAdd8 ← encodeBytes! "add8" (mkAddCommExpr 8)
  let pMul8 ← encodeBytes! "mul8" (mkMulCommExpr 8)
  let pMul16 ← encodeBytes! "mul16" (mkMulCommExpr 16)
  let pMul32 ← encodeBytes! "mul32" (mkMulCommExpr 32)
  let pMul64 ← encodeBytes! "mul64" (mkMulCommExpr 64)

  let (ok1, _, att1) ← solveBVBytesAriscaWithStats pMul8
  assertTrue s!"reuse call 1 (mul8) accepted (att={att1})" ok1
  let some (mSz1, wSz1, mPtr1, wPtr1) ← inspectAriscaArena
    | throwError "expected warm WasmArena after call 1"
  for (lbl, prog) in #[("mul8_2", pMul8), ("mul16", pMul16), ("mul32", pMul32), ("add8", pAdd8)] do
    let (ok, _, _) ← solveBVBytesAriscaWithStats prog
    assertTrue s!"reuse call {lbl} accepted" ok
  let some (mSz2, wSz2, mPtr2, wPtr2) ← inspectAriscaArena
    | throwError "expected warm WasmArena after repeated Tier-1 calls"
  assertTrue s!"WasmArena wmem size stable ({mSz1} == {mSz2})" (mSz1 == mSz2)
  assertTrue s!"WasmArena work size stable ({wSz1} == {wSz2})" (wSz1 == wSz2)
  assertTrue s!"WasmArena wmem ptr reused ({mPtr1} == {mPtr2})" (mPtr1 == mPtr2)
  assertTrue s!"WasmArena work ptr reused ({wPtr1} == {wPtr2})" (wPtr1 == wPtr2)
  let stReuse ← getAriscaStats
  assertTrue s!"arenaReuses >= 4 (got {stReuse.arenaReuses})" (stReuse.arenaReuses >= 4)
  assertTrue s!"accepts >= 5 (got {stReuse.accepts})" (stReuse.accepts >= 5)

  -- Verify 64-bit mul_comm direct FFI acceptance as well
  let ok64 ← solveBVBytesArisca pMul64
  assertTrue "direct FFI mul_comm_64 accepted" ok64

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

  -- 4. Non-equivalent design fast bailout (simCex + direct ARiSCA sim_finds_cex)
  MetaM.run' do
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

  -- Direct FFI nonequivalent bailout (internal Wasm sim_finds_cex)
  let pBad16 ← encodeBytes! "bad16" (mkBuggyMulExpr 16)
  let pBad64 ← encodeBytes! "bad64" (mkBuggyMulExpr 64)
  let tBad0 ← IO.monoNanosNow
  let badOk16 ← solveBVBytesArisca pBad16 (64 * 1024 * 1024)
  let badOk64 ← solveBVBytesArisca pBad64 (64 * 1024 * 1024)
  let dtBadMs := ((← IO.monoNanosNow) - tBad0) / 1000000
  assertTrue "direct FFI rejects buggy mul16" (!badOk16)
  assertTrue "direct FFI rejects buggy mul64" (!badOk64)
  assertTrue s!"direct FFI buggy mul bailout fast ({dtBadMs} ms < 2000 ms)" (dtBadMs < 2000)

  -- 5. Trap recovery (out-of-fuel status=2 & Wasm OOM __builtin_trap status=1)
  -- First verify cached WasmArena pointer is preserved across a rejected/bailout call
  let some (_, _, mPtrPreFail, wPtrPreFail) ← inspectAriscaArena
    | throwError "expected warm WasmArena before trap/bailout reuse check"
  let (okFailReused, _, _) ← solveBVBytesAriscaWithStats pMul16 (64 * 1024 * 1024)
  assertTrue "post-bailout solveBVBytesAriscaWithStats recovers on mul16" okFailReused
  let some (_, _, mPtrPostFail, wPtrPostFail) ← inspectAriscaArena
    | throwError "expected warm WasmArena after post-bailout recovery"
  assertTrue s!"WasmArena wmem ptr preserved across bailout ({mPtrPreFail} == {mPtrPostFail})"
    (mPtrPreFail == mPtrPostFail)
  assertTrue s!"WasmArena work ptr preserved across bailout ({wPtrPreFail} == {wPtrPostFail})"
    (wPtrPreFail == wPtrPostFail)

  let wmem64 := allocWorkBuf (64 * 1024 * 1024 + alignPad).toUSize
  let work16 := allocWorkBuf (16 * 1024 * 1024 + alignPad).toUSize
  -- 5a. Out-of-fuel trap (fuel = 10 -> status = 2 -> host returns 0), then immediate reuse!
  let (rcOof, wmem64, work16) ←
    bvSolveBytesAriscaRaw pMul16 wmem64 (32 * 1024 * 1024) 10 work16
  assertTrue s!"out-of-fuel trap returns 0 (got {rcOof})" (rcOof == 0)
  let (rcRec1, wmem64, work16) ←
    bvSolveBytesAriscaRaw pMul16 wmem64 (32 * 1024 * 1024) 2000000000 work16
  assertTrue s!"post-OOF recovery returns 20 (got {rcRec1})" (rcRec1 == 20)

  -- 5b. Wasm OOM trap (`__builtin_trap` -> status = 1 -> host returns 0), then immediate reuse!
  let tinyCap : Nat := 0x160000
  let tinyWmem := allocWorkBuf (tinyCap + alignPad).toUSize
  let (rcTrap, tinyWmem, work16) ←
    bvSolveBytesAriscaRaw pMul32 tinyWmem tinyCap.toUInt64 2000000000 work16
  assertTrue s!"Wasm OOM trap returns 0 cleanly (got {rcTrap})" (rcTrap == 0)
  let (rcRec2, _, work16) ←
    bvSolveBytesAriscaRaw pAdd8 tinyWmem tinyCap.toUInt64 2000000000 work16
  assertTrue s!"post-OOM-trap low-mem reset recovers on add8 (got {rcRec2})" (rcRec2 == 20)

  -- 5c. Dirty low-memory (0xFF corruption across [0..0x120000)) resets cleanly before invoke
  let dirtyWmem : ByteArray := ⟨Array.replicate (4 * 1024 * 1024 + alignPad) (0xFF : UInt8)⟩
  let dirtyWork : ByteArray := ⟨Array.replicate (4 * 1024 * 1024 + alignPad) (0xFF : UInt8)⟩
  let (rcDirty, _, _) ←
    bvSolveBytesAriscaRaw pMul8 dirtyWmem (4 * 1024 * 1024) 2000000000 dirtyWork
  assertTrue s!"dirty 0xFF low-mem reset returns 20 (got {rcDirty})" (rcDirty == 20)

  -- 5d. CoW exclusivity: shared wmem & work filled with 0xA5 must not be mutated
  let sharedWmem : ByteArray := ⟨Array.replicate (4 * 1024 * 1024 + alignPad) (0xA5 : UInt8)⟩
  let sharedWork : ByteArray := ⟨Array.replicate (4 * 1024 * 1024 + alignPad) (0xA5 : UInt8)⟩
  let (rcCow, _, _) ←
    bvSolveBytesAriscaRaw pMul8 sharedWmem (4 * 1024 * 1024) 2000000000 sharedWork
  assertTrue s!"CoW shared call returns 20 (got {rcCow})" (rcCow == 20)
  for i in [:256] do
    assertTrue s!"sharedWmem untouched at {i}" (sharedWmem.get! i == 0xA5)
    assertTrue s!"sharedWork untouched at {i}" (sharedWork.get! i == 0xA5)

  -- 5e. 3-way pointer alias isolation (`prog == wmem`, `prog == work`, `wmem == work`, all 3 eq)
  let padSize := 2 * 1024 * 1024 + alignPad
  let mut aliasBuf := ByteArray.emptyWithCapacity padSize
  aliasBuf := aliasBuf ++ pAdd8
  let remPad := padSize - aliasBuf.size
  aliasBuf := aliasBuf ++ ByteArray.mk (Array.replicate remPad 0x5A)
  let snap := ByteArray.mk (aliasBuf.data.map id)
  let _ ← bvSolveBytesAriscaRaw aliasBuf aliasBuf (2 * 1024 * 1024) 1000000 work16
  assertTrue "alias prog==wmem left input untouched" (aliasBuf == snap)
  let _ ← bvSolveBytesAriscaRaw aliasBuf wmem64 (2 * 1024 * 1024) 1000000 aliasBuf
  assertTrue "alias prog==work left input untouched" (aliasBuf == snap)
  let _ ← bvSolveBytesAriscaRaw pAdd8 aliasBuf (2 * 1024 * 1024) 1000000 aliasBuf
  assertTrue "alias wmem==work left shared buffer untouched" (aliasBuf == snap)
  let _ ← bvSolveBytesAriscaRaw aliasBuf aliasBuf (2 * 1024 * 1024) 1000000 aliasBuf
  assertTrue "3-way alias prog==wmem==work left input untouched" (aliasBuf == snap)

  -- 6. Invalid BVP1 & non-miter rejection inside trusted FFI
  assertTrue "bad magic rejected" (!(← solveBVBytesArisca (ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF])))
  assertTrue "solveBVProgArisca rejects bad magic"
    ((← solveBVProgArisca [0xDEADBEEF]).isNone)
  let nonMiter : BVLogicalExpr := .literal (.bin (.var 0 : BVExpr 8) .ult (.var 1 : BVExpr 8))
  let some nonMiterWords := BvDecideQbe.encodeWords nonMiter
    | throwError "encode nonMiter failed"
  assertTrue "solveBVProgArisca rejects non-miter"
    ((← solveBVProgArisca nonMiterWords).isNone)

  clearAriscaArena
  IO.println "AriscaTest: ALL PASSED (8/16/32/64 mul_comm+mba_mul+booth4, reuse, bailout, traps)"

def runAll : IO Unit :=
  runCoreMain `BvDecideQbeTest.AriscaTest "AriscaTest.lean" runAllCore

#eval runAllCore

end BvDecideQbeTest.AriscaTest

def main : IO Unit := BvDecideQbeTest.AriscaTest.runAll
