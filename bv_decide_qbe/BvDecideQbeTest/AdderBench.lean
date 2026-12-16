module

public import BvDecideQbe
public import BvDecideQbe.Encode
public import BvDecideQbe.CecEncode
public import BvDecideQbe.CecHints
public import BvDecideQbe.CecFFI
public import BvDecideQbe.AriscaRunExec
public import BvDecideQbe.FFI
public import BvDecideQbe.Prover
public import BvDecideQbe.TacticImpl
public import BvDecideQbeTest.Adders
public import BvDecideQbeTest.AdderCircuits
public import BvDecideQbeTest.TestCommon
public meta import BvDecideQbe.Encode
public meta import BvDecideQbe.CecEncode
public meta import BvDecideQbe.CecHints
public meta import BvDecideQbe.CecFFI
public meta import BvDecideQbe.AriscaRunExec
public meta import BvDecideQbe.BvSolveRunExec
public meta import BvDecideQbe.FFI
public meta import BvDecideQbe.Prover
public meta import BvDecideQbe.TacticImpl
public meta import BvDecideQbeTest.AdderCircuits
public meta import BvDecideQbeTest.TestCommon

/-!
# 3-Way Adder Equivalence Scaling Benchmark (`BvDecideQbeTest.AdderBench`)

Benchmarks `bv_decide_qbe` (verified Kissat), `bv_decide_qbe.arisca` (`runExec` / `probeExec`
over `shippedAriscaWasmUnit` for `w <= 128`), and `bv_decide_qbe.cec` (`CecEncode` + `CecHints` +
`runExec` / `probeExec` over `cecUnit`) across parametric adder families (`8..4096` bits) plus
non-equivalent mutated designs (`bvClaBugCarry`, `bvKoggeStoneBugRare`, `bvCsaBrentKungBug`).
-/

set_option autoImplicit false
set_option Elab.async false

public section

namespace BvDecideQbeTest.AdderBench

open BvDecideQbe
open BvDecideQbeTest.Adders

/-! ## 1. Tactic-Level Equivalence Theorems (Kissat, ARiSCA `runExec`, CEC `runExec`) -/

theorem tactic_kissat_rca_ks_16 (a b : BitVec 16) : rcaAdd a b = koggeStoneAdd a b := by
  simp [rcaAdd, rcaSlice, fullAdder1, bit1,
    koggeStoneAdd, koggeStoneLoop, prefixStepUnmasked]
  bv_decide_qbe -acNf

theorem tactic_arisca_rca_ks_16 (a b : BitVec 16) : rcaAdd a b = koggeStoneAdd a b := by
  simp [rcaAdd, rcaSlice, fullAdder1, bit1,
    koggeStoneAdd, koggeStoneLoop, prefixStepUnmasked]
  bv_decide_qbe (arisca := true) (ariscaProbeMs := some 0) -acNf

theorem tactic_cec_rca_ks_16 (a b : BitVec 16) : rcaAdd a b = koggeStoneAdd a b := by
  simp [rcaAdd, rcaSlice, fullAdder1, bit1,
    koggeStoneAdd, koggeStoneLoop, prefixStepUnmasked]
  cec_decide

theorem tactic_cec_cla_csel_32 (a b : BitVec 32) : claAdd a b = cselAdd a b := by
  simp [claAdd, claSlice, claGP, gpOp1,
    cselAdd, cselCore, rcaSlice, fullAdder1, muxBV, mux1, bit1]
  cec_decide

theorem tactic_cec_cselks_hcrip_32 (a b : BitVec 32) :
    cselKoggeStoneAdd a b 8 = hanCarlsonRippleAdd a b := by
  simp [cselKoggeStoneAdd, cselKoggeStoneCore, koggeStoneSlice, koggeStoneLoop,
    hanCarlsonRippleAdd, hanCarlsonSlice, hcOddLoop, oddMask, evenGt0Mask, rcaSlice,
    fullAdder1, injectCin, prefixStepUnmasked, prefixStepMask, mkMask, mkMaskGo, bit1,
    muxBV, mux1]
  cec_decide

theorem tactic_cec_bks_cla_32 (a b : BitVec 32) :
    brentKungSkipAdd a b 4 = claAdd a b := by
  simp [brentKungSkipAdd, brentKungSkipCore, brentKungSlice, bkUpLoop, bkDownLoop,
    bkUpMask, bkDownMask, blockProp, injectCin, claAdd, claSlice, claGP,
    gpOp1, prefixStepMask, mkMask, mkMaskGo, bit1]
  cec_decide

end BvDecideQbeTest.AdderBench

end

public meta section

namespace BvDecideQbeTest.AdderBench

open Lean
open Lean.Meta
open Std.Tactic.BVDecide
open BvDecideQbe
open BvDecideQbeTest.AdderCircuits
open BvDecideQbeTest.TestCommon

#eval show CoreM Unit from do
  assertOnlyAttestOrStd3AxiomsBatch #[
    ``tactic_kissat_rca_ks_16, ``tactic_arisca_rca_ks_16,
    ``tactic_cec_rca_ks_16, ``tactic_cec_cla_csel_32,
    ``tactic_cec_cselks_hcrip_32, ``tactic_cec_bks_cla_32
  ]
  IO.println "AdderBench tactic axiom check OK (6 theorems; all <= std3 + LeanQbeAttest)"

/-! ## 2. Structural 3-Way Benchmark Harness (`MetaM` via `probeExec`) -/

private def va (w : Nat) : BVExpr w := .var 0
private def vb (w : Nat) : BVExpr w := .var 1
private def vc (w : Nat) : BVExpr w := .var 2

/-- Run Kissat (`bv_solve_bytes`), ARiSCA (`probeExec` `shippedAriscaWasmUnit`, `w <= 128`),
and CEC (`probeExec` `cecUnit`) on one miter. -/
def benchOne {w : Nat} (label : String) (lhs rhs : BVExpr w)
    (runKissat : Bool := true) (runArisca : Bool := true) (runCec : Bool := true)
    (kissatTimeoutMs : Nat := 30000) : MetaM (Bool × Bool × Bool) := do
  let expr : BVLogicalExpr := .not (.literal (.bin lhs .eq rhs))
  let some encP := encodeForProver expr
    | throwError "encodeForProver failed on {label} w={w}"
  let some encB := encode expr
    | throwError "encode failed on {label} w={w}"
  let initWork := (estimateWorkSize encP.stats).toNat
  let mut kStr := "SKIP"
  let mut kOk := false
  if runKissat then
    let fuel := fuelOfMillis kissatTimeoutMs
    let t0 ← IO.monoNanosNow
    let out ← withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
      solveBVProgArrayWithStats encP.words initWork.toUInt64
        maxWorkBytes.toUInt64 fuel
    let t1 ← IO.monoNanosNow
    let ms := (t1 - t0) / 1000000
    kOk := match out.result with
      | .unsat _ | .sat _ => true
      | _ => false
    let tag := match out.result with
      | .unsat _ => "UNSAT"
      | .sat _ => "SAT"
      | .timeout => "TIMEOUT"
      | .workTooSmall => "OOM"
      | .unknown => "UNKNOWN"
    kStr := s!"{tag}({ms}ms)"

  let mut aStr := if w <= 128 then "SKIP" else "UNSUPPORTED(>128)"
  let mut aOk := false
  if runArisca && w <= 128 then
    let t0 ← IO.monoNanosNow
    let (acc, _, _) ← AriscaRunExec.solveBVBytesAriscaWithStats encB.bytes maxWorkBytes.toUInt64
    let t1 ← IO.monoNanosNow
    let ms := (t1 - t0) / 1000000
    aOk := acc
    aStr := if acc then s!"ACCEPT({ms}ms)" else s!"FAIL({ms}ms)"

  let mut cStr := "SKIP"
  let mut cOk := false
  let mut nPi := 0
  let mut nGates := 0
  if runCec then
    let t0 ← IO.monoNanosNow
    let prob := encodeBVExprToCec2 expr encP.varTable encP.atomBase encP.stats.totalAtomBits
    let t1 ← IO.monoNanosNow
    let hints := produceCec2Hints prob
    let t2 ← IO.monoNanosNow
    let workBytes := CecFFI.estimateCecWorkBytes prob.nPi prob.gates.size prob.outs.size
    let (st, _, _) ← CecFFI.checkCecBytesWithStats prob.bytes hints.bytes workBytes
    let t3 ← IO.monoNanosNow
    nPi := prob.nPi
    nGates := prob.gates.size
    cOk := st == .accept || st == .sat
    let tag := match st with
      | .accept => "ACCEPT"
      | .sat => "SAT"
      | .reject => "REJECT"
    let bbMs := (t1 - t0) / 1000000
    let hintMs := (t2 - t1) / 1000000
    let verMs := (t3 - t2) / 1000000
    let totMs := (t3 - t0) / 1000000
    cStr := s!"{tag}(bb={bbMs},hint={hintMs},ver={verMs},tot={totMs}ms,m={hints.nMerged})"

  IO.println s!"{label} w={w} pi={nPi} estG={encP.stats.estAigGates} aigG={nGates} \
    | Kissat={kStr} | Arisca={aStr} | CEC={cStr}"
  (← IO.getStdout).flush
  return (kOk, aOk, cOk)

private def benchPairAll (label : String) (mk : (w : Nat) → BVExpr w × BVExpr w)
    (widths : List Nat) (wideWidths : List Nat := [])
    (enableKissat : Bool := true) (enableArisca : Bool := true)
    (enableCec : Bool := true) : MetaM Unit := do
  let mut kTimedOut := !enableKissat
  let mut aFailed := !enableArisca
  let mut cRejected := !enableCec
  for w in widths do
    let (l, r) := mk w
    let (kOk, aOk, cOk) ← benchOne label l r (runKissat := !kTimedOut)
      (runArisca := (!aFailed && w <= 128)) (runCec := !cRejected)
    if !kOk && !kTimedOut then kTimedOut := true
    if !aOk && !aFailed && w <= 128 then aFailed := true
    if !cOk && !cRejected then cRejected := true
  for w in wideWidths do
    let (l, r) := mk w
    let (kOk, _, cOk) ← benchOne label l r (runKissat := !kTimedOut) (runArisca := false)
      (runCec := !cRejected)
    if !kOk && !kTimedOut then kTimedOut := true
    if !cOk && !cRejected then cRejected := true

def runBench (args : List String := []) : MetaM Unit := do
  let widths :=
    if args.contains "--quick" then [8, 16, 32, 64]
    else [8, 16, 32, 64, 128, 256, 512, 1024]
  let wideWidths := if args.contains "--wide" then [2048, 4096] else []
  let enableKissat := !args.contains "--no-kissat"
  let enableArisca := !args.contains "--no-arisca"
  let enableCec := !args.contains "--no-cec"
  IO.println "=== 3-Way Adder Equivalence Scaling Benchmark ==="
  benchPairAll "RCA==KS" (fun w => (bvRcaAdd (va w) (vb w), bvKoggeStoneAdd (va w) (vb w)))
    widths [] enableKissat enableArisca enableCec
  benchPairAll "RCA==BK" (fun w => (bvRcaAdd (va w) (vb w), bvBrentKungAdd (va w) (vb w)))
    widths wideWidths enableKissat enableArisca enableCec
  benchPairAll "KS==Sklansky"
    (fun w => (bvKoggeStoneAdd (va w) (vb w), bvSklanskyAdd (va w) (vb w)))
    widths [] enableKissat enableArisca enableCec
  benchPairAll "BK==HC" (fun w => (bvBrentKungAdd (va w) (vb w), bvHanCarlsonAdd (va w) (vb w)))
    widths [] enableKissat enableArisca enableCec
  benchPairAll "CLA==CSel" (fun w => (bvClaAdd (va w) (vb w), bvCselAdd (va w) (vb w)))
    widths wideWidths enableKissat enableArisca enableCec
  benchPairAll "CSkip==LF" (fun w => (bvCskipAdd (va w) (vb w), bvLadnerFischerAdd (va w) (vb w)))
    widths [] enableKissat enableArisca enableCec
  benchPairAll "CSelKS==HCRip"
    (fun w => (bvCselKoggeStoneAdd (va w) (vb w), bvHanCarlsonRippleAdd (va w) (vb w)))
    widths [] enableKissat enableArisca enableCec
  benchPairAll "BKSkip==CLA" (fun w => (bvBrentKungSkipAdd (va w) (vb w), bvClaAdd (va w) (vb w)))
    widths wideWidths enableKissat enableArisca enableCec
  benchPairAll "CSA+KS==CSA+BK"
    (fun w => (bvCsaKoggeStoneAdd (va w) (vb w) (vc w), bvCsaBrentKungAdd (va w) (vb w) (vc w)))
    widths [] enableKissat enableArisca enableCec

  IO.println "\n=== Mutated Non-Equivalent Pairs (Counterexample Detection) ==="
  let bugWidths :=
    if args.contains "--wide" then [16, 64, 256, 1024, 2048] else [16, 64, 256, 1024]
  for w in bugWidths do
    discard <| benchOne "BUG_RCA==CLABugCarry"
      (bvRcaAdd (va w) (vb w)) (bvClaBugCarry (va w) (vb w))
      (runKissat := enableKissat && w <= 1024) (runArisca := enableArisca && w == 16)
      (runCec := enableCec)
    discard <| benchOne "BUG_KS==KSBugRare"
      (bvKoggeStoneAdd (va w) (vb w)) (bvKoggeStoneBugRare (va w) (vb w))
      (runKissat := enableKissat && w <= 1024) (runArisca := enableArisca && w == 16)
      (runCec := enableCec)
    discard <| benchOne "BUG_CSA+KS==CSA+BKBug"
      (bvCsaKoggeStoneAdd (va w) (vb w) (vc w)) (bvCsaBrentKungBug (va w) (vb w) (vc w))
      (runKissat := enableKissat && w <= 1024) (runArisca := enableArisca && w == 16)
      (runCec := enableCec)

end BvDecideQbeTest.AdderBench

end
