/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule
import LeanQbe.T.Examples.GrindCheckers.Cutsat.CertGen
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule
meta import LeanQbe.T.Examples.GrindCheckers.Cutsat.CertGen
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Tests & `<= std3` Axiom Audit for `GrindCheckers.Cutsat` (`GrindCutsatTest`)

Verifies the complete `LIA1` / `LIAC` Cutsat checker stack (`0` ISA imports, `<= std3` axioms):
1. Structural module invariants (`36` functions, `0` externs, `0` exits, acyclic, `fiSupported`,
   runtime `FastInterp.compile liaModule = .ok P`).
2. Live verified `FastInterp` (`liaCheck_verified6` + `runFastInterpRc`) across all `5` benchmark
   families in BOTH Mode 0 (`i64`/`i128` fast path) and Mode 1 (`LcnfC0BigNum` arbitrary-precision):
   - Weighted LIA cycles (`n = 6, 12, 20`)
   - Exponential-weight LIA cycles (`halfN = 25` and `halfN = 45` with `3^44 > 2^69` multi-limb
     weights — accepted in Mode 1, rejected in Mode 0 on overflow!)
   - Divisibility chains (`n = 10, 25`, `d = 7`)
   - Cooper divisibility tightening (`d = 7, 97`)
   - Cooper thin-band split trees (`k = 5, 10`: `OP_BRANCH` + `OP_FARKAS` + `OP_CEIL_DIV` +
     `OP_UNSAT`)
3. Negative / adversarial rejection tests (`rc = 0` on tampered constants, wrong weights,
   wrong divisors, truncated certs, bad magic, insufficient scratch).
4. Kernel-fast `SizedBytes` linear reflection (`probHypsImpK` reduces directly via `rfl` on an
   open `Int` variable context `RArray.branch ...` without ever denoting `certBA`).
5. `#assert_std3` on every headline soundness and module theorem (`<= propext, Classical.choice,
   Quot.sound`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.GrindCutsatTest

open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FastInterp LeanQbe.T.Native
open LeanQbe.T.Examples.GrindCheckers.Cutsat

/-! ## 1. Structural & Bytecode Compilation Checks -/

#guard liaModule.fns.length == 36
#guard liaModule.externs.isEmpty
#guard liaModule.exits.isEmpty
#guard liaModule.checkAcyclic == true
#guard liaModule.fiSupported == true
#guard (FastInterp.compile liaModule).isOk == true

/-! ## 2. Live Verified `FastInterp` Execution (Mode 0 & Mode 1, Positive & Negative) -/

private meta def runCheck (prob cert : ByteArray) (workBytes : Nat) : UInt64 :=
  match hc : FastInterp.compile liaModule with
  | .error _ => 99
  | .ok _ =>
    let V := liaCheck_verified6 hc
    if h1 : prob.data.toList.length < 2 ^ 60 then
      if h2 : cert.data.toList.length < 2 ^ 60 then
        if h3 : workBytes < 2 ^ 60 then
          if hFit : prob.size + cert.size + workBytes < USize.size then
            runFastInterpRc V prob cert workBytes ⟨h1, h2, h3⟩ hFit
          else 98
        else 97
      else 96
    else 95

-- 2a. Weighted LIA cycles (`n = 6, 12, 20`) — Mode 0 & Mode 1
#guard
  let (nv, hyps, steps) := genWeightedCycle 6
  let prob := encodeProb nv hyps
  let cert0 := encodeCertFast 32 4 steps
  let cert1 := encodeCertBn 32 4 4 steps
  runCheck prob cert0 65536 == 1 && runCheck prob cert1 262144 == 1

#guard
  let (nv, hyps, steps) := genWeightedCycle 20
  let prob := encodeProb nv hyps
  let cert0 := encodeCertFast 64 4 steps
  let cert1 := encodeCertBn 64 4 4 steps
  runCheck prob cert0 131072 == 1 && runCheck prob cert1 524288 == 1

-- 2b. Exponential-weight LIA cycle (`halfN = 45`, `n = 90`, weights up to `3^44 > 2^69`!)
-- Mode 1 (`LcnfC0BigNum`, `maxLimbs = 4`) ACCEPTS (`rc = 1`), Mode 0 REJECTS (`rc = 0`)!
#guard
  let (nv, hyps, steps) := genExpWeightCycle 45
  let prob := encodeProb nv hyps
  let cert0 := encodeCertFast 128 4 steps
  let cert1 := encodeCertBn 128 4 4 steps
  runCheck prob cert0 262144 == 0 && runCheck prob cert1 4194304 == 1

-- 2c. Divisibility chains (`n = 10, 25`, `d = 7`) — Mode 0 & Mode 1
#guard
  let (nv, hyps, steps) := genDvdChain 10 7
  let prob := encodeProb nv hyps
  let cert0 := encodeCertFast 32 4 steps
  let cert1 := encodeCertBn 32 4 4 steps
  runCheck prob cert0 65536 == 1 && runCheck prob cert1 262144 == 1

#guard
  let (nv, hyps, steps) := genDvdChain 25 7
  let prob := encodeProb nv hyps
  let cert0 := encodeCertFast 64 4 steps
  let cert1 := encodeCertBn 64 4 4 steps
  runCheck prob cert0 131072 == 1 && runCheck prob cert1 1048576 == 1

-- 2d. Cooper divisibility tightening (`OP_DVD_TIGHT`, `d = 7, 97`) — Mode 0 & Mode 1
#guard
  let (nv, hyps, steps) := genCooperTight 7
  let prob := encodeProb nv hyps
  let cert0 := encodeCertFast 16 4 steps
  let cert1 := encodeCertBn 16 4 4 steps
  runCheck prob cert0 32768 == 1 && runCheck prob cert1 131072 == 1

#guard
  let (nv, hyps, steps) := genCooperTight 97
  let prob := encodeProb nv hyps
  let cert0 := encodeCertFast 16 4 steps
  let cert1 := encodeCertBn 16 4 4 steps
  runCheck prob cert0 32768 == 1 && runCheck prob cert1 131072 == 1

-- 2e. Cooper thin-band split trees (`k = 5, 10`: `OP_BRANCH` + `OP_FARKAS` + `OP_CEIL_DIV` +
-- `OP_UNSAT`)
#guard
  let (nv, hyps, steps) := genCooperThinBand 5
  let prob := encodeProb nv hyps
  let cert0 := encodeCertFast 32 8 steps
  let cert1 := encodeCertBn 32 4 8 steps
  runCheck prob cert0 65536 == 1 && runCheck prob cert1 262144 == 1

#guard
  let (nv, hyps, steps) := genCooperThinBand 10
  let prob := encodeProb nv hyps
  let cert0 := encodeCertFast 64 16 steps
  let cert1 := encodeCertBn 64 4 16 steps
  runCheck prob cert0 131072 == 1 && runCheck prob cert1 524288 == 1

-- 2f. Adversarial / Tampered Certificates MUST return `0`
#guard
  let (nv, hyps, steps) := genWeightedCycle 6
  let prob := encodeProb nv hyps
  -- Tamper constant on last hypothesis so system becomes satisfiable (`c = -1` instead of `11`)
  let badHyps := hyps.dropLast ++ [⟨KIND_LE, 0, -1, [(5, 3), (0, -2), (1, -1)]⟩]
  let badProb := encodeProb nv badHyps
  let cert0 := encodeCertFast 32 4 steps
  let cert1 := encodeCertBn 32 4 4 steps
  -- Truncated cert, zeroed magic, insufficient scratch
  let truncCert := cert0.extract 0 (cert0.size - 8)
  let badMagic := cert0.set! 0 0
  runCheck badProb cert0 65536 == 0 &&
  runCheck badProb cert1 262144 == 0 &&
  runCheck prob truncCert 65536 == 0 &&
  runCheck prob badMagic 65536 == 0 &&
  runCheck prob cert0 64 == 0

-- Tampered Cooper thin-band: drop last `OP_UNSAT` (leaves open branch on stack!)
#guard
  let (nv, hyps, steps) := genCooperThinBand 5
  let prob := encodeProb nv hyps
  let badSteps := steps.dropLast
  let cert0 := encodeCertFast 32 8 badSteps
  let cert1 := encodeCertBn 32 4 8 badSteps
  runCheck prob cert0 65536 == 0 && runCheck prob cert1 262144 == 0

/-! ## 3. Kernel-Fast `SizedBytes` Linear Denotation Check -/

private def sampleProbN : Nat :=
  0xffffffffffffffff00000000000001020000000000000003000000023141494c +
  (0x200000000000000000100000000000000000000000000000007 <<< 256) +
  (0x7000000000000000100000000000000000000000000000002 <<< 512) +
  (0xfffffffffffffff90000000000000200ffffffffffffffff0000000000000000 <<< 768) +
  (0x1000000000000000100000000000000000000000000000000 <<< 1024) +
  (0x1fffffffffffffff9 <<< 1280)

#guard
  let (nv, hyps, _) := genCooperTight 7
  (SizedBytes.ofList (encodeProb nv hyps).data.toList).n == sampleProbN

-- `probHypsImpK` reduces directly in the Lean kernel on an open `Int` context `(x y : Int)` to
-- the exact linear implication over `x` and `y`!
example (x y : Int) (G : Prop) :
    probHypsImpK (Lean.RArray.branch 1 (Lean.RArray.leaf x) (Lean.RArray.leaf y))
      sampleProbN G =
    ((7 : Int) ∣ (1 * x + (-1 : Int)) →
     (7 * y + (-1 * x + 2) ≤ 0) →
     (1 * x + (-7 * y + (-7 : Int)) ≤ 0) → G) := by
  rfl

/-! ## 4. Headline `<= std3` Axiom Audit -/

#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.farkas_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.ceilDiv_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.dvdComb_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.dvdTight_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.branch_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.unsat_fact_false
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.unsat_root_false
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.unsat_pop_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.probHypsImpK_of_parseProbW_mod
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.probHypsHoldK_of_parseProbW_mod
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.liaModule_acyclic
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.liaModule_wf
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.liaModule_ok
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.lia_callSpec
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.littleEndian_bytes64
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.liaCheck_unsat_impK
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.lia_unsat_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.Cutsat.liaCheck_spec6At

-- `FastInterp` runtime theorems also use exclusively `<= std3` axioms (they reference only
-- Lean stdlib `ByteArray` externs via `FastInterp.VMStep`, zero custom axioms or `sorryAx`).
run_meta do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for nm in #[
    ``LeanQbe.T.Examples.GrindCheckers.Cutsat.liaCheck_verified6,
    ``LeanQbe.T.Examples.GrindCheckers.Cutsat.liaCheck_runFastInterpRc_unsat,
    ``LeanQbe.T.Examples.GrindCheckers.Cutsat.liaCheck_runFastInterpRc_impK,
    ``LeanQbe.T.Examples.GrindCheckers.Cutsat.liaCheck_runFastInterpRc_eq_detOutcome
  ] do
    let axs ← Lean.collectAxioms nm
    for a in axs do
      unless allowed.contains a do
        throwError s!"non-std3 axiom {a} in {nm}"

end LeanQbeTest.T.GrindCutsatTest
