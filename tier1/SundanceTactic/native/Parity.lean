/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Examples.Sundance.Src.Cnf
import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
meta import Lean
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.Examples.Sundance.Src.Cnf
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
meta import SundanceTactic.Solve

/-!
# Backend parity and timings for `SundanceTactic.solve` (run by `native/test.sh`)

For each case: SMT-LIB2 → `CPC1` `PROB` bytes (verified frontend module, interpreted), then
`solve` with the `native` and (unless `SUNDANCE_PARITY_INTERP=0`) `interp` backends. Checks that
the verdicts are the expected ones, that both backends return byte-identical results, and that
every `UNSAT` `(prob, cert)` pair is accepted (`rc = 1`) by the verified `CheckCoreExt` checker
`cpc_check_sundance_core_bytes` under the interpreter. Fails with a non-zero exit (error) on
mismatch.
-/

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Sundance SundanceTactic
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

/-- `(name, expected verdict, SMT-LIB2 source)`. -/
meta def cases : List (String × String × String) :=
  [ ("prop", "unsat",
      "(set-logic QF_UF)(declare-const p Bool)(assert p)(assert (not p))(check-sat)")
  , ("prop_or", "unsat", "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)" ++
      "(assert (or p q))(assert (not p))(assert (not q))(check-sat)")
  , ("uf", "unsat", "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)" ++
      "(declare-fun f (U) U)(assert (= a b))(assert (not (= (f a) (f b))))(check-sat)")
  , ("uf_or", "unsat", "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)" ++
      "(declare-const b U)(declare-const c U)(declare-fun f (U) U)(assert (or (= a b) (= a c)))" ++
      "(assert (not (= (f a) (f b))))(assert (not (= (f a) (f c))))(check-sat)")
  , ("lia", "unsat", "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)" ++
      "(assert (<= x y))(assert (< y x))(check-sat)")
  , ("uflia", "unsat", "(set-logic QF_UFLIA)(declare-const x Int)(declare-const y Int)" ++
      "(declare-fun f (Int) Int)(assert (<= x y))(assert (<= y x))" ++
      "(assert (or (= x y) (< x y) (< y x)))(assert (not (= (f x) (f y))))(check-sat)")
  , ("uflia_usort", "unsat", "(set-logic QF_UFLIA)(declare-sort U 0)(declare-const a U)" ++
      "(declare-const b U)(declare-const x Int)(assert (= a b))(assert (<= x 0))" ++
      "(assert (not (= a b)))(check-sat)")
  , ("qfbv", "unsat", "(set-logic QF_BV)(declare-const x (_ BitVec 8))" ++
      "(assert (not (= (bvxor x x) #x00)))(check-sat)")
  , ("sat_prop", "sat", "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)" ++
      "(assert (or p q))(assert (not p))(check-sat)")
  , ("sat_lia", "sat", "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)" ++
      "(assert (<= x y))(check-sat)") ]

/-- `CPC1` `PROB` bytes for an SMT-LIB2 string (frontend header words 12/13 = prob off/len). -/
meta def feProb (src : String) : Option ByteArray :=
  let fm := FlatModule.ofModule Src.Cnf.sundanceFrontendMod
  match interpFlatCallBA fm "sundance_frontend_bytes" (driverAbi (1 <<< 20) (1 <<< 22))
      #[src.toUTF8] 15000000 with
  | .ok _ outs => outs[0]? >>= fun o => slice? o (rdU32 o 48) (rdU32 o 52)
  | _ => none

/-- Verified `CheckCoreExt` checker
`cpc_check_sundance_core_bytes(prob, prob_len, cert, cert_len, work, work_len)`. -/
meta def checkRc (prob cert : ByteArray) : Option UInt64 :=
  let fm := FlatModule.ofModule checkCoreExtMod
  match interpFlatCallBA fm "cpc_check_sundance_core_bytes"
      (NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
        #[1 <<< 20]) #[prob, cert] 20000000 with
  | .ok rc _ => some rc
  | _ => none

meta def verdictOf : SolveResult → String
  | .unsat .. => "unsat" | .sat .. => "sat" | .unknown .. => "unknown"

meta def sameResult : SolveResult → SolveResult → Bool
  | .unsat p c, .unsat p' c' => p == p' && c == c'
  | .sat m, .sat m' => m == m'
  | .unknown f _, .unknown f' _ => f == f'
  | _, _ => false

meta def timed (act : IO α) : IO (α × Nat) := do
  let t ← IO.monoMsNow
  let a ← act
  return (a, (← IO.monoMsNow) - t)

#eval show IO Unit from do
  let withInterp := (← IO.getEnv "SUNDANCE_PARITY_INTERP") != some "0"
  let envBin? := (← IO.getEnv "SUNDANCE_SOLVE_BIN").filter (!·.isEmpty)
  let baseCfg : SolveConfig ←
    if envBin?.isSome || (← nativeAvailable) then pure {}
    else pure { nativeBin? := some ("SundanceTactic" / "native" / "build" / "sundance-solve") }
  unless ← nativeAvailable baseCfg do
    throw (IO.userError
      s!"native solver missing at {← resolveNativeBin baseCfg}; run native/build.sh")
  let mut failures : Array String := #[]
  for (name, expected, src) in cases do
    let some input := feProb src | failures := failures.push s!"{name}: frontend failed"; continue
    let (rn, tn) ← timed (solve input { baseCfg with backend := .native })
    let mut line := s!"{name}: in={input.size}B native {rn.summary} {tn}ms"
    if verdictOf rn != expected then
      failures := failures.push s!"{name}: native verdict {verdictOf rn}, expected {expected}"
    if let .unsat p c := rn then
      let rc := checkRc p c
      line := line ++ s!" check={rc}"
      if rc != some 1 then failures := failures.push s!"{name}: checker rejected native cert"
    if withInterp then
      let (ri, ti) ← timed (solve input { baseCfg with backend := .interp })
      line := line ++ s!" | interp {ti}ms same={sameResult rn ri}"
      if !sameResult rn ri then
        failures := failures.push s!"{name}: native {rn.summary} ≠ interp {ri.summary}"
    IO.println line
  -- `auto` resolves to `native` when the binary exists; SMT-LIB2 text input is accepted too.
  let (ra, ta) ← timed (solve (cases.head!.2.2).toUTF8 baseCfg)
  IO.println s!"auto (smt2 input): {ra.summary} {ta}ms"
  if verdictOf ra != "unsat" then failures := failures.push "auto/smt2: expected unsat"
  if failures.isEmpty then
    IO.println s!"parity OK ({cases.length} cases, interp={withInterp})"
  else
    throw (IO.userError ("parity FAILED:\n" ++ "\n".intercalate failures.toList))
