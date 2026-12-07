/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Common.MetaBench
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Wire
public import LeanQbe.T.Examples.GrindCheckers.Field.Proc
public meta import Common.MetaBench
public meta import LeanQbe.T.Examples.GrindCheckers.Linarith.Wire
public meta import LeanQbe.T.Examples.GrindCheckers.Field.Proc

/-!
# `Common.BenchCases`: Shared Problem & Payload Generators for `bench/grind_checkers`

Deduplicates identical synthetic benchmark workload constructors shared across:
- `BenchExec.lean` and `BenchKernel.lean` (`Linarith` / `Order` cycles & `3^k` chains)
- `field/FieldBench.lean` and `field/GrindKernelBench.lean` (`Field` RPN & `PolyQ` families).
-/

set_option autoImplicit false

namespace Common.BenchCases

open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire

@[expose] public section

def mkWeightedCycle (n : Nat) : List LinHyp × List Int := Id.run do
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:n] do
    let kind : HypKind := if i + 1 == n then .lt else .le
    hs := hs ++ [⟨kind, [⟨i, 3⟩, ⟨(i + 1) % n, -2⟩, ⟨(i + 2) % n, -1⟩]⟩]
    ws := ws ++ [1]
  return (hs, ws)

def mkWeightedCycleSat (n : Nat) : List LinHyp := Id.run do
  let mut hs : List LinHyp := []
  for i in [0:n] do
    hs := hs ++ [⟨.le, [⟨i, 3⟩, ⟨(i + 1) % n, -2⟩, ⟨(i + 2) % n, -1⟩]⟩]
  return hs

def mkPow3Chain (k : Nat) : Nat × List LinHyp × List Int := Id.run do
  let nVars := 2 * k + 2
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:k] do
    hs := hs ++ [⟨.le, [⟨i, 1⟩, ⟨i + 1, -3⟩]⟩]
    ws := ws ++ [(3 : Int) ^ i]
  for j in [0:k] do
    hs := hs ++ [⟨.le, [⟨k + 1 + j, 3⟩, ⟨k + 1 + j + 1, -1⟩]⟩]
    ws := ws ++ [(3 : Int) ^ (k - 1 - j)]
  hs := hs ++ [⟨.le, [⟨k, 1⟩, ⟨k + 1, -1⟩]⟩]
  ws := ws ++ [(3 : Int) ^ k]
  hs := hs ++ [⟨.lt, [⟨2 * k + 1, 1⟩, ⟨0, -1⟩]⟩]
  ws := ws ++ [1]
  return (nVars, hs, ws)

def mkOrderNegCycle (n : Nat) : List OrdEdge := Id.run do
  let mut es : List OrdEdge := []
  for i in [0:n] do
    if i + 1 < n then es := es ++ [⟨i, i + 1, 1⟩]
    else es := es ++ [⟨i, 0, -(Int.ofNat n)⟩]
  return es

def fibPair : Nat → Nat × Nat
  | 0 => (1, 1)
  | k + 1 => let (a, b) := fibPair k; (b, a + b)

def harmonicRpn (n : Nat) : FratRpnExpr × FratRpnExpr := Id.run do
  let one := FratRpnExpr.natLit 1
  let mut sum1 : FratRpnExpr := .div one (.natLit 1)
  for k in [2 : n + 1] do sum1 := .add sum1 (.div one (.natLit k))
  let mut sum2 : FratRpnExpr := .div one (.natLit 2)
  for k in [2 : n + 1] do sum2 := .add sum2 (.div one (.natLit (k + 1)))
  return (.sub sum1 sum2, .sub one (.div one (.natLit (n + 1))))

def fibCfRpn (n : Nat) : FratRpnExpr × FratRpnExpr := Id.run do
  let one := FratRpnExpr.natLit 1
  let mut cf : FratRpnExpr := one
  for _ in [0 : n] do cf := .add (.inv cf) one
  let (fn1, fn2) := fibPair n
  return (cf, .div (.natLit fn2) (.natLit fn1))

def highPowRpn (n : Nat) : FratRpnExpr × FratRpnExpr := Id.run do
  let a := FratRpnExpr.div (.natLit 3) (.natLit 2)
  let b := FratRpnExpr.div (.natLit 2) (.natLit 3)
  let term (k : Nat) : FratRpnExpr := .mul (.npow a k) (.npow b k)
  let mut sum := term 1
  for k in [2 : n + 1] do sum := .add sum (term k)
  return (sum, .natLit n)

structure PqRawTerm where
  slots : Array (Nat × Nat)
  coef : Int
  deriving Inhabited

def genPolyQTerms (n : Nat) : Array PqRawTerm × Array PqRawTerm := Id.run do
  let mut lhs : Array PqRawTerm := #[]
  let mut base : Array (Array (Nat × Nat) × Int) := #[]
  for i in [0 : n] do
    let slots := #[
      (i % 4, 1 + (i % 5)),
      ((i + 1) % 4, 1 + ((i / 4) % 5)),
      ((i + 2) % 4, 1 + ((i / 20) % 5))
    ]
    let c1 : Int := Int.ofNat (2 + (i % 7))
    let c2 : Int := if i % 2 == 0 then Int.ofNat (1 + (i % 5)) else -Int.ofNat (1 + (i % 3))
    lhs := (lhs.push { slots, coef := c1 }).push { slots, coef := c2 }
    base := base.push (slots, 3 * (c1 + c2))
  let mut rhs : Array PqRawTerm := #[]
  for j in [0 : n] do
    let (slots, c) := base[n - 1 - j]!
    rhs := rhs.push { slots, coef := c }
  return (lhs, rhs)

def polyQBytes (n : Nat) : ByteArray :=
  let (lhsRaw, rhsRaw) := genPolyQTerms n
  encodeFratPolyQEq 12 (lhsRaw.map fun t => (encodePqMon t.slots, t.coef))
    36 (rhsRaw.map fun t => (encodePqMon t.slots, t.coef))

end

public meta section

open Common.MetaBench

def print4WaySetupHeader (suite : String) (fiBin? : Option String)
    (jitLabel : String) (jitBytes : Nat) (jitLoadMs : Float) : IO Unit := do
  let fiSetupMs ← match fiBin? with
    | some bin => do
      let out ← IO.Process.output { cmd := bin, args := #["--suite", suite, "--setup"] }
      unless out.exitCode == 0 do throw (IO.userError s!"fi --setup failed: {out.stderr}")
      parseFloatStr out.stdout
    | none => pure 0.0
  IO.println "# One-Time Cached Setup (excluded from per-goal solver runs):"
  IO.println s!"#   FastInterp (compile + slotAlloc + fuse + pack64): {fmtMs fiSetupMs} ms"
  IO.println s!"#   LeanQbeNative JIT ({jitLabel}, {jitBytes} B x86-64): {fmtMs jitLoadMs} ms"
  IO.println ""
  IO.println (
    "| Case | `grind` Tac (ms) | `grind` Kernel (ms) | `FastInterp` Run (ms) | JIT Run (ms) " ++
    "| C `-O3` (ms) | `denoteK` Kernel (ms) | `FastInterp` E2E (ms) | `FastInterp` vs `grind` K " ++
    "| JIT E2E (ms) | JIT vs `grind` K | DAG (`grind` -> C0) |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"

def runAndPrint4WayRow (suite label : String) (gm : GrindMeas) (cm : C0ProofMeas)
    (fiBin? cBin? : Option String) (probPath certPath : String) (workLen : Nat)
    (fiIters : Nat := 200) (cIters : Nat := 2000) : IO Unit := do
  let fiMs ← runExtBench fiBin? #["--suite", suite] probPath certPath workLen fiIters
  let cMs ← runExtBench cBin? #[] probPath certPath workLen cIters
  let fiTot := cm.encMs + fiMs + cm.kerMs
  let jitTot := cm.encMs + cm.jitMs + cm.kerMs
  let gTacS := if gm.ok then fmtMs gm.tacMs else "FAIL"
  let gKerS := if gm.ok then s!"**{fmtMs gm.kerMs}**" else "**FAIL**"
  let fiSpdS := if gm.ok && fiTot > 0.0 then s!"**{fmtX (gm.kerMs / fiTot)}**" else "N/A"
  let jitSpdS := if gm.ok && jitTot > 0.0 then s!"**{fmtX (gm.kerMs / jitTot)}**" else "N/A"
  let dagS := if gm.ok then s!"{gm.dag} -> {cm.dag}" else s!"FAIL -> {cm.dag}"
  IO.println (
    s!"| `{label}` | {gTacS} | {gKerS} | {fmtMs fiMs} " ++
    s!"| {fmtMs cm.jitMs} | {fmtMs cMs} | {fmtMs cm.kerMs} | **{fmtMs fiTot}** " ++
    s!"| {fiSpdS} | **{fmtMs jitTot}** | {jitSpdS} | {dagS} |")

end

end Common.BenchCases
