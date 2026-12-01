module

public import Lean
public import LeanQbe.T.Examples.CollatzQbeDemo
public meta import LeanQbe.T.Examples.CollatzQbeDemo
public meta import LeanQbe.T.Driver
public meta import LeanQbe.T.Amd64.Isa
public meta import LeanQbe.T.Amd64.PrintATTAlign
public meta import LeanQbe.T.Asm.JitImage
public meta import LeanQbeNative

/-!
# Trio 3 Runner: QBE-IR-Level WP-Guarded Native Execution (`CollatzQbeExec`)

Demonstrates the **QBE-IR trust boundary** (zero compiler/assembler proofs):
1. Checks `h : QbeSpec M fn [n, fuel] Q` (`collatzQbe_spec` in QBE-IR WP is the ONLY proof).
2. Compiles `M` with an **untrusted** pipeline (`Driver.compileFns` + `toATTAligned` + host `as`
   + `JitImage.ofObj`, zero compiler/assembler correctness theorems imported) and runs it via
   `LeanQbe.Native.Code.load` + `Code.run`.
3. When `rc = 1#64`, mints ONLY the non-unique QBE-IR observation axiom
   `QbeObservedReturn M fn [n, fuel] 1#64` and derives the goal via `post_of_observed h obs rfl`.
-/

set_option autoImplicit false
namespace NativeCollatzQbeDemo
open Lean Lean.Meta Lean.Elab.Tactic LeanQbe.T.Examples.CollatzQbeDemo

meta section

private def runCmd (cmd : String) (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed ({out.exitCode}): {out.stderr}"

/-- Compile `m` via untrusted `Driver.compileFns` + host `as`, load `.text`, and run
`fn(n, fuel)`. -/
private def compileAndRunQbe (m : LeanQbe.T.Module) (fn : String)
    (n fuel : BitVec 64) : IO UInt64 := do
  unless LeanQbe.Native.hostArch? == some .x86_64 do
    throw <| IO.userError "native_collatz_qbe: x86-64 Linux host required"
  let dirs ← IO.ofExcept <|
    LeanQbe.T.Driver.compileFns LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget m.fns
  let asm := LeanQbe.T.Driver.emitAsm LeanQbe.T.Amd64.toATTAligned m.fns dirs
  let tag ← IO.monoNanosNow
  let sPath : System.FilePath := s!"/tmp/collatz_qbe_{tag}.s"
  let oPath : System.FilePath := s!"/tmp/collatz_qbe_{tag}.o"
  try
    IO.FS.writeFile sPath asm
    runCmd "as" #["-o", oPath.toString, sPath.toString]
    let objBytes ← IO.FS.readBinFile oPath
    let img ← IO.ofExcept <| LeanQbe.T.Asm.JitImage.ofObj objBytes
    let some entry := img.entry? fn
      | throw <| IO.userError s!"native_collatz_qbe: missing entry `{fn}`"
    let code ← LeanQbe.Native.Code.load .x86_64 img.text
    let res ← code.run entry #[] #[.imm (UInt64.ofBitVec n), .imm (UInt64.ofBitVec fuel)]
    pure res.rc
  finally
    try IO.FS.removeFile sPath catch _ => pure ()
    try IO.FS.removeFile oPath catch _ => pure ()

private partial def parseBv64List (e : Expr) : MetaM (List (BitVec 64)) := do
  let e' ← whnf e
  if e'.isAppOfArity ``List.nil 1 then
    return []
  if e'.isAppOfArity ``List.cons 3 then
    let head := e'.getArg! 1
    let tail := e'.getArg! 2
    let some n ← Meta.getNatValue? (← whnf (← mkAppM ``BitVec.toNat #[head]))
      | throwError "native_collatz_qbe: non-concrete BitVec 64 argument{indentExpr head}"
    return BitVec.ofNat 64 n :: (← parseBv64List tail)
  throwError "native_collatz_qbe: expected concrete argument list, got{indentExpr e'}"

/-- Verify `h : QbeSpec collatzMod fn [n, fuel] Q`, execute natively, mint `QbeObservedReturn`,
and close the goal via `post_of_observed h obs rfl`. -/
elab "native_collatz_qbe" hTerm:term : tactic => do
  let hExpr ← instantiateMVars (← elabTerm hTerm none)
  if hExpr.hasFVar || hExpr.hasMVar then
    throwError "native_collatz_qbe: spec proof must be closed"
  for c in hExpr.getUsedConstants do
    for ax in (← Lean.collectAxioms c) do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "native_collatz_qbe: spec proof depends on disallowed axiom `{ax}`"
  let hTy ← instantiateMVars (← inferType hExpr)
  unless hTy.isAppOfArity ``QbeSpec 4 do
    throwError "native_collatz_qbe: expected `QbeSpec M fn args Q`, got{indentExpr hTy}"
  let args4 := hTy.getAppArgs
  let mExpr := args4[0]!
  let fnExpr := args4[1]!
  let argsExpr := args4[2]!
  unless ← isDefEq mExpr (mkConst ``collatzMod) do
    throwError "native_collatz_qbe: expected `collatzMod`, got{indentExpr mExpr}"
  let .lit (.strVal fn) ← whnf fnExpr
    | throwError "native_collatz_qbe: expected string literal fn, got{indentExpr fnExpr}"
  let [n, fuel] ← parseBv64List argsExpr
    | throwError "native_collatz_qbe: expected 2-element `[n, fuel]` argument list"
  let rc ← compileAndRunQbe collatzMod fn n fuel
  if rc != 1 then
    throwError s!"native_collatz_qbe: expected rc=1 for ({n.toNat}, {fuel.toNat}), got rc={rc}"
  let oneBv := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit 1)
  let obsTy := mkApp4 (mkConst ``QbeObservedReturn) mExpr fnExpr argsExpr oneBv
  if obsTy.hasFVar || obsTy.hasMVar then
    throwError "native_collatz_qbe: non-closed observation type"
  let axName ← Lean.mkAuxDeclName `_leanqbe.collatz_qbe.obs
  Lean.addDecl <| .axiomDecl {
    name := axName, levelParams := [], type := obsTy, isUnsafe := false
  }
  let prf ← mkAppM ``post_of_observed #[hExpr, mkConst axName]
  closeMainGoal `native_collatz_qbe (mkApp prf (← mkEqRefl oneBv))

end

public theorem collatz_27_200 : collatzReachesOne 200 27 := by
  native_collatz_qbe (collatzQbe_spec 27#64 200#64)

public theorem collatz_837799_1000 : collatzReachesOne 1000 837799 := by
  native_collatz_qbe (collatzQbe_spec 837799#64 1000#64)

/-- Negative test: `n = 27, fuel = 50` returns `rc = 0` (insufficient fuel), so
`native_collatz_qbe` refuses to mint an observation axiom. -/
public theorem collatz_27_50_rejected : True := by
  fail_if_success
    have _ : collatzReachesOne 50 27 := by
      native_collatz_qbe (collatzQbe_spec 27#64 50#64)
  trivial

#print axioms collatz_27_200
#print axioms collatz_837799_1000

end NativeCollatzQbeDemo
