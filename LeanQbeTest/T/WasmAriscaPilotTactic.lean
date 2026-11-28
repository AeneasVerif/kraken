/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.WasmAriscaPilotTacticCore
public meta import LeanQbeTest.T.WasmAriscaPilotTacticCore
public meta import Lean.Elab.Tactic
public meta import LeanQbe.T.Driver
public meta import LeanQbe.T.Amd64.Isa
public meta import LeanQbe.T.Amd64.PrintATTAlign
public meta import Kraken.X64.Syntax
public meta import Kraken.X64.PrintATT
public meta import LeanQbe.T.Wasm.Decode
public meta import LeanQbe.T.Examples.Arisca.WasmPilot.GuestBytes
public meta import LeanQbe.T.Examples.Arisca.WasmPilot.Module

/-!
# Verified Single-C0-Call Wasm+ARiSCA Decision Tactic (`arisca_wasm_decide`)

End-to-end pilot tactic closing Lean `BitVec w` (`1 ≤ w ≤ 128`) equality goals:
1. Reflects `lhs = rhs` into `ArExpr w` and bitblasts to AIGER via `blastTwo` + `aigerOfBitblast`.
2. Emits `x86-64` assembly from LeanQbe for `validGuestWasmBytes` (`T/Wasm`) and
   `hostAriscaMod` (`T/Xcap` + `Arisca`), links `libwasm_arisca_valid.so` + `pilot_runner`,
   and executes the single C0 call `arisca_solve_and_check_bytes`.
3. Upon live return code `20` (UNSAT), mints a closed per-goal axiom `_leanqbe.arisca_wasm.ax_N`
   for `ariscaCircuitProp 2#32 (...)` and closes the Lean goal via `arisca_wasm_sound_core`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaPilotTactic

open Lean
open Lean.Meta
open Lean.Elab.Tactic
open LeanQbeTest.T.WasmAriscaPilotTacticCore

meta section

private def pilotDir : System.FilePath :=
  "/tmp/leanqbe_wasm_arisca_pilot"

private def pilotRunnerCSrc : String :=
  "#include <dlfcn.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "typedef struct { uint64_t mem_base; uint64_t mem_len; uint64_t mem_cap; } WasmVmCtx;\n" ++
  "typedef uint64_t (*fn_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc != 3) return 2;\n" ++
  "  void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);\n" ++
  "  if (!h) { fprintf(stderr, \"dlopen: %s\\n\", dlerror()); return 3; }\n" ++
  "  fn_t fn = (fn_t)dlsym(h, \"arisca_solve_and_check_bytes\");\n" ++
  "  if (!fn) { fprintf(stderr, \"dlsym failed\\n\"); return 4; }\n" ++
  "  FILE *f = fopen(argv[2], \"rb\");\n" ++
  "  if (!f) { perror(\"fopen\"); return 5; }\n" ++
  "  fseek(f, 0, SEEK_END);\n" ++
  "  long sz = ftell(f);\n" ++
  "  fseek(f, 0, SEEK_SET);\n" ++
  "  if (sz <= 0) { fclose(f); return 6; }\n" ++
  "  uint8_t *aig = (uint8_t *)malloc((size_t)sz);\n" ++
  "  if (!aig || fread(aig, 1, (size_t)sz, f) != (size_t)sz) return 7;\n" ++
  "  fclose(f);\n" ++
  "  const size_t wsz = 2u * 65536u;\n" ++
  "  uint8_t *wmem = (uint8_t *)calloc(1, wsz);\n" ++
  "  uint8_t *work = (uint8_t *)calloc(1, 1024u * 1024u);\n" ++
  "  if (!wmem || !work) return 8;\n" ++
  "  WasmVmCtx vm = { (uint64_t)(uintptr_t)wmem, (uint64_t)wsz, (uint64_t)wsz };\n" ++
  "  uint64_t rc = fn((uint64_t)(uintptr_t)aig, (uint64_t)sz,\n" ++
  "    (uint64_t)(uintptr_t)&vm, 10000000ULL, (uint64_t)(uintptr_t)work, 1024ULL * 1024ULL);\n" ++
  "  printf(\"RESULT=%llu\\n\", (unsigned long long)rc);\n" ++
  "  free(aig); free(wmem); free(work); dlclose(h);\n" ++
  "  return rc == 20ULL ? 0 : 1;\n" ++
  "}\n"

private def emitModAsm (_globals : List String) (fns : List LeanQbe.T.Fn) :
    Except String String :=
  (· ++ "\n.section .note.GNU-stack,\"\",@progbits\n") <$>
    (LeanQbe.T.Driver.emitAsm (I := LeanQbe.T.Amd64.x64Isa)
      LeanQbe.T.Amd64.toATTAligned fns <$>
      LeanQbe.T.Driver.compileFns
        LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget fns)

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"command `{cmd}` exited {out.exitCode}: {out.stderr}\n{out.stdout}"
  return out.stdout

private def ensurePilotRunner : IO (System.FilePath × System.FilePath) := do
  IO.FS.createDirAll pilotDir
  let soPath := pilotDir / "libwasm_arisca_valid.so"
  let runnerPath := pilotDir / "pilot_runner"
  if (← soPath.pathExists) && (← runnerPath.pathExists) then
    return (soPath, runnerPath)
  let tag := s!"{← IO.monoNanosNow}"
  let guestPath := pilotDir / s!"valid_guest_{tag}.s"
  let hostPath := pilotDir / s!"host_arisca_{tag}.s"
  let cPath := pilotDir / s!"pilot_runner_{tag}.c"
  let soTmp := pilotDir / s!"libwasm_arisca_valid_{tag}.so"
  let runnerTmp := pilotDir / s!"pilot_runner_{tag}"
  let vgAsm ← match LeanQbe.T.Wasm.decodeAndLowerWasm
      LeanQbe.T.Examples.Arisca.WasmPilot.validGuestWasmBytes with
    | .error e => throw <| IO.userError s!"validGuest decode failed: {e}"
    | .ok (_, vgQm) =>
      match emitModAsm ["arisca_wasm_solve_aig"] vgQm.fns with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"validGuest compile failed: {e}"
  let hostAsm ← match emitModAsm
      ["arisca_solve_and_check_aig", "arisca_solve_and_check_bytes", "arisca_check_aig"]
      LeanQbe.T.Examples.Arisca.WasmPilot.hostAriscaMod.fns with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"hostAriscaMod compile failed: {e}"
  IO.FS.writeFile guestPath vgAsm
  IO.FS.writeFile hostPath hostAsm
  IO.FS.writeFile cPath pilotRunnerCSrc
  let _ ← runCmdChecked "cc" #["-shared", "-O2", guestPath.toString, hostPath.toString,
    "-o", soTmp.toString]
  let _ ← runCmdChecked "cc" #["-O2", cPath.toString, "-ldl", "-o", runnerTmp.toString]
  IO.FS.rename soTmp soPath
  IO.FS.rename runnerTmp runnerPath
  try IO.FS.removeFile guestPath catch _ => pure ()
  try IO.FS.removeFile hostPath catch _ => pure ()
  try IO.FS.removeFile cPath catch _ => pure ()
  return (soPath, runnerPath)

private def runLivePilotAiger (aigBytes : ByteArray) : IO Unit := do
  let (soPath, runnerPath) ← ensurePilotRunner
  let tag ← IO.monoNanosNow
  let aigPath := pilotDir / s!"query_{tag}.aig"
  IO.FS.writeBinFile aigPath aigBytes
  let out ←
    try
      IO.Process.output {
        cmd := runnerPath.toString
        args := #[soPath.toString, aigPath.toString]
      }
    finally
      try IO.FS.removeFile aigPath catch _ => pure ()
  if out.exitCode != 0 || !out.stdout.startsWith "RESULT=20" then
    throw <| IO.userError
      s!"arisca_wasm_decide live Wasm+ARiSCA check failed (rc={out.exitCode}): \
        {out.stdout} {out.stderr}"

private def evalConstNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  match e with
  | .lit (.natVal n) => return some n
  | _ => return none

private partial def reflectBv (w : Nat) (e : Expr) :
    StateT (Array Expr) MetaM (ArExpr w) := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let a ← reflectBv w (e.getArg! 4)
    let b ← reflectBv w (e.getArg! 5)
    return .add a b
  if e.isAppOfArity ``HMul.hMul 6 then
    let a ← reflectBv w (e.getArg! 4)
    let b ← reflectBv w (e.getArg! 5)
    return .mul a b
  if e.isAppOfArity ``HAnd.hAnd 6 then
    let a ← reflectBv w (e.getArg! 4)
    let b ← reflectBv w (e.getArg! 5)
    return .band a b
  if e.isAppOfArity ``HOr.hOr 6 then
    let a ← reflectBv w (e.getArg! 4)
    let b ← reflectBv w (e.getArg! 5)
    return .bor a b
  if e.isAppOfArity ``HXor.hXor 6 then
    let a ← reflectBv w (e.getArg! 4)
    let b ← reflectBv w (e.getArg! 5)
    return .bxor a b
  if e.isAppOfArity ``Complement.complement 3 then
    let a ← reflectBv w (e.getArg! 2)
    return .bnot a
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n ← evalConstNat? (e.getArg! 1) then
      return .const w (BitVec.ofNat w n)
  if e.isAppOfArity ``BitVec.ofNat 2 then
    if let some n ← evalConstNat? (e.getArg! 1) then
      return .const w (BitVec.ofNat w n)
  if e.hasLooseBVars then
    throwError m!"arisca_wasm_decide: unexpected loose bound variable in `{e}`"
  let vars ← get
  if let some idx := vars.findIdx? (· == e) then
    return .var (1 + idx * w) w
  let idx := vars.size
  set (vars.push e)
  return .var (1 + idx * w) w

private def arExprToExpr : {w : Nat} → ArExpr w → Expr
  | _, .var base w =>
    mkApp2 (mkConst ``ArExpr.var) (mkRawNatLit base) (mkRawNatLit w)
  | _, .const w v =>
    let bvConst := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit v.toNat)
    mkApp2 (mkConst ``ArExpr.const) (mkRawNatLit w) bvConst
  | w, .bnot a =>
    mkApp2 (mkConst ``ArExpr.bnot) (mkRawNatLit w) (arExprToExpr a)
  | w, .band a b =>
    mkApp3 (mkConst ``ArExpr.band) (mkRawNatLit w) (arExprToExpr a) (arExprToExpr b)
  | w, .bor a b =>
    mkApp3 (mkConst ``ArExpr.bor) (mkRawNatLit w) (arExprToExpr a) (arExprToExpr b)
  | w, .bxor a b =>
    mkApp3 (mkConst ``ArExpr.bxor) (mkRawNatLit w) (arExprToExpr a) (arExprToExpr b)
  | w, .add a b =>
    mkApp3 (mkConst ``ArExpr.add) (mkRawNatLit w) (arExprToExpr a) (arExprToExpr b)
  | w, .mul a b =>
    mkApp3 (mkConst ``ArExpr.mul) (mkRawNatLit w) (arExprToExpr a) (arExprToExpr b)

private def mkDecideCore (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  let hTrue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp3 (mkConst ``of_decide_eq_true) p inst hTrue

private def mkUnLam (bvTy : Expr) (op : Name) : MetaM Expr :=
  withLocalDeclD `x bvTy fun x => do
    mkLambdaFVars #[x] (← mkAppM op #[x])

private def mkBinLam (bvTy : Expr) (op : Name) : MetaM Expr :=
  withLocalDeclD `x bvTy fun x =>
    withLocalDeclD `y bvTy fun y => do
      mkLambdaFVars #[x, y] (← mkAppM op #[x, y])

private partial def mkEvalEqProof (w : Nat) (xsExpr σExpr : Expr) :
    ArExpr w → Expr → MetaM Expr
  | ae@(.var base _), orig => do
    let k := (base - 1) / w
    let hwPos ← mkDecideCore (← mkAppM ``LT.lt #[mkRawNatLit 0, mkRawNatLit w])
    let xsLen ← mkAppM ``List.length #[xsExpr]
    let hk ← mkDecideCore (← mkAppM ``LT.lt #[mkRawNatLit k, xsLen])
    let kLit := mkRawNatLit k
    let baseLit := mkRawNatLit base
    let hb := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) baseLit
    let prf := mkAppN (mkConst ``evalVar_slot)
      #[mkRawNatLit w, hwPos, xsExpr, kLit, baseLit, hk, hb]
    let aeExpr := arExprToExpr ae
    let lhsEval ← mkAppM ``ArExpr.eval #[σExpr, aeExpr]
    mkExpectedTypeHint prf (← mkEq lhsEval orig)
  | ae@(.const _ _), orig => do
    let aeExpr := arExprToExpr ae
    let lhsEval ← mkAppM ``ArExpr.eval #[σExpr, aeExpr]
    mkExpectedTypeHint (← mkEqRefl orig) (← mkEq lhsEval orig)
  | .bnot a, orig => do
    let orig := orig.consumeMData
    let pA ← mkEvalEqProof w xsExpr σExpr a (orig.getArg! 2)
    let bvTy := mkApp (mkConst ``BitVec) (mkRawNatLit w)
    mkCongrArg (← mkUnLam bvTy ``Complement.complement) pA
  | .band a b, orig => do
    let orig := orig.consumeMData
    let pA ← mkEvalEqProof w xsExpr σExpr a (orig.getArg! 4)
    let pB ← mkEvalEqProof w xsExpr σExpr b (orig.getArg! 5)
    let bvTy := mkApp (mkConst ``BitVec) (mkRawNatLit w)
    mkCongr (← mkCongrArg (← mkBinLam bvTy ``HAnd.hAnd) pA) pB
  | .bor a b, orig => do
    let orig := orig.consumeMData
    let pA ← mkEvalEqProof w xsExpr σExpr a (orig.getArg! 4)
    let pB ← mkEvalEqProof w xsExpr σExpr b (orig.getArg! 5)
    let bvTy := mkApp (mkConst ``BitVec) (mkRawNatLit w)
    mkCongr (← mkCongrArg (← mkBinLam bvTy ``HOr.hOr) pA) pB
  | .bxor a b, orig => do
    let orig := orig.consumeMData
    let pA ← mkEvalEqProof w xsExpr σExpr a (orig.getArg! 4)
    let pB ← mkEvalEqProof w xsExpr σExpr b (orig.getArg! 5)
    let bvTy := mkApp (mkConst ``BitVec) (mkRawNatLit w)
    mkCongr (← mkCongrArg (← mkBinLam bvTy ``HXor.hXor) pA) pB
  | .add a b, orig => do
    let orig := orig.consumeMData
    let pA ← mkEvalEqProof w xsExpr σExpr a (orig.getArg! 4)
    let pB ← mkEvalEqProof w xsExpr σExpr b (orig.getArg! 5)
    let bvTy := mkApp (mkConst ``BitVec) (mkRawNatLit w)
    mkCongr (← mkCongrArg (← mkBinLam bvTy ``HAdd.hAdd) pA) pB
  | .mul a b, orig => do
    let orig := orig.consumeMData
    let pA ← mkEvalEqProof w xsExpr σExpr a (orig.getArg! 4)
    let pB ← mkEvalEqProof w xsExpr σExpr b (orig.getArg! 5)
    let bvTy := mkApp (mkConst ``BitVec) (mkRawNatLit w)
    mkCongr (← mkCongrArg (← mkBinLam bvTy ``HMul.hMul) pA) pB

private def mkBvListExpr (bvTy : Expr) (vars : Array Expr) : MetaM Expr := do
  let nil ← mkAppOptM ``List.nil #[some bvTy]
  vars.reverse.foldlM (fun acc v => mkAppM ``List.cons #[v, acc]) nil

end

public section

/-- Solve `BitVec w` (`1 ≤ w ≤ 128`) equality goals by bitblasting to AIGER, running the
single-C0-call Wasm-sandboxed ARiSCA pilot (`arisca_solve_and_check_bytes`), minting a
per-goal `_leanqbe.arisca_wasm.ax_N` certificate axiom, and closing via `arisca_wasm_sound_core`. -/
elab "arisca_wasm_decide" : tactic => do
  evalTactic (← `(tactic| intros))
  let goal ← getMainGoal
  goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    let some (ty, lhs, rhs) := tgt.eq?
      | throwError m!"arisca_wasm_decide: expected equality goal, got `{tgt}`"
    let tyWhnf ← whnf ty
    if !tyWhnf.isAppOfArity ``BitVec 1 then
      throwError m!"arisca_wasm_decide: expected `BitVec w` equality, got `{tyWhnf}`"
    let some w ← evalConstNat? (tyWhnf.getArg! 0)
      | throwError m!"arisca_wasm_decide: bitwidth must be a constant Nat literal"
    if w < 1 || w > 128 then
      throwError m!"arisca_wasm_decide: bitwidth {w} must satisfy 1 ≤ w ≤ 128"
    let ((lhsE, rhsE), vars) ← (do
      let l ← reflectBv w lhs
      let r ← reflectBv w rhs
      return (l, r)).run #[]
    let nAtoms := vars.size * w
    let (g, outsL, outsR) := blastTwo nAtoms w lhsE rhsE
    if !(2 * (g.A + 1 + g.nodes.size) < 4294967296) then
      throwError "arisca_wasm_decide: AIG exceeds 32-bit capacity"
    let aigBytes := aigerOfBitblast g (outsL ++ outsR)
    runLivePilotAiger aigBytes
    let wExpr := mkRawNatLit w
    let nAtomsExpr := mkRawNatLit nAtoms
    let lhsExpr := arExprToExpr lhsE
    let rhsExpr := arExprToExpr rhsE
    let b2Expr := mkApp4 (mkConst ``blastTwo) nAtomsExpr wExpr lhsExpr rhsExpr
    let gExpr ← mkAppM ``Prod.fst #[b2Expr]
    let outsPair ← mkAppM ``Prod.snd #[b2Expr]
    let outsExpr ← mkAppM ``List.append
      #[← mkAppM ``Prod.fst #[outsPair], ← mkAppM ``Prod.snd #[outsPair]]
    let arAig ← mkAppM
      ``LeanQbe.T.Examples.Arisca.Proof.ariscaAigOfBitblast #[gExpr, outsExpr]
    let bvTwo := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit 2)
    let propTy ← mkAppM ``LeanQbe.T.Examples.Arisca.Proof.ariscaCircuitProp #[bvTwo, arAig]
    if propTy.hasFVar || propTy.hasMVar then
      throwError m!"arisca_wasm_decide: internal error, non-closed axiom type `{propTy}`"
    let axName ← Lean.mkAuxDeclName `_leanqbe.arisca_wasm.ax
    Lean.addDecl <| .axiomDecl {
      name := axName
      levelParams := []
      type := propTy
      isUnsafe := false
    }
    let bvTy := mkApp (mkConst ``BitVec) wExpr
    let xsExpr ← mkBvListExpr bvTy vars
    let σExpr ← mkAppM ``envAtom #[wExpr, xsExpr]
    let hw1Prf ← mkDecideCore (← mkAppM ``LE.le #[mkRawNatLit 1, wExpr])
    let hw128Prf ← mkDecideCore (← mkAppM ``LE.le #[wExpr, mkRawNatLit 128])
    let hvarsLHS ← mkAppM ``ArExpr.varsIn #[nAtomsExpr, lhsExpr]
    let hvarsRHS ← mkAppM ``ArExpr.varsIn #[nAtomsExpr, rhsExpr]
    let hvarsBool ← mkAppM ``Bool.and #[hvarsLHS, hvarsRHS]
    let hvarsPrf ← mkDecideCore (← mkEq hvarsBool (mkConst ``true))
    let gA ← mkAppM ``LeanQbe.T.Examples.Bitblast.Ref.Aig.A #[gExpr]
    let gNodes ← mkAppM ``LeanQbe.T.Examples.Bitblast.Ref.Aig.nodes #[gExpr]
    let gNodesSz ← mkAppM ``Array.size #[gNodes]
    let capSum ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[gA, mkRawNatLit 1], gNodesSz]
    let capMul ← mkAppM ``HMul.hMul #[mkRawNatLit 2, capSum]
    let hcapPrf ← mkDecideCore (← mkAppM ``LT.lt #[capMul, mkRawNatLit 4294967296])
    let hCore := mkAppN (mkConst ``arisca_wasm_sound_core)
      #[nAtomsExpr, wExpr, hw1Prf, hw128Prf,
        lhsExpr, rhsExpr, σExpr, hvarsPrf, hcapPrf, mkConst axName]
    let hEvalL ← mkEvalEqProof w xsExpr σExpr lhsE lhs
    let hEvalR ← mkEvalEqProof w xsExpr σExpr rhsE rhs
    let prf ← mkEqTrans (← mkEqSymm hEvalL) (← mkEqTrans hCore hEvalR)
    goal.assign prf

end

end LeanQbeTest.T.WasmAriscaPilotTactic
