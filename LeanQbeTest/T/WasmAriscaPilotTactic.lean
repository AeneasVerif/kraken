/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.WasmAriscaPilotTacticCore
public import LeanQbe.T.Driver
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.PrintATTAlign
public import Kraken.X64.Syntax
public import LeanQbe.T.Wasm.Decode
public import LeanQbe.T.Examples.Arisca.WasmPilot.GuestBytes
public import LeanQbe.T.Examples.Arisca.WasmPilot.Module
meta import LeanQbeTest.T.WasmAriscaPilotTacticCore
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import Kraken.X64.Syntax
meta import Kraken.X64.PrintATT
meta import LeanQbe.T.Wasm.Decode
meta import LeanQbe.T.Examples.Arisca.WasmPilot.GuestBytes
meta import LeanQbe.T.Examples.Arisca.WasmPilot.Module

/-!
# Verified Single-C0-Call Wasm+ARiSCA Decision Tactic (`arisca_wasm_decide`)

End-to-end pilot tactic closing Lean `BitVec w` (`1 ≤ w ≤ 128`) equality goals:
1. Reflects `lhs = rhs` into a `let`-DAG `ArExpr` and bitblasts to AIGER via `blastDag` +
   `aigerOfBitblast` (`sub`, `neg`, shifts, zero/sign-extend, `extractLsb'`, `++`, `replicate`).
2. Emits `x86-64` assembly from LeanQbe for `validGuestWasmBytes` (`T/Wasm`) and
   `hostAriscaMod` (`T/Xcap` + `Arisca`), links `libwasm_arisca_valid.so` + `pilot_runner_v2`,
   auto-sizes `wmem`/`work`/`fuel` (with Tier-2 retry), and calls `arisca_solve_and_check_bytes`.
3. Upon live return code `20` (UNSAT), mints a closed per-goal axiom `_leanqbe.arisca_wasm.ax_N`
   for `ariscaCircuitProp 2#32 (...)` and closes the Lean goal via `arisca_wasm_sound_dag`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaPilotTactic

open Lean
open Lean.Meta
open Lean.Elab.Tactic
open LeanQbeTest.T.WasmAriscaPilotTacticCore

meta section

private def pilotDir : IO System.FilePath := do
  match ← IO.getEnv "ARISCA_WASM_DIR" with
  | some d =>
    if d.isEmpty then return "/tmp/leanqbe_wasm_arisca_pilot"
    else return System.FilePath.mk d
  | none => return "/tmp/leanqbe_wasm_arisca_pilot"

private def pilotRunnerCSrc : String :=
  "#include <dlfcn.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <time.h>\n" ++
  "typedef struct { uint64_t mem_base; uint64_t mem_len; uint64_t mem_cap; } WasmVmCtx;\n" ++
  "typedef uint64_t (*fn_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "static double now_ms(void) {\n" ++
  "  struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);\n" ++
  "  return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;\n" ++
  "}\n" ++
  "static uint64_t run_once(fn_t fn, const uint8_t *aig, size_t sz,\n" ++
  "    size_t wsz, size_t work_sz, uint64_t fuel, double *ms_out) {\n" ++
  "  uint8_t *wmem = (uint8_t *)calloc(1, wsz);\n" ++
  "  uint8_t *work = (uint8_t *)calloc(1, work_sz);\n" ++
  "  if (!wmem || !work) { free(wmem); free(work); return 999ULL; }\n" ++
  "  WasmVmCtx vm = { (uint64_t)(uintptr_t)wmem, (uint64_t)wsz, (uint64_t)wsz };\n" ++
  "  double t0 = now_ms();\n" ++
  "  uint64_t rc = fn((uint64_t)(uintptr_t)aig, (uint64_t)sz,\n" ++
  "    (uint64_t)(uintptr_t)&vm, fuel, (uint64_t)(uintptr_t)work, (uint64_t)work_sz);\n" ++
  "  *ms_out = now_ms() - t0;\n" ++
  "  free(wmem); free(work);\n" ++
  "  return rc;\n" ++
  "}\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc != 3) return 2;\n" ++
  "  void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);\n" ++
  "  if (!h) { fprintf(stderr, \"dlopen: %s\\n\", dlerror()); return 3; }\n" ++
  "  fn_t fn = (fn_t)dlsym(h, \"arisca_solve_and_check_bytes\");\n" ++
  "  if (!fn) { fprintf(stderr, \"dlsym failed\\n\"); dlclose(h); return 4; }\n" ++
  "  FILE *f = fopen(argv[2], \"rb\");\n" ++
  "  if (!f) { perror(\"fopen\"); dlclose(h); return 5; }\n" ++
  "  fseek(f, 0, SEEK_END);\n" ++
  "  long sz = ftell(f);\n" ++
  "  fseek(f, 0, SEEK_SET);\n" ++
  "  if (sz <= 0) { fclose(f); dlclose(h); return 6; }\n" ++
  "  uint8_t *aig = (uint8_t *)malloc((size_t)sz + 1);\n" ++
  "  if (!aig || fread(aig, 1, (size_t)sz, f) != (size_t)sz) {\n" ++
  "    free(aig); fclose(f); dlclose(h); return 7;\n" ++
  "  }\n" ++
  "  aig[sz] = 0; fclose(f);\n" ++
  "  size_t M = 4096, I = 0, L = 0, O = 2, A = 4096;\n" ++
  "  sscanf((const char *)aig, \"aig %zu %zu %zu %zu %zu\", &M, &I, &L, &O, &A);\n" ++
  "  size_t pages = (80ULL * (M + 1ULL) + 4096ULL + 65535ULL) / 65536ULL;\n" ++
  "  if (pages < 2) pages = 2;\n" ++
  "  size_t wsz1 = pages * 65536ULL;\n" ++
  "  size_t work1 = (M <= 1800) ? (1ULL << 20)\n" ++
  "    : ((M <= 8000) ? (8ULL << 20) : (16ULL << 20));\n" ++
  "  uint64_t fuel1 = (M <= 1800) ? 20000000ULL : 200000000ULL;\n" ++
  "  double solve_ms = 0.0;\n" ++
  "  uint64_t rc = run_once(fn, aig, (size_t)sz, wsz1, work1, fuel1, &solve_ms);\n" ++
  "  if (rc != 20ULL) {\n" ++
  "    size_t pages2 = pages * 2;\n" ++
  "    if (pages2 < 512) pages2 = 512;\n" ++
  "    if (pages2 > 16384) pages2 = 16384;\n" ++
  "    size_t work2 = 256ULL * 1024ULL * 1024ULL;\n" ++
  "    rc = run_once(fn, aig, (size_t)sz, pages2 * 65536ULL,\n" ++
  "      work2, 2000000000ULL, &solve_ms);\n" ++
  "  }\n" ++
  "  printf(\"RESULT=%llu SOLVE_MS=%.3f\\n\", (unsigned long long)rc, solve_ms);\n" ++
  "  free(aig); dlclose(h);\n" ++
  "  return rc == 20ULL ? 0 : 1;\n" ++
  "}\n"

private def emitModAsm (_globals : List String) (fns : List LeanQbe.T.Fn) :
    Except String String :=
  match LeanQbe.T.Driver.compileFns
      LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget fns with
  | .error e => .error e
  | .ok code =>
    .ok (".text\n" ++ String.join (fns.map fun f => s!".globl {f.name}\n") ++
      LeanQbe.T.Amd64.toATTAligned code ++ "\n.section .note.GNU-stack,\"\",@progbits\n")

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"command `{cmd}` exited {out.exitCode}: {out.stderr}\n{out.stdout}"
  return out.stdout

private def nsToMs (t0 t1 : Nat) : Float :=
  Float.ofNat (t1 - t0) / 1000000.0

private def parseSolveMs (stdout : String) : String :=
  match stdout.splitOn "SOLVE_MS=" with
  | _ :: rest :: _ =>
    ((rest.splitOn "\n").headD "").trimAscii.toString
  | _ => "0.000"

private def ensurePilotRunner : IO (System.FilePath × System.FilePath × Float) := do
  let dir ← pilotDir
  IO.FS.createDirAll dir
  let soPath := dir / "libwasm_arisca_valid.so"
  let runnerPath := dir / "pilot_runner_v2"
  let tSo0 ← IO.monoNanosNow
  if !(← soPath.pathExists) then
    let tag := s!"{← IO.monoNanosNow}"
    let guestPath := dir / s!"valid_guest_{tag}.s"
    let hostPath := dir / s!"host_arisca_{tag}.s"
    let soTmp := dir / s!"libwasm_arisca_valid_{tag}.so"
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
    let _ ← runCmdChecked "cc"
      #["-shared", "-O2", guestPath.toString, hostPath.toString, "-o", soTmp.toString]
    IO.FS.rename soTmp soPath
    try IO.FS.removeFile guestPath catch _ => pure ()
    try IO.FS.removeFile hostPath catch _ => pure ()
  let tSo1 ← IO.monoNanosNow
  if !(← runnerPath.pathExists) then
    let tag := s!"{← IO.monoNanosNow}"
    let cPath := dir / s!"pilot_runner_v2_{tag}.c"
    let runnerTmp := dir / s!"pilot_runner_v2_{tag}"
    IO.FS.writeFile cPath pilotRunnerCSrc
    let _ ← runCmdChecked "cc" #["-O2", cPath.toString, "-ldl", "-o", runnerTmp.toString]
    IO.FS.rename runnerTmp runnerPath
    try IO.FS.removeFile cPath catch _ => pure ()
  return (soPath, runnerPath, nsToMs tSo0 tSo1)

private def runLivePilotAiger (aigBytes : ByteArray) : IO (Float × Float × String) := do
  let (soPath, runnerPath, soMs) ← ensurePilotRunner
  let dir ← pilotDir
  let tag ← IO.monoNanosNow
  let aigPath := dir / s!"query_{tag}.aig"
  IO.FS.writeBinFile aigPath aigBytes
  let tRun0 ← IO.monoNanosNow
  let out ←
    try
      IO.Process.output {
        cmd := runnerPath.toString
        args := #[soPath.toString, aigPath.toString]
      }
    finally
      try IO.FS.removeFile aigPath catch _ => pure ()
  let tRun1 ← IO.monoNanosNow
  if out.exitCode != 0 || !out.stdout.startsWith "RESULT=20" then
    throw <| IO.userError
      s!"arisca_wasm_decide live Wasm+ARiSCA check failed (rc={out.exitCode}): \
        {out.stdout} {out.stderr}"
  return (soMs, nsToMs tRun0 tRun1, parseSolveMs out.stdout)

private def evalConstNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  match e with
  | .lit (.natVal n) => return some n
  | _ => return none

private def arExprToExpr : {w : Nat} → ArExpr w → Expr
  | _, .var base w =>
    mkApp2 (mkConst ``ArExpr.var) (mkRawNatLit base) (mkRawNatLit w)
  | _, .const w v =>
    let bvConst := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit v.toNat)
    mkApp2 (mkConst ``ArExpr.const) (mkRawNatLit w) bvConst
  | _, .ref idx w =>
    mkApp2 (mkConst ``ArExpr.ref) (mkRawNatLit idx) (mkRawNatLit w)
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
  | w, .shl a k =>
    mkApp3 (mkConst ``ArExpr.shl) (mkRawNatLit w) (arExprToExpr a) (mkRawNatLit k)
  | w, .lshr a k =>
    mkApp3 (mkConst ``ArExpr.lshr) (mkRawNatLit w) (arExprToExpr a) (mkRawNatLit k)
  | w', @ArExpr.zext wSrc _ a =>
    mkApp3 (mkConst ``ArExpr.zext) (mkRawNatLit wSrc) (mkRawNatLit w') (arExprToExpr a)
  | w', @ArExpr.sext wSrc _ a =>
    mkApp3 (mkConst ``ArExpr.sext) (mkRawNatLit wSrc) (mkRawNatLit w') (arExprToExpr a)

private def mkDecideCore (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  let hTrue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp3 (mkConst ``of_decide_eq_true) p inst hTrue

private def sigmaBvPred : Expr :=
  mkLambda `w .default (mkConst ``Nat) (mkApp (mkConst ``BitVec) (.bvar 0))

private def sigmaBvTy : Expr :=
  mkApp2 (mkConst ``Sigma [0, 0]) (mkConst ``Nat) sigmaBvPred

private def mkSigmaBv (w : Nat) (v : Expr) : Expr :=
  mkApp4 (mkConst ``Sigma.mk [0, 0]) (mkConst ``Nat) sigmaBvPred (mkRawNatLit w) v

private def defaultSigmaBv : Expr :=
  mkSigmaBv 0 (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 0) (mkRawNatLit 0))

private def sigmaArPred : Expr :=
  mkLambda `w .default (mkConst ``Nat) (mkApp (mkConst ``ArExpr) (.bvar 0))

private def sigmaArTy : Expr :=
  mkApp2 (mkConst ``Sigma [0, 0]) (mkConst ``Nat) sigmaArPred

private def mkSigmaAr (w : Nat) (ae : Expr) : Expr :=
  mkApp4 (mkConst ``Sigma.mk [0, 0]) (mkConst ``Nat) sigmaArPred (mkRawNatLit w) ae

private def mkUnBvLam (w : Nat) (f : Expr → MetaM Expr) : MetaM Expr :=
  let bvTy := mkApp (mkConst ``BitVec) (mkRawNatLit w)
  withLocalDeclD `x bvTy fun x => do
    mkLambdaFVars #[x] (← f x)

private def mkBinBvLam (w : Nat) (op : Name) : MetaM Expr :=
  let bvTy := mkApp (mkConst ``BitVec) (mkRawNatLit w)
  withLocalDeclD `x bvTy fun x =>
    withLocalDeclD `y bvTy fun y => do
      mkLambdaFVars #[x, y] (← mkAppM op #[x, y])

private structure VarEntry where
  val  : Expr
  w    : Nat
  base : Nat
  deriving Inhabited

private structure StepEntry where
  w     : Nat
  ae    : ArExpr w
  orig  : Expr
  mkPrf : Expr → Expr → MetaM Expr

private instance : Inhabited StepEntry where
  default := ⟨0, .const 0 0#0, mkConst ``Unit.unit, fun _ _ => pure (mkConst ``Unit.unit)⟩

private structure ReflState where
  vars     : Array VarEntry := #[]
  nextAtom : Nat := 1
  steps    : Array StepEntry := #[]
  fvarMap  : PersistentHashMap FVarId (Nat × Nat) := {}
  cse      : PersistentHashMap Expr (Nat × Nat) := {}

private inductive ReflNode (w : Nat) where
  | leaf (ae : ArExpr w) (orig : Expr) (mkPrf : Expr → Expr → MetaM Expr)
  | step (id : Nat) (orig : Expr)

private def ReflNode.toOrig {w : Nat} : ReflNode w → Expr
  | .leaf _ orig _ => orig
  | .step _ orig => orig

private def ReflNode.toArExpr {w : Nat} (depth : Nat) : ReflNode w → ArExpr w
  | .leaf ae _ _ => ae
  | .step id _ => .ref (depth - 1 - id) w

private def ReflNode.mkPrfAt {w : Nat} (depth : Nat) (xsExpr σExpr envExpr : Expr) :
    ReflNode w → MetaM Expr
  | .leaf _ _ mkPrf => mkPrf xsExpr envExpr
  | .step id orig => do
    let idx := depth - 1 - id
    let lhsGet ← mkAppM ``List.getD #[envExpr, mkRawNatLit idx, defaultSigmaBv]
    let rhsPair := mkSigmaBv w orig
    let hGet ← mkExpectedTypeHint (← mkEqRefl rhsPair) (← mkEq lhsGet rhsPair)
    return mkAppN (mkConst ``ref_evalEnv_eq)
      #[σExpr, envExpr, mkRawNatLit idx, mkRawNatLit w, orig, hGet]

private def mkVarProof (k w base : Nat) (orig xsExpr envExpr : Expr) : MetaM Expr := do
  let xsLen ← mkAppM ``List.length #[xsExpr]
  let hk ← mkDecideCore (← mkAppM ``LT.lt #[mkRawNatLit k, xsLen])
  let lhsGet ← mkAppM ``List.getD #[xsExpr, mkRawNatLit k, defaultSigmaBv]
  let rhsPair := mkSigmaBv w orig
  let hGet ← mkExpectedTypeHint (← mkEqRefl rhsPair) (← mkEq lhsGet rhsPair)
  let prefixTake ← mkAppM ``List.take #[mkRawNatLit k, xsExpr]
  let sigmaFst := mkApp2 (mkConst ``Sigma.fst [0, 0]) (mkConst ``Nat) sigmaBvPred
  let prefixWidths ← mkAppM ``List.map #[sigmaFst, prefixTake]
  let prefixSum ← mkAppM ``List.sum #[prefixWidths]
  let rhsBase ← mkAppM ``HAdd.hAdd #[mkRawNatLit 1, prefixSum]
  let hb ← mkExpectedTypeHint (← mkEqRefl (mkRawNatLit base))
    (← mkEq (mkRawNatLit base) rhsBase)
  return mkAppN (mkConst ``var_envBits_eq)
    #[xsExpr, envExpr, mkRawNatLit k, mkRawNatLit base, mkRawNatLit w, orig, hk, hGet, hb]

private def isPrimBvConst (fn : Name) : Bool :=
  fn == ``HAdd.hAdd || fn == ``HMul.hMul || fn == ``HSub.hSub || fn == ``Neg.neg ||
  fn == ``HAnd.hAnd || fn == ``HOr.hOr || fn == ``HXor.hXor ||
  fn == ``Complement.complement || fn == ``HShiftLeft.hShiftLeft ||
  fn == ``HShiftRight.hShiftRight || fn == ``BitVec.shiftLeft ||
  fn == ``BitVec.ushiftRight || fn == ``BitVec.zeroExtend || fn == ``BitVec.truncate ||
  fn == ``BitVec.setWidth || fn == ``BitVec.signExtend || fn == ``BitVec.extractLsb' ||
  fn == ``HAppend.hAppend || fn == ``BitVec.append || fn == ``BitVec.replicate ||
  fn == ``BitVec.cast || fn == ``BitVec.ofNat || fn == ``OfNat.ofNat ||
  fn == ``BitVec.add || fn == ``BitVec.mul || fn == ``BitVec.sub || fn == ``BitVec.neg ||
  fn == ``BitVec.and || fn == ``BitVec.or || fn == ``BitVec.xor || fn == ``BitVec.not

private partial def tryUnfoldStep? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
    let inst ← whnf (e.getArg! 2)
    if inst.isAppOfArity ``Decidable.isTrue 2 then
      let thn := e.getArg! 3
      return some (if e.isAppOfArity ``dite 5 then thn.beta #[inst.getArg! 1] else thn)
    if inst.isAppOfArity ``Decidable.isFalse 2 then
      let els := e.getArg! 4
      return some (if e.isAppOfArity ``dite 5 then els.beta #[inst.getArg! 1] else els)
  if e.isAppOfArity ``cond 4 then
    let c ← whnf (e.getArg! 1)
    if c.isConstOf ``Bool.true then return some (e.getArg! 2)
    if c.isConstOf ``Bool.false then return some (e.getArg! 3)
  if let .proj pn idx s := e then
    if let .letE n ty val body nd := s then
      return some (.letE n ty val (.proj pn idx body) nd)
    if let some s' ← tryUnfoldStep? s then
      return some (.proj pn idx s')
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    let s := e.getArg! 2
    if let .letE n ty val body nd := s then
      return some (.letE n ty val (mkApp3 e.getAppFn (e.getArg! 0) (e.getArg! 1) body) nd)
    if let some s' ← tryUnfoldStep? s then
      return some (mkApp3 e.getAppFn (e.getArg! 0) (e.getArg! 1) s')
  let cfg : Meta.Config :=
    { zeta := false, zetaDelta := false, iota := true, beta := true, proj := .yesWithDelta }
  let e' ← withConfig (fun _ => cfg) (whnfCore e)
  if e' != e then return some e'
  let fn := e.getAppFn
  if let .const fnName _ := fn then
    if isPrimBvConst fnName then return none
    if let some u ← unfoldDefinition? e then return some u
    if let some u ← withTransparency .all (unfoldDefinition? e) then return some u
  return none

private def evalBvTyWidth? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnf ty
  if ty.isAppOfArity ``BitVec 1 then
    evalConstNat? (ty.getArg! 0)
  else
    return none

private def mkStepNode (w : Nat) (orig : Expr) (ae : ArExpr w)
    (mkPrf : Expr → Expr → MetaM Expr) (st : ReflState) : ReflNode w × ReflState :=
  let stepId := st.steps.size
  let st' := {
    st with
    steps := st.steps.push ⟨w, ae, orig, mkPrf⟩
    cse := st.cse.insert orig (stepId, w)
  }
  (.step stepId orig, st')

private partial def reflectCps (w : Nat) (e : Expr) (st : ReflState)
    (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).consumeMData
  if let .fvar fid := e then
    if let some (stepId, sw) := st.fvarMap.find? fid then
      if sw == w then
        return ← k (.step stepId e) st
  if let some (stepId, sw) := st.cse.find? e then
    if sw == w then
      return ← k (.step stepId e) st
  if let .letE n ty val body _ := e then
    if let some vw ← evalBvTyWidth? ty then
      return ← reflectCps vw val st fun nodeVal st1 => do
        withLetDecl n ty val (nondep := false) fun fvar => do
          let depth := st1.steps.size
          let aeVal := nodeVal.toArExpr depth
          let mkVal xsExpr envExpr := do
            let σExpr ← mkAppM ``envBits #[xsExpr]
            nodeVal.mkPrfAt depth xsExpr σExpr envExpr
          let stepId := st1.steps.size
          let st2 := {
            st1 with
            steps := st1.steps.push ⟨vw, aeVal, fvar, mkVal⟩
            fvarMap := st1.fvarMap.insert fvar.fvarId! (stepId, vw)
          }
          let res ← reflectCps w (body.instantiate1 fvar) st2 k
          mkLetFVars #[fvar] res (usedLetOnly := false) (generalizeNondepLet := false)
    else
      return ← reflectCps w (body.instantiate1 val) st k
  if e.isAppOfArity ``HAdd.hAdd 6 then
    return ← reflectBin w ``HAdd.hAdd ArExpr.add e (e.getArg! 4) (e.getArg! 5) st k
  if e.isAppOfArity ``HMul.hMul 6 then
    return ← reflectBin w ``HMul.hMul ArExpr.mul e (e.getArg! 4) (e.getArg! 5) st k
  if e.isAppOfArity ``HAnd.hAnd 6 then
    return ← reflectBin w ``HAnd.hAnd ArExpr.band e (e.getArg! 4) (e.getArg! 5) st k
  if e.isAppOfArity ``HOr.hOr 6 then
    return ← reflectBin w ``HOr.hOr ArExpr.bor e (e.getArg! 4) (e.getArg! 5) st k
  if e.isAppOfArity ``HXor.hXor 6 then
    return ← reflectBin w ``HXor.hXor ArExpr.bxor e (e.getArg! 4) (e.getArg! 5) st k
  if e.isAppOfArity ``HSub.hSub 6 then
    return ← reflectSub w e (e.getArg! 4) (e.getArg! 5) st k
  if e.isAppOfArity ``Neg.neg 3 then
    return ← reflectNeg w e (e.getArg! 2) st k
  if e.isAppOfArity ``Complement.complement 3 then
    return ← reflectCps w (e.getArg! 2) st fun nA st1 => do
      let d := st1.steps.size
      let ae := .bnot (nA.toArExpr d)
      let mkPrf xsExpr envExpr := do
        let σExpr ← mkAppM ``envBits #[xsExpr]
        let pA ← nA.mkPrfAt d xsExpr σExpr envExpr
        let lam ← mkUnBvLam w fun x => mkAppM ``Complement.complement #[x]
        mkCongrArg lam pA
      let (node, st2) := mkStepNode w e ae mkPrf st1
      k node st2
  if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 || e.isAppOfArity ``BitVec.shiftLeft 3 then
    let (aExpr, kExpr) :=
      if e.isAppOfArity ``BitVec.shiftLeft 3 then (e.getArg! 1, e.getArg! 2)
      else (e.getArg! 4, e.getArg! 5)
    if let some shift ← evalConstNat? kExpr then
      return ← reflectCps w aExpr st fun nA st1 => do
        let d := st1.steps.size
        let ae := .shl (nA.toArExpr d) shift
        let mkPrf xsExpr envExpr := do
          let σExpr ← mkAppM ``envBits #[xsExpr]
          let pA ← nA.mkPrfAt d xsExpr σExpr envExpr
          let lam ← mkUnBvLam w fun x =>
            mkAppM ``HShiftLeft.hShiftLeft #[x, mkRawNatLit shift]
          mkCongrArg lam pA
        let (node, st2) := mkStepNode w e ae mkPrf st1
        k node st2
  if e.isAppOfArity ``HShiftRight.hShiftRight 6 || e.isAppOfArity ``BitVec.ushiftRight 3 then
    let (aExpr, kExpr) :=
      if e.isAppOfArity ``BitVec.ushiftRight 3 then (e.getArg! 1, e.getArg! 2)
      else (e.getArg! 4, e.getArg! 5)
    if let some shift ← evalConstNat? kExpr then
      return ← reflectCps w aExpr st fun nA st1 => do
        let d := st1.steps.size
        let ae := .lshr (nA.toArExpr d) shift
        let mkPrf xsExpr envExpr := do
          let σExpr ← mkAppM ``envBits #[xsExpr]
          let pA ← nA.mkPrfAt d xsExpr σExpr envExpr
          let lam ← mkUnBvLam w fun x =>
            mkAppM ``HShiftRight.hShiftRight #[x, mkRawNatLit shift]
          mkCongrArg lam pA
        let (node, st2) := mkStepNode w e ae mkPrf st1
        k node st2
  if e.isAppOfArity ``BitVec.setWidth 3 || e.isAppOfArity ``BitVec.zeroExtend 3 ||
      e.isAppOfArity ``BitVec.truncate 3 then
    if let some vw ← evalConstNat? (e.getArg! 0) then
      return ← reflectCps vw (e.getArg! 2) st fun nA st1 => do
        let d := st1.steps.size
        let ae := .zext w (nA.toArExpr d)
        let mkPrf xsExpr envExpr := do
          let σExpr ← mkAppM ``envBits #[xsExpr]
          let pA ← nA.mkPrfAt d xsExpr σExpr envExpr
          let lam ← mkUnBvLam vw fun x =>
            mkAppM ``BitVec.setWidth #[mkRawNatLit w, x]
          mkCongrArg lam pA
        let (node, st2) := mkStepNode w e ae mkPrf st1
        k node st2
  if e.isAppOfArity ``BitVec.signExtend 3 then
    if let some vw ← evalConstNat? (e.getArg! 0) then
      return ← reflectCps vw (e.getArg! 2) st fun nA st1 => do
        let d := st1.steps.size
        let ae := .sext w (nA.toArExpr d)
        let mkPrf xsExpr envExpr := do
          let σExpr ← mkAppM ``envBits #[xsExpr]
          let pA ← nA.mkPrfAt d xsExpr σExpr envExpr
          let lam ← mkUnBvLam vw fun x =>
            mkAppM ``BitVec.signExtend #[mkRawNatLit w, x]
          mkCongrArg lam pA
        let (node, st2) := mkStepNode w e ae mkPrf st1
        k node st2
  if e.isAppOfArity ``BitVec.extractLsb' 4 then
    if let (some vw, some lo, some len) :=
        (← evalConstNat? (e.getArg! 0), ← evalConstNat? (e.getArg! 1),
          ← evalConstNat? (e.getArg! 2)) then
      if len == w then
        return ← reflectCps vw (e.getArg! 3) st fun nA st1 => do
          let d := st1.steps.size
          let ae := .zext w (.lshr (nA.toArExpr d) lo)
          let mkPrf xsExpr envExpr := do
            let σExpr ← mkAppM ``envBits #[xsExpr]
            let pA ← nA.mkPrfAt d xsExpr σExpr envExpr
            let lam ← mkUnBvLam vw fun x => do
              mkAppM ``BitVec.setWidth
                #[mkRawNatLit w, ← mkAppM ``HShiftRight.hShiftRight #[x, mkRawNatLit lo]]
            let pSw ← mkCongrArg lam pA
            let hEx := mkAppN (mkConst ``extractLsb'_eq_setWidth_ushiftRight)
              #[mkRawNatLit vw, nA.toOrig, mkRawNatLit lo, mkRawNatLit w]
            mkEqTrans pSw (← mkEqSymm hEx)
          let (node, st2) := mkStepNode w e ae mkPrf st1
          k node st2
  if e.isAppOfArity ``HAppend.hAppend 6 || e.isAppOfArity ``BitVec.append 4 then
    let (aExpr, bExpr) :=
      if e.isAppOfArity ``BitVec.append 4 then (e.getArg! 2, e.getArg! 3)
      else (e.getArg! 4, e.getArg! 5)
    if let (some w1, some w2) :=
        (← evalBvTyWidth? (← inferType aExpr), ← evalBvTyWidth? (← inferType bExpr)) then
      if w1 + w2 == w then
        return ← reflectAppend w w1 w2 e aExpr bExpr st k
  if e.isAppOfArity ``BitVec.replicate 3 then
    if let (some w0, some n) :=
        (← evalConstNat? (e.getArg! 0), ← evalConstNat? (e.getArg! 1)) then
      if w0 == 1 && n == w then
        return ← reflectCps 1 (e.getArg! 2) st fun nB st1 => do
          let d := st1.steps.size
          let ae := .sext w (nB.toArExpr d)
          let mkPrf xsExpr envExpr := do
            let σExpr ← mkAppM ``envBits #[xsExpr]
            let pB ← nB.mkPrfAt d xsExpr σExpr envExpr
            let lam ← mkUnBvLam 1 fun x =>
              mkAppM ``BitVec.signExtend #[mkRawNatLit w, x]
            let pSext ← mkCongrArg lam pB
            let hRep := mkAppN (mkConst ``replicate_one_eq_signExtend)
              #[mkRawNatLit w, nB.toOrig]
            mkEqTrans pSext (← mkEqSymm hRep)
          let (node, st2) := mkStepNode w e ae mkPrf st1
          k node st2
  if e.isAppOfArity ``BitVec.cast 4 then
    if let (some w0, some w1) :=
        (← evalConstNat? (e.getArg! 0), ← evalConstNat? (e.getArg! 1)) then
      if w0 == w && w1 == w then
        return ← reflectCps w (e.getArg! 3) st k
  if e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``BitVec.ofNat 2 then
    if let some n ← evalConstNat? (e.getArg! 1) then
      let ae := .const w (BitVec.ofNat w n)
      let mkPrf _ _ := mkEqRefl e
      return ← k (.leaf ae e mkPrf) st
  if let some e' ← tryUnfoldStep? e then
    return ← reflectCps w e' st k
  if e.hasLooseBVars then
    throwError m!"arisca_wasm_decide: unexpected loose bound variable in `{e}`"
  if let some idx := st.vars.findIdx? (fun v => v.val == e && v.w == w) then
    let ve := st.vars[idx]!
    let ae := .var ve.base w
    let mkPrf xsExpr envExpr := mkVarProof idx w ve.base e xsExpr envExpr
    return ← k (.leaf ae e mkPrf) st
  let idx := st.vars.size
  let base := st.nextAtom
  let st' := {
    st with
    vars := st.vars.push ⟨e, w, base⟩
    nextAtom := base + w
  }
  let ae := .var base w
  let mkPrf xsExpr envExpr := mkVarProof idx w base e xsExpr envExpr
  k (.leaf ae e mkPrf) st'
where
  reflectBin (w : Nat) (opName : Name) (ctor : ArExpr w → ArExpr w → ArExpr w)
      (orig aExpr bExpr : Expr) (st : ReflState)
      (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr :=
    reflectCps w aExpr st fun nA st1 =>
      reflectCps w bExpr st1 fun nB st2 => do
        let d := st2.steps.size
        let ae := ctor (nA.toArExpr d) (nB.toArExpr d)
        let mkPrf xsExpr envExpr := do
          let σExpr ← mkAppM ``envBits #[xsExpr]
          let pA ← nA.mkPrfAt d xsExpr σExpr envExpr
          let pB ← nB.mkPrfAt d xsExpr σExpr envExpr
          let lam ← mkBinBvLam w opName
          mkCongr (← mkCongrArg lam pA) pB
        let (node, st3) := mkStepNode w orig ae mkPrf st2
        k node st3

  reflectSub (w : Nat) (orig aExpr bExpr : Expr) (st : ReflState)
      (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr :=
    reflectCps w aExpr st fun nA st1 =>
      reflectCps w bExpr st1 fun nB st2 => do
        let d := st2.steps.size
        let ae := .add (nA.toArExpr d) (.add (.bnot (nB.toArExpr d)) (.const w 1#w))
        let mkPrf xsExpr envExpr := do
          let σExpr ← mkAppM ``envBits #[xsExpr]
          let pA ← nA.mkPrfAt d xsExpr σExpr envExpr
          let pB ← nB.mkPrfAt d xsExpr σExpr envExpr
          let notLam ← mkUnBvLam w fun x => mkAppM ``Complement.complement #[x]
          let pNotB ← mkCongrArg notLam pB
          let addLam ← mkBinBvLam w ``HAdd.hAdd
          let bvOne := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit 1)
          let pNotPlusOne ← mkCongr (← mkCongrArg addLam pNotB) (← mkEqRefl bvOne)
          let pSum ← mkCongr (← mkCongrArg addLam pA) pNotPlusOne
          let hSub := mkAppN (mkConst ``sub_eq_add_not_add_one)
            #[mkRawNatLit w, nA.toOrig, nB.toOrig]
          mkEqTrans pSum (← mkEqSymm hSub)
        let (node, st3) := mkStepNode w orig ae mkPrf st2
        k node st3

  reflectNeg (w : Nat) (orig aExpr : Expr) (st : ReflState)
      (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr :=
    reflectCps w aExpr st fun nA st1 => do
      let d := st1.steps.size
      let ae := .add (.bnot (nA.toArExpr d)) (.const w 1#w)
      let mkPrf xsExpr envExpr := do
        let σExpr ← mkAppM ``envBits #[xsExpr]
        let pA ← nA.mkPrfAt d xsExpr σExpr envExpr
        let notLam ← mkUnBvLam w fun x => mkAppM ``Complement.complement #[x]
        let pNotA ← mkCongrArg notLam pA
        let addLam ← mkBinBvLam w ``HAdd.hAdd
        let bvOne := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit 1)
        let pSum ← mkCongr (← mkCongrArg addLam pNotA) (← mkEqRefl bvOne)
        let hNeg := mkAppN (mkConst ``neg_eq_not_add_one) #[mkRawNatLit w, nA.toOrig]
        mkEqTrans pSum (← mkEqSymm hNeg)
      let (node, st2) := mkStepNode w orig ae mkPrf st1
      k node st2

  reflectAppend (w w1 w2 : Nat) (orig aExpr bExpr : Expr) (st : ReflState)
      (k : ReflNode w → ReflState → MetaM Expr) : MetaM Expr :=
    reflectCps w1 aExpr st fun nA st1 =>
      reflectCps w2 bExpr st1 fun nB st2 => do
        let d := st2.steps.size
        let ae := .bor (.shl (.zext w (nA.toArExpr d)) w2) (.zext w (nB.toArExpr d))
        let mkPrf xsExpr envExpr := do
          let σExpr ← mkAppM ``envBits #[xsExpr]
          let pA ← nA.mkPrfAt d xsExpr σExpr envExpr
          let pB ← nB.mkPrfAt d xsExpr σExpr envExpr
          let lamA ← mkUnBvLam w1 fun x => do
            let sx ← mkAppM ``BitVec.setWidth #[mkRawNatLit w, x]
            mkAppM ``HShiftLeft.hShiftLeft #[sx, mkRawNatLit w2]
          let lamB ← mkUnBvLam w2 fun x =>
            mkAppM ``BitVec.setWidth #[mkRawNatLit w, x]
          let orLam ← mkBinBvLam w ``HOr.hOr
          let pOr ← mkCongr (← mkCongrArg orLam (← mkCongrArg lamA pA)) (← mkCongrArg lamB pB)
          let hApp := mkAppN (mkConst ``append_eq_shl_or)
            #[mkRawNatLit w1, mkRawNatLit w2, nA.toOrig, nB.toOrig]
          mkEqTrans pOr (← mkEqSymm hApp)
        let (node, st3) := mkStepNode w orig ae mkPrf st2
        k node st3

private def mkVarsListExpr (vars : Array VarEntry) : Expr :=
  let nil := mkApp (mkConst ``List.nil [0]) sigmaBvTy
  vars.reverse.foldl (fun acc v =>
    mkApp3 (mkConst ``List.cons [0]) sigmaBvTy (mkSigmaBv v.w v.val) acc) nil

private partial def buildDagProof (w : Nat) (lhsOrig rhsOrig : Expr)
    (nL : ReflNode w) (nR : ReflNode w) (st : ReflState)
    (axName : Name) : MetaM Expr := do
  let nAtoms := st.nextAtom - 1
  let wExpr := mkRawNatLit w
  let nAtomsExpr := mkRawNatLit nAtoms
  let xsExpr := mkVarsListExpr st.vars
  let σExpr ← mkAppM ``envBits #[xsExpr]
  let p0 := mkApp (mkConst ``List.nil [0]) sigmaArTy
  let v0 := mkApp (mkConst ``List.nil [0]) sigmaBvTy
  let h0 ← mkEqRefl (← mkAppM ``evalProgRev #[σExpr, p0])
  go 0 p0 v0 h0 nAtomsExpr wExpr xsExpr σExpr
where
  go (idx : Nat) (pCur vCur hEnvCur : Expr) (nAtomsExpr wExpr xsExpr σExpr : Expr) :
      MetaM Expr := do
    if idx < st.steps.size then
      let s := st.steps[idx]!
      let swExpr := mkRawNatLit s.w
      let saeExpr := arExprToExpr s.ae
      let pNextVal := mkApp3 (mkConst ``List.cons [0]) sigmaArTy (mkSigmaAr s.w saeExpr) pCur
      let vNextVal := mkApp3 (mkConst ``List.cons [0]) sigmaBvTy (mkSigmaBv s.w s.orig) vCur
      let pListTy := mkApp (mkConst ``List [0]) sigmaArTy
      let vListTy := mkApp (mkConst ``List [0]) sigmaBvTy
      withLetDecl `p pListTy pNextVal (nondep := false) fun pNext =>
        withLetDecl `v vListTy vNextVal (nondep := false) fun vNext => do
          let hv ← s.mkPrf xsExpr vCur
          let hEnvNext := mkAppN (mkConst ``evalProgRev_cons_step)
            #[σExpr, swExpr, saeExpr, pCur, vCur, s.orig, hEnvCur, hv]
          let body ← go (idx + 1) pNext vNext hEnvNext nAtomsExpr wExpr xsExpr σExpr
          mkLetFVars #[pNext, vNext] body (usedLetOnly := false) (generalizeNondepLet := false)
    else
      let depth := st.steps.size
      let lhsE := nL.toArExpr depth
      let rhsE := nR.toArExpr depth
      let lhsExpr := arExprToExpr lhsE
      let rhsExpr := arExprToExpr rhsE
      let progLit := st.steps.foldl (fun acc s =>
        mkApp3 (mkConst ``List.cons [0]) sigmaArTy (mkSigmaAr s.w (arExprToExpr s.ae)) acc)
        (mkApp (mkConst ``List.nil [0]) sigmaArTy)
      let bdLit := mkAppN (mkConst ``blastDag)
        #[nAtomsExpr, wExpr, progLit, lhsExpr, rhsExpr]
      let gLit ← mkAppM ``Prod.fst #[bdLit]
      let outsPairLit ← mkAppM ``Prod.snd #[bdLit]
      let outsLit ← mkAppM ``List.append
        #[← mkAppM ``Prod.fst #[outsPairLit], ← mkAppM ``Prod.snd #[outsPairLit]]
      let arAig ← mkAppM
        ``LeanQbe.T.Examples.Arisca.Proof.ariscaAigOfBitblast #[gLit, outsLit]
      let bvTwo := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit 2)
      let propTy ← mkAppM ``LeanQbe.T.Examples.Arisca.Proof.ariscaCircuitProp #[bvTwo, arAig]
      if propTy.hasFVar || propTy.hasMVar then
        throwError m!"arisca_wasm_decide: internal error, non-closed axiom type `{propTy}`"
      Lean.addDecl <| .axiomDecl {
        name := axName
        levelParams := []
        type := propTy
        isUnsafe := false
      }
      let hw1Prf ← mkDecideCore (← mkAppM ``LE.le #[mkRawNatLit 1, wExpr])
      let hw128Prf ← mkDecideCore (← mkAppM ``LE.le #[wExpr, mkRawNatLit 128])
      let pwExpr ← mkAppM ``progWidths #[pCur]
      let hvp ← mkAppM ``progVarsIn #[nAtomsExpr, pCur]
      let hvl ← mkAppM ``ArExpr.varsInEnv #[nAtomsExpr, pwExpr, lhsExpr]
      let hvr ← mkAppM ``ArExpr.varsInEnv #[nAtomsExpr, pwExpr, rhsExpr]
      let hvarsBool ← mkAppM ``Bool.and #[hvp, ← mkAppM ``Bool.and #[hvl, hvr]]
      let hvarsPrf ← mkDecideCore (← mkEq hvarsBool (mkConst ``true))
      let capBound ← mkAppM ``dagSizeBound #[nAtomsExpr, pCur, lhsExpr, rhsExpr]
      let capMul ← mkAppM ``HMul.hMul #[mkRawNatLit 2, capBound]
      let hcapPrf ← mkDecideCore (← mkAppM ``LT.lt #[capMul, mkRawNatLit 4294967296])
      let hCore := mkAppN (mkConst ``arisca_wasm_sound_dag_fast)
        #[nAtomsExpr, wExpr, hw1Prf, hw128Prf,
          pCur, lhsExpr, rhsExpr, σExpr, hvarsPrf, hcapPrf, mkConst axName]
      let hEvalL0 ← nL.mkPrfAt depth xsExpr σExpr vCur
      let hEvalR0 ← nR.mkPrfAt depth xsExpr σExpr vCur
      let lhsLam ← withLocalDeclD `env (mkApp (mkConst ``List [0]) sigmaBvTy) fun env => do
        mkLambdaFVars #[env] (← mkAppM ``ArExpr.evalEnv #[σExpr, env, lhsExpr])
      let rhsLam ← withLocalDeclD `env (mkApp (mkConst ``List [0]) sigmaBvTy) fun env => do
        mkLambdaFVars #[env] (← mkAppM ``ArExpr.evalEnv #[σExpr, env, rhsExpr])
      let hEvalL ← mkEqTrans (← mkCongrArg lhsLam hEnvCur) hEvalL0
      let hEvalR ← mkEqTrans (← mkCongrArg rhsLam hEnvCur) hEvalR0
      let prf ← mkEqTrans (← mkEqSymm hEvalL) (← mkEqTrans hCore hEvalR)
      mkExpectedTypeHint prf (← mkEq lhsOrig rhsOrig)

end

public section

/-- Solve `BitVec w` (`1 ≤ w ≤ 128`) equality goals by reflecting into a `let`-DAG `ArExpr`,
bitblasting to AIGER via `blastDag`, running the live Wasm-sandboxed ARiSCA `.so`, minting
a closed per-goal `_leanqbe.arisca_wasm.ax_N` axiom, and closing via `arisca_wasm_sound_dag_fast`.
-/
elab "arisca_wasm_decide" : tactic => do
  evalTactic (← `(tactic| intros))
  let goal ← getMainGoal
  goal.withContext do
    let tTotal0 ← IO.monoNanosNow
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
    let axName ← Lean.mkAuxDeclName `_leanqbe.arisca_wasm.ax
    let prf ← reflectCps w lhs {} fun nL st1 =>
      reflectCps w rhs st1 fun nR st2 => do
        let nAtoms := st2.nextAtom - 1
        let progRev := st2.steps.toList.reverse.map fun s => (⟨s.w, s.ae⟩ : Σ k, ArExpr k)
        let depth := st2.steps.size
        let lhsE := nL.toArExpr depth
        let rhsE := nR.toArExpr depth
        if !(2 * dagSizeBound nAtoms progRev lhsE rhsE < 4294967296) then
          throwError "arisca_wasm_decide: AIG bound exceeds 32-bit capacity"
        let (g, outsL, outsR) := blastDag nAtoms w progRev lhsE rhsE
        let tBlast1 ← IO.monoNanosNow
        let aigBytes := aigerOfBitblast g (outsL ++ outsR)
        let (soMs, runnerMs, solveMs) ← runLivePilotAiger aigBytes
        let tElab0 ← IO.monoNanosNow
        let p ← buildDagProof w nL.toOrig nR.toOrig nL nR st2 axName
        let tTotal1 ← IO.monoNanosNow
        if (← IO.getEnv "ARISCA_WASM_PROFILE") == some "1" then
          IO.eprintln s!"[arisca_wasm_profile] w={w} A={g.nodes.size} vars={st2.vars.size} \
            steps={st2.steps.size} reflect_blast_ms={nsToMs tTotal0 tBlast1} \
            so_ms={soMs} runner_ms={runnerMs} solve_ms={solveMs} \
            proof_ms={nsToMs tElab0 tTotal1} total_ms={nsToMs tTotal0 tTotal1}"
        return p
    goal.assign prf

end

end LeanQbeTest.T.WasmAriscaPilotTactic
