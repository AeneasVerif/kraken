/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.GrindCheckersACX64
public import LeanQbeAttest
meta import Lean
meta import LeanQbeNative
meta import LeanQbeAttest
meta import LeanQbeTest.T.GrindCheckersACX64

/-!
# 4-Way Pinned Benchmark: `grind` Kernel vs `FastInterp` (`Pack64`) vs Native JIT vs C `-O3`

Benchmarks Priority 3 (`GrindCheckers.AC` Direct Verified C0 Normalization Solver + Rewrite-Chain
Checker) across scaling `ACNorm_n` (`n = 10, 25, 50, 80, 120, 250`) and `ACChain_10` / `ACChain_25`:

1. **`grind` baseline**: `t_grind_tac` + `t_grind_kernel` (`Environment.addDeclCore` into clean
   `envBefore` on all hoisted aux theorems + main theorem) + structural `dagSize`.
2. **`FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`, `<= std3`)**: `t_encode` + native compiled
   `t_fi_run` (`runFastInterpPackedRc`) + `t_kernel_denoteK` (`Environment.addDeclCore`).
3. **`LeanQbeNative` W^X JIT (`acReal : Realization byteSem acUnit`)**: `t_encode` + `t_jit_run`
   (`Code.run` W^X arena + `call6`) + `t_kernel_denoteK` (`Environment.addDeclCore` on the real
   attested theorem minted by `LeanQbe.Attest.runAttested`, audited for `std3 + {_native_obs}`).
4. **`clang -O3` reference ceiling**: C99 `ac_check_bytes` on the identical `AC01` wire buffers.
-/

set_option autoImplicit false

namespace AcBench

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbeTest.T.GrindCheckersACX64

/-- Mode 1 specialization of `ac_chain_sound` for `Std.Associative` + `Std.Commutative`
(`flags = 1`), keeping the attested proof term compact (`O(1)` overhead). -/
public theorem ac_chain_ac_sound {α : Type} {workLen : Nat} {prob cert : SizedBytes}
    (h : (acProc workLen).post (sizedInputs #[prob, cert]) ⟨1#64, #[]⟩)
    (ctx : Lean.Grind.AC.Context α) [instA : Std.Associative ctx.op]
    [instC : Std.Commutative ctx.op]
    (hflags : probFlagsK prob.n = 1)
    (hhyps : hypsHoldK ctx prob.n) :
    denoteGoalLhsK ctx prob.n = denoteGoalRhsK ctx prob.n :=
  ac_chain_sound h ctx
    (by rw [hflags]; exact ⟨instA, fun _ => instC,
      fun hf => absurd hf (by decide), fun hf => absurd hf (by decide)⟩)
    hhyps

meta section

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native.Std3Guard

private def fmtMs (f : Float) : String :=
  let scaled := (Float.round (f * 1000.0)).toUInt64.toNat
  let whole := scaled / 1000
  let frac := toString (scaled % 1000)
  let pad := String.ofList (List.replicate (3 - frac.length) '0')
  s!"{whole}.{pad}{frac}"

private def fmtX (f : Float) : String :=
  let scaled := (Float.round (f * 10.0)).toUInt64.toNat
  let whole := scaled / 10
  let frac := scaled % 10
  s!"{whole}.{frac}x"

/-- Structural DAG node count (`0` unsafe primitives). -/
private def dagSize (e : Expr) : Nat :=
  ((go e).run {}).2.size
where
  go (x : Expr) : StateM (Std.HashSet Expr) Unit := do
    if (← get).contains x then return
    modify (·.insert x)
    match x with
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()

/-- Collect newly minted helper constants in topological order (`0` unsafe primitives). -/
private partial def collectNewConsts (envBefore envAfter : Environment) (e : Expr) : Array Name :=
  let (_, _, ord) := visitExpr envBefore envAfter e ({}, {}, #[])
  ord
where
  visitExpr (envB envA : Environment) (x : Expr)
      (st : Std.HashSet Expr × Std.HashSet Name × Array Name) :
      Std.HashSet Expr × Std.HashSet Name × Array Name :=
    if st.1.contains x then st
    else
      let st := (st.1.insert x, st.2.1, st.2.2)
      match x with
      | .const n _ =>
        if !envB.contains n && !st.2.1.contains n then
          let st := (st.1, st.2.1.insert n, st.2.2)
          match envA.find? n with
          | some ci =>
            let st := visitExpr envB envA ci.type st
            let st := match ci.value? (allowOpaque := true) with
              | some v => visitExpr envB envA v st
              | none => st
            (st.1, st.2.1, st.2.2.push n)
          | none => st
        else st
      | .app f a => visitExpr envB envA a (visitExpr envB envA f st)
      | .lam _ t b _ | .forallE _ t b _ =>
        visitExpr envB envA b (visitExpr envB envA t st)
      | .letE _ t v b _ =>
        visitExpr envB envA b (visitExpr envB envA v (visitExpr envB envA t st))
      | .mdata _ b | .proj _ _ b => visitExpr envB envA b st
      | _ => st

private def elabGoal (code : String) : MetaM Expr := do
  let env ← getEnv
  match Parser.runParserCategory env `term code with
  | .error e => throwError "parse error: {e}"
  | .ok stx =>
    let (e, _) ← (do
      let e ← Elab.Term.elabTerm stx (some (mkSort Level.zero))
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e).run {} {}
    return e

/-- Identical `ACNorm_n` generator from `bench_grind_kernel.lean`. -/
private def genACGoalStr (n : Nat) : String := Id.run do
  let mut binders := "(α : Type) (op : α → α → α) [Std.Associative op] [Std.Commutative op] "
  for i in [0:n] do
    binders := binders ++ s!"(x{i} : α) "
  let mut fwd := "x0"
  let mut rev := s!"x{n - 1}"
  for i in [1:n] do
    fwd := s!"op ({fwd}) x{i}"
    rev := s!"op x{n - 1 - i} ({rev})"
  s!"∀ {binders}, {fwd} = {rev}"

/-- Identical `ACChain_n` generator from `bench_grind_kernel.lean`. -/
private def genACChainGoalStr (n : Nat) : String := Id.run do
  let mut binders :=
    "(α : Type) (op : α → α → α) [Std.Associative op] [Std.Commutative op] (z : α) "
  for i in [0:n + 1] do
    binders := binders ++ s!"(x{i} : α) "
  let mut hStr := ""
  for i in [0:n] do
    hStr := hStr ++ s!"(h{i} : op x{i} z = op z x{i + 1}) "
  s!"∀ {binders} {hStr}, op (op x0 z) z = op z (op x{n} z)"

private def buildNormExprs (n : Nat) : Lean.Grind.AC.Expr × Lean.Grind.AC.Expr := Id.run do
  let mut fwd : Lean.Grind.AC.Expr := .var 0
  let mut rev : Lean.Grind.AC.Expr := .var (n - 1)
  for i in [1:n] do
    fwd := .op fwd (.var i)
    rev := .op (.var (n - 1 - i)) rev
  return (fwd, rev)

/-- Wide 10-step AC rewrite chain in a 35-atom AC context (`h_i : op y_i z_i = y_{i+1}`). -/
private def genACChainWideGoalStr (nSteps nPad : Nat) : String := Id.run do
  let mut binders := "(α : Type) (op : α → α → α) [Std.Associative op] [Std.Commutative op] "
  for i in [0:nSteps + 1] do
    binders := binders ++ s!"(y{i} : α) "
  for i in [0:nSteps] do
    binders := binders ++ s!"(z{i} : α) "
  for i in [0:nPad] do
    binders := binders ++ s!"(p{i} : α) "
  let mut hStr := ""
  for i in [0:nSteps] do
    hStr := hStr ++ s!"(h{i} : op y{i} z{i} = y{i + 1}) "
  let mut lhsAtoms : Array String := #["y0"]
  for i in [0:nSteps] do lhsAtoms := lhsAtoms.push s!"z{i}"
  for i in [0:nPad] do lhsAtoms := lhsAtoms.push s!"p{i}"
  let mut rhsAtoms : Array String := #[s!"y{nSteps}"]
  for i in [0:nPad] do rhsAtoms := rhsAtoms.push s!"p{i}"
  let mut lhs := lhsAtoms[0]!
  for i in [1:lhsAtoms.size] do
    lhs := s!"op ({lhs}) {lhsAtoms[i]!}"
  let mut rhs := rhsAtoms[rhsAtoms.size - 1]!
  for i in [1:rhsAtoms.size] do
    rhs := s!"op {rhsAtoms[rhsAtoms.size - 1 - i]!} ({rhs})"
  s!"∀ {binders} {hStr}, {lhs} = {rhs}"

private def buildChainWideData (nSteps nPad : Nat) :
    Lean.Grind.AC.Expr × Lean.Grind.AC.Expr ×
      Array (Lean.Grind.AC.Expr × Lean.Grind.AC.Expr) × Array AcStepCert := Id.run do
  -- Var layout: y0..y_{nSteps} = 0..nSteps; z0..z_{nSteps-1} = (nSteps+1)..(2*nSteps);
  -- p0..p_{nPad-1} = (2*nSteps+1)..(2*nSteps+nPad)
  let yIdx (i : Nat) := i
  let zIdx (i : Nat) := nSteps + 1 + i
  let pIdx (i : Nat) := 2 * nSteps + 1 + i
  let mut lhsVars : Array Nat := #[yIdx 0]
  for i in [0:nSteps] do lhsVars := lhsVars.push (zIdx i)
  for i in [0:nPad] do lhsVars := lhsVars.push (pIdx i)
  let mut rhsVars : Array Nat := #[yIdx nSteps]
  for i in [0:nPad] do rhsVars := rhsVars.push (pIdx i)
  let mut lhs : Lean.Grind.AC.Expr := .var lhsVars[0]!
  for i in [1:lhsVars.size] do lhs := .op lhs (.var lhsVars[i]!)
  let mut rhs : Lean.Grind.AC.Expr := .var rhsVars[rhsVars.size - 1]!
  for i in [1:rhsVars.size] do rhs := .op (.var rhsVars[rhsVars.size - 1 - i]!) rhs
  let mut padU32 : Array UInt32 := #[]
  for i in [0:nPad] do padU32 := padU32.push (UInt32.ofNat (pIdx i))
  let mut hyps : Array (Lean.Grind.AC.Expr × Lean.Grind.AC.Expr) := #[]
  let mut steps : Array AcStepCert := #[]
  for i in [0:nSteps] do
    hyps := hyps.push (.op (.var (yIdx i)) (.var (zIdx i)), .var (yIdx (i + 1)))
    let mut suf : Array UInt32 := #[]
    for j in [i + 1 : nSteps] do suf := suf.push (UInt32.ofNat (zIdx j))
    steps := steps.push { hypIdx := UInt32.ofNat i, dir := 0, pre := padU32, suf }
  return (lhs, rhs, hyps, steps)

private structure GrindMeas where
  ok     : Bool
  tacMs  : Float
  kerMs  : Float
  dag    : Nat

private def benchGrind (label : String) (goalTy : Expr) : MetaM GrindMeas := do
  let envBefore ← getEnv
  let mut bestTac := 1e18
  let mut savedDecls : Array Declaration := #[]
  let mut savedDag := 0
  for rep in [0:5] do
    setEnv envBefore
    let t0 ← IO.monoNanosNow
    let mvar ← mkFreshExprMVar goalTy
    let ok ← try
      let stx ← `(tactic| grind)
      let (goals, _) ← Elab.runTactic mvar.mvarId! stx
      pure goals.isEmpty
    catch _ =>
      pure false
    let t1 ← IO.monoNanosNow
    if !ok then
      setEnv envBefore
      return { ok := false, tacMs := (t1 - t0).toFloat / 1e6, kerMs := 0.0, dag := 0 }
    let ms := (t1 - t0).toFloat / 1e6
    if ms < bestTac then bestTac := ms
    if rep == 0 then
      let envAfter ← getEnv
      let pf ← instantiateMVars mvar
      let newConsts := collectNewConsts envBefore envAfter pf
      let mut dag := dagSize pf
      let mut decls : Array Declaration := #[]
      for n in newConsts do
        if let some ci := envAfter.find? n then
          if let some v := ci.value? (allowOpaque := true) then
            dag := dag + dagSize v
            decls := decls.push (.thmDecl {
              name := n, levelParams := ci.levelParams, type := ci.type, value := v
            })
      decls := decls.push (.thmDecl {
        name := Name.mkSimple s!"_grind_{label}"
        levelParams := [], type := goalTy, value := pf
      })
      savedDecls := decls
      savedDag := dag
    if ms > 250.0 then break
  setEnv envBefore
  let mut bestKer := 1e18
  for _ in [0:5] do
    let k0 ← IO.monoNanosNow
    let mut curEnv := envBefore
    for d in savedDecls do
      match curEnv.addDeclCore 0 0 d none with
      | .ok e' => curEnv := e'
      | .error err =>
        let msg ← (err.toMessageData (← getOptions)).toString
        throwError "{label}: grind kernel error: {msg}"
    let k1 ← IO.monoNanosNow
    let kms := (k1 - k0).toFloat / 1e6
    if kms < bestKer then bestKer := kms
    if kms > 250.0 then break
  return { ok := true, tacMs := bestTac, kerMs := bestKer, dag := savedDag }

private def sizedLit (b : ByteArray) : Expr :=
  mkApp2 (mkConst ``SizedBytes.mk) (mkRawNatLit b.size) (mkRawNatLit (encodeByteArray b))

private partial def mkAndRightChain (hyps : Array Expr) (i : Nat) : MetaM (Expr × Expr) := do
  let hi := hyps[i]!
  let tyi ← inferType hi
  if i + 1 >= hyps.size then
    return (tyi, hi)
  else
    let (restTy, restPrf) ← mkAndRightChain hyps (i + 1)
    let prf := mkApp4 (mkConst ``And.intro) tyi restTy hi restPrf
    let ty := mkApp2 (mkConst ``And) tyi restTy
    return (ty, prf)

private structure C0ProofMeas where
  encMs : Float
  jitMs : Float
  kerMs : Float
  dag   : Nat

private inductive BenchKind where
  | norm (n : Nat)
  | chainSimple (n : Nat)
  | chainWide (nSteps : Nat) (nPad : Nat)

private def buildChainSimpleData (n : Nat) :
    Lean.Grind.AC.Expr × Lean.Grind.AC.Expr ×
      Array (Lean.Grind.AC.Expr × Lean.Grind.AC.Expr) × Array AcStepCert := Id.run do
  let lhs : Lean.Grind.AC.Expr := .op (.op (.var 1) (.var 0)) (.var 0)
  let rhs : Lean.Grind.AC.Expr := .op (.var 0) (.op (.var (n + 1)) (.var 0))
  let mut hyps : Array (Lean.Grind.AC.Expr × Lean.Grind.AC.Expr) := #[]
  let mut steps : Array AcStepCert := #[]
  for i in [0:n] do
    hyps := hyps.push (.op (.var (i + 1)) (.var 0), .op (.var 0) (.var (i + 2)))
    steps := steps.push { hypIdx := UInt32.ofNat i, dir := 0, pre := #[], suf := #[0] }
  return (lhs, rhs, hyps, steps)

private def benchC0AndAttest (label : String) (kind : BenchKind) (goalTy : Expr)
    (jitCode : LeanQbe.Native.Code) (jitEntry : Nat)
    (probPath certPath : String) (workLen : Nat) : MetaM C0ProofMeas := do
  -- 1. Measure `t_encode` (AC01 wire encoding + SizedBytes literal construction)
  let mut bestEnc := 1e18
  let mut probBA := ByteArray.empty
  let mut certBA := ByteArray.empty
  let mut probE := mkConst ``True
  let mut certE := mkConst ``True
  for _ in [0:5] do
    let e0 ← IO.monoNanosNow
    match kind with
    | .norm n =>
      let (lhs, rhs) := buildNormExprs n
      probBA := encodeAcNormProbBA 1 lhs rhs
      certBA := ByteArray.empty
    | .chainSimple n =>
      let (lhs, rhs, hyps, steps) := buildChainSimpleData n
      probBA := encodeAcChainProbBA 1 lhs rhs hyps
      certBA := encodeAcChainCertBA steps
    | .chainWide nSteps nPad =>
      let (lhs, rhs, hyps, steps) := buildChainWideData nSteps nPad
      probBA := encodeAcChainProbBA 1 lhs rhs hyps
      certBA := encodeAcChainCertBA steps
    probE := sizedLit probBA
    certE := sizedLit certBA
    let e1 ← IO.monoNanosNow
    let ems := (e1 - e0).toFloat / 1e6
    if ems < bestEnc then bestEnc := ems

  IO.FS.writeBinFile probPath probBA
  IO.FS.writeBinFile certPath certBA

  -- 2. Measure `t_jit_run` (W^X arena + call6 via LeanQbe.Native.Code.run, 100 inner iters)
  let jitIters := 100
  let bufs : Array LeanQbe.Native.Buf :=
    #[⟨probBA, 0⟩, ⟨certBA, 0⟩, ⟨ByteArray.empty, workLen⟩]
  let args : Array LeanQbe.Native.Arg :=
    #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
  let mut bestJit := 1e18
  for _ in [0:5] do
    let j0 ← IO.monoNanosNow
    for _ in [0:jitIters] do
      let res ← jitCode.run jitEntry bufs args
      unless res.rc == 1 do
        throwError "{label}: JIT returned rc={res.rc}"
    let j1 ← IO.monoNanosNow
    let jms := ((j1 - j0).toFloat / 1e6) / jitIters.toFloat
    if jms < bestJit then bestJit := jms

  -- 3. Attest via `LeanQbe.Attest.runAttested` and construct closed theorem for `goalTy`
  let envBefore ← getEnv
  let workLenE := mkRawNatLit workLen
  let procE := mkApp (mkConst ``acProc) workLenE
  let realE := mkConst ``acReal
  let (attRes, hPost) ← LeanQbe.Attest.runAttested procE realE #[probBA, certBA]
  unless attRes.rc == 1 do
    throwError "{label}: runAttested returned rc={attRes.rc}"
  let envWithObs ← getEnv

  let prfVal ← forallTelescope goalTy fun xs _ => do
    -- xs = #[α, op, instA, instC, vars..., hyps...]
    let αE := xs[0]!
    let opE := xs[1]!
    let instAE := xs[2]!
    let instCE := xs[3]!
    let (isChain, nVars) := match kind with
      | .norm n => (false, n)
      | .chainSimple n => (true, n + 2)
      | .chainWide nSteps nPad => (true, 2 * nSteps + 1 + nPad)
    let varExprs := xs.extract 4 (4 + nVars)
    let hypExprs := xs.extract (4 + nVars) xs.size
    let pliftTy := mkApp (mkConst ``PLift [.succ .zero]) αE
    let ctxVars ← if h : 0 < varExprs.size then
      (RArray.ofArray varExprs h).toExpr pliftTy fun x =>
        mkApp2 (mkConst ``PLift.up [.succ .zero]) αE x
    else
      throwError "{label}: empty var array"
    let ctxE := mkApp3 (mkConst ``Lean.Grind.AC.Context.mk [.succ .zero]) αE ctxVars opE
    let rfl1 ← mkEqRefl (mkRawNatLit 1)
    let body ← if !isChain then
      let rfl0 ← mkEqRefl (mkRawNatLit 0)
      pure <| mkAppN (mkConst ``ac_norm_ac_sound [.zero])
        #[αE, workLenE, probE, certE, hPost, ctxE, instAE, instCE, rfl1, rfl0]
    else
      let (_, hypsPrf) ← mkAndRightChain hypExprs 0
      pure <| mkAppN (mkConst ``ac_chain_ac_sound)
        #[αE, workLenE, probE, certE, hPost, ctxE, instAE, instCE, rfl1, hypsPrf]
    mkLambdaFVars xs body

  let thmName := Name.mkSimple s!"_c0_ac_{label}"
  let decl := Declaration.thmDecl {
    name := thmName, levelParams := [], type := goalTy, value := prfVal
  }
  -- Audit axioms on the attested theorem (`<= std3 + 1 _native_obs`)
  addDecl decl
  let axs ← collectAxioms thmName
  let isObs (nm : Name) : Bool := (nm.toString.splitOn "_native_obs").length > 1
  unless (axs.filter isObs).size == 1 do
    throwError "{label}: expected 1 _native_obs, got {axs}"
  for ax in axs do
    unless isObs ax || allowedStd3Axioms.contains ax do
      throwError "{label}: disallowed axiom {ax}"

  -- 4. Measure pure C++ kernel `t_kernel_denoteK` into `envWithObs` (best of 5)
  let mut bestKer := 1e18
  for _ in [0:5] do
    let k0 ← IO.monoNanosNow
    match envWithObs.addDeclCore 0 0 decl none with
    | .ok _ => pure ()
    | .error err =>
      let msg ← (err.toMessageData (← getOptions)).toString
      throwError "{label}: C0 denoteK kernel error: {msg}"
    let k1 ← IO.monoNanosNow
    let kms := (k1 - k0).toFloat / 1e6
    if kms < bestKer then bestKer := kms

  setEnv envBefore
  return { encMs := bestEnc, jitMs := bestJit, kerMs := bestKer, dag := dagSize prfVal }

private def parseFloatStr (s : String) : IO Float := do
  let parts := s.trimAscii.toString.splitOn "."
  match parts with
  | [w] => return w.toNat!.toFloat
  | [w, f] =>
    let denom := Float.pow 10.0 f.length.toFloat
    return w.toNat!.toFloat + f.toNat!.toFloat / denom
  | _ => throw (IO.userError s!"cannot parse float: {s}")

private def runExtBench (bin? : Option String) (probPath certPath : String)
    (workLen iters : Nat) : IO Float := do
  let some bin := bin? | return 0.0
  let out ← IO.Process.output {
    cmd := bin
    args := #[probPath, certPath, toString workLen, toString iters]
  }
  unless out.exitCode == 0 do
    throw (IO.userError s!"{bin} failed ({out.exitCode}): {out.stderr}")
  parseFloatStr out.stdout

#eval show MetaM Unit from do
  let fiBin? ← IO.getEnv "AC_FI_BENCH_BIN"
  let cBin? ← IO.getEnv "AC_BENCH_C_BIN"
  let tmpDir := (← IO.getEnv "AC_BENCH_TMP").getD "/tmp"

  -- One-time JIT load measurement
  let some jitEntry := acImg.entry? "ac_check_bytes"
    | throwError "ac_check_bytes missing from acImg"
  let mut bestJitLoad := 1e18
  let mut jitCode? : Option LeanQbe.Native.Code := none
  for _ in [0:5] do
    let l0 ← IO.monoNanosNow
    let c ← LeanQbe.Native.Code.load .x86_64 acImg.text
    let l1 ← IO.monoNanosNow
    let lms := (l1 - l0).toFloat / 1e6
    if lms < bestJitLoad then bestJitLoad := lms
    if jitCode?.isNone then jitCode? := some c
  let some jitCode := jitCode? | throwError "JIT load failed"

  let fiSetupMs ← match fiBin? with
    | some bin => do
      let out ← IO.Process.output { cmd := bin, args := #["--setup"] }
      unless out.exitCode == 0 do throwError "fi --setup failed: {out.stderr}"
      parseFloatStr out.stdout
    | none => pure 0.0

  IO.println s!"# One-Time Cached Setup (excluded from per-goal solver runs):"
  IO.println s!"#   FastInterp (compile + slotAlloc + fuse + pack64): {fmtMs fiSetupMs} ms"
  IO.println s!"#   LeanQbeNative JIT (W^X Code.load, {acImg.text.size} B x86-64): \
{fmtMs bestJitLoad} ms"
  IO.println ""
  IO.println (
    "| Case | `grind` Tac (ms) | `grind` Kernel (ms) | `FastInterp` Run (ms) | JIT Run (ms) " ++
    "| C `-O3` (ms) | `denoteK` Kernel (ms) | `FastInterp` E2E (ms) | `FastInterp` vs `grind` K " ++
    "| JIT E2E (ms) | JIT vs `grind` K | DAG (`grind` -> C0) |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"

  let cases : Array (String × BenchKind × Nat) := #[
    ("ACNorm_10",      .norm 10,         4096),
    ("ACNorm_25",      .norm 25,         4096),
    ("ACNorm_50",      .norm 50,         4096),
    ("ACNorm_80",      .norm 80,         8192),
    ("ACNorm_120",     .norm 120,        8192),
    ("ACNorm_250",     .norm 250,        16384),
    ("ACChain_10",     .chainWide 10 40, 8192),
    ("ACChain_20_w50", .chainWide 20 50, 8192),
    ("ACChain_Sup20",  .chainSimple 20,  4096)
  ]

  for (label, kind, workLen) in cases do
    let goalStr := match kind with
      | .norm n => genACGoalStr n
      | .chainSimple n => genACChainGoalStr n
      | .chainWide nSteps nPad => genACChainWideGoalStr nSteps nPad
    let goalTy ← elabGoal goalStr
    let gm ← benchGrind label goalTy
    let probPath := s!"{tmpDir}/{label}.prob.bin"
    let certPath := s!"{tmpDir}/{label}.cert.bin"
    let cm ← benchC0AndAttest label kind goalTy jitCode jitEntry probPath certPath workLen
    let fiMs ← runExtBench fiBin? probPath certPath workLen 200
    let cMs ← runExtBench cBin? probPath certPath workLen 2000
    let fiTot := cm.encMs + fiMs + cm.kerMs
    let jitTot := cm.encMs + cm.jitMs + cm.kerMs
    let gTacS := if gm.ok then fmtMs gm.tacMs else "FAIL"
    let gKerS := if gm.ok then s!"**{fmtMs gm.kerMs}**" else "**FAIL**"
    let fiSpdS := if gm.ok && fiTot > 0.0 then s!"**{fmtX (gm.kerMs / fiTot)}**" else "N/A"
    let jitSpdS := if gm.ok && jitTot > 0.0 then s!"**{fmtX (gm.kerMs / jitTot)}**" else "N/A"
    let dagS := if gm.ok then s!"{gm.dag} -> {cm.dag}" else s!"FAIL -> {cm.dag}"
    let row :=
      s!"| `{label}` | {gTacS} | {gKerS} | {fmtMs fiMs} " ++
      s!"| {fmtMs cm.jitMs} | {fmtMs cMs} | {fmtMs cm.kerMs} | **{fmtMs fiTot}** " ++
      s!"| {fiSpdS} | **{fmtMs jitTot}** | {jitSpdS} | {dagS} |"
    IO.println row

end

end AcBench
