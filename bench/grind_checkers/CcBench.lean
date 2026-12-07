/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.GrindCheckers.CC.Proc
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSeg
public import LeanQbeAttest
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbeNative
meta import LeanQbeAttest
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.GrindCheckers.CC.Proc
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# 4-Way Pinned Benchmark: `grind` Kernel vs `FastInterp` (`Pack64`) vs Native JIT vs C `-O3`

Benchmarks `GrindCheckers.CC` (`cc_solve_bytes`, empty `certBA`) across:
1. **Ground EUF equality chains**: `EufChain_n` (`n = 50, 100, 250, 500`).
2. **Deep binary congruence ladders**: `BinLadder_n` (`n = 50, 100, 250, 500`).
3. **Multi-sorted diamond congruence graphs**: `Diamond_k` (`k = 25, 50, 100`).

Compares:
1. **`grind` baseline**: `t_grind_tac` + `t_grind_kernel` (`Environment.addDeclCore`).
2. **`FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`, `<= std3`)**: `t_encode` + native compiled
   `t_fi_run` (`runFastInterpPackedRc`) + `t_kernel_denoteK` (`Environment.addDeclCore`).
3. **`LeanQbeNative` W^X JIT (`ccReal : Realization byteSem ccUnit`)**: `t_encode` + `t_jit_run`
   (`Code.run` W^X arena + `call6`) + `t_kernel_denoteK` (`Environment.addDeclCore` on the
   attested theorem minted by `LeanQbe.Attest.runAttested`, audited for `std3 + {_native_obs}`).
4. **`clang -O3` reference ceiling**: C99 `cc_solve_bytes` on the identical `CC01` wire buffers.
-/

set_option autoImplicit false

namespace CcBench

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.GrindCheckers.CC
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open scoped LeanQbe.T in
linked_seg_cert! ccCert
  x64Target x64Layout x64LegalTarget x64LabelClean ccUnit.mod (hints := live) (chunkSize := 3)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image ccImg := ccCert.code exports ["cc_solve_bytes"]

public theorem cc_abiClean : abiClean ccCert.code = true := by
  t_kernel_rfl

public theorem cc_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + ccImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (ccImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck ccImg.check base).prog = true
  rw [(checkImage_loaded ccImg.check base hfit).1]
  t_kernel_rfl

private noncomputable def ccRealRaw : Realization byteSem ccUnit :=
  realizeLinked ccUnit ccCert (by decide)
    ccImg ["cc_solve_bytes"] (ImageOk.of_checkValidNat ccImg.valid)
    ccImg.hostOf ccImg.loaded cc_abiClean cc_noBareRelLabel

public theorem ccReal_lift :
    ∀ {fn abi dom post}, fn ∈ (["cc_solve_bytes"] : List Sym) →
      QbeCallSpec ccUnit fn abi dom post → ccImg.Spec byteSem dom fn abi post :=
  ccRealRaw.lift

@[expose, native_realization] public def ccReal : Realization byteSem ccUnit :=
  Realization.mk ccImg ["cc_solve_bytes"] ccReal_lift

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

private def dagSize (e : Expr) : Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut work : Array Expr := #[e]
  while !work.isEmpty do
    let x := work.back!
    work := work.pop
    if !seen.contains x then
      seen := seen.insert x
      match x with
      | .app f a => work := work.push a |>.push f
      | .lam _ t b _ | .forallE _ t b _ => work := work.push b |>.push t
      | .letE _ t v b _ => work := work.push b |>.push v |>.push t
      | .mdata _ b | .proj _ _ b => work := work.push b
      | _ => pure ()
  return seen.size

private def collectNewConsts (envBefore envAfter : Environment) (e : Expr) : Array Name := Id.run do
  let mut seenE : Std.HashSet Expr := {}
  let mut seenN : Std.HashSet Name := {}
  let mut ord : Array Name := #[]
  let mut stack : Array (Bool × Name × Expr) := #[(false, .anonymous, e)]
  while !stack.isEmpty do
    let (emit, nm, x) := stack.back!
    stack := stack.pop
    if emit then
      ord := ord.push nm
    else if !seenE.contains x then
      seenE := seenE.insert x
      match x with
      | .const n _ =>
        if !envBefore.contains n && !seenN.contains n then
          seenN := seenN.insert n
          match envAfter.find? n with
          | some ci =>
            stack := stack.push (true, n, x)
            if let some v := ci.value? (allowOpaque := true) then
              stack := stack.push (false, .anonymous, v)
            stack := stack.push (false, .anonymous, ci.type)
          | none => pure ()
      | .app f a =>
        stack := stack.push (false, .anonymous, a) |>.push (false, .anonymous, f)
      | .lam _ t b _ | .forallE _ t b _ =>
        stack := stack.push (false, .anonymous, b) |>.push (false, .anonymous, t)
      | .letE _ t v b _ =>
        stack := stack.push (false, .anonymous, b) |>.push (false, .anonymous, v)
          |>.push (false, .anonymous, t)
      | .mdata _ b | .proj _ _ b =>
        stack := stack.push (false, .anonymous, b)
      | _ => pure ()
  return ord

private inductive BenchKind where
  | eufChain (n : Nat)
  | binLadder (n : Nat)
  | diamond (k : Nat)

private def withFlatDecls (specs : Array (Name × (Array Expr → MetaM Expr)))
    (k : Array Expr → MetaM Expr) : MetaM Expr := do
  let mut lctx ← getLCtx
  let mut fvars : Array Expr := #[]
  for (nm, mkTy) in specs do
    let ty ← withLCtx lctx (← getLocalInstances) (mkTy fvars)
    let id ← mkFreshFVarId
    lctx := lctx.mkLocalDecl id nm ty .default
    fvars := fvars.push (mkFVar id)
  withLCtx lctx (← getLocalInstances) do
    let body ← k fvars
    mkForallFVars fvars body

private def forallTelescopeFlat (ty : Expr) (k : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  let mut lctx ← getLCtx
  let mut fvars : Array Expr := #[]
  let mut cur := ty
  while cur.isForall do
    let n := cur.bindingName!
    let bi := cur.bindingInfo!
    let d := cur.bindingDomain!.instantiateRev fvars
    let fvId ← mkFreshFVarId
    lctx := lctx.mkLocalDecl fvId n d bi
    fvars := fvars.push (mkFVar fvId)
    cur := cur.bindingBody!
  let body := cur.instantiateRev fvars
  withLCtx lctx (← getLocalInstances) do
    k fvars body

private def buildGoalTy (kind : BenchKind) : MetaM Expr := do
  let type0 := mkSort (.succ .zero)
  match kind with
  | .eufChain n =>
    let mut specs : Array (Name × (Array Expr → MetaM Expr)) := #[(`α, fun _ => pure type0)]
    for i in [0:n] do
      specs := specs.push (Name.mkSimple s!"x{i}", fun fvs => pure fvs[0]!)
    for i in [0:n - 1] do
      specs := specs.push (Name.mkSimple s!"h{i}", fun fvs => mkEq fvs[1 + i]! fvs[2 + i]!)
    withFlatDecls specs fun fvs => mkEq fvs[1]! fvs[n]!
  | .binLadder n =>
    withFlatDecls #[
      (`α, fun _ => pure type0),
      (`f, fun fvs => pure (mkForall `_ .default fvs[0]! (mkForall `_ .default fvs[0]! fvs[0]!))),
      (`x0, fun fvs => pure fvs[0]!),
      (`y0, fun fvs => pure fvs[0]!),
      (`b, fun fvs => pure fvs[0]!),
      (`h0, fun fvs => mkEq fvs[2]! fvs[3]!)
    ] fun fvs => do
      let fE := fvs[1]!
      let mut l := fvs[2]!
      let mut r := fvs[3]!
      let bE := fvs[4]!
      for _ in [0:n] do
        l := mkApp2 fE l bE
        r := mkApp2 fE r bE
      mkEq l r
  | .diamond k =>
    let mut specs : Array (Name × (Array Expr → MetaM Expr)) := #[
      (`α, fun _ => pure type0),
      (`β, fun _ => pure type0),
      (`h, fun fvs => pure (mkForall `_ .default fvs[0]! fvs[1]!)),
      (`f, fun fvs => pure (mkForall `_ .default fvs[1]! (mkForall `_ .default fvs[0]! fvs[0]!))),
      (`g, fun fvs => pure (mkForall `_ .default fvs[0]! (mkForall `_ .default fvs[0]! fvs[0]!))),
      (`a0, fun fvs => pure fvs[0]!),
      (`b0, fun fvs => pure fvs[0]!),
      (`c0, fun fvs => pure fvs[0]!),
      (`d0, fun fvs => pure fvs[0]!)
    ]
    for i in [0:k + 1] do
      specs := specs.push (Name.mkSimple s!"l{i}", fun fvs => pure fvs[0]!)
      specs := specs.push (Name.mkSimple s!"r{i}", fun fvs => pure fvs[0]!)
    for i in [0:k] do
      specs := specs.push (Name.mkSimple s!"u{i}", fun fvs => pure fvs[1]!)
      specs := specs.push (Name.mkSimple s!"v{i}", fun fvs => pure fvs[1]!)
      specs := specs.push (Name.mkSimple s!"m{i}", fun fvs => pure fvs[0]!)
      specs := specs.push (Name.mkSimple s!"n{i}", fun fvs => pure fvs[0]!)
    let lIdx (i : Nat) := 9 + 2 * i
    let rIdx (i : Nat) := 9 + 2 * i + 1
    let uvmnBase := 9 + 2 * (k + 1)
    let uIdx (i : Nat) := uvmnBase + 4 * i
    let vIdx (i : Nat) := uvmnBase + 4 * i + 1
    let mIdx (i : Nat) := uvmnBase + 4 * i + 2
    let nIdx (i : Nat) := uvmnBase + 4 * i + 3
    specs := specs.push (`ha, fun fvs => mkEq fvs[5]! fvs[6]!)
    specs := specs.push (`hc, fun fvs => mkEq fvs[7]! fvs[8]!)
    specs := specs.push (`eL0, fun fvs => mkEq fvs[lIdx 0]! fvs[5]!)
    specs := specs.push (`eR0, fun fvs => mkEq fvs[rIdx 0]! fvs[6]!)
    for i in [0:k] do
      specs := specs.push (Name.mkSimple s!"eu{i}",
        fun fvs => mkEq fvs[uIdx i]! (mkApp fvs[2]! fvs[lIdx i]!))
      specs := specs.push (Name.mkSimple s!"ev{i}",
        fun fvs => mkEq fvs[vIdx i]! (mkApp fvs[2]! fvs[rIdx i]!))
      specs := specs.push (Name.mkSimple s!"em{i}",
        fun fvs => mkEq fvs[mIdx i]! (mkApp2 fvs[3]! fvs[uIdx i]! fvs[7]!))
      specs := specs.push (Name.mkSimple s!"en{i}",
        fun fvs => mkEq fvs[nIdx i]! (mkApp2 fvs[3]! fvs[vIdx i]! fvs[8]!))
      specs := specs.push (Name.mkSimple s!"el{i}",
        fun fvs => mkEq fvs[lIdx (i + 1)]! (mkApp2 fvs[4]! fvs[mIdx i]! fvs[nIdx i]!))
      specs := specs.push (Name.mkSimple s!"er{i}",
        fun fvs => mkEq fvs[rIdx (i + 1)]! (mkApp2 fvs[4]! fvs[nIdx i]! fvs[mIdx i]!))
    withFlatDecls specs fun fvs => mkEq fvs[lIdx k]! fvs[rIdx k]!

private def buildEufChainBA (n : Nat) : ByteArray := Id.run do
  let mut nodes : Array CcNode := #[]
  for i in [0:n] do
    nodes := nodes.push (CcNode.atom (UInt32.ofNat i))
  let mut eqs : Array (UInt32 × UInt32) := #[]
  for i in [0:n - 1] do
    eqs := eqs.push (UInt32.ofNat i, UInt32.ofNat (i + 1))
  encodeCcEqProbBA nodes eqs 0 (UInt32.ofNat (n - 1))

private def buildBinLadderBA (n : Nat) : ByteArray := Id.run do
  let mut nodes : Array CcNode := #[CcNode.atom 0, CcNode.atom 1, CcNode.atom 2]
  let mut l : UInt32 := 0
  let mut r : UInt32 := 1
  for _ in [0:n] do
    let l' := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 0 l 2)
    let r' := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 0 r 2)
    l := l'
    r := r'
  encodeCcEqProbBA nodes #[(0, 1)] l r

private def buildDiamondBA (k : Nat) : ByteArray := Id.run do
  -- Atoms layout matching binders:
  -- 0=a0, 1=b0, 2=c0, 3=d0
  -- 4 + 2*i = l_i, 5 + 2*i = r_i  (for i = 0..k) -> total 4 + 2*(k+1) = 2*k + 6
  -- baseB = 2*k + 6: for i = 0..k-1: baseB + 4*i + {0=u_i, 1=v_i, 2=m_i, 3=n_i}
  -- Total atoms = 6*k + 6.
  -- Function symbols: 0 = h, 1 = f, 2 = g.
  let nAtoms := 6 * k + 6
  let mut nodes : Array CcNode := #[]
  for a in [0:nAtoms] do
    nodes := nodes.push (CcNode.atom (UInt32.ofNat a))
  let aIdx := 0
  let bIdx := 1
  let cIdx := 2
  let dIdx := 3
  let lIdx (i : Nat) := 4 + 2 * i
  let rIdx (i : Nat) := 5 + 2 * i
  let baseB := 2 * k + 6
  let uIdx (i : Nat) := baseB + 4 * i
  let vIdx (i : Nat) := baseB + 4 * i + 1
  let mIdx (i : Nat) := baseB + 4 * i + 2
  let nIdx (i : Nat) := baseB + 4 * i + 3
  let mut eqs : Array (UInt32 × UInt32) := #[
    (UInt32.ofNat aIdx, UInt32.ofNat bIdx),
    (UInt32.ofNat cIdx, UInt32.ofNat dIdx),
    (UInt32.ofNat (lIdx 0), UInt32.ofNat aIdx),
    (UInt32.ofNat (rIdx 0), UInt32.ofNat bIdx)
  ]
  for i in [0:k] do
    let ndU := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app1 0 (UInt32.ofNat (lIdx i)))
    let ndV := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app1 0 (UInt32.ofNat (rIdx i)))
    let ndM := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 1 (UInt32.ofNat (uIdx i)) (UInt32.ofNat cIdx))
    let ndN := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 1 (UInt32.ofNat (vIdx i)) (UInt32.ofNat dIdx))
    let ndL := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 2 (UInt32.ofNat (mIdx i)) (UInt32.ofNat (nIdx i)))
    let ndR := UInt32.ofNat nodes.size
    nodes := nodes.push (CcNode.app2 2 (UInt32.ofNat (nIdx i)) (UInt32.ofNat (mIdx i)))
    eqs := eqs.push (UInt32.ofNat (uIdx i), ndU)
    eqs := eqs.push (UInt32.ofNat (vIdx i), ndV)
    eqs := eqs.push (UInt32.ofNat (mIdx i), ndM)
    eqs := eqs.push (UInt32.ofNat (nIdx i), ndN)
    eqs := eqs.push (UInt32.ofNat (lIdx (i + 1)), ndL)
    eqs := eqs.push (UInt32.ofNat (rIdx (i + 1)), ndR)
  encodeCcEqProbBA nodes eqs (UInt32.ofNat (lIdx k)) (UInt32.ofNat (rIdx k))

-- benchKind moved above buildGoalTy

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
    let ok ← tryCatchRuntimeEx (Lean.withCurrHeartbeats do
      try
        let stx ← `(tactic| grind)
        let (goals, _) ← Elab.runTactic mvar.mvarId! stx
        pure goals.isEmpty
      catch _ =>
        pure false) (fun _ => pure false)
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
        name := Name.mkSimple s!"_grind_cc_{label}"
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

private def mkOptSigmaRightChain (SortsE : Expr)
    (hyps : Array (Expr × Nat)) : MetaM (Expr × Expr) := do
  if hyps.isEmpty then
    throwError "empty hyps"
  let lastIdx := hyps.size - 1
  let (hLast, sLast) := hyps[lastIdx]!
  let eqTyL ← inferType hLast
  let some (_, lhsL, rhsL) := eqTyL.eq?
    | throwError "expected equality hyp at {lastIdx}"
  let mut curPrf := mkApp5 (mkConst ``eq_to_optSigma [.zero])
    SortsE (mkRawNatLit sLast) lhsL rhsL hLast
  let mut curTy ← inferType curPrf
  for rev in [1:hyps.size] do
    let idx := lastIdx - rev
    let (hi, si) := hyps[idx]!
    let eqTy ← inferType hi
    let some (_, lhs, rhs) := eqTy.eq?
      | throwError "expected equality hyp at {idx}"
    let prf := mkApp5 (mkConst ``eq_to_optSigma [.zero]) SortsE (mkRawNatLit si) lhs rhs hi
    let ty ← inferType prf
    curPrf := mkApp4 (mkConst ``And.intro) ty curTy prf curPrf
    curTy := mkApp2 (mkConst ``And) ty curTy
  return (curTy, curPrf)

private structure C0ProofMeas where
  encMs : Float
  jitMs : Float
  kerMs : Float
  dag   : Nat

private def benchC0AndAttest (label : String) (kind : BenchKind) (goalTy : Expr)
    (jitCode : LeanQbe.Native.Code) (jitEntry : Nat)
    (probPath certPath : String) (workLen : Nat) : MetaM C0ProofMeas := do
  -- 1. Measure `t_encode` (CC01 wire encoding + SizedBytes literal construction)
  let mut bestEnc := 1e18
  let mut probBA := ByteArray.empty
  let certBA := ByteArray.empty
  let mut probE := mkConst ``True
  let mut certE := mkConst ``True
  for _ in [0:5] do
    let e0 ← IO.monoNanosNow
    probBA := match kind with
      | .eufChain n => buildEufChainBA n
      | .binLadder n => buildBinLadderBA n
      | .diamond k => buildDiamondBA k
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

  -- 3. Attest via `LeanQbe.Attest.runAttested` and build closed kernel theorem
  let envBefore ← getEnv
  let workLenE := mkRawNatLit workLen
  let procE := mkApp (mkConst ``ccProc) workLenE
  let realE := mkConst ``ccReal
  let (attRes, hPost) ← LeanQbe.Attest.runAttested procE realE #[probBA, certBA]
  unless attRes.rc == 1 do
    throwError "{label}: runAttested returned rc={attRes.rc}"
  let envWithObs ← getEnv

  let natTy := mkConst ``Nat
  let type0 := mkSort (.succ .zero)
  let prfVal ← forallTelescopeFlat goalTy fun xs targetTy => do
    let some (_, lhsGoalE, rhsGoalE) := targetTy.eq?
      | throwError "{label}: expected Eq goal, got {targetTy}"
    let (sortsE, atomPairs, funEntries, hypPairs) ← match kind with
      | .eufChain n => do
        -- xs = #[α, x0..x_{n-1}, h0..h_{n-2}]
        let αE := xs[0]!
        let sortsE := mkLambda `_ .default natTy αE
        let atoms := (xs.extract 1 (1 + n)).map fun x => (x, 0)
        let funs : Array Expr := #[]
        let hyps := (xs.extract (1 + n) xs.size).map fun h => (h, 0)
        pure (sortsE, atoms, funs, hyps)
      | .binLadder _n => do
        -- xs = #[α, f, x0, y0, b, h0]
        let αE := xs[0]!
        let fE := xs[1]!
        let x0E := xs[2]!
        let sortsE := mkLambda `_ .default natTy αE
        let atoms := #[(xs[2]!, 0), (xs[3]!, 0), (xs[4]!, 0)]
        let dummyFn1 := mkLambda `_ .default αE x0E
        let feF := mkApp6 (mkConst ``FunEntry.mk [.zero])
          sortsE (mkRawNatLit 0) (mkRawNatLit 0) (mkRawNatLit 0) dummyFn1 fE
        let hyps := #[(xs[5]!, 0)]
        pure (sortsE, atoms, #[feF], hyps)
      | .diamond k => do
        -- xs = #[α, β, h, f, g, a0, b0, c0, d0, l0,r0..lk,rk, u0,v0,m0,n0..., hyps...]
        let αE := xs[0]!
        let βE := xs[1]!
        let hE := xs[2]!
        let fE := xs[3]!
        let gE := xs[4]!
        let a0E := xs[5]!
        let motive := mkLambda `_ .default natTy type0
        let tailβ := mkLambda `_ .default natTy βE
        let sortsE := mkLambda `s .default natTy
          (mkApp4 (mkConst ``Nat.casesOn [.succ (.succ .zero)]) motive (mkBVar 0) αE tailβ)
        let nAtoms := 6 * k + 6
        let atoms := (xs.extract 5 (5 + nAtoms)).map fun x => (x, 0)
        -- First 4 are α, next 2*(k+1) are l_i, r_i (α), then blocks of 4: u_i,v_i (β), m_i,n_i (α)
        let mut atomSorts : Array (Expr × Nat) := #[]
        for idx in [0:nAtoms] do
          let sId := if idx < 2 * k + 6 then 0
            else if (idx - (2 * k + 6)) % 4 < 2 then 1
            else 0
          atomSorts := atomSorts.push (xs[5 + idx]!, sId)
        let _ := atoms
        let dummyFn2h := mkLambda `x .default αE (mkLambda `_ .default αE (mkApp hE (mkBVar 1)))
        let feH := mkApp6 (mkConst ``FunEntry.mk [.zero])
          sortsE (mkRawNatLit 0) (mkRawNatLit 0) (mkRawNatLit 1) hE dummyFn2h
        let dummyFn1α := mkLambda `_ .default αE a0E
        let dummyFn1β := mkLambda `_ .default βE a0E
        let feF := mkApp6 (mkConst ``FunEntry.mk [.zero])
          sortsE (mkRawNatLit 1) (mkRawNatLit 0) (mkRawNatLit 0) dummyFn1β fE
        let feG := mkApp6 (mkConst ``FunEntry.mk [.zero])
          sortsE (mkRawNatLit 0) (mkRawNatLit 0) (mkRawNatLit 0) dummyFn1α gE
        let hypStart := 5 + nAtoms
        let rawHyps := xs.extract hypStart xs.size
        -- First 4 hyps (ha, hc, eL0, eR0) are sort α (0); then each stage has 6 hyps:
        -- eu, ev (sort β = 1), em, en, el, er (sort α = 0)
        let mut hypSorts : Array (Expr × Nat) := #[]
        for j in [0:rawHyps.size] do
          let sId := if j < 4 then 0 else if (j - 4) % 6 < 2 then 1 else 0
          hypSorts := hypSorts.push (rawHyps[j]!, sId)
        pure (sortsE, atomSorts, #[feH, feF, feG], hypSorts)

    let sigTy := mkApp2 (mkConst ``Sigma [.zero, .zero]) natTy sortsE
    let optSigTy := mkApp (mkConst ``Option [.zero]) sigTy
    let atomsArr ← if h : 0 < atomPairs.size then
      (RArray.ofArray atomPairs h).toExpr sigTy fun (xE, sId) =>
        mkApp4 (mkConst ``Sigma.mk [.zero, .zero]) natTy sortsE (mkRawNatLit sId) xE
    else
      throwError "{label}: empty atom array"
    let feTy := mkApp (mkConst ``FunEntry [.zero]) sortsE
    let dummyEntry : Expr :=
      let αDummy := mkApp sortsE (mkRawNatLit 0)
      let fn1D := mkLambda `x .default αDummy (mkBVar 0)
      let fn2D := mkLambda `x .default αDummy (mkLambda `y .default αDummy (mkBVar 1))
      mkApp6 (mkConst ``FunEntry.mk [.zero])
        sortsE (mkRawNatLit 0) (mkRawNatLit 0) (mkRawNatLit 0) fn1D fn2D
    let funsNonEmpty := if funEntries.isEmpty then #[dummyEntry] else funEntries
    let funsArr ← if h : 0 < funsNonEmpty.size then
      (RArray.ofArray funsNonEmpty h).toExpr feTy id
    else
      throwError "{label}: unreachable"
    let ctxE := mkApp3 (mkConst ``LeanQbe.T.Examples.GrindCheckers.CC.Context.mk [.zero])
      sortsE atomsArr funsArr
    let hndE ← mkEqRefl (mkRawNatLit 0)
    let (hhypsTy, hhypsE) ← mkOptSigmaRightChain sortsE hypPairs
    let zeroLit := mkRawNatLit 0
    let sigLhs := mkApp4 (mkConst ``Sigma.mk [.zero, .zero]) natTy sortsE zeroLit lhsGoalE
    let sigRhs := mkApp4 (mkConst ``Sigma.mk [.zero, .zero]) natTy sortsE zeroLit rhsGoalE
    let someLhs := mkApp2 (mkConst ``Option.some [.zero]) sigTy sigLhs
    let someRhs := mkApp2 (mkConst ``Option.some [.zero]) sigTy sigRhs
    let hlE ← mkEqRefl someLhs
    let hrE ← mkEqRefl someRhs
    let hlTy ← inferType hlE
    let hrTy ← inferType hrE
    let hconjPrf := mkApp4 (mkConst ``And.intro) hlTy (mkApp2 (mkConst ``And) hrTy hhypsTy)
      hlE (mkApp4 (mkConst ``And.intro) hrTy hhypsTy hrE hhypsE)
    let _ := optSigTy
    let body := mkAppN (mkConst ``cc_eq_typed_shared_sound [.zero])
      #[sortsE, workLenE, probE, certE, hPost, ctxE, hndE,
        zeroLit, lhsGoalE, rhsGoalE, hconjPrf]
    mkLambdaFVars xs body

  let thmName := Name.mkSimple s!"_c0_cc_{label}"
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

private def runBenchBatch (imgText : ByteArray) (jitEntry? : Option Nat)
    (cases : Array (String × BenchKind × Nat))
    (printHeader : Bool := false) : MetaM Unit := do
  let fiBin? ← IO.getEnv "CC_FI_BENCH_BIN"
  let cBin? ← IO.getEnv "CC_BENCH_C_BIN"
  let tmpDir := (← IO.getEnv "CC_BENCH_TMP").getD "/tmp"

  let some jitEntry := jitEntry?
    | throwError "cc_solve_bytes missing from ccImg"
  let mut bestJitLoad := 1e18
  let mut jitCode? : Option LeanQbe.Native.Code := none
  for _ in [0:5] do
    let l0 ← IO.monoNanosNow
    let c ← LeanQbe.Native.Code.load .x86_64 imgText
    let l1 ← IO.monoNanosNow
    let lms := (l1 - l0).toFloat / 1e6
    if lms < bestJitLoad then bestJitLoad := lms
    if jitCode?.isNone then jitCode? := some c
  let some jitCode := jitCode? | throwError "JIT load failed"

  if printHeader then
    let fiSetupMs ← match fiBin? with
      | some bin => do
        let out ← IO.Process.output { cmd := bin, args := #["--setup"] }
        unless out.exitCode == 0 do throwError "fi --setup failed: {out.stderr}"
        parseFloatStr out.stdout
      | none => pure 0.0
    IO.println s!"# One-Time Cached Setup (excluded from per-goal solver runs):"
    IO.println s!"#   FastInterp (compile + slotAlloc + fuse + pack64): {fmtMs fiSetupMs} ms"
    IO.println s!"#   LeanQbeNative JIT (W^X Code.load, {imgText.size} B x86-64): \
{fmtMs bestJitLoad} ms"
    IO.println ""
    IO.println (
      "| Case | `grind` Tac (ms) | `grind` Kernel (ms) | `FastInterp` Run (ms) | JIT Run (ms) " ++
      "| C `-O3` (ms) | `denoteK` Kernel (ms) | `FastInterp` E2E (ms) " ++
      "| `FastInterp` vs `grind` K | JIT E2E (ms) | JIT vs `grind` K | DAG (`grind` -> C0) |")
    IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"

  for (label, kind, workLen) in cases do
    let goalTy ← Lean.withCurrHeartbeats (buildGoalTy kind)
    let gm ← Lean.withCurrHeartbeats (benchGrind label goalTy)
    let probPath := s!"{tmpDir}/{label}.prob.bin"
    let certPath := s!"{tmpDir}/{label}.cert.bin"
    let cm ← Lean.withCurrHeartbeats
      (benchC0AndAttest label kind goalTy jitCode jitEntry probPath certPath workLen)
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

#eval runBenchBatch ccImg.text (ccImg.entry? "cc_solve_bytes") #[
  ("EufChain_50",   .eufChain 50,   ccMinWorkBytes 50),
  ("EufChain_100",  .eufChain 100,  ccMinWorkBytes 100),
  ("EufChain_250",  .eufChain 250,  ccMinWorkBytes 250),
  ("EufChain_500",  .eufChain 500,  ccMinWorkBytes 500)
] true

#eval runBenchBatch ccImg.text (ccImg.entry? "cc_solve_bytes") #[
  ("BinLadder_50",  .binLadder 50,  ccMinWorkBytes 103),
  ("BinLadder_100", .binLadder 100, ccMinWorkBytes 203),
  ("BinLadder_250", .binLadder 250, ccMinWorkBytes 503),
  ("BinLadder_500", .binLadder 500, ccMinWorkBytes 1003)
]

#eval runBenchBatch ccImg.text (ccImg.entry? "cc_solve_bytes")
  #[("Diamond_5",  .diamond 5,  ccMinWorkBytes (12 * 5 + 6))]
#eval runBenchBatch ccImg.text (ccImg.entry? "cc_solve_bytes")
  #[("Diamond_10", .diamond 10, ccMinWorkBytes (12 * 10 + 6))]
#eval runBenchBatch ccImg.text (ccImg.entry? "cc_solve_bytes")
  #[("Diamond_25", .diamond 25, ccMinWorkBytes (12 * 25 + 6))]
#eval runBenchBatch ccImg.text (ccImg.entry? "cc_solve_bytes")
  #[("Diamond_50", .diamond 50, ccMinWorkBytes (12 * 50 + 6))]

end

end CcBench
