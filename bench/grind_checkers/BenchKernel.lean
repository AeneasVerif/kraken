/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbeAttest
public import Common.MetaBench
public import Common.BenchCases
public import LeanQbe.T.FastInterp.AttestBridge
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Examples.GrindCheckers.BenchHarness
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
public import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectProc
public meta import Lean
public meta import LeanQbeAttest
public meta import Common.MetaBench
public meta import Common.BenchCases
public meta import LeanQbe.T.FastInterp.AttestBridge
public meta import LeanQbe.T.Examples.Native.LratBytes
public meta import LeanQbe.T.Examples.GrindCheckers.BenchHarness
public meta import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
public meta import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectProc

/-!
# `BenchKernel`: Unified C++ Kernel Benchmark for `LFK1`, `ORD1`, & `LFK1-Direct`

Replaces both the original `BenchKernel.lean` and the 300-LOC inline `DirectBenchKernel.lean`
heredoc in `run_linarith_direct_bench.sh` using `Common.MetaBench` (`0` `unsafe`, `0` `sorry`).
-/

set_option autoImplicit false

public meta section

open Lean Meta Elab
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open Common.MetaBench Common.BenchCases

private def genLinarithCycleGoalStr (n : Nat) : String := Id.run do
  let mut binders := "(α : Type) [Lean.Grind.IntModule α] [LE α] [LT α] " ++
    "[Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedAdd α] "
  for i in [0:n] do binders := binders ++ s!"(x{i} : α) "
  let mut hyps := ""
  for i in [0:n - 1] do
    hyps := hyps ++ s!"((3 : Int) • x{i} ≤ (2 : Int) • x{(i + 1) % n} + x{(i + 2) % n}) → "
  hyps := hyps ++ s!"((3 : Int) • x{n - 1} < (2 : Int) • x0 + x1) → False"
  return s!"∀ {binders}, {hyps}"

private def genPow3ChainGoalStr (k : Nat) : String := Id.run do
  let mut binders := "(α : Type) [Lean.Grind.IntModule α] [LE α] [LT α] " ++
    "[Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedAdd α] "
  for i in [0:k + 1] do binders := binders ++ s!"(x{i} : α) "
  for j in [0:k + 1] do binders := binders ++ s!"(y{j} : α) "
  let mut hyps := ""
  for i in [0:k] do hyps := hyps ++ s!"((1 : Int) • x{i} ≤ (3 : Int) • x{i + 1}) → "
  for j in [0:k] do hyps := hyps ++ s!"((3 : Int) • y{j} ≤ (1 : Int) • y{j + 1}) → "
  hyps := hyps ++ s!"((1 : Int) • x{k} ≤ (1 : Int) • y0) → "
  hyps := hyps ++ s!"((1 : Int) • y{k} < (1 : Int) • x0) → False"
  return s!"∀ {binders}, {hyps}"

private def genOrderCycleGoalStr (n : Nat) : String := Id.run do
  let mut binders := ""
  for i in [0:n] do binders := binders ++ s!"(x{i} : Int) "
  let mut hyps := ""
  for i in [0:n - 1] do hyps := hyps ++ s!"(x{i} ≤ x{i + 1} + 1) → "
  hyps := hyps ++ s!"(x{n - 1} ≤ x0 - {n}) → False"
  return s!"∀ {binders}, {hyps}"

private def mkObs1Val : MetaM Expr := do
  mkAppM ``NativeObs.mk #[
    mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1),
    ← mkArrayLit (mkApp (.const ``List [Level.zero]) (.const ``UInt8 [])) []]

private def mkHrcRefl1 : Expr :=
  mkApp2 (.const ``Eq.refl [Level.succ Level.zero])
    (mkApp (.const ``BitVec []) (mkNatLit 64))
    (mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1))

private def buildLfkDecls (isDirect : Bool) (isChain : Bool) (tag : String) (param : Nat)
    (goalTy : Expr) (probBA certBA : ByteArray) : MetaM (Array Declaration) := do
  let probExpr := sizedLit probBA
  let sndExpr := sizedLit (if isDirect then ByteArray.empty else certBA)
  let insExpr ← mkAppM ``sizedInputs #[← mkArrayLit (.const ``SizedBytes []) [probExpr, sndExpr]]
  let postConst := if isDirect then ``lfkDirectPost else ``lfkPost
  let obsTy := mkApp2 (.const postConst []) insExpr (← mkObs1Val)
  let vProb := mkSizedBytesValidDecl (Name.mkSimple s!"_vprob_{tag}") probExpr
  let nVars := if isChain then 2 * param + 2 else param
  let fullTy := Expr.forallE `hObs obsTy goalTy .default
  let pf ← forallTelescope fullTy fun fvars _ => do
    let hObs := fvars[0]!
    let α := fvars[1]!
    let xs := fvars[8 : 8 + nVars].toArray
    let hs := fvars[8 + nVars : 8 + 2 * nVars].toArray
    let ctx := mkRArrayExpr α xs 0 nVars
    let mut normPfs : Array Expr := Array.mkEmpty nVars
    for i in [0:nVars] do
      let h := hs[i]!
      let np ← if !isChain then
          if i + 1 < nVars then mkAppM ``lfk_norm_le_3_2_1 #[h]
          else mkAppM ``lfk_norm_lt_3_2_1 #[h]
        else
          if i + 1 < nVars then mkAppM ``lfk_norm_le_pq #[h]
          else mkAppM ``lfk_norm_lt_pq #[h]
      normPfs := normPfs.push np
    let hhyps ← mkAndChain normPfs
    let soundConst := if isDirect then ``lfk_direct_unsat_sound else ``lfk_unsat_sound
    let body ← mkAppM soundConst #[hObs, mkHrcRefl1, ctx, hhyps]
    mkLambdaFVars fvars body
  let mainDecl : Declaration := .thmDecl {
    name := Name.mkSimple s!"_thm_{tag}", levelParams := [], type := fullTy, value := pf
  }
  if isDirect then return #[vProb, mainDecl]
  else return #[vProb, mkSizedBytesValidDecl (Name.mkSimple s!"_vcert_{tag}") sndExpr, mainDecl]

private def buildOrderCycleDecls (tag : String) (n : Nat) (goalTy : Expr)
    (probBA : ByteArray) : MetaM (Array Declaration) := do
  let probExpr := sizedLit probBA
  let emptyExpr := sizedLit ByteArray.empty
  let insExpr ← mkAppM ``sizedInputs #[← mkArrayLit (.const ``SizedBytes []) [probExpr, emptyExpr]]
  let obsTy := mkApp2 (.const ``orderPost []) insExpr (← mkObs1Val)
  let vProb := mkSizedBytesValidDecl (Name.mkSimple s!"_vprob_{tag}") probExpr
  let fullTy := Expr.forallE `hObs obsTy goalTy .default
  let pf ← forallTelescope fullTy fun fvars _ => do
    let hObs := fvars[0]!
    let xs := fvars[1 : 1 + n].toArray
    let hs := fvars[1 + n : 1 + 2 * n].toArray
    let ctx := mkRArrayExpr (.const ``Int []) xs 0 n
    let mut normPfs : Array Expr := Array.mkEmpty n
    for i in [0:n] do
      let h := hs[i]!
      let np ← if i + 1 < n then mkAppM ``ord_norm_le_add_int #[h]
               else mkAppM ``ord_norm_le_sub_int #[h]
      normPfs := normPfs.push np
    let hhyps ← mkAndChain normPfs
    let body ← mkAppM ``order_neg_cycle_sound #[hObs, mkHrcRefl1, ctx, hhyps]
    mkLambdaFVars fvars body
  let mainDecl : Declaration := .thmDecl {
    name := Name.mkSimple s!"_thm_{tag}", levelParams := [], type := fullTy, value := pf
  }
  return #[vProb, mainDecl]

private def benchDenkTag (tag label goalStr : String)
    (mkDenDecls : Expr → MetaM (Array Declaration)) : MetaM Unit := do
  let env0 ← getEnv
  let opts ← getOptions
  let goalTy ← elabGoal goalStr
  let denDecls ← mkDenDecls goalTy
  setEnv env0
  let denMs ← checkDeclsBestOf env0 denDecls 5 opts
  IO.println s!"{tag}\t{label}\t{denMs}"

private def benchGrindTag (label goalStr : String) : MetaM Unit := do
  let goalTy ← elabGoal goalStr
  let gm ← benchGrindGoal label goalTy 5 (useIntros := false) (earlyStopMs := 500.0)
  let gTacStr := if gm.ok then s!"{gm.tacMs}" else "FAIL"
  let gKerStr := if gm.ok then s!"{gm.kerMs}" else "FAIL"
  IO.println s!"GRIND\t{label}\t{gTacStr}\t{gKerStr}"

-- G1 (`lin_cycle_*`, `lin_bigchain3_*`, `ord_cycle_*`) entry points:
def runLfkCycleDenk (n : Nat) : MetaM Unit := do
  let (hs, ws) := mkWeightedCycle n
  let p := encodeLfkProb n hs
  let c := encodeLfkCertI64 ws
  benchDenkTag "DENK" s!"lin_cycle_{n}" (genLinarithCycleGoalStr n)
    (fun ty => buildLfkDecls false false s!"c{n}" n ty p c)

def runLfkCycleGrind (n : Nat) : MetaM Unit :=
  benchGrindTag s!"lin_cycle_{n}" (genLinarithCycleGoalStr n)

def runLfkChainDenk (k : Nat) : MetaM Unit := do
  let (nv, hs, ws) := mkPow3Chain k
  let maxLimbs := (2 * k) / 64 + 1
  let p := encodeLfkProb nv hs
  let c := encodeLfkCertBig ws maxLimbs
  benchDenkTag "DENK" s!"lin_bigchain3_{k}" (genPow3ChainGoalStr k)
    (fun ty => buildLfkDecls false true s!"b{k}" k ty p c)

def runLfkChainGrind (k : Nat) : MetaM Unit :=
  benchGrindTag s!"lin_bigchain3_{k}" (genPow3ChainGoalStr k)

def runOrdCycleDenk (n : Nat) : MetaM Unit := do
  let p := encodeOrderProb n (mkOrderNegCycle n)
  benchDenkTag "DENK" s!"ord_cycle_{n}" (genOrderCycleGoalStr n)
    (fun ty => buildOrderCycleDecls s!"o{n}" n ty p)

def runOrdCycleGrind (n : Nat) : MetaM Unit :=
  benchGrindTag s!"ord_cycle_{n}" (genOrderCycleGoalStr n)

-- `LFK1-Direct` vs `G1a` (`DENK_G1A` + `DENK_DIR`) entry points for `run_linarith_direct_bench.sh`:
def runDirectCycleDenk (n : Nat) : MetaM Unit := do
  let (hs, ws) := mkWeightedCycle n
  let p := encodeLfkProb n hs
  let c := encodeLfkCertI64 ws
  let g := genLinarithCycleGoalStr n
  benchDenkTag "DENK_G1A" s!"Linarith_{n}" g
    (fun ty => buildLfkDecls false false s!"g1a_c{n}" n ty p c)
  benchDenkTag "DENK_DIR" s!"Linarith_{n}" g
    (fun ty => buildLfkDecls true false s!"dir_c{n}" n ty p c)

def runDirectCycleGrind (n : Nat) : MetaM Unit :=
  benchGrindTag s!"Linarith_{n}" (genLinarithCycleGoalStr n)

def runDirectChainDenk (k : Nat) : MetaM Unit := do
  let (nv, hs, ws) := mkPow3Chain k
  let maxLimbs := (2 * k) / 64 + 1
  let p := encodeLfkProb nv hs
  let c := encodeLfkCertBig ws maxLimbs
  let g := genPow3ChainGoalStr k
  benchDenkTag "DENK_G1A" s!"lin_bigchain3_{k}" g
    (fun ty => buildLfkDecls false true s!"g1a_b{k}" k ty p c)
  benchDenkTag "DENK_DIR" s!"lin_bigchain3_{k}" g
    (fun ty => buildLfkDecls true true s!"dir_b{k}" k ty p c)

def runDirectChainGrind (k : Nat) : MetaM Unit :=
  benchGrindTag s!"lin_bigchain3_{k}" (genPow3ChainGoalStr k)

end

@[interp_realization] public noncomputable def benchLratInterpReal :
    LeanQbe.T.Native.InterpRealization LeanQbe.T.Examples.Native.LratBytes.lratUnit :=
  LeanQbe.T.Native.InterpRealization.ofUnit LeanQbe.T.Examples.Native.LratBytes.lratUnit rfl

open Lean Lean.Meta LeanQbe.Attest LeanQbe.T.FastInterp LeanQbe.T.Examples.GrindCheckers
  LeanQbe.T.Examples.Native.LratBytes in
public meta def benchLratAttestHookPrint : Lean.MetaM Unit := do
  let prob := lratBaselineProblem 192
  let procExpr := mkApp (mkConst ``lratProc) (mkNatLit 8192)
  let _ ← runExec procExpr #[prob.bs1, prob.bs2] { policy := some .interpOnly }
  let t0 ← IO.monoNanosNow
  let (r0, _) ← runExec procExpr #[prob.bs1, prob.bs2] { policy := some .interpOnly }
  let t1 ← IO.monoNanosNow
  match ← registerFastInterpUnit ``lratUnit lratUnit rfl
      (guards := #[FiProcGuard.ofArenaProc (lratProc 8192) rfl]) with
  | .error e => throwError "reg failed: {reprStr e}"
  | .ok _ =>
    resetPack64HookStats
    let p0 ← IO.monoNanosNow
    let r1 ← pack64InterpHook ``lratUnit 0 "lrat_check_bytes" (lratProc 8192).abi
      #[prob.bs1, prob.bs2]
    let p1 ← IO.monoNanosNow
    let st ← getPack64HookStats
    let rc1 := (r1.map Prod.fst).getD 0
    IO.println (s!"ATTEST|lrat_192|vm_ns={t1 - t0}|pack64_ns={p1 - p0}|" ++
      s!"rc_old={r0.rc}|rc_new={rc1}|hits={st.hits}")
