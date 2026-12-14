/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Spill
public import LeanQbe.T.Arm64.Targ
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.Arm64.Native.ByteSemDecodeAlu
public import LeanQbeTest.T.BoringSslStages.Common
import LeanQbe.T.BlockLayoutStaged
import LeanQbe.T.MainCertFlat
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.MainCertLayoutStaged
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.BoringSslStages.Common
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# BoringSSL TLS 1.3 AArch64 Compilation Shard `Arm64S12c` (`nat_s12c`)

Uses staged `BlockLayout` kernel verification (`MainCertLayoutStaged.emitStagedPostPair`) for
`asym_check_v3_extensions` so `direct_eq` verifies cleanly within 16 GB RAM.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BoringSslStages.Arm64S12c

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.BoringSsl.DirectCtx
open LeanQbe.T.Examples.BoringSsl.Asymmetric
open LeanQbeTest.T.BoringSslStages.Common

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoX64OrVll "BoringSslStages.Arm64S12c"
end

@[expose] def fns : List Fn := nat_s12c
@[expose] def extIn : List (SigEntry × Nat) := armExt12c

set_option maxRecDepth 32768 in
@[expose] def h0 : armIsa.Hints :=
  by_elab
    let h := Spill.hints armIsa asym_check_v3_extensions []
    return Lean.toExpr h

@[expose] def hints : List armIsa.Hints := [h0]

set_option maxRecDepth 98304 in
@[expose] def rawCode : List _root_.Directive :=
  by_elab
    match Rega.lowerFn armIsa h0 asym_check_v3_extensions.ext
        asym_check_v3_extensions asym_check_v3_extensions.tables with
    | .ok c => return Lean.toExpr c
    | .error e => throwError "Arm64S12c lowerFn failed: {e}"

set_option maxRecDepth 98304 in
@[expose] def code : List _root_.Directive :=
  by_elab
    return Lean.toExpr (armIsa.postPair rawCode)

@[expose] def bounds : List (Sym × Nat) := [(asym_check_v3_extensions.name, 336)]

private theorem h_lower :
    Rega.lowerFn armIsa h0 asym_check_v3_extensions.ext
      asym_check_v3_extensions asym_check_v3_extensions.tables = .ok rawCode := by
  t_kernel_rfl

private theorem h_chk :
    checkAndBoundExtGen armIsa armIsa.frame.raBytes [] 0 bsslDirectCtx.indBudget
      extIn h0 asym_check_v3_extensions.ext asym_check_v3_extensions.tables = some 336 := by
  t_kernel_rfl

meta section
open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let rawLit := Lean.toExpr rawCode
  let st? := evalLayoutStage armLayoutOps rawCode
  let dirTy := Lean.mkConst ``_root_.Directive
  let listDirTy := mkApp (Lean.mkConst ``List [.zero]) dirTy
  let toExprDirInst ← liftTermElabM <|
    Meta.synthInstance (mkApp (Lean.mkConst ``Lean.ToExpr [.zero]) listDirTy)
  let dummy := Lean.mkConst ``Unit
  let b : CertBaseEnv :=
    { targE := dummy, layoutE := dummy, ltE := dummy, clE := dummy
      isaE := Lean.mkConst ``LeanQbe.T.Arm64.armIsa
      raE := dummy, labelE := dummy, progSmallE := dummy
      dirTy, listDirTy, listHintsTy := dummy, toExprHintsInst := dummy, toExprDirInst
      ext0E := dummy, exitsE := dummy, nXE := dummy, maxBE := dummy, maxDirsE := dummy
      compileCert := false, compileExt := false }
  let rawC := Lean.mkConst ``rawCode
  let codeC := Lean.mkConst ``code
  let thmNm ← liftCoreM <|
    emitStagedPostPair `Arm64S12c.asym_check_v3_extensions b rawC codeC rawLit st?
  let postTy := mkApp3 (Lean.mkConst ``Eq [.one]) listDirTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.Isa.postPair) (Lean.mkConst ``LeanQbe.T.Arm64.armIsa) rawC)
    codeC
  liftCoreM <|
    addCertThm `LeanQbeTest.T.BoringSslStages.Arm64S12c.post_eq postTy (Lean.mkConst thmNm)
end

private theorem fns_eq : fns = [asym_check_v3_extensions] := rfl
private theorem tbls_eq : asym_check_v3_extensions.tables = [] := by t_kernel_rfl

private theorem compile_singleton_eq (f : Fn) (h : armIsa.Hints) (rc c : List _root_.Directive)
    (b : Nat) (ht : f.tables = [])
    (hl : Rega.lowerFn armIsa h f.ext f f.tables = .ok rc)
    (hc : checkAndBoundExtGen armIsa armIsa.frame.raBytes [] 0 bsslDirectCtx.indBudget
      extIn h f.ext f.tables = some b)
    (hp : armIsa.postPair rc = c) :
    compileModuleGenDirectAux bsslDirectCtx armIsa armIsa.frame.raBytes extIn [] 0 [f] [h] =
      .ok (c, [(f.name, b)]) := by
  dsimp only [compileModuleGenDirectAux]
  rw [ht] at hl hc ⊢
  simp only [bsslDirectCtx, CompileCtx.roInd, checkTablesIn, List.isEmpty_nil, List.all_nil,
    Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    List.append_nil] at hc ⊢
  rw [hl, hc]; dsimp only; rw [hp]

theorem direct_eq :
    compileModuleGenDirectAux bsslDirectCtx armTarget.toIsa armTarget.frame.raBytes
      extIn [] 0 fns hints = .ok (code, bounds) := by
  show compileModuleGenDirectAux bsslDirectCtx armIsa armIsa.frame.raBytes
      extIn [] 0 fns hints = .ok (code, bounds)
  rw [fns_eq]
  exact compile_singleton_eq asym_check_v3_extensions h0 rawCode code 336
    tbls_eq h_lower h_chk post_eq

theorem bounds_le : ∀ p ∈ bounds, p.2 ≤ 32768 := by
  intro p hp
  have h : bounds.all (fun q => Nat.ble q.2 32768) = true := by t_kernel_rfl
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h p hp)

@[expose] def chunk : CompiledChunkGen armTarget bsslDirectCtx [] 0 :=
  { extCallees := extIn, fns, hints, maxBound := 32768
    compiled := { fnCode := code, bounds, direct_eq, bounds_le } }

theorem abiClean_ok : abiClean code = true := by t_kernel_rfl
theorem noLit_ok : noLitAddrProgRo code = true := by t_kernel_rfl
theorem bounds_len : bounds.length = fns.length := by t_kernel_rfl
theorem bounds_targets_ok : bsslTargetsBounded
    ["bssl_tls13_expect_flight", "bssl_x509_verify_peer_cert"] bsslIndBudget bounds = true := by
  t_kernel_rfl

#assert_std3 direct_eq
#assert_std3 bounds_le
#assert_std3 chunk
#assert_std3 abiClean_ok
#assert_std3 noLit_ok
#assert_std3 bounds_len
#assert_std3 bounds_targets_ok

end LeanQbeTest.T.BoringSslStages.Arm64S12c
