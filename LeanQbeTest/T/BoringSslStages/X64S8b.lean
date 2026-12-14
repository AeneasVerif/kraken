/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Spill
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
public import LeanQbeTest.T.BoringSslStages.Common
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.BoringSslStages.Common
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# BoringSSL TLS 1.3 x86-64 Compilation Shard `X64S8b` (`s8b_sha512_edA`)
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BoringSslStages.X64S8b

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.BoringSsl.Cert
open LeanQbe.T.Examples.BoringSsl.CertNative
open LeanQbeTest.T.BoringSslStages.Common

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "BoringSslStages.X64S8b"
end

@[expose] def fns : List Fn := s8b_sha512_edA
@[expose] def extIn : List (SigEntry × Nat) := natExt9

set_option maxRecDepth 32768 in
@[expose] def hints : List x64Isa.Hints :=
  by_elab
    let hs := s8b_sha512_edA.map fun f => Spill.hints x64Isa f []
    return Lean.toExpr hs

set_option maxRecDepth 65536 in
@[expose] def raw : List _root_.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleGenDirectAux bsslNativeCtx x64Isa x64Isa.frame.raBytes
        natExt9 [] 0 s8b_sha512_edA hints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "X64S8b compile failed: {e}"

@[expose] def code : List _root_.Directive := raw.1
@[expose] def bounds : List (Sym × Nat) := raw.2

theorem direct_eq :
    compileModuleGenDirectAux bsslNativeCtx x64Target.toIsa x64Target.frame.raBytes
      extIn [] 0 fns hints = .ok (code, bounds) := by
  show compileModuleGenDirectAux bsslNativeCtx x64Isa x64Isa.frame.raBytes
      extIn [] 0 fns hints = .ok (code, bounds)
  t_kernel_rfl

theorem bounds_le : ∀ p ∈ bounds, p.2 ≤ 32768 := by
  intro p hp
  have h : bounds.all (fun q => Nat.ble q.2 32768) = true := by t_kernel_rfl
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h p hp)

@[expose] def chunk : CompiledChunkGen x64Target bsslNativeCtx [] 0 :=
  { extCallees := extIn, fns, hints, maxBound := 32768
    compiled := { fnCode := code, bounds, direct_eq, bounds_le } }

theorem abiClean_ok : abiClean code = true := by t_kernel_rfl
theorem relClean_ok : noBareRelLabelProg code = true := by t_kernel_rfl
theorem bounds_len : bounds.length = fns.length := by t_kernel_rfl
theorem bounds_targets_ok : bsslTargetsBounded
    ["bssl_tls13_expect_flight", "bssl_x509_verify_peer_cert"] bsslIndBudget bounds = true := by
  t_kernel_rfl

#assert_std3 chunk
#assert_std3 abiClean_ok
#assert_std3 relClean_ok
#assert_std3 bounds_len
#assert_std3 bounds_targets_ok

end LeanQbeTest.T.BoringSslStages.X64S8b
