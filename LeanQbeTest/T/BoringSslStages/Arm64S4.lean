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
public import LeanQbeTest.T.BoringSslStages.CryptoCommon
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.BoringSslStages.CryptoCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# BoringSSL TLS 1.3 AArch64 Compilation Shard `Arm64S4` (`s4_aesCore`)
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BoringSslStages.Arm64S4

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.BoringSsl.DirectCtx
open LeanQbeTest.T.BoringSslStages.CryptoCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoX64OrVll "BoringSslStages.Arm64S4"
end

@[expose] def fns : List Fn := s4_aesCore
@[expose] def extIn : List (SigEntry × Nat) := armExt4

set_option maxRecDepth 32768 in
@[expose] def hints : List armIsa.Hints :=
  by_elab
    let hs := s4_aesCore.map fun f =>
      if f.name == "aes_encrypt_4blocks_rounds" then Spill.hints armIsa f [] .legacy
      else Spill.hints armIsa f []
    return Lean.toExpr hs

set_option maxRecDepth 262144 in
@[expose] def raw : List _root_.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleGenDirectAux bsslDirectCtx armIsa armIsa.frame.raBytes
        armExt4 [] 0 s4_aesCore hints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "Arm64S4 compile failed: {e}"

@[expose] def code : List _root_.Directive := raw.1
@[expose] def bounds : List (Sym × Nat) := raw.2

theorem direct_eq :
    compileModuleGenDirectAux bsslDirectCtx armTarget.toIsa armTarget.frame.raBytes
      extIn [] 0 fns hints = .ok (code, bounds) := by
  show compileModuleGenDirectAux bsslDirectCtx armIsa armIsa.frame.raBytes
      extIn [] 0 fns hints = .ok (code, bounds)
  t_kernel_rfl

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

#assert_std3 chunk
#assert_std3 abiClean_ok
#assert_std3 noLit_ok
#assert_std3 bounds_len
#assert_std3 bounds_targets_ok

end LeanQbeTest.T.BoringSslStages.Arm64S4
