/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen

/-!
# Leaf Direct-Compilation Context for BoringSSL Stages (`BoringSsl.DirectCtx`)

Strictly architecture-free (`0` ISA imports, `0` BoringSSL C++0/Proofs/FullMod imports, `<= std3`)
leaf exporting the shared `DirectCertGen` stack budget, direct compilation context, and
target-scoped bound checker so crypto primitive compilation shards (`S0..S8c`) remain completely
decoupled from `BoringSsl.{Types..FullMod,Proofs*,Cert*}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.DirectCtx

open LeanQbe.T

/-- Shared indirect-dispatch stack budget (`8192` B, keeping total `maxBound ≤ 24736 ≤ 32768`). -/
@[expose] public def bsslIndBudget : Nat := 8192

/-- Shared arch-free `DirectCertGen` compilation context (`allowCallInd := true`, `runMid := false`,
`indBudget := bsslIndBudget`) decoupled from module-specific symbol tables. -/
@[expose] public def bsslDirectCtx : CompileCtx :=
  CompileCtx.roInd [] [] [] bsslIndBudget

/-- Target-scoped indirect-callee stack bound check (`∀ p ∈ bounds, p.1 ∈ targets → p.2 ≤ b`). -/
@[expose] public def bsslTargetsBounded (targets : List Sym) (indBudget : Nat)
    (bounds : List (Sym × Nat)) : Bool :=
  bounds.all fun p => !targets.contains p.1 || Nat.ble p.2 indBudget

end LeanQbe.T.Examples.BoringSsl.DirectCtx
