/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Codec
public import LeanQbe.T.Examples.Cpc.Wire.WfCore
public import LeanQbe.T.Examples.Cpc.Ref.Validate
public import LeanQbe.T.Examples.Cpc.Ref.Replay

/-!
# Pure Computable `CPC1` Reference Checker Entrypoints (`Cpc.Ref.Check`)

100% pure computable (`[P-Ref]` compliant: zero proofs, zero `meta import`, zero C0/Kraken/Spec/
Proof imports) two-pass reference checker combining Pass-1 DAG validation (`Ref.Validate`) and
Pass-2 step/scope replay (`Ref.Replay`). Soundness (`check = true → ProofOk → p.Unsat` and
`checkBytes = true → ∃ p rom, splitIn0 in0 = some (p, rom) ∧ p.Wf ∧ p.Unsat`) is proved in
`Cpc.Rules.RefSound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Ref

open LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-- Two-pass reference checker on decoded `(p, c)` parameterized by an extra-rule checker. -/
def checkWith (checkExtra : ExtraRuleChecker) (p : Prob) (c : Cert) : Bool :=
  match validateDagTables p c with
  | none => false
  | some vd => replayWith checkExtra vd

/-- Phase-0 control-only two-pass reference checker on decoded `(p, c)`. -/
def check (p : Prob) (c : Cert) : Bool :=
  checkWith noExtraRuleChecker p c

/-- Two-pass reference checker on raw `(in0, cert)` byte lists parameterized by `checkExtra`. -/
def checkBytesWith (checkExtra : ExtraRuleChecker) (in0 cert : List UInt8) : Bool :=
  match validateBytes in0 cert with
  | none => false
  | some (vd, _rom) => replayWith checkExtra vd

/-- Phase-0 control-only two-pass reference checker on raw `(in0, cert)` byte lists. -/
def checkBytes (in0 cert : List UInt8) : Bool :=
  checkBytesWith noExtraRuleChecker in0 cert

/-- `ByteArray` wrapper for `checkBytesWith`. -/
def checkByteArraysWith (checkExtra : ExtraRuleChecker) (in0 cert : ByteArray) : Bool :=
  checkBytesWith checkExtra in0.toList cert.toList

/-- `ByteArray` wrapper for `checkBytes`. -/
def checkByteArrays (in0 cert : ByteArray) : Bool :=
  checkBytes in0.toList cert.toList

end

end LeanQbe.T.Examples.Cpc.Ref
