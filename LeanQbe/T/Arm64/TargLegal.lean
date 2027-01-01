/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.LegalFlat

/-!
# AAPCS64 Arm64 Defs-Only Legalization & Directive-Size Façade (`Arm64.TargLegal`)

Pure executable façade re-exporting `armIsa` and `armLegalTarget` alongside AAPCS64 Arm64 IR
legalization (`armLegalizeFn`, `armLegalizeFlatFn`), source-support checks, and uniform
directive-size / `progSmall` helpers with **zero** `*Lemmas*` or `Target` proof imports, isolating
downstream oracle, data, and cert-helper modules from `Arm64/TargLemmas.lean` proof edits.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-- Defs-only alias for `armLegalTarget`. -/
abbrev armTargLegal : LegalTarget := armLegalTarget

/-- Legalize a type signature `ts` for AAPCS64 Arm64 (`armLegalTarget.legalSig`). -/
@[expose] def armLegalSig (ts : List Ty) : List Ty :=
  armLegalTarget.legalSig ts

/-- Legalize a closed PHOAS `Func` for AAPCS64 Arm64 (`Func.legal armLegalTarget`). -/
@[expose] def armLegalizeFunc {as rs : List Ty} (f : Func as rs) :
    Func (armLegalTarget.legalSig as) (armLegalTarget.legalSig rs) :=
  Func.legal armLegalTarget f

/-- Legalize a named PHOAS `Fn` for AAPCS64 Arm64 (`fn.legal armLegalTarget`). -/
@[expose] def armLegalizeFn (fn : Fn) : Fn :=
  fn.legal armLegalTarget

/-- Legalize a first-order `TFlat` body for AAPCS64 Arm64 (`legalFlat armLegalTarget`). -/
@[expose] def armLegalizeFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    TFlat (armLegalTarget.legalSig rs) :=
  legalFlat armLegalTarget (as := as) tf

/-- Legalize a first-order `TFlatFn` for AAPCS64 Arm64. -/
@[expose] def armLegalizeFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, armLegalTarget.legalSig f.as, armLegalTarget.legalSig f.rs,
    legalFlat armLegalTarget (as := f.as) f.body⟩

/-- Executable AAPCS64 Arm64 source-support check on a PHOAS `Fn`. -/
@[expose] def armSupportsSource (fn : Fn) : Bool :=
  fn.body.supportsSource armLegalTarget

/-- Executable AAPCS64 Arm64 source-support check on a first-order `TFlatFn`. -/
@[expose] def armSupportsSourceFlat (f : TFlatFn) : Bool :=
  armLegalTarget.valid && f.as.all armLegalTarget.supportsTy &&
    f.rs.all armLegalTarget.supportsTy && f.body.supportsSource armLegalTarget

/-- Pure byte-size per AArch64 directive under 4-byte uniform layout (`0` `*Lemmas*` imports). -/
@[expose, reducible] def armLegalDirSize : Directive → Nat
  | .instr _ => 4
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word bytes _ => bytes
  | .align _ _ => 0
  | .nop _ => 4
  | .nops bytes => bytes

/-- Kernel-reducible check that laying out `p` under 4-byte uniform layout fits in `2 ^ 64`. -/
@[expose] def armLegalProgSmall (p : List Directive) : Bool :=
  decide ((p.map armLegalDirSize).sum < 2 ^ 64)

/-- Extract label symbol if `d` is an AArch64 `.label` directive. -/
@[expose] def armLegalLabelOf? : Directive → Option String
  | .label l => some l
  | _ => none

end LeanQbe.T.Arm64
