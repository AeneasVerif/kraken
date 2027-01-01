/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.LegalFlat

/-!
# SysV x64 Defs-Only Legalization & Directive-Size Façade (`Amd64.TargLegal`)

Pure executable façade re-exporting `x64Isa` and `x64LegalTarget` alongside SysV x64 IR
legalization (`x64LegalizeFn`, `x64LegalizeFlatFn`), source-support checks, SIMD vector type
abbreviations, and uniform directive-size / `progSmall` helpers with **zero** `*Lemmas*` or
`Target` proof imports, isolating downstream oracle, data, and cert-helper modules from
`Amd64/TargLemmas.lean` proof edits.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T Kraken.X64

/-- 256-bit packed `i32` vector (`8 × i32`). -/
abbrev v8i32 : Ty := Ty.vec 3 i32

/-- 512-bit packed `i32` vector (`16 × i32`). -/
abbrev v16i32 : Ty := Ty.vec 4 i32

/-- 64-bit packed `i32` pair (`2 × i32`, split during x64 legalization). -/
abbrev v2i32 : Ty := Ty.vec 1 i32

/-- 64-bit packed `f32` pair (`2 × f32`, split during x64 legalization). -/
abbrev v2f32 : Ty := Ty.vec 1 f32

/-- 256-bit packed `f32` vector (`8 × f32`). -/
abbrev v8f32 : Ty := Ty.vec 3 f32

/-- 512-bit packed `f32` vector (`16 × f32`). -/
abbrev v16f32 : Ty := Ty.vec 4 f32

/-- 128-bit packed `f64` vector (`2 × f64`). -/
abbrev v2f64 : Ty := Ty.vec 1 f64

/-- 256-bit packed `f64` vector (`4 × f64`). -/
abbrev v4f64 : Ty := Ty.vec 2 f64

/-- 512-bit packed `f64` vector (`8 × f64`). -/
abbrev v8f64 : Ty := Ty.vec 3 f64

/-- Defs-only alias for `x64LegalTarget`. -/
abbrev x64TargLegal : LegalTarget := x64LegalTarget

/-- Legalize a type signature `ts` for SysV x64 (`x64LegalTarget.legalSig`). -/
@[expose] def x64LegalSig (ts : List Ty) : List Ty :=
  x64LegalTarget.legalSig ts

/-- Legalize a closed PHOAS `Func` for SysV x64 (`Func.legal x64LegalTarget`). -/
@[expose] def x64LegalizeFunc {as rs : List Ty} (f : Func as rs) :
    Func (x64LegalTarget.legalSig as) (x64LegalTarget.legalSig rs) :=
  Func.legal x64LegalTarget f

/-- Legalize a named PHOAS `Fn` for SysV x64 (`fn.legal x64LegalTarget`). -/
@[expose] def x64LegalizeFn (fn : Fn) : Fn :=
  fn.legal x64LegalTarget

/-- Legalize a first-order `TFlat` body for SysV x64 (`legalFlat x64LegalTarget`). -/
@[expose] def x64LegalizeFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    TFlat (x64LegalTarget.legalSig rs) :=
  legalFlat x64LegalTarget (as := as) tf

/-- Legalize a first-order `TFlatFn` for SysV x64. -/
@[expose] def x64LegalizeFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, x64LegalTarget.legalSig f.as, x64LegalTarget.legalSig f.rs,
    legalFlat x64LegalTarget (as := f.as) f.body⟩

/-- Executable SysV x64 source-support check on a PHOAS `Fn`. -/
@[expose] def x64SupportsSource (fn : Fn) : Bool :=
  fn.body.supportsSource x64LegalTarget

/-- Executable SysV x64 source-support check on a first-order `TFlatFn`. -/
@[expose] def x64SupportsSourceFlat (f : TFlatFn) : Bool :=
  x64LegalTarget.valid && f.as.all x64LegalTarget.supportsTy &&
    f.rs.all x64LegalTarget.supportsTy && f.body.supportsSource x64LegalTarget

/-- Pure byte-size per x64 directive under 4-byte uniform layout (`0` `*Lemmas*` imports). -/
@[expose, reducible] def x64LegalDirSize : Directive → Nat
  | .instr _ => 4
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word bytes _ => bytes
  | .align _ _ => 0
  | .nop _ => 4
  | .nops bytes => bytes

/-- Kernel-reducible check that laying out `p` under 4-byte uniform layout fits in `2 ^ 64`. -/
@[expose] def x64LegalProgSmall (p : List Directive) : Bool :=
  decide ((p.map x64LegalDirSize).sum < 2 ^ 64)

/-- Extract label symbol if `d` is an x64 `.label` directive. -/
@[expose] def x64LegalLabelOf? : Directive → Option String
  | .label l => some l
  | _ => none

end LeanQbe.T.Amd64
