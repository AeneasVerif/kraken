/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.DualArchCertKit
public import LeanQbe.T.MainCertSegElab
public meta import Lean

/-!
# Single- & Dual-Architecture Declarative Certificate Macros (`LeanQbe.T.DualArchCertElab`)

Exports `cert_target_fn!`, `cert_target_seg!`, `cert_target_linked_seg!`, `dual_fn_cert!`,
`dual_seg_cert!`, and `dual_linked_seg_cert!` in a dedicated `[M3]`-allowlisted `*Elab` module
with `public import LeanQbe.T.MainCertSegElab` so downstream callers can invoke the macros under
firewall Rule M2 (`import LeanQbe.T.DualArchCertElab`, `meta import *.Isa`,
`0` `meta import *.Targ`).
-/

set_option autoImplicit false

namespace LeanQbe.T

public section

/-- `cert_target_fn! certId τ flatFn (opt := val)*` invokes `fn_cert!` over `τ : CertTarget`. -/
syntax "cert_target_fn! " ident term:arg term:arg ("(" ident " := " term ")")* : command

/-- `cert_target_seg! certId τ fns (opt := val)*` invokes `seg_cert!` over `τ : CertTarget`. -/
syntax "cert_target_seg! " ident term:arg term:arg ("(" ident " := " term ")")* : command

/-- `cert_target_linked_seg! certId τ mod (opt := val)*` invokes `linked_seg_cert!` over
`τ : CertTarget`. -/
syntax "cert_target_linked_seg! " ident term:arg term:arg ("(" ident " := " term ")")* : command

/-- `dual_fn_cert! cert1 cert2 τ1 τ2 flatFn (opt := val)*` compiles a single `TFlatFn` across two
`CertTarget` bundles `τ1` and `τ2`, routing per-target `*1`/`*2` (`*Fst`/`*Snd`, `*X64`/`*Arm64`)
options to the respective target and shared options to both. -/
syntax "dual_fn_cert! " ident ident term:arg term:arg term:arg
    ("(" ident " := " term ")")* : command

/-- `dual_seg_cert! cert1 cert2 τ1 τ2 fns (opt := val)*` compiles a function slice `fns` across
two `CertTarget` bundles `τ1` and `τ2`, routing per-target `*1`/`*2` (`*Fst`/`*Snd`,
`*X64`/`*Arm64`) options to the corresponding target and shared options to both. -/
syntax "dual_seg_cert! " ident ident term:arg term:arg term:arg
    ("(" ident " := " term ")")* : command

/-- `dual_linked_seg_cert! cert1 cert2 τ1 τ2 mod (opt := val)*` compiles a whole `Module` into two
`LinkedCert`s (`cert1`, `cert2`) across `τ1` and `τ2`. -/
syntax "dual_linked_seg_cert! " ident ident term:arg term:arg term:arg
    ("(" ident " := " term ")")* : command

end

public meta section

open scoped LeanQbe.T

private def classifyDualOptKey (k : Lean.Name) : Option (Bool × Lean.Name) :=
  match k.eraseMacroScopes with
  | `hints1 | `hintsFst | `hintsX64 => some (false, `hints)
  | `hints2 | `hintsSnd | `hintsArm64 => some (true, `hints)
  | `ext1 | `extFst | `extX64 => some (false, `ext)
  | `ext2 | `extSnd | `extArm64 => some (true, `ext)
  | `maxBound1 | `maxBoundFst | `maxBoundX64 => some (false, `maxBound)
  | `maxBound2 | `maxBoundSnd | `maxBoundArm64 => some (true, `maxBound)
  | `maxDirs1 | `maxDirsFst | `maxDirsX64 => some (false, `maxDirs)
  | `maxDirs2 | `maxDirsSnd | `maxDirsArm64 => some (true, `maxDirs)
  | `chunkSize1 | `chunkSizeFst | `chunkSizeX64 => some (false, `chunkSize)
  | `chunkSize2 | `chunkSizeSnd | `chunkSizeArm64 => some (true, `chunkSize)
  | `staged1 | `stagedFst | `stagedX64 => some (false, `staged)
  | `staged2 | `stagedSnd | `stagedArm64 => some (true, `staged)
  | `exclude1 | `excludeFst | `excludeX64 => some (false, `exclude)
  | `exclude2 | `excludeSnd | `excludeArm64 => some (true, `exclude)
  | `pruneExt1 | `pruneExtFst | `pruneExtX64 => some (false, `pruneExt)
  | `pruneExt2 | `pruneExtSnd | `pruneExtArm64 => some (true, `pruneExt)
  | `compile1 | `compileFst | `compileX64 => some (false, `compile)
  | `compile2 | `compileSnd | `compileArm64 => some (true, `compile)
  | `compileExt1 | `compileExtFst | `compileExtX64 => some (false, `compileExt)
  | `compileExt2 | `compileExtSnd | `compileExtArm64 => some (true, `compileExt)
  | _ => none

private def splitDualCertOpts (cmd : String)
    (keys : Array Lean.Ident) (vals : Array Lean.Term) :
    Lean.MacroM
      (Array Lean.Ident × Array Lean.Term × Array Lean.Ident × Array Lean.Term) := do
  let mut k1 : Array Lean.Ident := #[]
  let mut v1 : Array Lean.Term := #[]
  let mut k2 : Array Lean.Ident := #[]
  let mut v2 : Array Lean.Term := #[]
  let mut seen1 : Array Lean.Name := #[]
  let mut seen2 : Array Lean.Name := #[]
  for i in [:keys.size] do
    let ki := keys[i]!
    let vi := vals[i]!
    match classifyDualOptKey ki.getId with
    | some (false, baseNm) =>
      if seen1.contains baseNm then
        Lean.Macro.throwErrorAt ki s!"{cmd}: duplicate first-target option for '{baseNm}'"
      seen1 := seen1.push baseNm
      k1 := k1.push (Lean.mkIdentFrom ki baseNm)
      v1 := v1.push vi
    | some (true, baseNm) =>
      if seen2.contains baseNm then
        Lean.Macro.throwErrorAt ki s!"{cmd}: duplicate second-target option for '{baseNm}'"
      seen2 := seen2.push baseNm
      k2 := k2.push (Lean.mkIdentFrom ki baseNm)
      v2 := v2.push vi
    | none =>
      let baseNm := ki.getId.eraseMacroScopes
      if seen1.contains baseNm || seen2.contains baseNm then
        Lean.Macro.throwErrorAt ki s!"{cmd}: duplicate option '{baseNm}'"
      seen1 := seen1.push baseNm
      seen2 := seen2.push baseNm
      k1 := k1.push ki; v1 := v1.push vi
      k2 := k2.push ki; v2 := v2.push vi
  return (k1, v1, k2, v2)

/-- Unpack `[T, L, lt, cl]`, `⟨T, L, lt, cl⟩`, or `CertTarget.mk T L lt cl` syntactically into
`(T, L, lt, cl)`, falling back to reducible projections `(($t).T, ($t).L, ($t).lt, ($t).hcl)`. -/
private def unpackTargetSpec (t : Lean.Term) :
    Lean.MacroM (Lean.Term × Lean.Term × Lean.Term × Lean.Term) := do
  let mut cur := t
  for _ in [:8] do
    match cur with
    | `(($inner:term)) => cur := inner
    | `([$T:term, $L:term, $lt:term, $cl:term]) => return (T, L, lt, cl)
    | `(⟨$T:term, $L:term, $lt:term, $cl:term⟩) => return (T, L, lt, cl)
    | `(CertTarget.mk $T:term $L:term $lt:term $cl:term) => return (T, L, lt, cl)
    | `(LeanQbe.T.CertTarget.mk $T:term $L:term $lt:term $cl:term) => return (T, L, lt, cl)
    | _ =>
      match ← Lean.Macro.expandMacro? cur.raw with
      | some next => cur := ⟨next⟩
      | none => break
  let T ← `(($t).T)
  let L ← `(($t).L)
  let lt ← `(($t).lt)
  let cl ← `(($t).hcl)
  return (T, L, lt, cl)

macro_rules
  | `(cert_target_fn! $certId:ident $t:term $flatFn:term $[($k:ident := $v:term)]*) => do
    let (T, L, lt, cl) ← unpackTargetSpec t
    `(fn_cert! $certId $T $L $lt $cl $flatFn $[($k := $v)]*)
  | `(cert_target_seg! $certId:ident $t:term $fns:term $[($k:ident := $v:term)]*) => do
    let (T, L, lt, cl) ← unpackTargetSpec t
    `(seg_cert! $certId $T $L $lt $cl $fns $[($k := $v)]*)
  | `(cert_target_linked_seg! $certId:ident $t:term $mod:term $[($k:ident := $v:term)]*) => do
    let (T, L, lt, cl) ← unpackTargetSpec t
    `(linked_seg_cert! $certId $T $L $lt $cl $mod $[($k := $v)]*)
  | `(dual_fn_cert! $c1:ident $c2:ident $t1:term $t2:term $flatFn:term
        $[($k:ident := $v:term)]*) => do
    let (T1, L1, lt1, cl1) ← unpackTargetSpec t1
    let (T2, L2, lt2, cl2) ← unpackTargetSpec t2
    let (k1, v1, k2, v2) ← splitDualCertOpts "dual_fn_cert!" k v
    `(fn_cert! $c1 $T1 $L1 $lt1 $cl1 $flatFn $[($k1 := $v1)]*
      fn_cert! $c2 $T2 $L2 $lt2 $cl2 $flatFn $[($k2 := $v2)]*)
  | `(dual_seg_cert! $c1:ident $c2:ident $t1:term $t2:term $fns:term
        $[($k:ident := $v:term)]*) => do
    let (T1, L1, lt1, cl1) ← unpackTargetSpec t1
    let (T2, L2, lt2, cl2) ← unpackTargetSpec t2
    let (k1, v1, k2, v2) ← splitDualCertOpts "dual_seg_cert!" k v
    `(seg_cert! $c1 $T1 $L1 $lt1 $cl1 $fns $[($k1 := $v1)]*
      seg_cert! $c2 $T2 $L2 $lt2 $cl2 $fns $[($k2 := $v2)]*)
  | `(dual_linked_seg_cert! $c1:ident $c2:ident $t1:term $t2:term $mod:term
        $[($k:ident := $v:term)]*) => do
    let (T1, L1, lt1, cl1) ← unpackTargetSpec t1
    let (T2, L2, lt2, cl2) ← unpackTargetSpec t2
    let (k1, v1, k2, v2) ← splitDualCertOpts "dual_linked_seg_cert!" k v
    `(linked_seg_cert! $c1 $T1 $L1 $lt1 $cl1 $mod $[($k1 := $v1)]*
      linked_seg_cert! $c2 $T2 $L2 $lt2 $cl2 $mod $[($k2 := $v2)]*)

end

end LeanQbe.T
