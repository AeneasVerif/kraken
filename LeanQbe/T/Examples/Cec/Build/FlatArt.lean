/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
meta import Lean
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.Cec.Src.ArtBridge

/-!
# Materialized `TFlatFn` Data Leaf for `cecArtModule` (`Cec.Build.FlatArt`)

Arch-free (`0` `Amd64`/`Arm64` imports) materialization of the `14` C0 functions of
`LeanQbe.T.Examples.Cec.Src.ArtBridge.cec_art_fns` into exposed, noncomputable (`compile := false`)
`TFlatFn` definitions (`cecArtFlatFns` and `cecArtFlatMod`) with kernel-checked `rfl` bridges
(`cecArtFlatMod_fns_flat_eq`, `cecArtFlatMod_fns_eq`, `cecArtFlatMod_eq`). Shared verbatim by both
`Cec.Build.Amd64.Art` and `Cec.Build.Arm64.Art` with zero recompilation of `Cec.Build.*.Core`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Build

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src.ArtBridge

public section

/-- External callees invoked by `cec_art_fns` (`8` CEC core + `arisca_full_solve_and_check_aig`). -/
@[expose] def cecArtExterns : List Extern :=
  [ ⟨"cec_hint_u32", [i64], [.bool, i32]⟩
  , ⟨"cec_subst_lit", [i64, i32], [i32]⟩
  , ⟨"cec_mk_and", [i64, i32, i32], [i32]⟩
  , ⟨"cec_read_cone", [i64, i32], [.bool]⟩
  , ⟨"cec_clear_local", [i64, i32], []⟩
  , ⟨"cec_exec_hint_op", [i64], [.bool]⟩
  , ⟨"cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]⟩
  , ⟨"cec_run_ctx", [i64], [i64]⟩
  , ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]⟩ ]

/-- Acyclic `14`-function sub-module for `cec_art_fns` (used by `cecArtLC`). -/
@[expose] def cecArtModule : Module :=
  { fns := cec_art_fns, externs := cecArtExterns, exits := [] }

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `cecArtFlatMod `cecArtFlatFns ``cecArtModule cecArtModule
    (some (Lean.mkConst ``cecArtExterns))

end

/-- Whole-module equality between materialized `cecArtFlatMod` and `cecArtModule`. -/
theorem cecArtFlatMod_eq : cecArtFlatMod = cecArtModule :=
  congrArg
    (fun fs => ({ fns := fs, externs := cecArtExterns, exits := [] } : Module))
    cecArtFlatMod_fns_eq

end

end LeanQbe.T.Examples.Cec.Build
