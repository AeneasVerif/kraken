/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.FastInterp.Kit
public import LeanQbe.T.Examples.FastInterp.KissatFi
public import LeanQbe.T.Examples.Vibesat.Src.Full
public import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Elab

/-!
# Vibesat FastInterp Base-0 Thin Wrapper & Model Extraction (`FastInterp.VibesatFi`)

Definitions only (`0` theorems, M1-clean, `0` edits to `Vibesat/Src/` or `Vibesat/DetReloc/`,
`0` `*Lemmas`/`*Proofs`/`Native`/ISA imports; parametric over any acyclic lowered Wasm guest linked
via `linkGuestWithHost` or `Module.link`):
- `vibesat_solve_fi`: thin 6-argument base-0 C0 adapter unpacking `fuel = *(u64 *)p1`, checking
  `len1 >= 16` and `w - po <= n` for `w = (po + 63) & ~63`, and forwarding strictly non-null
  `(p1 + 16, len1 - 16, w, n - (w - po), fuel)` to `vibesat_solve_bytes`.
- `vibesatSolveBytesExtern`, `vibesatFiWrapMod`, `vibesatTopoGuestMod`, `vibesatFiModOf`,
  `vibesatFiLinkedModOf`, `vibesatFiClosedModOf`, `vibesatFiAllMod`: parametric wrapper & closed
  Wasm guest+host linkers.
- `VibesatFiPost`, `VibesatFiDualPost`, `vibesatFiSpec`, `vibesatFiDualSpec`,
  `VibesatFiBase0Post`, `VibesatFiBase0DualPost`, `vibesatFiEnvOf`, `vibesatFiDualEnvOf`:
  canonical base-0 dual SAT+UNSAT contracts ready to instantiate `FI6`'s `Spec6At`.
- Pure-Lean workspace observation, SAT model extraction (`vibesatFiInnerWork`,
  `vibesatFiExtractModel`, `vibesatFiExtractModelBA`, `vibesatFiObs`, `vibesatFiObsList`), and
  model re-checker (`vibesatFiRecheckModel`, `vibesatFiRecheckModelBA`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Vibesat.Src.Full

/-! ## 1. Thin 6-Argument Base-0 C0 Wrapper (`vibesat_solve_fi`) -/

local elab "fastinterp_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitModule := false)

fastinterp_c0! vibesatFi "
extern u64 vibesat_solve_bytes(u64 cnf_ptr, u64 cnf_len, u64 work_ptr,
                               u64 work_cap, u64 fuel);

u64 vibesat_solve_fi(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {
  if (len1 < 16ULL) { return 0ULL; }
  u64 w = (po + 63ULL) & (~63ULL);
  if (w - po > n) { return 0ULL; }
  u64 fuel = *(u64 *)p1;
  return vibesat_solve_bytes(p1 + 16ULL, len1 - 16ULL, w, n - (w - po), fuel);
}
"

/-! ## 2. Parametric Guest+Host Linking, Input Packing & Sizing -/

/-- Extern declaration for the 5-argument Vibesat solver entry (`vibesat_solve_bytes`). -/
@[expose] public def vibesatSolveBytesExtern : Extern :=
  ⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64]⟩

/-- Standalone 1-function wrapper module exposing `vibesat_solve_fi`. -/
@[expose] public def vibesatFiWrapMod : Module :=
  fiEntryWrapMod vibesat_solve_fi vibesatSolveBytesExtern

/-- Canonical closed topological Wasm guest module obtained via `topoSortFns`. -/
@[expose] public def vibesatTopoGuestMod (guestFns : List Fn) : Module :=
  { fns := topoSortFns guestFns, externs := [], exits := [] }

/-- Link `vibesat_solve_fi` parametrically on top of any Vibesat-compatible module `M`
(e.g. `linkGuestWithHost guestFns` or `vibesatLinkedMod topoMod`), keeping `M.fns` untouched as a
prefix. -/
@[expose] public def vibesatFiModOf (M : Module) : Module :=
  linkEntry M vibesat_solve_fi vibesatSolveBytesExtern

/-- Link an acyclic Wasm guest `guestFns` via `linkGuestWithHost` and wrap with
`vibesat_solve_fi` for `FastInterp`. -/
@[expose] public def vibesatFiLinkedModOf (guestFns : List Fn) : Module :=
  vibesatFiModOf (linkGuestWithHost guestFns)

/-- Closed FastInterp Vibesat module linking an already-topologically-sorted guest module
`topoMod` beneath `vibesatHostModule` via `Module.link` and wrapping with `vibesat_solve_fi`. -/
@[expose] public def vibesatFiClosedModOf (topoMod : Module) : Module :=
  vibesatFiModOf (topoMod.link vibesatHostModule)

/-- Canonical concrete FastInterp Vibesat module built from `vibesatAllModule`. -/
@[expose] public def vibesatFiAllMod : Module :=
  vibesatFiModOf vibesatAllModule

/-- Pack `(fuel, seed, cnf)` into the FastInterp primary input `ByteArray` (`hdr16 ++ cnf`). -/
@[expose] public def vibesatFiInput1 (fuel : UInt64) (cnf : ByteArray)
    (seed : UInt64 := 0) : ByteArray :=
  mkFiInput1 fuel seed cnf

/-- Pack `(fuel, seed, cnf)` into the FastInterp primary input byte list (`hdr16 ++ cnf`). -/
@[expose] public def vibesatFiInput1List (fuel : UInt64) (cnf : List UInt8)
    (seed : UInt64 := 0) : List UInt8 :=
  mkFiInput1List fuel seed cnf

/-- Minimum aligned workspace capacity (`1 MiB`) enabling in-place Wasm `XorGauss` carving in
`vibesat_solve_bytes`. -/
@[expose] public def vibesatFiMinWasmCarveWorkCap : Nat := 1048576

/-- Output buffer size guaranteeing `workCap` bytes after up to `63` bytes of 64-byte alignment
padding at `po`. -/
@[expose] public def vibesatFiOutlen (workCap : Nat := 0x200000) : Nat :=
  workCap + 64

/-- Default input-scaled `outlen` policy for Vibesat (`>= 2 MiB + 64`, guaranteeing `>= 1 MiB`
carved Wasm + host workspace, escalating up to `256 MiB`). -/
@[expose] public def vibesatFiOutlenPolicy : FiOutlenPolicy :=
  { mul := 16, add := 65536, minBytes := 0x200040, maxBytes := 0x10000000 }

/-! ## 3. Canonical Base-0 Contracts & Environments -/

/-- UNSAT + deterministic `UnitUnsatForced` postcondition for `vibesat_solve_fi`. -/
public abbrev VibesatFiPost : List UInt8 → BitVec 64 → BitVec 64 → BitVec 64 → Prop :=
  KissatFiPost

/-- Dual SAT+UNSAT + deterministic `UnitUnsatForced` postcondition for `vibesat_solve_fi`. -/
public abbrev VibesatFiDualPost : List UInt8 → BitVec 64 → BitVec 64 → BitVec 64 → Prop :=
  KissatFiDualPost

/-- Frame-polymorphic UNSAT contract for `vibesat_solve_fi` at base-0 `p1 = 0`. -/
public abbrev vibesatFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  kissatFiSpec

/-- Frame-polymorphic dual SAT+UNSAT contract for `vibesat_solve_fi` at base-0 `p1 = 0`. -/
public abbrev vibesatFiDualSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  kissatFiDualSpec

/-- Canonical `FI6`-ready base-0 relational postcondition (UNSAT + `UnitUnsatForced`). -/
public abbrev VibesatFiBase0Post :
    List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop :=
  KissatFiBase0Post

/-- Canonical `FI6`-ready base-0 relational postcondition with dual SAT+UNSAT soundness. -/
public abbrev VibesatFiBase0DualPost :
    List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop :=
  KissatFiBase0DualPost

/-- Linked verification environment for `vibesatFiModOf M` (UNSAT-only contract). -/
@[expose] public def vibesatFiUnsatEnvOf (M : Module) (Γ : Env) : Env :=
  linkEntryEnv M Γ vibesat_solve_fi vibesatSolveBytesExtern vibesatFiSpec

/-- Linked verification environment for `vibesatFiModOf M` (dual SAT+UNSAT contract). -/
@[expose] public def vibesatFiEnvOf (M : Module) (Γ : Env) : Env :=
  linkEntryEnv M Γ vibesat_solve_fi vibesatSolveBytesExtern vibesatFiDualSpec

/-! ## 4. Pure-Lean Workspace Observation, Model Extraction & Re-Check -/

/-- Canonical caller-visible observation `(rc, model)` of a Vibesat FastInterp run. -/
public abbrev VibesatFiObs := KissatFiObs

/-- Drop the `[0, 63]`-byte alignment gap from the returned `out` buffer. -/
public abbrev vibesatFiInnerWork := kissatFiInnerWork

/-- `ByteArray` counterpart of `vibesatFiInnerWork`. -/
public abbrev vibesatFiInnerWorkBA := kissatFiInnerWorkBA

/-- Extract the `2 * mv` SAT model bytes from the returned `out` byte list. -/
public abbrev vibesatFiExtractModel := kissatFiExtractModel

/-- Zero-copy `ByteArray` SAT model extractor for Vibesat FastInterp runs. -/
public abbrev vibesatFiExtractModelBA := kissatFiExtractModelBA

/-- Zero-copy `(rc, model)` observer from `(rc, out)`. -/
public abbrev vibesatFiObs := kissatFiObs

/-- Byte-list counterpart of `vibesatFiObs` for specification and Theorem B bridging. -/
public abbrev vibesatFiObsList := kissatFiObsList

/-- Linear-time pure-Lean SAT model re-checker on extracted `model` bytes against DIMACS `cnf`. -/
public abbrev vibesatFiRecheckModel := kissatFiRecheckModel

/-- `ByteArray` wrapper for `vibesatFiRecheckModel`. -/
public abbrev vibesatFiRecheckModelBA := kissatFiRecheckModelBA

end LeanQbe.T.Examples.FastInterp
