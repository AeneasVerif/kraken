/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.ShellExport
public import LeanQbe.T.Examples.BRep.Spec.Tier0

/-!
# Arch-Free `Spec.XFree` Contracts for Stage 2b Shell Export & Watertight Mesh Guard
  (`BRep/Spec/ShellExport.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `3` pure-GPR dual-arch
Stage-2b export guard functions in `BRep/Src/ShellExport.lean`:
* `brep_check_export_loops`: certifies `exportLoopValid` for every exported loop.
* `brep_check_mesh_watertight`: certifies `TriMeshWatertight` (0 naked edges, 0 deg tris).
* `brep_check_uv_tris_jacobian`: certifies `UvTrisJacobianAligned` via exact `orient2d_i128`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Read-Only Heap Predicates (`ExportLoopArrayAt`, `TriIdxArrayAt`, `UvTriArrayAt`) -/

@[expose] public def ExportLoopAt (p : BitVec 64) (lp : ExportLoopModel) (m : Mem 64) : Prop :=
  lp.surfKind < 2 ^ 32 ∧ lp.nSegs < 2 ^ 32 ∧ lp.isOuter < 2 ^ 32 ∧ lp.flags < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 lp.surfKind) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 lp.nSegs) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 lp.isOuter) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 lp.flags)

@[expose] public def ExportLoopArrayAt (base : BitVec 64) (loops : List ExportLoopModel)
    (m : Mem 64) : Prop :=
  loops.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < loops.length),
    ExportLoopAt (base + BitVec.ofNat 64 (16 * i)) (loops[i]'hi) m

@[expose] public def TriIdxAt (p : BitVec 64) (tr : TriIdxModel) (m : Mem 64) : Prop :=
  tr.v0 < 2 ^ 32 ∧ tr.v1 < 2 ^ 32 ∧ tr.v2 < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 tr.v0) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 tr.v1) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 tr.v2)

@[expose] public def TriIdxArrayAt (base : BitVec 64) (tris : List TriIdxModel)
    (m : Mem 64) : Prop :=
  tris.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < tris.length),
    TriIdxAt (base + BitVec.ofNat 64 (16 * i)) (tris[i]'hi) m

@[expose] public def TwinU32ArrayAt (base : BitVec 64) (twins : List Nat) (m : Mem 64) : Prop :=
  twins.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < twins.length),
    twins[i]'hi < 2 ^ 32 ∧
    loadVal m i32 (base + BitVec.ofNat 64 (4 * i)) = some (BitVec.ofNat 32 (twins[i]'hi))

@[expose] public def UvTriAt (p : BitVec 64) (ut : UvTriModel) (m : Mem 64) : Prop :=
  -(2 ^ 63 : Int) ≤ ut.u0 ∧ ut.u0 < 2 ^ 63 ∧
  -(2 ^ 63 : Int) ≤ ut.v0 ∧ ut.v0 < 2 ^ 63 ∧
  -(2 ^ 63 : Int) ≤ ut.u1 ∧ ut.u1 < 2 ^ 63 ∧
  -(2 ^ 63 : Int) ≤ ut.v1 ∧ ut.v1 < 2 ^ 63 ∧
  -(2 ^ 63 : Int) ≤ ut.u2 ∧ ut.u2 < 2 ^ 63 ∧
  -(2 ^ 63 : Int) ≤ ut.v2 ∧ ut.v2 < 2 ^ 63 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 ut.u0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 ut.v0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 ut.u1) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 ut.v1) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 ut.u2) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 ut.v2)

@[expose] public def UvTriArrayAt (base : BitVec 64) (uvTris : List UvTriModel)
    (m : Mem 64) : Prop :=
  uvTris.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < uvTris.length),
    UvTriAt (base + BitVec.ofNat 64 (48 * i)) (uvTris[i]'hi) m

/-! ## 2. Stage-2b Export Guard `Spec.XFree` Contracts -/

/-- 1. `brep_check_export_loops(loops, n_loops) -> {1, 6}` certifies non-empty `loops` and
`exportLoopValid` for all loops. -/
@[expose] public def brepCheckExportLoopsSpec : Spec [i64, i64] [i64] :=
  fun (loopsPtr, nBv, ()) m Q _ =>
    ∃ (loops : List ExportLoopModel),
      nBv = BitVec.ofNat 64 loops.length ∧
      ExportLoopArrayAt loopsPtr loops m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          0 < loops.length ∧
          ∀ (i : Nat) (hi : i < loops.length), exportLoopValid (loops[i]'hi)) →
        Q (rc, ()) m

/-- 2. `brep_check_mesh_watertight(tris, twins, n_tris, n_verts) -> {1, 6}` certifies
`TriMeshWatertight` (including unique directed half-edges / strict degree-2 manifold edges). -/
@[expose] public def brepCheckMeshWatertightSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (trisPtr, twinsPtr, nTrisBv, nVertsBv, ()) m Q _ =>
    ∃ (tris : List TriIdxModel) (twins : List Nat),
      nTrisBv = BitVec.ofNat 64 tris.length ∧
      twins.length = 3 * tris.length ∧
      TriIdxArrayAt trisPtr tris m ∧
      TwinU32ArrayAt twinsPtr twins m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → TriMeshWatertight nVertsBv.toNat tris twins) →
        Q (rc, ()) m

/-- 3. `brep_check_uv_tris_jacobian(uv_tris, n_tris, want_sign) -> {1, 6}` certifies
`UvTrisJacobianAligned` (with runtime `|coord| < 2^60` guard preventing signed overflow UB!). -/
@[expose] public def brepCheckUvTrisJacobianSpec : Spec [i64, i64, i64] [i64] :=
  fun (uvPtr, nBv, wantBv, ()) m Q _ =>
    ∃ (uvTris : List UvTriModel),
      nBv = BitVec.ofNat 64 uvTris.length ∧
      UvTriArrayAt uvPtr uvTris m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → UvTrisJacobianAligned wantBv.toInt uvTris) →
        Q (rc, ()) m

@[expose] public def brepShellExportSpecs : List SpecEntry :=
  [ { name := "brep_check_export_loops", as := [i64, i64], rs := [i64],
      spec := brepCheckExportLoopsSpec }
  , { name := "brep_check_mesh_watertight", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepCheckMeshWatertightSpec }
  , { name := "brep_check_uv_tris_jacobian", as := [i64, i64, i64], rs := [i64],
      spec := brepCheckUvTrisJacobianSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
