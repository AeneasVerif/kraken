/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.MinkowskiCert

/-!
# Arch-Free `Spec.XFree` Contracts for Phase-2 Minkowski Offset, Tangency & Bounds Certificates
  (`BRep/Spec/MinkowskiCert.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `5` pure-GPR dual-arch
Phase-2 Minkowski certificate-checking functions in `BRep/Src/MinkowskiCert.lean`:
* `brep_mink_check_offset_plane`: returns `1` iff `OffsetPlaneCertOk c`, else `0`.
* `brep_mink_check_cyl_edge`: returns `1` iff `CylEdgeCertOk c`, else `0`.
* `brep_mink_check_sphere_corner`: returns `1` iff `SphereCornerCertOk c`, else `0`.
* `brep_check_minkowski_offset`: returns `1` iff `MinkOffsetArrayOk certs`, else `0`.
* `brep_mink_check_bounds_monotone`: returns `1` iff `MinkBoundsCertOk b`, else `0`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` cross-subsystem `Spec` imports, `0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Signed Range & Read-Only Heap Predicates -/

/-- Exact signed 32-bit two's-complement representability (`[-2^31, 2^31 - 1]`). -/
@[expose] public def inI32Range (v : Int) : Prop :=
  -2 ^ 31 ≤ v ∧ v < 2 ^ 31

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def inI64Range (v : Int) : Prop :=
  -2 ^ 63 ≤ v ∧ v < 2 ^ 63

/-- Exact read-only layout of a 3D `i64` vector (`24` bytes) at `p`. -/
@[expose] public def Vec3I64At (p : BitVec 64) (v : Vec3Z) (m : Mem 64) : Prop :=
  inI64Range v.x ∧ inI64Range v.y ∧ inI64Range v.z ∧
  loadVal m i64 p = some (BitVec.ofInt 64 v.x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 v.z)

/-- Exact read-only layout of one 128-byte `BrepMinkOffsetCert` at `p`. -/
@[expose] public def MinkOffsetCertAt (p : BitVec 64) (c : MinkOffsetCertModel)
    (m : Mem 64) : Prop :=
  c.kind < 2 ^ 32 ∧
  c.flags < 2 ^ 32 ∧
  inI32Range c.rNum ∧ inI32Range c.rDen ∧
  inI64Range c.d0 ∧ inI64Range c.d1 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 c.kind) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 c.flags) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofInt 32 c.rNum) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofInt 32 c.rDen) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 c.d0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 c.d1) ∧
  Vec3I64At (p + 32#64) c.n m ∧
  Vec3I64At (p + 56#64) c.a m ∧
  Vec3I64At (p + 80#64) c.d m ∧
  Vec3I64At (p + 104#64) c.p m

/-- Contiguous read-only array of `BrepMinkOffsetCert` records (stride `128`). -/
@[expose] public def MinkOffsetCertArrayAt (base : BitVec 64)
    (certs : List MinkOffsetCertModel) (m : Mem 64) : Prop :=
  certs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < certs.length),
    MinkOffsetCertAt (base + BitVec.ofNat 64 (128 * i)) (certs[i]'hi) m

/-- Exact read-only layout of one 112-byte `BrepMinkBoundsCert` at `p`. -/
@[expose] public def MinkBoundsCertAt (p : BitVec 64) (b : MinkBoundsCertModel)
    (m : Mem 64) : Prop :=
  inI64Range b.r ∧
  b.op < 2 ^ 64 ∧
  Vec3I64At p b.loA m ∧
  Vec3I64At (p + 24#64) b.hiA m ∧
  Vec3I64At (p + 48#64) b.loB m ∧
  Vec3I64At (p + 72#64) b.hiB m ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 b.r) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 b.op)

/-! ## 2. Phase-2 Minkowski Certificate `Spec.XFree` Contracts -/

/-- 1. `brep_mink_check_offset_plane(c) -> {0, 1}` certifies `OffsetPlaneCertOk c`. -/
@[expose] public def brepMinkCheckOffsetPlaneSpec : Spec [i64] [i64] :=
  fun (cPtr, ()) m Q _ =>
    ∃ (c : MinkOffsetCertModel),
      MinkOffsetCertAt cPtr c m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ OffsetPlaneCertOk c) →
        Q (rc, ()) m

/-- 2. `brep_mink_check_cyl_edge(c) -> {0, 1}` certifies `CylEdgeCertOk c`. -/
@[expose] public def brepMinkCheckCylEdgeSpec : Spec [i64] [i64] :=
  fun (cPtr, ()) m Q _ =>
    ∃ (c : MinkOffsetCertModel),
      MinkOffsetCertAt cPtr c m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ CylEdgeCertOk c) →
        Q (rc, ()) m

/-- 3. `brep_mink_check_sphere_corner(c) -> {0, 1}` certifies `SphereCornerCertOk c`. -/
@[expose] public def brepMinkCheckSphereCornerSpec : Spec [i64] [i64] :=
  fun (cPtr, ()) m Q _ =>
    ∃ (c : MinkOffsetCertModel),
      MinkOffsetCertAt cPtr c m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ SphereCornerCertOk c) →
        Q (rc, ()) m

/-- 4. `brep_check_minkowski_offset(certs, n_certs) -> {0, 1}` certifies
`MinkOffsetArrayOk certs`. -/
@[expose] public def brepCheckMinkowskiOffsetSpec : Spec [i64, i64] [i64] :=
  fun (certsPtr, nBv, ()) m Q _ =>
    ∃ (certs : List MinkOffsetCertModel),
      nBv = BitVec.ofNat 64 certs.length ∧
      MinkOffsetCertArrayAt certsPtr certs m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ MinkOffsetArrayOk certs) →
        Q (rc, ()) m

/-- 5. `brep_mink_check_bounds_monotone(b) -> {0, 1}` certifies `MinkBoundsCertOk b`. -/
@[expose] public def brepMinkCheckBoundsMonotoneSpec : Spec [i64] [i64] :=
  fun (bPtr, ()) m Q _ =>
    ∃ (b : MinkBoundsCertModel),
      MinkBoundsCertAt bPtr b m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ MinkBoundsCertOk b) →
        Q (rc, ()) m

@[expose] public def brepMinkowskiCertSpecs : List SpecEntry :=
  [ { name := "brep_mink_check_offset_plane", as := [i64], rs := [i64],
      spec := brepMinkCheckOffsetPlaneSpec }
  , { name := "brep_mink_check_cyl_edge", as := [i64], rs := [i64],
      spec := brepMinkCheckCylEdgeSpec }
  , { name := "brep_mink_check_sphere_corner", as := [i64], rs := [i64],
      spec := brepMinkCheckSphereCornerSpec }
  , { name := "brep_check_minkowski_offset", as := [i64, i64], rs := [i64],
      spec := brepCheckMinkowskiOffsetSpec }
  , { name := "brep_mink_check_bounds_monotone", as := [i64], rs := [i64],
      spec := brepMinkCheckBoundsMonotoneSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
