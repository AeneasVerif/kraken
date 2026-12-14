/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.ProfilesCert

/-!
# Arch-Free `Spec.XFree` Contracts for Phase-2 Profiles, Mirror & Edge-TNP Certificates
  (`BRep/Spec/ProfilesCert.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `9` pure-GPR dual-arch
functions in `BRep/Src/ProfilesCert.lean` (`4` basis helpers + `5` top-level certifiers):
* `brep_prof_basis3_bounded`: returns `1` iff `profBasis3Bounded b`, else `0`.
* `brep_prof_basis3_det`: returns exact signed 64-bit `profBasis3Det b` for bounded `b`.
* `brep_prof_basis3_householder_ok`: returns `1` iff `profBasis3HouseholderEq mc.normal
  mc.inBasis mc.rawBasis`, else `0`.
* `brep_prof_basis3_restore_ok`: returns `1` iff `profBasis3RestoredFrom raw out`, else `0`.
* `brep_prof_check_arc2d_exact`: returns `1` (`BREP_OK`) iff `Arc2DCertOk a`, else `6`.
* `brep_prof_check_revolve_bounds`: returns `1` iff `RevolveProfileOk pts sweepFlag`, else `6`.
* `brep_prof_check_mirror_det_flip`: returns `1` iff `MirrorFrameCertOk mc`, else `6`.
* `brep_toponame_edge_key_cmp`: returns exact `edgeKeyCmp a.key b.key` (`0`, `1`, or `2`).
* `brep_toponame_check_edge_lineage`: returns `1` iff `EdgeLineageOk entries feat`, else `6`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` cross-subsystem `Spec` imports, `0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Signed Range & Read-Only Heap Predicates -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def profInI64Range (v : Int) : Prop :=
  -2 ^ 63 ≤ v ∧ v < 2 ^ 63

/-- Exact read-only layout of one 64-byte `BrepArc2DCert` at `p`. -/
@[expose] public def Arc2DCertAt (p : BitVec 64) (a : Arc2DCertModel) (m : Mem 64) : Prop :=
  profInI64Range a.cx ∧ profInI64Range a.cy ∧
  profInI64Range a.sx ∧ profInI64Range a.sy ∧
  profInI64Range a.ex ∧ profInI64Range a.ey ∧
  profInI64Range a.ccw ∧ profInI64Range a.pad ∧
  loadVal m i64 p = some (BitVec.ofInt 64 a.cx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 a.cy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 a.sx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 a.sy) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 a.ex) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 a.ey) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 a.ccw) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 a.pad)

/-- Exact read-only layout of one 16-byte `BrepRevolveProfilePt` at `p`. -/
@[expose] public def RevolveProfilePtAt (p : BitVec 64) (pt : RevolveProfilePtModel)
    (m : Mem 64) : Prop :=
  profInI64Range pt.r ∧ profInI64Range pt.z ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.r) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.z)

/-- Contiguous read-only array of `BrepRevolveProfilePt` vertices (stride `16`). -/
@[expose] public def RevolveProfileArrayAt (base : BitVec 64)
    (pts : List RevolveProfilePtModel) (m : Mem 64) : Prop :=
  pts.length < 2 ^ 59 ∧
  ∀ (i : Nat) (hi : i < pts.length),
    RevolveProfilePtAt (base + BitVec.ofNat 64 (16 * i)) (pts[i]'hi) m

/-- Exact read-only layout of one 72-byte `BrepBasis3I64` (`i64 c[9]`) at `p`. -/
@[expose] public def ProfBasis3At (p : BitVec 64) (b : ProfBasis3) (m : Mem 64) : Prop :=
  ∀ (i : Nat), i < 9 →
    profInI64Range (profBasis3Coord b i) ∧
    loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) =
      some (BitVec.ofInt 64 (profBasis3Coord b i))

/-- Exact read-only layout of one 256-byte `BrepMirrorFrameCert` at `p`. -/
@[expose] public def MirrorFrameCertAt (p : BitVec 64) (mc : MirrorFrameCertModel)
    (m : Mem 64) : Prop :=
  profInI64Range mc.normal.x ∧ profInI64Range mc.normal.y ∧ profInI64Range mc.normal.z ∧
  profInI64Range mc.loopReversed ∧ profInI64Range mc.pad ∧
  loadVal m i64 p = some (BitVec.ofInt 64 mc.normal.x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 mc.normal.y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 mc.normal.z) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 mc.loopReversed) ∧
  ProfBasis3At (p + 32#64) mc.inBasis m ∧
  ProfBasis3At (p + 104#64) mc.rawBasis m ∧
  ProfBasis3At (p + 176#64) mc.outBasis m ∧
  loadVal m i64 (p + 248#64) = some (BitVec.ofInt 64 mc.pad)

/-- Exact read-only layout of one 32-byte `BrepEdgeLineageEntry` at `p`. -/
@[expose] public def EdgeLineageEntryAt (p : BitVec 64) (e : EdgeLineageEntryModel)
    (m : Mem 64) : Prop :=
  e.key.creatorFeature < 2 ^ 32 ∧
  e.key.faceA < 2 ^ 32 ∧
  e.key.faceB < 2 ^ 32 ∧
  e.key.edgeRank < 2 ^ 32 ∧
  e.key.orientBit < 2 ^ 32 ∧
  e.key.entityKind < 2 ^ 32 ∧
  e.edgeIdx < 2 ^ 32 ∧
  e.kept < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 e.key.creatorFeature) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 e.key.faceA) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 e.key.faceB) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 e.key.edgeRank) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 e.key.orientBit) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 e.key.entityKind) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 e.edgeIdx) ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 e.kept)

/-- Contiguous read-only array of `BrepEdgeLineageEntry` records (stride `32`). -/
@[expose] public def EdgeLineageArrayAt (base : BitVec 64)
    (entries : List EdgeLineageEntryModel) (m : Mem 64) : Prop :=
  entries.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < entries.length),
    EdgeLineageEntryAt (base + BitVec.ofNat 64 (32 * i)) (entries[i]'hi) m

/-! ## 2. Phase-2 `ProfilesCert` `Spec.XFree` Contracts -/

/-- Helper 1: `brep_prof_basis3_bounded(b) -> {0, 1}` certifies `profBasis3Bounded b`. -/
@[expose] public def brepProfBasis3BoundedSpec : Spec [i64] [i64] :=
  fun (bPtr, ()) m Q _ =>
    ∃ (b : ProfBasis3),
      ProfBasis3At bPtr b m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ profBasis3Bounded b) →
        Q (rc, ()) m

/-- Helper 2: `brep_prof_basis3_det(b) -> i64` computes exact `profBasis3Det b` for bounded `b`. -/
@[expose] public def brepProfBasis3DetSpec : Spec [i64] [i64] :=
  fun (bPtr, ()) m Q _ =>
    ∃ (b : ProfBasis3),
      ProfBasis3At bPtr b m ∧
      profBasis3Bounded b ∧
      Q (BitVec.ofInt 64 (profBasis3Det b), ()) m

/-- Helper 3: `brep_prof_basis3_householder_ok(m) -> {0, 1}` certifies exact cleared-denominator
Householder reflection across `mc.normal` on `(u, v, w)` for bounded `mc`. -/
@[expose] public def brepProfBasis3HouseholderOkSpec : Spec [i64] [i64] :=
  fun (mPtr, ()) m Q _ =>
    ∃ (mc : MirrorFrameCertModel),
      MirrorFrameCertAt mPtr mc m ∧
      profVec3Bounded mc.normal ∧
      profBasis3Bounded mc.inBasis ∧
      profBasis3Bounded mc.rawBasis ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ profBasis3HouseholderEq mc.normal mc.inBasis mc.rawBasis) →
        Q (rc, ()) m

/-- Helper 4: `brep_prof_basis3_restore_ok(raw, out) -> {0, 1}` certifies `out` is one of the 3
exact right-handed signed-permutation restorations of `raw`. -/
@[expose] public def brepProfBasis3RestoreOkSpec : Spec [i64, i64] [i64] :=
  fun (rawPtr, outPtr, ()) m Q _ =>
    ∃ (raw out : ProfBasis3),
      ProfBasis3At rawPtr raw m ∧
      ProfBasis3At outPtr out m ∧
      profBasis3Bounded raw ∧
      profBasis3Bounded out ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ profBasis3RestoredFrom raw out) →
        Q (rc, ()) m

/-- 1. `brep_prof_check_arc2d_exact(arc) -> {1, 6}` certifies `Arc2DCertOk a`. -/
@[expose] public def brepProfCheckArc2dExactSpec : Spec [i64] [i64] :=
  fun (arcPtr, ()) m Q _ =>
    ∃ (a : Arc2DCertModel),
      Arc2DCertAt arcPtr a m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Arc2DCertOk a) →
        Q (rc, ()) m

/-- 2. `brep_prof_check_revolve_bounds(pts, n_pts, sweep_flag) -> {1, 6}` certifies
`RevolveProfileOk pts sweepFlag`. -/
@[expose] public def brepProfCheckRevolveBoundsSpec : Spec [i64, i64, i64] [i64] :=
  fun (ptsPtr, nBv, sweepBv, ()) m Q _ =>
    ∃ (pts : List RevolveProfilePtModel) (sweepFlag : Int),
      nBv = BitVec.ofNat 64 pts.length ∧
      profInI64Range sweepFlag ∧
      sweepBv = BitVec.ofInt 64 sweepFlag ∧
      RevolveProfileArrayAt ptsPtr pts m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ RevolveProfileOk pts sweepFlag) →
        Q (rc, ()) m

/-- 3. `brep_prof_check_mirror_det_flip(m) -> {1, 6}` certifies `MirrorFrameCertOk mc`. -/
@[expose] public def brepProfCheckMirrorDetFlipSpec : Spec [i64] [i64] :=
  fun (mPtr, ()) m Q _ =>
    ∃ (mc : MirrorFrameCertModel),
      MirrorFrameCertAt mPtr mc m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ MirrorFrameCertOk mc) →
        Q (rc, ()) m

/-- 4. `brep_toponame_edge_key_cmp(a, b) -> {0, 1, 2}` computes exact `edgeKeyCmp a.key b.key`. -/
@[expose] public def brepTopoNameEdgeKeyCmpSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (a b : EdgeLineageEntryModel),
      EdgeLineageEntryAt aPtr a m ∧
      EdgeLineageEntryAt bPtr b m ∧
      Q (BitVec.ofNat 64 (edgeKeyCmp a.key b.key), ()) m

/-- 5. `brep_toponame_check_edge_lineage(edges, n_edges, expected_feature) -> {1, 6}` certifies
`EdgeLineageOk entries expectedFeatureBv.toNat`. -/
@[expose] public def brepTopoNameCheckEdgeLineageSpec : Spec [i64, i64, i64] [i64] :=
  fun (edgesPtr, nBv, featBv, ()) m Q _ =>
    ∃ (entries : List EdgeLineageEntryModel),
      nBv = BitVec.ofNat 64 entries.length ∧
      EdgeLineageArrayAt edgesPtr entries m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ EdgeLineageOk entries featBv.toNat) →
        Q (rc, ()) m

@[expose] public def brepProfilesCertSpecs : List SpecEntry :=
  [ { name := "brep_prof_basis3_bounded", as := [i64], rs := [i64],
      spec := brepProfBasis3BoundedSpec }
  , { name := "brep_prof_basis3_det", as := [i64], rs := [i64],
      spec := brepProfBasis3DetSpec }
  , { name := "brep_prof_basis3_householder_ok", as := [i64], rs := [i64],
      spec := brepProfBasis3HouseholderOkSpec }
  , { name := "brep_prof_basis3_restore_ok", as := [i64, i64], rs := [i64],
      spec := brepProfBasis3RestoreOkSpec }
  , { name := "brep_prof_check_arc2d_exact", as := [i64], rs := [i64],
      spec := brepProfCheckArc2dExactSpec }
  , { name := "brep_prof_check_revolve_bounds", as := [i64, i64, i64], rs := [i64],
      spec := brepProfCheckRevolveBoundsSpec }
  , { name := "brep_prof_check_mirror_det_flip", as := [i64], rs := [i64],
      spec := brepProfCheckMirrorDetFlipSpec }
  , { name := "brep_toponame_edge_key_cmp", as := [i64, i64], rs := [i64],
      spec := brepTopoNameEdgeKeyCmpSpec }
  , { name := "brep_toponame_check_edge_lineage", as := [i64, i64, i64], rs := [i64],
      spec := brepTopoNameCheckEdgeLineageSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
