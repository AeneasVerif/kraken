/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.NurbsSsi

/-!
# Arch-Free Total-Correctness Separation-Logic Contracts (`BRep/Spec/NurbsSsi.lean`)

Exit-insensitive (`0` exits) total-correctness separation-logic contracts for all `37` pure-GPR
dual-arch (`Amd64` + `Arm64`) functions in `BRep/Src/NurbsSsi.lean`:
* Every exported function proves a **two-way total-correctness biconditional**
  (`rc = 1#64 ↔ ValidInput`) with explicit frame `R`, certifying BOTH fail-closed soundness
  (`rc = 0#64` on null/invalid input, leaving slots intact) AND total completeness (every valid
  bounded input provably returns `1#64` and writes the exact mathematical output model!).

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-`Spec` imports,
`0` blanket `public section`, `<= 12` conjuncts per `pre`/`post`, all public decls prefixed
`nurbsSsi*` / `NurbsSsi*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. LP64 ABI-Locked Memory Predicates (Exact `brep_nurbs_ssi_types.h` Layout) -/

/-- Exact signed 64-bit representability predicate. -/
@[expose] public def NurbsSsiInI64 (v : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ v ∧ v < (2 ^ 63 : Int)

/-- Contiguous writable `n`-word 64-bit slot array at `p`. -/
@[expose] public def NurbsSsiWord64Slots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ w : BitVec 64, cell64 p w m) ⋆ NurbsSsiWord64Slots (p + 8#64) n

/-- Contiguous array of `n` fixed-stride slots starting at `p`. -/
@[expose] public def NurbsSsiSlotArray (stride : Nat) (slot : BitVec 64 → Mem 64 → Prop)
    (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => slot p ⋆ NurbsSsiSlotArray stride slot (p + BitVec.ofNat 64 stride) n

/-- Read-only 32-byte `BrepNurbsCtrlPt` at `p`. -/
@[expose] public def NurbsSsiCtrlPtRoAt (p : BitVec 64) (pt : NurbsSsiCtrlPtModel)
    (m : Mem 64) : Prop :=
  NurbsSsiInI64 pt.wx ∧ NurbsSsiInI64 pt.wy ∧ NurbsSsiInI64 pt.wz ∧ NurbsSsiInI64 pt.w ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.wx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.wy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pt.wz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 pt.w)

/-- Owned 32-byte `BrepNurbsCtrlPt` at `p`. -/
@[expose] public def NurbsSsiCtrlPtAt (p : BitVec 64) (pt : NurbsSsiCtrlPtModel) :
    Mem 64 → Prop :=
  fun m =>
    NurbsSsiInI64 pt.wx ∧ NurbsSsiInI64 pt.wy ∧ NurbsSsiInI64 pt.wz ∧ NurbsSsiInI64 pt.w ∧
    (cell64 p (BitVec.ofInt 64 pt.wx) ⋆
     cell64 (p + 8#64) (BitVec.ofInt 64 pt.wy) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 pt.wz) ⋆
     cell64 (p + 24#64) (BitVec.ofInt 64 pt.w)) m

/-- Writable 32-byte `BrepNurbsCtrlPt` slot at `p`. -/
@[expose] public def NurbsSsiCtrlPtSlot (p : BitVec 64) : Mem 64 → Prop :=
  NurbsSsiWord64Slots p 4

/-- Owned 64-byte `BrepNurbsBox3` at `p`. -/
@[expose] public def NurbsSsiBox3At (p : BitVec 64) (b : NurbsSsiBox3Model) : Mem 64 → Prop :=
  fun m =>
    NurbsSsiInI64 b.xmin ∧ NurbsSsiInI64 b.xmax ∧
    NurbsSsiInI64 b.ymin ∧ NurbsSsiInI64 b.ymax ∧
    NurbsSsiInI64 b.zmin ∧ NurbsSsiInI64 b.zmax ∧ NurbsSsiInI64 b.scaleDen ∧
    (cell64 p (BitVec.ofInt 64 b.xmin) ⋆
     cell64 (p + 8#64) (BitVec.ofInt 64 b.xmax) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 b.ymin) ⋆
     cell64 (p + 24#64) (BitVec.ofInt 64 b.ymax) ⋆
     cell64 (p + 32#64) (BitVec.ofInt 64 b.zmin) ⋆
     cell64 (p + 40#64) (BitVec.ofInt 64 b.zmax) ⋆
     cell64 (p + 48#64) (BitVec.ofInt 64 b.scaleDen) ⋆
     cell64 (p + 56#64) 0#64) m

/-- Writable 64-byte `BrepNurbsBox3` slot at `p`. -/
@[expose] public def NurbsSsiBox3Slot (p : BitVec 64) : Mem 64 → Prop :=
  NurbsSsiWord64Slots p 8

/-- Owned 64-byte `BrepNurbsEvalOut` at `p`. -/
@[expose] public def NurbsSsiEvalOutAt (p : BitVec 64) (o : NurbsSsiEvalOutModel) :
    Mem 64 → Prop :=
  fun m =>
    NurbsSsiInI64 o.x ∧ NurbsSsiInI64 o.y ∧ NurbsSsiInI64 o.z ∧ NurbsSsiInI64 o.w ∧
    NurbsSsiInI64 o.dx ∧ NurbsSsiInI64 o.dy ∧ NurbsSsiInI64 o.dz ∧
    (cell64 p (BitVec.ofInt 64 o.x) ⋆
     cell64 (p + 8#64) (BitVec.ofInt 64 o.y) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 o.z) ⋆
     cell64 (p + 24#64) (BitVec.ofInt 64 o.w) ⋆
     cell64 (p + 32#64) (BitVec.ofInt 64 o.dx) ⋆
     cell64 (p + 40#64) (BitVec.ofInt 64 o.dy) ⋆
     cell64 (p + 48#64) (BitVec.ofInt 64 o.dz) ⋆
     cell64 (p + 56#64) 0#64) m

/-- Writable 64-byte `BrepNurbsEvalOut` slot at `p`. -/
@[expose] public def NurbsSsiEvalOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  NurbsSsiWord64Slots p 8

/-- Read-only 704-byte `BrepNurbsCurve` at `p`. -/
@[expose] public def NurbsSsiCurveRoAt (p : BitVec 64) (c : NurbsSsiCurveModel)
    (m : Mem 64) : Prop :=
  c.deg < 2 ^ 64 ∧ c.nCtrl < 2 ^ 64 ∧ NurbsSsiInI64 c.knotScale ∧
  c.ctrl.length = 16 ∧ c.knots.length = 20 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 c.deg) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 c.nCtrl) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 c.knotScale) ∧
  (∀ i, i < 16 → NurbsSsiCtrlPtRoAt (p + BitVec.ofNat 64 (32 + 32 * i))
    (nurbsSsiCtrlAt c.ctrl i) m) ∧
  (∀ j, j < 20 → NurbsSsiInI64 (nurbsSsiKnotAt c.knots j) ∧
    loadVal m i64 (p + BitVec.ofNat 64 (544 + 8 * j)) =
      some (BitVec.ofInt 64 (nurbsSsiKnotAt c.knots j)))

/-- Recursive owned active-prefix `ctrl` slots `[idx .. idx + rem)` inside a curve/patch. -/
@[expose] public def NurbsSsiCtrlRangeAt (base : BitVec 64) (pts : List NurbsSsiCtrlPtModel)
    (active : Nat → Bool) : Nat → Nat → Mem 64 → Prop
  | _, 0 => emp
  | idx, rem + 1 =>
    (fun m =>
      if active idx then NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (32 * idx))
        (nurbsSsiCtrlAt pts idx) m
      else NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * idx)) m) ⋆
    NurbsSsiCtrlRangeAt base pts active (idx + 1) rem

/-- Recursive owned active-prefix `knots` slots `[idx .. idx + rem)` inside a curve. -/
@[expose] public def NurbsSsiKnotRangeAt (base : BitVec 64) (ks : List Int)
    (active : Nat → Bool) : Nat → Nat → Mem 64 → Prop
  | _, 0 => emp
  | idx, rem + 1 =>
    (fun m =>
      if active idx then
        NurbsSsiInI64 (nurbsSsiKnotAt ks idx) ∧
        cell64 (base + BitVec.ofNat 64 (8 * idx)) (BitVec.ofInt 64 (nurbsSsiKnotAt ks idx)) m
      else (∃ w : BitVec 64, cell64 (base + BitVec.ofNat 64 (8 * idx)) w m)) ⋆
    NurbsSsiKnotRangeAt base ks active (idx + 1) rem

/-- Writable 704-byte `BrepNurbsCurve` slot at `p`
(`4` header + `16` ctrl + `20` knots = 88 words). -/
@[expose] public def NurbsSsiCurveSlot (p : BitVec 64) : Mem 64 → Prop :=
  NurbsSsiWord64Slots p 4 ⋆
  NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot (p + 32#64) 16 ⋆
  NurbsSsiWord64Slots (p + 544#64) 20

/-- Owned 704-byte `BrepNurbsCurve` written by Export 2
(`ctrl[0..nCtrl-1]` & `knots[0..nCtrl+deg]`). -/
@[expose] public def NurbsSsiCurveWrittenAt (p : BitVec 64) (c : NurbsSsiCurveModel) :
    Mem 64 → Prop :=
  fun m =>
    c.deg < 2 ^ 64 ∧ c.nCtrl < 2 ^ 64 ∧ NurbsSsiInI64 c.knotScale ∧
    (cell64 p (BitVec.ofNat 64 c.deg) ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 c.nCtrl) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 c.knotScale) ⋆
     cell64 (p + 24#64) 0#64 ⋆
     NurbsSsiCtrlRangeAt (p + 32#64) c.ctrl (fun i => decide (i < c.nCtrl)) 0 16 ⋆
     NurbsSsiKnotRangeAt (p + 544#64) c.knots (fun j => decide (j < c.nCtrl + c.deg + 1)) 0 20) m

/-- Read-only 528-byte `BrepNurbsPatch` at `p`. -/
@[expose] public def NurbsSsiPatchRoAt (p : BitVec 64) (pm : NurbsSsiPatchModel)
    (m : Mem 64) : Prop :=
  pm.degU < 2 ^ 64 ∧ pm.degV < 2 ^ 64 ∧ pm.ctrl.length = 16 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 pm.degU) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 pm.degV) ∧
  (∀ idx, idx < 16 → NurbsSsiCtrlPtRoAt (p + BitVec.ofNat 64 (16 + 32 * idx))
    (nurbsSsiCtrlAt pm.ctrl idx) m)

/-- Read-only active-only `BrepNurbsPatch` at `p` (sufficient for all active grid evaluations). -/
@[expose] public def NurbsSsiPatchActiveRoAt (p : BitVec 64) (pm : NurbsSsiPatchModel)
    (m : Mem 64) : Prop :=
  pm.degU < 2 ^ 64 ∧ pm.degV < 2 ^ 64 ∧ pm.ctrl.length = 16 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 pm.degU) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 pm.degV) ∧
  (∀ i j, i ≤ pm.degU → j ≤ pm.degV →
    NurbsSsiCtrlPtRoAt (p + BitVec.ofNat 64 (16 + 32 * (i * 4 + j)))
      (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) m)

/-- Writable 528-byte `BrepNurbsPatch` slot at `p` (`2` header + `16` ctrl = 66 words). -/
@[expose] public def NurbsSsiPatchSlot (p : BitVec 64) : Mem 64 → Prop :=
  NurbsSsiWord64Slots p 2 ⋆ NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot (p + 16#64) 16

/-- Owned 528-byte `BrepNurbsPatch` written on active grid `(i ≤ degU ∧ j ≤ degV)`. -/
@[expose] public def NurbsSsiPatchWrittenAt (p : BitVec 64) (pm : NurbsSsiPatchModel) :
    Mem 64 → Prop :=
  fun m =>
    pm.degU < 2 ^ 64 ∧ pm.degV < 2 ^ 64 ∧
    (cell64 p (BitVec.ofNat 64 pm.degU) ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 pm.degV) ⋆
     NurbsSsiCtrlRangeAt (p + 16#64) pm.ctrl
       (fun idx => decide (idx / 4 ≤ pm.degU ∧ idx % 4 ≤ pm.degV)) 0 16) m

/-- Read-only 128-byte `BrepVkabSurf` at `p` (exact ABI match with `brep_vkab_types.h`). -/
@[expose] public def NurbsSsiSurfRoAt (p : BitVec 64) (s : VkabSurfModel) (m : Mem 64) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind < 2 ^ 32 ∧ s.frameScale < 2 ^ 64 ∧
  NurbsSsiInI64 s.cx ∧ NurbsSsiInI64 s.cy ∧ NurbsSsiInI64 s.cz ∧
  NurbsSsiInI64 s.ux ∧ NurbsSsiInI64 s.uy ∧ NurbsSsiInI64 s.uz ∧
  NurbsSsiInI64 s.vx ∧ NurbsSsiInI64 s.vy ∧ NurbsSsiInI64 s.vz ∧
  NurbsSsiInI64 s.wx ∧ NurbsSsiInI64 s.wy ∧ NurbsSsiInI64 s.wz ∧
  NurbsSsiInI64 s.r1 ∧ NurbsSsiInI64 s.r2 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 s.surfId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 s.kind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 s.frameScale) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.cx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.cy) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.cz) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.ux) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.uy) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 s.uz) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 s.vx) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 s.vy) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 s.vz) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 s.wx) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 s.wy) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 s.wz) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 s.r1) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 s.r2)

/-- Read-only 2D profile control-point array `prof[0..degV]` at `p`. -/
@[expose] public def NurbsSsiProfileRoAt (p : BitVec 64) (prof : List NurbsSsiCtrlPtModel)
    (degV : Nat) (m : Mem 64) : Prop :=
  degV + 1 ≤ prof.length ∧
  ∀ j, j ≤ degV → NurbsSsiCtrlPtRoAt (p + BitVec.ofNat 64 (32 * j)) (nurbsSsiCtrlAt prof j) m

/-- Owned 16-byte `BrepNurbsPairOut` at `p`. -/
@[expose] public def NurbsSsiPairOutAt (p : BitVec 64) (o : NurbsSsiPairOutModel) :
    Mem 64 → Prop :=
  fun m =>
    o.status < 2 ^ 64 ∧ o.axis < 2 ^ 64 ∧
    (cell64 p (BitVec.ofNat 64 o.status) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 o.axis)) m

/-- Writable 16-byte `BrepNurbsPairOut` slot at `p`. -/
@[expose] public def NurbsSsiPairOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  NurbsSsiWord64Slots p 2

/-- Read-only 64-byte `BrepNurbsRay` at `p`. -/
@[expose] public def NurbsSsiRayRoAt (p : BitVec 64) (r : NurbsSsiRayModel) (m : Mem 64) : Prop :=
  NurbsSsiInI64 r.ox ∧ NurbsSsiInI64 r.oy ∧ NurbsSsiInI64 r.oz ∧
  NurbsSsiInI64 r.dx ∧ NurbsSsiInI64 r.dy ∧ NurbsSsiInI64 r.dz ∧ NurbsSsiInI64 r.scaleDen ∧
  loadVal m i64 p = some (BitVec.ofInt 64 r.ox) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 r.oy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 r.oz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 r.dx) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 r.dy) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 r.dz) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 r.scaleDen)

/-- Read-only 64-byte `BrepNurbsRayBox` at `p`. -/
@[expose] public def NurbsSsiRayBoxRoAt (p : BitVec 64) (b : NurbsSsiRayBoxModel)
    (m : Mem 64) : Prop :=
  NurbsSsiInI64 b.uLo ∧ NurbsSsiInI64 b.uHi ∧
  NurbsSsiInI64 b.vLo ∧ NurbsSsiInI64 b.vHi ∧
  NurbsSsiInI64 b.tLo ∧ NurbsSsiInI64 b.tHi ∧ NurbsSsiInI64 b.boxDen ∧
  loadVal m i64 p = some (BitVec.ofInt 64 b.uLo) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 b.uHi) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 b.vLo) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 b.vHi) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 b.tLo) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 b.tHi) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 b.boxDen)

/-- Read-only 80-byte `BrepNurbsKrawczykHint` at `p`. -/
@[expose] public def NurbsSsiHintRoAt (p : BitVec 64) (h : NurbsSsiHintModel)
    (m : Mem 64) : Prop :=
  h.y.length = 9 ∧ NurbsSsiInI64 h.yDen ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 h.yDen) ∧
  ∀ k, k < 9 → NurbsSsiInI64 (nurbsSsiHintAt h k) ∧
    loadVal m i64 (p + BitVec.ofNat 64 (8 * k)) = some (BitVec.ofInt 64 (nurbsSsiHintAt h k))

/-- Owned 32-byte `BrepNurbsRayOut` at `p`. -/
@[expose] public def NurbsSsiRayOutAt (p : BitVec 64) (o : NurbsSsiRayOutModel) :
    Mem 64 → Prop :=
  fun m =>
    o.status < 2 ^ 64 ∧ NurbsSsiInI64 o.normNum ∧
    NurbsSsiInI64 o.normDen ∧ NurbsSsiInI64 o.detY ∧
    (cell64 p (BitVec.ofNat 64 o.status) ⋆
     cell64 (p + 8#64) (BitVec.ofInt 64 o.normNum) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 o.normDen) ⋆
     cell64 (p + 24#64) (BitVec.ofInt 64 o.detY)) m

/-- Writable 32-byte `BrepNurbsRayOut` slot at `p`. -/
@[expose] public def NurbsSsiRayOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  NurbsSsiWord64Slots p 4

/-! ## 2. Total-Correctness `Spec`s for All `37` Functions -/

/-- 1. `brep_nurbs_floor_div`: exact mathematical `floor(v / d)`
for `|v| ≤ 2^61`, `1 ≤ d < 2^62`. -/
@[expose] public def nurbsSsiFloorDivSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (v : Int) (d : Nat),
      nurbsSsiInSym v (2 ^ 61) ∧ 1 ≤ d ∧ d < 2 ^ 62 ∧
      args.1 = BitVec.ofInt 64 v ∧ args.2.1 = BitVec.ofNat 64 d ∧
      Q (BitVec.ofInt 64 (nurbsSsiFloorDiv v d), ()) m

/-- 2. `brep_nurbs_ceil_div`: exact mathematical `ceil(v / d)` for `|v| ≤ 2^61`, `1 ≤ d < 2^62`. -/
@[expose] public def nurbsSsiCeilDivSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (v : Int) (d : Nat),
      nurbsSsiInSym v (2 ^ 61) ∧ 1 ≤ d ∧ d < 2 ^ 62 ∧
      args.1 = BitVec.ofInt 64 v ∧ args.2.1 = BitVec.ofNat 64 d ∧
      Q (BitVec.ofInt 64 (nurbsSsiCeilDiv v d), ()) m

/-- 3. `brep_nurbs_iv_mul`: exact interval product endpoint when all 4 products fit in `i64`. -/
@[expose] public def nurbsSsiIvMulSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (aLo aHi bLo bHi : Int) (isMax : Bool),
      NurbsSsiInI64 aLo ∧ NurbsSsiInI64 aHi ∧ NurbsSsiInI64 bLo ∧ NurbsSsiInI64 bHi ∧
      NurbsSsiInI64 (aLo * bLo) ∧ NurbsSsiInI64 (aLo * bHi) ∧
      NurbsSsiInI64 (aHi * bLo) ∧ NurbsSsiInI64 (aHi * bHi) ∧
      args.1 = BitVec.ofInt 64 aLo ∧ args.2.1 = BitVec.ofInt 64 aHi ∧
      args.2.2.1 = BitVec.ofInt 64 bLo ∧ args.2.2.2.1 = BitVec.ofInt 64 bHi ∧
      args.2.2.2.2.1 = (if isMax then 1#64 else 0#64) ∧
      Q (BitVec.ofInt 64 (nurbsSsiIvMul aLo aHi bLo bHi isMax), ()) m

/-- 4. `brep_nurbs_min_sq`: exact `min_{x ∈ [lo, hi]} x²` for `|lo|, |hi| ≤ 2^30`. -/
@[expose] public def nurbsSsiMinSqSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ lo hi : Int,
      nurbsSsiInSym lo (2 ^ 30) ∧ nurbsSsiInSym hi (2 ^ 30) ∧
      args.1 = BitVec.ofInt 64 lo ∧ args.2.1 = BitVec.ofInt 64 hi ∧
      Q (BitVec.ofInt 64 (nurbsSsiMinSq lo hi), ()) m

/-- 5. `brep_nurbs_max_sq`: exact `max_{x ∈ [lo, hi]} x²` for `|lo|, |hi| ≤ 2^30`. -/
@[expose] public def nurbsSsiMaxSqSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ lo hi : Int,
      nurbsSsiInSym lo (2 ^ 30) ∧ nurbsSsiInSym hi (2 ^ 30) ∧
      args.1 = BitVec.ofInt 64 lo ∧ args.2.1 = BitVec.ofInt 64 hi ∧
      Q (BitVec.ofInt 64 (nurbsSsiMaxSq lo hi), ()) m

/-- 6. `brep_nurbs_check_curve`: two-way validator returning `1#64 ↔ NurbsSsiCurveValid`. -/
@[expose] public def nurbsSsiCheckCurveSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let cPtr := args.1; let maxCtrlBv := args.2.1
    let cBndBv := args.2.2.1; let wBndBv := args.2.2.2.1
    (cPtr = 0#64 ∧ Q (0#64, ()) m) ∨
    (∃ (c : NurbsSsiCurveModel) (maxCtrl : Nat) (cBnd wBnd : Nat),
      cPtr ≠ 0#64 ∧ maxCtrl ≤ 16 ∧ cBnd < 2 ^ 60 ∧ wBnd < 2 ^ 60 ∧
      maxCtrlBv = BitVec.ofNat 64 maxCtrl ∧
      cBndBv = BitVec.ofNat 64 cBnd ∧ wBndBv = BitVec.ofNat 64 wBnd ∧
      NurbsSsiCurveRoAt cPtr c m ∧
      ∀ rc, (rc = 1#64 ↔ NurbsSsiCurveValid c maxCtrl cBnd wBnd) →
            (rc = 0#64 ∨ rc = 1#64) → Q (rc, ()) m)

/-- 7. `brep_nurbs_check_patch`: two-way validator returning `1#64 ↔ NurbsSsiPatchValid`. -/
@[expose] public def nurbsSsiCheckPatchSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let pPtr := args.1; let cBndBv := args.2.1; let wBndBv := args.2.2.1
    (pPtr = 0#64 ∧ Q (0#64, ()) m) ∨
    (∃ (pm : NurbsSsiPatchModel) (cBnd wBnd : Nat),
      pPtr ≠ 0#64 ∧ cBnd < 2 ^ 60 ∧ wBnd < 2 ^ 60 ∧
      cBndBv = BitVec.ofNat 64 cBnd ∧ wBndBv = BitVec.ofNat 64 wBnd ∧
      NurbsSsiPatchRoAt pPtr pm m ∧
      ∀ rc, (rc = 1#64 ↔ NurbsSsiPatchValid pm cBnd wBnd) →
            (rc = 0#64 ∨ rc = 1#64) → Q (rc, ()) m)

/-- 8. `brep_nurbs_check_frame`: two-way validator returning `1#64 ↔ NurbsSsiFrameValid`. -/
@[expose] public def nurbsSsiCheckFrameSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let fPtr := args.1; let scMaxBv := args.2.1; let cBndBv := args.2.2.1
    (fPtr = 0#64 ∧ Q (0#64, ()) m) ∨
    (∃ (s : VkabSurfModel) (scMax cBnd : Nat),
      fPtr ≠ 0#64 ∧ scMax ≤ 1024 ∧ cBnd < 2 ^ 30 ∧
      scMaxBv = BitVec.ofNat 64 scMax ∧ cBndBv = BitVec.ofNat 64 cBnd ∧
      NurbsSsiSurfRoAt fPtr s m ∧
      ∀ rc, (rc = 1#64 ↔ NurbsSsiFrameValid s scMax cBnd) →
            (rc = 0#64 ∨ rc = 1#64) → Q (rc, ()) m)

/-- 9. `brep_nurbs_find_span`: exact active knot span `k = nurbsSsiFindSpan c tNum tDen`. -/
@[expose] public def nurbsSsiFindSpanSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (c : NurbsSsiCurveModel) (maxCtrl : Nat) (cBnd wBnd tNum tDen : Int),
      NurbsSsiCurveValid c maxCtrl cBnd wBnd ∧ maxCtrl ≤ 16 ∧
      1 ≤ tDen ∧ tDen ≤ 10 ∧ 0 ≤ tNum ∧ tNum ≤ tDen ∧
      args.2.1 = BitVec.ofInt 64 tNum ∧ args.2.2.1 = BitVec.ofInt 64 tDen ∧
      NurbsSsiCurveRoAt args.1 c m ∧
      Q (BitVec.ofNat 64 (nurbsSsiFindSpan c tNum tDen), ()) m

/-- 10. `brep_nurbs_eval_deg1`: exact degree-1 de Boor evaluator. -/
@[expose] public def nurbsSsiEvalDeg1Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let cPtr := args.1; let kBv := args.2.1; let tNumBv := args.2.2.1
    let tDenBv := args.2.2.2.1; let outPtr := args.2.2.2.2.1
    ∃ (c : NurbsSsiCurveModel) (k : Nat) (tNum tDen : Int) (R : Mem 64 → Prop),
      NurbsSsiCurveValid c 16 65536 2048 ∧ c.deg = 1 ∧
      1 ≤ k ∧ k < c.nCtrl ∧ 1 ≤ tDen ∧ tDen ≤ 10 ∧ 0 ≤ tNum ∧ tNum ≤ tDen ∧
      kBv = BitVec.ofNat 64 k ∧ tNumBv = BitVec.ofInt 64 tNum ∧ tDenBv = BitVec.ofInt 64 tDen ∧
      (NurbsSsiEvalOutSlot outPtr ⋆ R) m ∧ (∀ mR, R mR → NurbsSsiCurveRoAt cPtr c mR) ∧
      ∀ m', (NurbsSsiEvalOutAt outPtr (nurbsSsiEvalDeg1 c k tNum tDen) ⋆ R) m' → Q (1#64, ()) m'

/-- 11. `brep_nurbs_eval_deg2`: exact degree-2 de Boor evaluator. -/
@[expose] public def nurbsSsiEvalDeg2Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let cPtr := args.1; let kBv := args.2.1; let tNumBv := args.2.2.1
    let tDenBv := args.2.2.2.1; let outPtr := args.2.2.2.2.1
    ∃ (c : NurbsSsiCurveModel) (k : Nat) (tNum tDen : Int) (R : Mem 64 → Prop),
      NurbsSsiCurveValid c 16 65536 2048 ∧ c.deg = 2 ∧
      2 ≤ k ∧ k < c.nCtrl ∧ 1 ≤ tDen ∧ tDen ≤ 10 ∧ 0 ≤ tNum ∧ tNum ≤ tDen ∧
      kBv = BitVec.ofNat 64 k ∧ tNumBv = BitVec.ofInt 64 tNum ∧ tDenBv = BitVec.ofInt 64 tDen ∧
      (NurbsSsiEvalOutSlot outPtr ⋆ R) m ∧ (∀ mR, R mR → NurbsSsiCurveRoAt cPtr c mR) ∧
      ∀ m', (NurbsSsiEvalOutAt outPtr (nurbsSsiEvalDeg2 c k tNum tDen) ⋆ R) m' → Q (1#64, ()) m'

/-- 12. `brep_nurbs_deg3_q_comp`: exact degree-3 de Boor level-2 point component. -/
@[expose] public def nurbsSsiDeg3QCompSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (c : NurbsSsiCurveModel) (k comp : Nat) (tNum tDen : Int) (isQ1 : Bool),
      NurbsSsiCurveValid c 16 65536 2048 ∧ c.deg = 3 ∧
      3 ≤ k ∧ k < c.nCtrl ∧ comp < 4 ∧ 1 ≤ tDen ∧ tDen ≤ 10 ∧ 0 ≤ tNum ∧ tNum ≤ tDen ∧
      args.2.1 = BitVec.ofNat 64 (k * 4 + comp) ∧
      args.2.2.1 = BitVec.ofInt 64 tNum ∧ args.2.2.2.1 = BitVec.ofInt 64 tDen ∧
      args.2.2.2.2.1 = (if isQ1 then 1#64 else 0#64) ∧
      NurbsSsiCurveRoAt args.1 c m ∧
      Q (BitVec.ofInt 64 (nurbsSsiDeg3QComp c k comp tNum tDen isQ1), ()) m

/-- 13. `brep_nurbs_eval_deg3`: exact degree-3 de Boor evaluator. -/
@[expose] public def nurbsSsiEvalDeg3Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let cPtr := args.1; let kBv := args.2.1; let tNumBv := args.2.2.1
    let tDenBv := args.2.2.2.1; let outPtr := args.2.2.2.2.1
    ∃ (c : NurbsSsiCurveModel) (k : Nat) (tNum tDen : Int) (R : Mem 64 → Prop),
      NurbsSsiCurveValid c 16 65536 2048 ∧ c.deg = 3 ∧
      3 ≤ k ∧ k < c.nCtrl ∧ 1 ≤ tDen ∧ tDen ≤ 10 ∧ 0 ≤ tNum ∧ tNum ≤ tDen ∧
      kBv = BitVec.ofNat 64 k ∧ tNumBv = BitVec.ofInt 64 tNum ∧ tDenBv = BitVec.ofInt 64 tDen ∧
      (NurbsSsiEvalOutSlot outPtr ⋆ R) m ∧ (∀ mR, R mR → NurbsSsiCurveRoAt cPtr c mR) ∧
      ∀ m', (NurbsSsiEvalOutAt outPtr (nurbsSsiEvalDeg3 c k tNum tDen) ⋆ R) m' → Q (1#64, ()) m'

/-- 14. **[EXPORT 1]** `brep_nurbs_eval_rat_curve` two-way total-correctness contract. -/
@[expose] public def nurbsSsiEvalRatCurveSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let cPtr := args.1; let tNumBv := args.2.1; let tDenBv := args.2.2.1; let outPtr := args.2.2.2.1
    ((cPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (0#64, ()) m) ∨
    (∃ (c : NurbsSsiCurveModel) (tNum tDen : Int) (R : Mem 64 → Prop),
      cPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      NurbsSsiInI64 tNum ∧ NurbsSsiInI64 tDen ∧
      tNumBv = BitVec.ofInt 64 tNum ∧ tDenBv = BitVec.ofInt 64 tDen ∧
      (NurbsSsiEvalOutSlot outPtr ⋆ R) m ∧ (∀ mR, R mR → NurbsSsiCurveRoAt cPtr c mR) ∧
      ∀ rc m',
        let ok := NurbsSsiCurveValid c 16 65536 2048 ∧
                  1 ≤ tDen ∧ tDen ≤ 10 ∧ 0 ≤ tNum ∧ tNum ≤ tDen
        (rc = 1#64 ↔ ok) → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → (NurbsSsiEvalOutAt outPtr (nurbsSsiEvalCurve c tNum tDen) ⋆ R) m') →
        (rc = 0#64 → (NurbsSsiEvalOutSlot outPtr ⋆ R) m') →
        Q (rc, ()) m')

/-- 15. `brep_nurbs_insert_knots`: exact scaled knot insertion writer. -/
@[expose] public def nurbsSsiInsertKnotsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let kBv := args.2.1; let tNumBv := args.2.2.1
    let tDenBv := args.2.2.2.1; let outPtr := args.2.2.2.2.1
    ∃ (c : NurbsSsiCurveModel) (k : Nat) (tNum tDen : Int) (R : Mem 64 → Prop),
      NurbsSsiCurveValid c 15 4096 256 ∧ c.deg ≤ k ∧ k < c.nCtrl ∧
      1 ≤ tDen ∧ tDen ≤ 8 ∧ 0 < tNum ∧ tNum < tDen ∧
      k = nurbsSsiFindSpan c tNum tDen ∧
      kBv = BitVec.ofNat 64 k ∧ tNumBv = BitVec.ofInt 64 tNum ∧ tDenBv = BitVec.ofInt 64 tDen ∧
      (NurbsSsiWord64Slots (outPtr + 544#64) 20 ⋆ R) m ∧
      (∀ mR, R mR → NurbsSsiCurveRoAt inPtr c mR) ∧
      ∀ m',
        (NurbsSsiKnotRangeAt (outPtr + 544#64) (nurbsSsiKnotInsert c tNum tDen).knots
          (fun j => decide (j < c.nCtrl + c.deg + 2)) 0 20 ⋆ R) m' →
        Q (1#64, ()) m'

/-- 16. `brep_nurbs_insert_ctrl`: exact Böhm-inserted weighted control-polygon writer. -/
@[expose] public def nurbsSsiInsertCtrlSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let kBv := args.2.1; let tNumBv := args.2.2.1
    let tDenBv := args.2.2.2.1; let outPtr := args.2.2.2.2.1
    ∃ (c : NurbsSsiCurveModel) (k : Nat) (tNum tDen : Int) (R : Mem 64 → Prop),
      NurbsSsiCurveValid c 15 4096 256 ∧ c.deg ≤ k ∧ k < c.nCtrl ∧
      1 ≤ tDen ∧ tDen ≤ 8 ∧ 0 < tNum ∧ tNum < tDen ∧
      k = nurbsSsiFindSpan c tNum tDen ∧
      kBv = BitVec.ofNat 64 k ∧ tNumBv = BitVec.ofInt 64 tNum ∧ tDenBv = BitVec.ofInt 64 tDen ∧
      (NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot (outPtr + 32#64) 16 ⋆ R) m ∧
      (∀ mR, R mR → NurbsSsiCurveRoAt inPtr c mR) ∧
      ∀ m',
        (NurbsSsiCtrlRangeAt (outPtr + 32#64) (nurbsSsiKnotInsert c tNum tDen).ctrl
          (fun i => decide (i < c.nCtrl + 1)) 0 16 ⋆ R) m' →
        Q (1#64, ()) m'

/-- 17. **[EXPORT 2]** `brep_nurbs_knot_insert_curve` two-way total-correctness contract. -/
@[expose] public def nurbsSsiKnotInsertCurveSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let tNumBv := args.2.1
    let tDenBv := args.2.2.1; let outPtr := args.2.2.2.1
    ((inPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (0#64, ()) m) ∨
    (∃ (c : NurbsSsiCurveModel) (tNum tDen : Int) (R : Mem 64 → Prop),
      inPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      NurbsSsiInI64 tNum ∧ NurbsSsiInI64 tDen ∧
      tNumBv = BitVec.ofInt 64 tNum ∧ tDenBv = BitVec.ofInt 64 tDen ∧
      (NurbsSsiCurveSlot outPtr ⋆ R) m ∧ (∀ mR, R mR → NurbsSsiCurveRoAt inPtr c mR) ∧
      ∀ rc m',
        let ok := NurbsSsiCurveValid c 15 4096 256 ∧
                  1 ≤ tDen ∧ tDen ≤ 8 ∧ 0 < tNum ∧ tNum < tDen
        (rc = 1#64 ↔ ok) → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → (NurbsSsiCurveWrittenAt outPtr (nurbsSsiKnotInsert c tNum tDen) ⋆ R) m') →
        (rc = 0#64 → (NurbsSsiCurveSlot outPtr ⋆ R) m') →
        Q (rc, ()) m')

/-- 18. `brep_nurbs_patch_axis_bound`: exact AABB axis bound (scale 1024). -/
@[expose] public def nurbsSsiPatchAxisBoundSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (pm : NurbsSsiPatchModel) (cb wb : Int) (axis : Nat) (isMax : Bool),
      NurbsSsiPatchValid pm cb wb ∧ cb ≤ 2 ^ 30 ∧ wb ≤ 2 ^ 30 ∧ axis < 3 ∧
      args.2.1 = BitVec.ofNat 64 axis ∧ args.2.2.1 = (if isMax then 1#64 else 0#64) ∧
      NurbsSsiPatchActiveRoAt args.1 pm m ∧
      Q (BitVec.ofInt 64 (nurbsSsiPatchAxisBound pm axis isMax), ()) m

/-- 19. `brep_nurbs_patch_write_aabb`: exact tight convex-hull 3D AABB writer. -/
@[expose] public def nurbsSsiPatchWriteAabbSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    let pPtr := args.1; let boxPtr := args.2.1
    ∃ (pm : NurbsSsiPatchModel) (cb wb : Int) (R : Mem 64 → Prop),
      NurbsSsiPatchValid pm cb wb ∧ cb ≤ 2 ^ 30 ∧ wb ≤ 2 ^ 30 ∧
      (NurbsSsiBox3Slot boxPtr ⋆ R) m ∧ (∀ mR, R mR → NurbsSsiPatchActiveRoAt pPtr pm mR) ∧
      ∀ m', (NurbsSsiBox3At boxPtr (nurbsSsiPatchAABB pm) ⋆ R) m' → Q (1#64, ()) m'

/-- 20. `brep_nurbs_subdiv_line`: exact 1D de Casteljau subdivision along one row/column. -/
@[expose] public def nurbsSsiSubdivLineSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let lineInfo := args.2.1
    let loPtr := args.2.2.1; let hiPtr := args.2.2.2.1
    ∃ (pm : NurbsSsiPatchModel) (splitDir fixed : Nat) (R : Mem 64 → Prop),
      NurbsSsiPatchValid pm 1048576 65536 ∧ splitDir ≤ 1 ∧
      fixed ≤ (if splitDir = 0 then pm.degV else pm.degU) ∧
      lineInfo = BitVec.ofNat 64 (splitDir * 8 + fixed) ∧
      let lineDeg := if splitDir = 0 then pm.degU else pm.degV
      let idxAt (t : Nat) : Nat := if splitDir = 0 then t * 4 + fixed else fixed * 4 + t
      let loPatch := nurbsSsiSubdivideHalf pm splitDir false
      let hiPatch := nurbsSsiSubdivideHalf pm splitDir true
      let lineSlots (base : BitVec 64) : Nat → Mem 64 → Prop :=
        Nat.rec emp (fun t acc =>
          NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (16 + 32 * idxAt t)) ⋆ acc)
      let lineWritten (base : BitVec 64) (q : NurbsSsiPatchModel) : Nat → Mem 64 → Prop :=
        Nat.rec emp (fun t acc =>
          NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (16 + 32 * idxAt t))
            (nurbsSsiCtrlAt q.ctrl (idxAt t)) ⋆ acc)
      ((lineSlots loPtr (lineDeg + 1) ⋆ lineSlots hiPtr (lineDeg + 1)) ⋆ R) m ∧
      (∀ mR, R mR → NurbsSsiPatchActiveRoAt inPtr pm mR) ∧
      ∀ m',
        ((lineWritten loPtr loPatch (lineDeg + 1) ⋆
          lineWritten hiPtr hiPatch (lineDeg + 1)) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 21. **[EXPORT 3]** `brep_nurbs_subdivide_patch_uv` two-way total-correctness contract. -/
@[expose] public def nurbsSsiSubdividePatchUvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let dirBv := args.2.1; let loPtr := args.2.2.1
    let hiPtr := args.2.2.2.1; let boxPtr := args.2.2.2.2.1
    ((inPtr = 0#64 ∨ loPtr = 0#64 ∨ hiPtr = 0#64 ∨ boxPtr = 0#64) ∧ Q (0#64, ()) m) ∨
    (∃ (pm : NurbsSsiPatchModel) (splitDir : Nat) (R : Mem 64 → Prop),
      inPtr ≠ 0#64 ∧ loPtr ≠ 0#64 ∧ hiPtr ≠ 0#64 ∧ boxPtr ≠ 0#64 ∧
      splitDir < 2 ^ 64 ∧ dirBv = BitVec.ofNat 64 splitDir ∧
      ((NurbsSsiPatchSlot loPtr ⋆ NurbsSsiPatchSlot hiPtr ⋆
        NurbsSsiBox3Slot boxPtr ⋆ NurbsSsiBox3Slot (boxPtr + 64#64)) ⋆ R) m ∧
      (∀ mR, R mR → NurbsSsiPatchRoAt inPtr pm mR) ∧
      ∀ rc m',
        let ok := splitDir ≤ 1 ∧ NurbsSsiPatchValid pm 1048576 65536
        let loP := nurbsSsiSubdivideHalf pm splitDir false
        let hiP := nurbsSsiSubdivideHalf pm splitDir true
        (rc = 1#64 ↔ ok) → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ((NurbsSsiPatchWrittenAt loPtr loP ⋆ NurbsSsiPatchWrittenAt hiPtr hiP ⋆
            NurbsSsiBox3At boxPtr (nurbsSsiPatchAABB loP) ⋆
            NurbsSsiBox3At (boxPtr + 64#64) (nurbsSsiPatchAABB hiP)) ⋆ R) m') →
        (rc = 0#64 →
          ((NurbsSsiPatchSlot loPtr ⋆ NurbsSsiPatchSlot hiPtr ⋆
            NurbsSsiBox3Slot boxPtr ⋆ NurbsSsiBox3Slot (boxPtr + 64#64)) ⋆ R) m') →
        Q (rc, ()) m')

/-- 22. `brep_nurbs_revolve_quad`: exact single-quadrant stereographic revolved NURBS patch. -/
@[expose] public def nurbsSsiRevolveQuadSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let fPtr := args.1; let profPtr := args.2.1; let dvBv := args.2.2.1
    let qBv := args.2.2.2.1; let outPtr := args.2.2.2.2.1
    ∃ (frame : VkabSurfModel) (prof : List NurbsSsiCtrlPtModel) (degV q : Nat)
      (R : Mem 64 → Prop),
      NurbsSsiFrameValid frame 1024 16384 ∧ NurbsSsiProfileValid prof degV ∧ q < 4 ∧
      dvBv = BitVec.ofNat 64 degV ∧ qBv = BitVec.ofNat 64 q ∧
      (NurbsSsiPatchSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → NurbsSsiSurfRoAt fPtr frame mR ∧ NurbsSsiProfileRoAt profPtr prof degV mR) ∧
      ∀ m',
        (NurbsSsiPatchWrittenAt outPtr (nurbsSsiRevolveQuad frame prof degV q) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 23. **[EXPORT 4]** `brep_nurbs_revolve_curve_patch` two-way total-correctness contract. -/
@[expose] public def nurbsSsiRevolveCurvePatchSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let fPtr := args.1; let profPtr := args.2.1; let dvBv := args.2.2.1; let outPtr := args.2.2.2.1
    ((fPtr = 0#64 ∨ profPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (0#64, ()) m) ∨
    (∃ (frame : VkabSurfModel) (prof : List NurbsSsiCtrlPtModel) (degV : Nat)
       (R : Mem 64 → Prop),
      fPtr ≠ 0#64 ∧ profPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      degV < 2 ^ 64 ∧ dvBv = BitVec.ofNat 64 degV ∧
      (NurbsSsiSlotArray 528 NurbsSsiPatchSlot outPtr 4 ⋆ R) m ∧
      (∀ mR, R mR → NurbsSsiSurfRoAt fPtr frame mR ∧
        (1 ≤ degV ∧ degV ≤ 3 → NurbsSsiProfileRoAt profPtr prof degV mR)) ∧
      ∀ rc m',
        let ok := NurbsSsiFrameValid frame 1024 16384 ∧ NurbsSsiProfileValid prof degV
        (rc = 1#64 ↔ ok) → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ((NurbsSsiPatchWrittenAt outPtr (nurbsSsiRevolveQuad frame prof degV 0) ⋆
            NurbsSsiPatchWrittenAt (outPtr + 528#64) (nurbsSsiRevolveQuad frame prof degV 1) ⋆
            NurbsSsiPatchWrittenAt (outPtr + 1056#64) (nurbsSsiRevolveQuad frame prof degV 2) ⋆
            NurbsSsiPatchWrittenAt (outPtr + 1584#64)
              (nurbsSsiRevolveQuad frame prof degV 3)) ⋆ R) m') →
        (rc = 0#64 → (NurbsSsiSlotArray 528 NurbsSsiPatchSlot outPtr 4 ⋆ R) m') →
        Q (rc, ()) m')

/-- 24. `brep_nurbs_local_hl`: exact homogeneous local coordinate `w · l_axis(P)`. -/
@[expose] public def nurbsSsiLocalHlSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (s : VkabSurfModel) (pt : NurbsSsiCtrlPtModel) (axis : Nat),
      NurbsSsiAnalyticSurfValid s ∧
      nurbsSsiInSym pt.wx 4096 ∧ nurbsSsiInSym pt.wy 4096 ∧
      nurbsSsiInSym pt.wz 4096 ∧ 1 ≤ pt.w ∧ pt.w ≤ 64 ∧ axis < 3 ∧
      args.2.2.1 = BitVec.ofNat 64 axis ∧
      NurbsSsiSurfRoAt args.1 s m ∧ NurbsSsiCtrlPtRoAt args.2.1 pt m ∧
      Q (BitVec.ofInt 64 (nurbsSsiLocalHl s pt axis), ()) m

/-- 25. **[EXPORT 5]** `brep_nurbs_analytic_hull_prune` two-way total-correctness contract. -/
@[expose] public def nurbsSsiAnalyticHullPruneSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let sPtr := args.1; let pPtr := args.2.1; let outPtr := args.2.2.1
    ((sPtr = 0#64 ∨ pPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (0#64, ()) m) ∨
    (∃ (s : VkabSurfModel) (pm : NurbsSsiPatchModel) (R : Mem 64 → Prop),
      sPtr ≠ 0#64 ∧ pPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (NurbsSsiWord64Slots outPtr 1 ⋆ R) m ∧
      (∀ mR, R mR → NurbsSsiSurfRoAt sPtr s mR ∧ NurbsSsiPatchRoAt pPtr pm mR) ∧
      ∀ rc m',
        let ok := NurbsSsiAnalyticSurfValid s ∧ NurbsSsiPatchValid pm 4096 64
        (rc = 1#64 ↔ ok) → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → (cell64 outPtr (BitVec.ofInt 64 (nurbsSsiAnalyticPrune s pm)) ⋆ R) m') →
        (rc = 0#64 → (NurbsSsiWord64Slots outPtr 1 ⋆ R) m') →
        Q (rc, ()) m')

/-- 26. `brep_nurbs_patch_tan_bound`: exact control-net tangent interval endpoint. -/
@[expose] public def nurbsSsiPatchTanBoundSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (pm : NurbsSsiPatchModel) (dir axis : Nat) (isMax : Bool),
      NurbsSsiPatchValid pm 4096 64 ∧ dir ≤ 1 ∧ axis < 3 ∧
      args.2.1 = BitVec.ofNat 64 (dir * 4 + axis) ∧
      args.2.2.1 = (if isMax then 1#64 else 0#64) ∧
      NurbsSsiPatchActiveRoAt args.1 pm m ∧
      Q (BitVec.ofInt 64 (nurbsSsiPatchTanBound pm dir axis isMax), ()) m

/-- 27. `brep_nurbs_patch_norm_bound`: exact control-net normal-cone interval endpoint. -/
@[expose] public def nurbsSsiPatchNormBoundSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (pm : NurbsSsiPatchModel) (axis : Nat) (isMax : Bool),
      NurbsSsiPatchValid pm 4096 64 ∧ axis < 3 ∧
      args.2.1 = BitVec.ofNat 64 axis ∧ args.2.2.1 = (if isMax then 1#64 else 0#64) ∧
      NurbsSsiPatchActiveRoAt args.1 pm m ∧
      Q (BitVec.ofInt 64 (nurbsSsiPatchNormBound pm axis isMax), ()) m

/-- 28. `brep_nurbs_cones_transverse_axis`: exact normal-cone cross-product axis exclusion. -/
@[expose] public def nurbsSsiConesTransverseAxisSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (p1 p2 : NurbsSsiPatchModel) (axis : Nat),
      NurbsSsiPatchValid p1 4096 64 ∧ NurbsSsiPatchValid p2 4096 64 ∧ axis < 3 ∧
      args.2.2.1 = BitVec.ofNat 64 axis ∧
      NurbsSsiPatchActiveRoAt args.1 p1 m ∧ NurbsSsiPatchActiveRoAt args.2.1 p2 m ∧
      Q ((if nurbsSsiConesTransverseAxis p1 p2 axis then 1#64 else 0#64), ()) m

/-- 29. **[EXPORT 6]** `brep_nurbs_patch_pair_prune_and_cone` two-way total-correctness contract. -/
@[expose] public def nurbsSsiPatchPairPruneAndConeSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let p1Ptr := args.1; let p2Ptr := args.2.1; let outPtr := args.2.2.1
    ((p1Ptr = 0#64 ∨ p2Ptr = 0#64 ∨ outPtr = 0#64) ∧ Q (0#64, ()) m) ∨
    (∃ (p1 p2 : NurbsSsiPatchModel) (R : Mem 64 → Prop),
      p1Ptr ≠ 0#64 ∧ p2Ptr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (NurbsSsiPairOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → NurbsSsiPatchRoAt p1Ptr p1 mR ∧ NurbsSsiPatchRoAt p2Ptr p2 mR) ∧
      ∀ rc m',
        let ok := NurbsSsiPatchValid p1 4096 64 ∧ NurbsSsiPatchValid p2 4096 64
        (rc = 1#64 ↔ ok) → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → (NurbsSsiPairOutAt outPtr (nurbsSsiPatchPairGate p1 p2) ⋆ R) m') →
        (rc = 0#64 → (NurbsSsiPairOutSlot outPtr ⋆ R) m') →
        Q (rc, ()) m')

/-- 30. `brep_nurbs_bern_bound`: exact Bernstein basis interval endpoint scaled by `16384`. -/
@[expose] public def nurbsSsiBernBoundSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (d idx : Nat) (loS hiS : Int) (isMax : Bool),
      d ≤ 3 ∧ idx ≤ d ∧ 0 ≤ loS ∧ loS ≤ hiS ∧ hiS ≤ nurbsSsiBernScale ∧
      args.1 = BitVec.ofNat 64 d ∧ args.2.1 = BitVec.ofNat 64 idx ∧
      args.2.2.1 = BitVec.ofInt 64 loS ∧ args.2.2.2.1 = BitVec.ofInt 64 hiS ∧
      args.2.2.2.2.1 = (if isMax then 1#64 else 0#64) ∧
      Q (BitVec.ofInt 64 (nurbsSsiBernBound d idx loS hiS isMax), ()) m

/-- 31. `brep_nurbs_patch_val_iv`: exact patch `H/W/∂H/∂W` interval endpoint scaled by `16384`. -/
@[expose] public def nurbsSsiPatchValIvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (pm : NurbsSsiPatchModel) (uLoS uHiS vLoS vHiS : Int) (mode comp : Nat) (isMax : Bool),
      NurbsSsiPatchValid pm 256 16 ∧
      0 ≤ uLoS ∧ uLoS ≤ uHiS ∧ uHiS ≤ nurbsSsiBernScale ∧
      0 ≤ vLoS ∧ vLoS ≤ vHiS ∧ vHiS ≤ nurbsSsiBernScale ∧
      mode ≤ 2 ∧ comp < 4 ∧
      args.2.1 = BitVec.ofNat 64 (uLoS.toNat * 65536 + uHiS.toNat) ∧
      args.2.2.1 = BitVec.ofNat 64 (vLoS.toNat * 65536 + vHiS.toNat) ∧
      args.2.2.2.1 = BitVec.ofNat 64 (mode * 4 + comp) ∧
      args.2.2.2.2.1 = (if isMax then 1#64 else 0#64) ∧
      NurbsSsiPatchActiveRoAt args.1 pm m ∧
      Q (BitVec.ofInt 64 (nurbsSsiPatchValIv pm uLoS uHiS vLoS vHiS mode comp isMax), ()) m

/-- 32. `brep_nurbs_ray_f_iv`: exact residual `F(m)` or Jacobian `J(B)` interval endpoint. -/
@[expose] public def nurbsSsiRayFIvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel) (box : NurbsSsiRayBoxModel)
      (hint : NurbsSsiHintModel) (mode axis : Nat) (isMax : Bool),
      NurbsSsiPatchValid pm 256 16 ∧ NurbsSsiRayInputsValid ray box hint ∧
      mode ≤ 3 ∧ axis < 3 ∧
      args.2.2.2.1 = BitVec.ofNat 64 (mode * 4 + axis) ∧
      args.2.2.2.2.1 = (if isMax then 1#64 else 0#64) ∧
      NurbsSsiRayRoAt args.1 ray m ∧ NurbsSsiPatchActiveRoAt args.2.1 pm m ∧
      NurbsSsiRayBoxRoAt args.2.2.1 box m ∧
      Q (BitVec.ofInt 64 (nurbsSsiRayFIv ray pm box mode axis isMax), ()) m

/-- 33. `brep_nurbs_krawczyk_m_entry`: exact `(I - Y · J(B))_{r,c}` interval endpoint. -/
@[expose] public def nurbsSsiKrawczykMEntrySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel) (box : NurbsSsiRayBoxModel)
      (hint : NurbsSsiHintModel) (row col : Nat) (isMax : Bool),
      NurbsSsiPatchValid pm 256 16 ∧ NurbsSsiRayInputsValid ray box hint ∧
      row < 3 ∧ col < 3 ∧
      args.2.2.2.2.1 = BitVec.ofNat 64 (row * 8 + col * 2 + if isMax then 1 else 0) ∧
      NurbsSsiRayRoAt args.1 ray m ∧ NurbsSsiPatchActiveRoAt args.2.1 pm m ∧
      NurbsSsiRayBoxRoAt args.2.2.1 box m ∧ NurbsSsiHintRoAt args.2.2.2.1 hint m ∧
      Q (BitVec.ofInt 64 (nurbsSsiKrawczykMEntry ray pm box hint row col isMax), ()) m

/-- 34. `brep_nurbs_krawczyk_yf_entry`: exact `(Y · F(m))_r` interval endpoint. -/
@[expose] public def nurbsSsiKrawczykYfEntrySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel) (box : NurbsSsiRayBoxModel)
      (hint : NurbsSsiHintModel) (row : Nat) (isMax : Bool),
      NurbsSsiPatchValid pm 256 16 ∧ NurbsSsiRayInputsValid ray box hint ∧
      row < 3 ∧ args.2.2.2.2.1 = BitVec.ofNat 64 (row * 2 + if isMax then 1 else 0) ∧
      NurbsSsiRayRoAt args.1 ray m ∧ NurbsSsiPatchActiveRoAt args.2.1 pm m ∧
      NurbsSsiRayBoxRoAt args.2.2.1 box m ∧ NurbsSsiHintRoAt args.2.2.2.1 hint m ∧
      Q (BitVec.ofInt 64 (nurbsSsiKrawczykYfEntry ray pm box hint row isMax), ()) m

/-- 35. `brep_nurbs_ray_misses_aabb`: exact 3-axis AABB ray-exclusion slab test. -/
@[expose] public def nurbsSsiRayMissesAabbSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel) (box : NurbsSsiRayBoxModel)
      (hint : NurbsSsiHintModel),
      NurbsSsiPatchValid pm 256 16 ∧ NurbsSsiRayInputsValid ray box hint ∧
      NurbsSsiRayRoAt args.1 ray m ∧ NurbsSsiPatchActiveRoAt args.2.1 pm m ∧
      Q ((if nurbsSsiRayMissesAabb ray pm then 1#64 else 0#64), ()) m

/-- 36. `brep_nurbs_check_ray_inputs`: two-way validator returning
`1#64 ↔ NurbsSsiRayInputsValid`. -/
@[expose] public def nurbsSsiCheckRayInputsSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let rPtr := args.1; let bPtr := args.2.1; let hPtr := args.2.2.1
    ((rPtr = 0#64 ∨ bPtr = 0#64 ∨ hPtr = 0#64) ∧ Q (0#64, ()) m) ∨
    (∃ (ray : NurbsSsiRayModel) (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel),
      rPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ hPtr ≠ 0#64 ∧
      NurbsSsiRayRoAt rPtr ray m ∧ NurbsSsiRayBoxRoAt bPtr box m ∧ NurbsSsiHintRoAt hPtr hint m ∧
      ∀ rc, (rc = 1#64 ↔ NurbsSsiRayInputsValid ray box hint) →
            (rc = 0#64 ∨ rc = 1#64) → Q (rc, ()) m)

/-- 37. **[EXPORT 7]** `brep_nurbs_ray_patch_krawczyk_cert` two-way total-correctness contract. -/
@[expose] public def nurbsSsiRayPatchKrawczykCertSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let rPtr := args.1; let pPtr := args.2.1; let bPtr := args.2.2.1
    let hPtr := args.2.2.2.1; let outPtr := args.2.2.2.2.1
    ((rPtr = 0#64 ∨ pPtr = 0#64 ∨ bPtr = 0#64 ∨ hPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (0#64, ()) m) ∨
    (∃ (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel) (box : NurbsSsiRayBoxModel)
       (hint : NurbsSsiHintModel) (R : Mem 64 → Prop),
      rPtr ≠ 0#64 ∧ pPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ hPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (NurbsSsiRayOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → NurbsSsiRayRoAt rPtr ray mR ∧ NurbsSsiPatchRoAt pPtr pm mR ∧
        NurbsSsiRayBoxRoAt bPtr box mR ∧ NurbsSsiHintRoAt hPtr hint mR) ∧
      ∀ rc m',
        let ok := NurbsSsiPatchValid pm 256 16 ∧ NurbsSsiRayInputsValid ray box hint
        (rc = 1#64 ↔ ok) → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → (NurbsSsiRayOutAt outPtr (nurbsSsiRayKrawczyk ray pm box hint) ⋆ R) m') →
        (rc = 0#64 → (NurbsSsiRayOutSlot outPtr ⋆ R) m') →
        Q (rc, ()) m')

/-! ## 3. Canonical Spec Table (`37` functions, exact `brepNurbsSsi_fns` order) -/

@[expose] public def nurbsSsiSpecs : List SpecEntry :=
  [ ⟨"brep_nurbs_floor_div", [i64, i64], [i64], nurbsSsiFloorDivSpec, false⟩
  , ⟨"brep_nurbs_ceil_div", [i64, i64], [i64], nurbsSsiCeilDivSpec, false⟩
  , ⟨"brep_nurbs_iv_mul", [i64, i64, i64, i64, i64], [i64], nurbsSsiIvMulSpec, false⟩
  , ⟨"brep_nurbs_min_sq", [i64, i64], [i64], nurbsSsiMinSqSpec, false⟩
  , ⟨"brep_nurbs_max_sq", [i64, i64], [i64], nurbsSsiMaxSqSpec, false⟩
  , ⟨"brep_nurbs_check_curve", [i64, i64, i64, i64], [i64], nurbsSsiCheckCurveSpec, false⟩
  , ⟨"brep_nurbs_check_patch", [i64, i64, i64], [i64], nurbsSsiCheckPatchSpec, false⟩
  , ⟨"brep_nurbs_check_frame", [i64, i64, i64], [i64], nurbsSsiCheckFrameSpec, false⟩
  , ⟨"brep_nurbs_find_span", [i64, i64, i64], [i64], nurbsSsiFindSpanSpec, false⟩
  , ⟨"brep_nurbs_eval_deg1", [i64, i64, i64, i64, i64], [i64], nurbsSsiEvalDeg1Spec, false⟩
  , ⟨"brep_nurbs_eval_deg2", [i64, i64, i64, i64, i64], [i64], nurbsSsiEvalDeg2Spec, false⟩
  , ⟨"brep_nurbs_deg3_q_comp", [i64, i64, i64, i64, i64], [i64], nurbsSsiDeg3QCompSpec, false⟩
  , ⟨"brep_nurbs_eval_deg3", [i64, i64, i64, i64, i64], [i64], nurbsSsiEvalDeg3Spec, false⟩
  , ⟨"brep_nurbs_eval_rat_curve", [i64, i64, i64, i64], [i64], nurbsSsiEvalRatCurveSpec, false⟩
  , ⟨"brep_nurbs_insert_knots", [i64, i64, i64, i64, i64], [i64], nurbsSsiInsertKnotsSpec, false⟩
  , ⟨"brep_nurbs_insert_ctrl", [i64, i64, i64, i64, i64], [i64], nurbsSsiInsertCtrlSpec, false⟩
  , ⟨"brep_nurbs_knot_insert_curve", [i64, i64, i64, i64], [i64],
      nurbsSsiKnotInsertCurveSpec, false⟩
  , ⟨"brep_nurbs_patch_axis_bound", [i64, i64, i64], [i64], nurbsSsiPatchAxisBoundSpec, false⟩
  , ⟨"brep_nurbs_patch_write_aabb", [i64, i64], [i64], nurbsSsiPatchWriteAabbSpec, false⟩
  , ⟨"brep_nurbs_subdiv_line", [i64, i64, i64, i64], [i64], nurbsSsiSubdivLineSpec, false⟩
  , ⟨"brep_nurbs_subdivide_patch_uv", [i64, i64, i64, i64, i64], [i64],
      nurbsSsiSubdividePatchUvSpec, false⟩
  , ⟨"brep_nurbs_revolve_quad", [i64, i64, i64, i64, i64], [i64], nurbsSsiRevolveQuadSpec, false⟩
  , ⟨"brep_nurbs_revolve_curve_patch", [i64, i64, i64, i64], [i64],
      nurbsSsiRevolveCurvePatchSpec, false⟩
  , ⟨"brep_nurbs_local_hl", [i64, i64, i64], [i64], nurbsSsiLocalHlSpec, false⟩
  , ⟨"brep_nurbs_analytic_hull_prune", [i64, i64, i64], [i64],
      nurbsSsiAnalyticHullPruneSpec, false⟩
  , ⟨"brep_nurbs_patch_tan_bound", [i64, i64, i64], [i64], nurbsSsiPatchTanBoundSpec, false⟩
  , ⟨"brep_nurbs_patch_norm_bound", [i64, i64, i64], [i64], nurbsSsiPatchNormBoundSpec, false⟩
  , ⟨"brep_nurbs_cones_transverse_axis", [i64, i64, i64], [i64],
      nurbsSsiConesTransverseAxisSpec, false⟩
  , ⟨"brep_nurbs_patch_pair_prune_and_cone", [i64, i64, i64], [i64],
      nurbsSsiPatchPairPruneAndConeSpec, false⟩
  , ⟨"brep_nurbs_bern_bound", [i64, i64, i64, i64, i64], [i64], nurbsSsiBernBoundSpec, false⟩
  , ⟨"brep_nurbs_patch_val_iv", [i64, i64, i64, i64, i64], [i64], nurbsSsiPatchValIvSpec, false⟩
  , ⟨"brep_nurbs_ray_f_iv", [i64, i64, i64, i64, i64], [i64], nurbsSsiRayFIvSpec, false⟩
  , ⟨"brep_nurbs_krawczyk_m_entry", [i64, i64, i64, i64, i64], [i64],
      nurbsSsiKrawczykMEntrySpec, false⟩
  , ⟨"brep_nurbs_krawczyk_yf_entry", [i64, i64, i64, i64, i64], [i64],
      nurbsSsiKrawczykYfEntrySpec, false⟩
  , ⟨"brep_nurbs_ray_misses_aabb", [i64, i64], [i64], nurbsSsiRayMissesAabbSpec, false⟩
  , ⟨"brep_nurbs_check_ray_inputs", [i64, i64, i64], [i64], nurbsSsiCheckRayInputsSpec, false⟩
  , ⟨"brep_nurbs_ray_patch_krawczyk_cert", [i64, i64, i64, i64, i64], [i64],
      nurbsSsiRayPatchKrawczykCertSpec, false⟩ ]

end LeanQbe.T.Examples.BRep.Spec
