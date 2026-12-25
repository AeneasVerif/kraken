/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.VKernelCad3D

/-!
# 100% Tier-1 Full Functional `Spec.XFree` Contracts for Wave G4 `NativeBRepVKernelCad3D`
  (`BRep/Spec/VKernelCad3D.lean`)

Exit-insensitive (`Spec.XFree`), **100% Tier-1 full functional** separation-logic contracts for
ALL `29` pure-GPR dual-arch (`Amd64` + `Arm64`) functions (`16` exported + `13` internal helpers)
in `BRep/Src/VKernelCad3D.lean` (**ZERO** Tier-2 shortcuts, **ZERO** unconstrained `∃ R'` frame
drops, exact output models matching `Ref/VKernelCad3D.lean` word-for-word, and upfront capacity
guards):
* Group 1 (`1`–`6`): exact `i128` arithmetic, 5-surface validator, rational `(px/q, py/q, pz/q)`
  evaluator (`1 ≤ q ≤ 4`), & bottom-up CSG DAG sign classifier.
* Group 2 (`7`–`10`): Stage-1 pairwise z-projection, x-event collector, exact 128-bit in-place
  rational sort/dedup, & Stage-2 `1D → 2D` alternating base cell complex constructor.
* Group 3 (`11`–`16`, incl. `12a`, `15a`, `15b`): Stage-3 cylindrical stack lifter, lower-dim
  adjacency & separating-sheet builder, Stage-4 Requicha regularization & 2-chain boundary
  extractor, order-8 contact-jet comparator, `2k`-sheet pinch & `d ≥ 3` vertex-star verifier, &
  top-level pipeline orchestrator.
* Group 4 (`17`–`22`, incl. `18a`, `18b`, `20a`, `20b`): Gap-4a verified host-glue replacements
  (exact closed-form convex containment, `VkPolyShell` + `Bsp3D` → `BrepPbtArena` promoter, & 2D
  loop simplicity checker).

Strictly `[P-Spec]`-clean (`0` theorems/proofs, `0` `Proof.*` or cross-`Spec` imports, `0` blanket
`public section`, `100%` `@[expose]`, strict `vkCad3d*` / `VkCad3d*` public prefix for `[M7]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Reusable Word-Slot & Struct/Array Layout Predicates (`VkCad3d*`) -/

/-- Writable uninitialized `n`-word `u64` array slot at `base`. -/
@[expose] public def VkCad3dWord64Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ w : BitVec 64, cell64 base w m) ⋆
              VkCad3dWord64Slots (base + 8#64) n

/-- Writable contiguous `u64` array at `base`. -/
@[expose] public def VkCad3dWord64ArrayAt (base : BitVec 64) : List Nat → Mem 64 → Prop
  | [] => emp
  | x :: rest => (fun m => x < 2 ^ 64 ∧ cell64 base (BitVec.ofNat 64 x) m) ⋆
                  VkCad3dWord64ArrayAt (base + 8#64) rest

/-- Read-only 32-byte `BrepVkcad3dRatPt3` at `p`. -/
@[expose] public def VkCad3dRatPt3RoAt (p : BitVec 64) (pt : VkCad3dRatPt3Model)
    (m : Mem 64) : Prop :=
  vkCad3dInI64 pt.xQ ∧ vkCad3dInI64 pt.yQ ∧ vkCad3dInI64 pt.zQ ∧ pt.q < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.xQ) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.yQ) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pt.zQ) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 pt.q)

/-- Owned 32-byte `BrepVkcad3dRatPt3` slot at `p`. -/
@[expose] public def VkCad3dRatPt3Slot (p : BitVec 64) (m : Mem 64) : Prop :=
  VkCad3dWord64Slots p 4 m

/-- Field-range invariant for 128-byte `BrepVkabSurf`. -/
@[expose] public def VkCad3dSurfInRange (s : VkabSurfModel) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind < 2 ^ 32 ∧ s.frameScale < 2 ^ 64 ∧
  vkCad3dInI64 s.cx ∧ vkCad3dInI64 s.cy ∧ vkCad3dInI64 s.cz ∧
  vkCad3dInI64 s.ux ∧ vkCad3dInI64 s.uy ∧ vkCad3dInI64 s.uz ∧
  vkCad3dInI64 s.vx ∧ vkCad3dInI64 s.vy ∧ vkCad3dInI64 s.vz ∧
  vkCad3dInI64 s.wx ∧ vkCad3dInI64 s.wy ∧ vkCad3dInI64 s.wz ∧
  vkCad3dInI64 s.r1 ∧ vkCad3dInI64 s.r2

/-- Read-only 128-byte `BrepVkabSurf` at `p`. -/
@[expose] public def VkCad3dSurfRoAt (p : BitVec 64) (s : VkabSurfModel) (m : Mem 64) : Prop :=
  VkCad3dSurfInRange s ∧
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

/-- Read-only 64-byte `BrepVkabCsgNode` at `p`. -/
@[expose] public def VkCad3dCsgNodeRoAt (p : BitVec 64) (nd : VkabCsgNodeModel)
    (m : Mem 64) : Prop :=
  nd.op < 2 ^ 64 ∧ nd.leftIdx < 2 ^ 64 ∧ nd.rightIdx < 2 ^ 64 ∧ nd.hasSlab < 2 ^ 64 ∧
  vkCad3dInI64 nd.zLo ∧ vkCad3dInI64 nd.zHi ∧
  loadVal m i64 p = some (BitVec.ofNat 64 nd.op) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 nd.leftIdx) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 nd.rightIdx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 nd.hasSlab) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 nd.zLo) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 nd.zHi)

/-- Read-only 32-byte `BrepVkabSolidDesc` + backing arrays at `p`. -/
@[expose] public def VkCad3dSolidDescRoAt (p : BitVec 64) (sol : VkabSolidDescModel)
    (m : Mem 64) : Prop :=
  ∃ sPtr nPtr : BitVec 64,
    sPtr ≠ 0#64 ∧ nPtr ≠ 0#64 ∧
    sol.surfs.length < 2 ^ 56 ∧ sol.nodes.length < 2 ^ 57 ∧
    loadVal m i64 p = some sPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 sol.surfs.length) ∧
    loadVal m i64 (p + 16#64) = some nPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 sol.nodes.length) ∧
    (∀ (i : Nat) (hi : i < sol.surfs.length),
      sPtr + BitVec.ofNat 64 (128 * i) ≠ 0#64 ∧
      VkCad3dSurfRoAt (sPtr + BitVec.ofNat 64 (128 * i)) (sol.surfs[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sol.nodes.length),
      VkCad3dCsgNodeRoAt (nPtr + BitVec.ofNat 64 (64 * i)) (sol.nodes[i]'hi) m)

/-! ## 2. Stage-1 & Stage-2 Layout Predicates (`RatEvent`, `ProjInfo`, `Fiber2D`, `BaseCell2D`) -/

/-- Read-only 32-byte `BrepVkcad3dRatEvent` at `p`. -/
@[expose] public def VkCad3dRatEventRoAt (p : BitVec 64) (e : VkCad3dRatEventModel)
    (m : Mem 64) : Prop :=
  vkCad3dInI64 e.num ∧ e.den < 2 ^ 64 ∧ e.srcMask < 2 ^ 64 ∧ e.kind < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 e.num) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 e.den) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 e.srcMask) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 e.kind)

/-- Owned 32-byte `BrepVkcad3dRatEvent` at `p`. -/
@[expose] public def VkCad3dRatEventAt (p : BitVec 64) (e : VkCad3dRatEventModel)
    (m : Mem 64) : Prop :=
  vkCad3dInI64 e.num ∧ e.den < 2 ^ 64 ∧ e.srcMask < 2 ^ 64 ∧ e.kind < 2 ^ 64 ∧
  (cell64 p (BitVec.ofInt 64 e.num) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 e.den) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 e.srcMask) ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 e.kind)) m

/-- Owned contiguous array of 32-byte `BrepVkcad3dRatEvent`s. -/
@[expose] public def VkCad3dRatEventArrayAt (base : BitVec 64) :
    List VkCad3dRatEventModel → Mem 64 → Prop
  | [] => emp
  | e :: rest => VkCad3dRatEventAt base e ⋆ VkCad3dRatEventArrayAt (base + 32#64) rest

/-- Writable uninitialized `n` 32-byte `BrepVkcad3dRatEvent` slots. -/
@[expose] public def VkCad3dRatEventSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkCad3dWord64Slots base 4 ⋆ VkCad3dRatEventSlots (base + 32#64) n

/-- Owned 48-byte `BrepVkcad3dProjInfo` at `p`. -/
@[expose] public def VkCad3dProjInfoAt (p : BitVec 64) (pi : VkCad3dProjInfoModel)
    (m : Mem 64) : Prop :=
  vkCad3dInI64 pi.a2 ∧ vkCad3dInI64 pi.b2 ∧ pi.nEmitted < 2 ^ 64 ∧
  pi.hasRadPlane < 2 ^ 64 ∧ vkCad3dInI64 pi.radNum ∧ pi.radDen < 2 ^ 64 ∧
  (cell64 p (BitVec.ofInt 64 pi.a2) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 pi.b2) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 pi.nEmitted) ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 pi.hasRadPlane) ⋆
   cell64 (p + 32#64) (BitVec.ofInt 64 pi.radNum) ⋆
   cell64 (p + 40#64) (BitVec.ofNat 64 pi.radDen)) m

/-- Writable uninitialized 48-byte `BrepVkcad3dProjInfo` slot at `p`. -/
@[expose] public def VkCad3dProjInfoSlot (p : BitVec 64) (m : Mem 64) : Prop :=
  VkCad3dWord64Slots p 6 m

/-- Owned 48-byte `BrepVkcad3dEventBuf` header at `p`. -/
@[expose] public def VkCad3dEventBufAt (p evPtr projPtr : BitVec 64) (cap cnt p0 p1 : Nat)
    (m : Mem 64) : Prop :=
  cap < 2 ^ 64 ∧ cnt < 2 ^ 64 ∧ p0 < 2 ^ 64 ∧ p1 < 2 ^ 64 ∧
  (cell64 p evPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 cnt) ⋆ cell64 (p + 24#64) projPtr ⋆
   cell64 (p + 32#64) (BitVec.ofNat 64 p0) ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 p1)) m

/-- Read-only 32-byte `BrepVkcad3dFiber2DIn` + backing `y_vals[]` at `p`. -/
@[expose] public def VkCad3dFiber2DRoAt (p : BitVec 64) (fi : VkCad3dFiber2DInModel)
    (m : Mem 64) : Prop :=
  ∃ yPtr : BitVec 64,
    vkCad3dInI64 fi.sxQ ∧ fi.dimX < 2 ^ 64 ∧ fi.yVals.length < 2 ^ 60 ∧
    (fi.yVals.length > 0 → yPtr ≠ 0#64) ∧
    loadVal m i64 p = some (BitVec.ofInt 64 fi.sxQ) ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 fi.dimX) ∧
    loadVal m i64 (p + 16#64) = some yPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 fi.yVals.length) ∧
    ∀ (k : Nat) (hk : k < fi.yVals.length),
      vkCad3dInI64 (fi.yVals[k]'hk) ∧
      loadVal m i64 (yPtr + BitVec.ofNat 64 (8 * k)) = some (BitVec.ofInt 64 (fi.yVals[k]'hk))

/-- Owned 32-byte `BrepAtotalBaseCell2D` at `p`. -/
@[expose] public def VkCad3dBaseCell2DAt (p : BitVec 64) (b : AtotalBaseCell2DModel)
    (m : Mem 64) : Prop :=
  b.baseId < 2 ^ 32 ∧ b.dim2 < 2 ^ 32 ∧ b.stackFirst < 2 ^ 32 ∧
  b.stackLen < 2 ^ 32 ∧ b.cad2dCell < 2 ^ 32 ∧ b.pad < 2 ^ 64 ∧
  (array (t := i32) p
     [ BitVec.ofNat 32 b.baseId, BitVec.ofNat 32 b.dim2, BitVec.ofNat 32 b.stackFirst,
       BitVec.ofNat 32 b.stackLen, BitVec.ofNat 32 b.cad2dCell, b.flags ] ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 b.pad)) m

/-- Read-only 32-byte `BrepAtotalBaseCell2D` at `p`. -/
@[expose] public def VkCad3dBaseCell2DRoAt (p : BitVec 64) (b : AtotalBaseCell2DModel)
    (m : Mem 64) : Prop :=
  b.baseId < 2 ^ 32 ∧ b.dim2 < 2 ^ 32 ∧ b.stackFirst < 2 ^ 32 ∧
  b.stackLen < 2 ^ 32 ∧ b.cad2dCell < 2 ^ 32 ∧ b.pad < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 b.baseId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 b.dim2) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 b.stackFirst) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 b.stackLen) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 b.cad2dCell) ∧
  loadVal m i32 (p + 20#64) = some b.flags ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 b.pad)

/-- Owned contiguous array of 32-byte `BrepAtotalBaseCell2D`s. -/
@[expose] public def VkCad3dBaseCell2DArrayAt (base : BitVec 64) :
    List AtotalBaseCell2DModel → Mem 64 → Prop
  | [] => emp
  | b :: rest => VkCad3dBaseCell2DAt base b ⋆ VkCad3dBaseCell2DArrayAt (base + 32#64) rest

/-- Writable uninitialized `n` 32-byte `BrepAtotalBaseCell2D` slots. -/
@[expose] public def VkCad3dBaseCell2DSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ ws : List (BitVec 32), ws.length = 6 ∧ array (t := i32) base ws m) ⋆
              VkCad3dWord64Slots (base + 24#64) 1 ⋆
              VkCad3dBaseCell2DSlots (base + 32#64) n

/-- Owned 48-byte `BrepVkcad3dBaseSample2D` at `p`. -/
@[expose] public def VkCad3dBaseSample2DAt (p : BitVec 64) (s : VkCad3dBaseSample2DModel)
    (m : Mem 64) : Prop :=
  vkCad3dInI64 s.sxQ ∧ vkCad3dInI64 s.syQ ∧ s.q < 2 ^ 64 ∧
  s.fiberIdx < 2 ^ 64 ∧ s.yPos < 2 ^ 64 ∧ s.dim2 < 2 ^ 64 ∧
  (cell64 p (BitVec.ofInt 64 s.sxQ) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 s.syQ) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 s.q) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 s.fiberIdx) ⋆
   cell64 (p + 32#64) (BitVec.ofNat 64 s.yPos) ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 s.dim2)) m

/-- Read-only 48-byte `BrepVkcad3dBaseSample2D` at `p`. -/
@[expose] public def VkCad3dBaseSample2DRoAt (p : BitVec 64) (s : VkCad3dBaseSample2DModel)
    (m : Mem 64) : Prop :=
  vkCad3dInI64 s.sxQ ∧ vkCad3dInI64 s.syQ ∧ s.q < 2 ^ 64 ∧
  s.fiberIdx < 2 ^ 64 ∧ s.yPos < 2 ^ 64 ∧ s.dim2 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 s.sxQ) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.syQ) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 s.q) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 s.fiberIdx) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 s.yPos) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 s.dim2)

/-- Owned contiguous array of 48-byte `BrepVkcad3dBaseSample2D`s. -/
@[expose] public def VkCad3dBaseSample2DArrayAt (base : BitVec 64) :
    List VkCad3dBaseSample2DModel → Mem 64 → Prop
  | [] => emp
  | s :: rest => VkCad3dBaseSample2DAt base s ⋆ VkCad3dBaseSample2DArrayAt (base + 48#64) rest

/-- Writable uninitialized `n` 48-byte `BrepVkcad3dBaseSample2D` slots. -/
@[expose] public def VkCad3dBaseSample2DSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkCad3dWord64Slots base 6 ⋆ VkCad3dBaseSample2DSlots (base + 48#64) n

/-! ## 3. Stage-3 & Stage-4 Layout Predicates (`ZStack`, `CadCell3`, `Adj`, `Sheet`, `Bnd`) -/

/-- Read-only 16-byte `BrepVkcad3dZStackIn` + backing `roots[]` at `p`. -/
@[expose] public def VkCad3dZStackRoAt (p : BitVec 64) (zs : VkCad3dZStackInModel)
    (m : Mem 64) : Prop :=
  ∃ rPtr : BitVec 64,
    zs.roots.length < 2 ^ 59 ∧ (zs.roots.length > 0 → rPtr ≠ 0#64) ∧
    loadVal m i64 p = some rPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 zs.roots.length) ∧
    ∀ (i : Nat) (hi : i < zs.roots.length),
      let r := zs.roots[i]'hi
      vkCad3dInI64 r.zVal ∧ r.surfId < 2 ^ 64 ∧
      loadVal m i64 (rPtr + BitVec.ofNat 64 (16 * i)) = some (BitVec.ofInt 64 r.zVal) ∧
      loadVal m i64 (rPtr + BitVec.ofNat 64 (16 * i) + 8#64) = some (BitVec.ofNat 64 r.surfId)

/-- Field-range invariant for 64-byte `BrepAtotalCadCell3`. -/
@[expose] public def VkCad3dCell3InRange (c : AtotalCadCell3Model) : Prop :=
  c.cellId < 2 ^ 32 ∧ c.baseId < 2 ^ 32 ∧ c.stackPos < 2 ^ 32 ∧ c.isSection < 2 ^ 32 ∧
  vkCad3dInI32 c.sigmaA ∧ vkCad3dInI32 c.sigmaB ∧ c.inA < 2 ^ 32 ∧ c.inB < 2 ^ 32 ∧
  vkCad3dInI64 c.zLo ∧ vkCad3dInI64 c.zHi ∧ c.surfId < 2 ^ 32 ∧
  c.keep3d < 2 ^ 32 ∧ c.inClosure < 2 ^ 32

/-- Read-only 64-byte `BrepAtotalCadCell3` at `p`. -/
@[expose] public def VkCad3dCell3RoAt (p : BitVec 64) (c : AtotalCadCell3Model)
    (m : Mem 64) : Prop :=
  VkCad3dCell3InRange c ∧
  loadVal m i32 p = some (BitVec.ofNat 32 c.cellId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 c.baseId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 c.stackPos) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 c.isSection) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofInt 32 c.sigmaA) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofInt 32 c.sigmaB) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 c.inA) ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 c.inB) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 c.zLo) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 c.zHi) ∧
  loadVal m i32 (p + 48#64) = some (BitVec.ofNat 32 c.surfId) ∧
  loadVal m i32 (p + 52#64) = some (BitVec.ofNat 32 c.keep3d) ∧
  loadVal m i32 (p + 56#64) = some (BitVec.ofNat 32 c.inClosure) ∧
  loadVal m i32 (p + 60#64) = some c.flags

/-- Owned 64-byte `BrepAtotalCadCell3` at `p`. -/
@[expose] public def VkCad3dCell3At (p : BitVec 64) (c : AtotalCadCell3Model)
    (m : Mem 64) : Prop :=
  VkCad3dCell3InRange c ∧
  (array (t := i32) p
     [ BitVec.ofNat 32 c.cellId, BitVec.ofNat 32 c.baseId, BitVec.ofNat 32 c.stackPos,
       BitVec.ofNat 32 c.isSection, BitVec.ofInt 32 c.sigmaA, BitVec.ofInt 32 c.sigmaB,
       BitVec.ofNat 32 c.inA, BitVec.ofNat 32 c.inB ] ⋆
   cell64 (p + 32#64) (BitVec.ofInt 64 c.zLo) ⋆
   cell64 (p + 40#64) (BitVec.ofInt 64 c.zHi) ⋆
   array (t := i32) (p + 48#64)
     [ BitVec.ofNat 32 c.surfId, BitVec.ofNat 32 c.keep3d,
       BitVec.ofNat 32 c.inClosure, c.flags ]) m

/-- Owned contiguous array of 64-byte `BrepAtotalCadCell3`s. -/
@[expose] public def VkCad3dCell3ArrayAt (base : BitVec 64) :
    List AtotalCadCell3Model → Mem 64 → Prop
  | [] => emp
  | c :: rest => VkCad3dCell3At base c ⋆ VkCad3dCell3ArrayAt (base + 64#64) rest

/-- Writable uninitialized `n` 64-byte `BrepAtotalCadCell3` slots. -/
@[expose] public def VkCad3dCell3Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ ws1 ws2 : List (BitVec 32), ws1.length = 8 ∧ ws2.length = 4 ∧
      (array (t := i32) base ws1 ⋆ VkCad3dWord64Slots (base + 32#64) 2 ⋆
       array (t := i32) (base + 48#64) ws2) m) ⋆ VkCad3dCell3Slots (base + 64#64) n

/-- Read-only 32-byte `BrepAtotalCadAdj` at `p`. -/
@[expose] public def VkCad3dAdjRoAt (p : BitVec 64) (a : AtotalCadAdjModel)
    (m : Mem 64) : Prop :=
  a.lowCell < 2 ^ 32 ∧ a.openCell < 2 ^ 32 ∧ a.adjKind < 2 ^ 32 ∧
  a.pad0 < 2 ^ 64 ∧ a.pad1 < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 a.lowCell) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 a.openCell) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 a.adjKind) ∧
  loadVal m i32 (p + 12#64) = some a.flags ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 a.pad0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 a.pad1)

/-- Owned 32-byte `BrepAtotalCadAdj` at `p`. -/
@[expose] public def VkCad3dAdjAt (p : BitVec 64) (a : AtotalCadAdjModel) (m : Mem 64) : Prop :=
  a.lowCell < 2 ^ 32 ∧ a.openCell < 2 ^ 32 ∧ a.adjKind < 2 ^ 32 ∧
  a.pad0 < 2 ^ 64 ∧ a.pad1 < 2 ^ 64 ∧
  (array (t := i32) p
     [ BitVec.ofNat 32 a.lowCell, BitVec.ofNat 32 a.openCell,
       BitVec.ofNat 32 a.adjKind, a.flags ] ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 a.pad0) ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 a.pad1)) m

/-- Owned contiguous array of 32-byte `BrepAtotalCadAdj`s. -/
@[expose] public def VkCad3dAdjArrayAt (base : BitVec 64) :
    List AtotalCadAdjModel → Mem 64 → Prop
  | [] => emp
  | a :: rest => VkCad3dAdjAt base a ⋆ VkCad3dAdjArrayAt (base + 32#64) rest

/-- Writable uninitialized `n` 32-byte `BrepAtotalCadAdj` slots. -/
@[expose] public def VkCad3dAdjSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ ws : List (BitVec 32), ws.length = 4 ∧ array (t := i32) base ws m) ⋆
              VkCad3dWord64Slots (base + 16#64) 2 ⋆ VkCad3dAdjSlots (base + 32#64) n

/-- Read-only 32-byte `BrepAtotalSheet` at `p`. -/
@[expose] public def VkCad3dSheetRoAt (p : BitVec 64) (s : AtotalSheetModel)
    (m : Mem 64) : Prop :=
  s.sheetId < 2 ^ 32 ∧ s.cellId < 2 ^ 32 ∧ s.surfId < 2 ^ 32 ∧
  s.cellBelow < 2 ^ 32 ∧ s.cellAbove < 2 ^ 32 ∧ s.uvLoopId < 2 ^ 32 ∧ s.pad < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 s.sheetId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 s.cellId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 s.surfId) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 s.cellBelow) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 s.cellAbove) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 s.uvLoopId) ∧
  loadVal m i32 (p + 24#64) = some s.flags ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 s.pad)

/-- Owned 32-byte `BrepAtotalSheet` at `p`. -/
@[expose] public def VkCad3dSheetAt (p : BitVec 64) (s : AtotalSheetModel) (m : Mem 64) : Prop :=
  s.sheetId < 2 ^ 32 ∧ s.cellId < 2 ^ 32 ∧ s.surfId < 2 ^ 32 ∧
  s.cellBelow < 2 ^ 32 ∧ s.cellAbove < 2 ^ 32 ∧ s.uvLoopId < 2 ^ 32 ∧ s.pad < 2 ^ 32 ∧
  array (t := i32) p
    [ BitVec.ofNat 32 s.sheetId, BitVec.ofNat 32 s.cellId, BitVec.ofNat 32 s.surfId,
      BitVec.ofNat 32 s.cellBelow, BitVec.ofNat 32 s.cellAbove, BitVec.ofNat 32 s.uvLoopId,
      s.flags, BitVec.ofNat 32 s.pad ] m

/-- Owned contiguous array of 32-byte `BrepAtotalSheet`s. -/
@[expose] public def VkCad3dSheetArrayAt (base : BitVec 64) :
    List AtotalSheetModel → Mem 64 → Prop
  | [] => emp
  | s :: rest => VkCad3dSheetAt base s ⋆ VkCad3dSheetArrayAt (base + 32#64) rest

/-- Writable uninitialized `n` 32-byte `u32[8]` slots (shared for `Sheet`/`BndFace`/`PinchTwin`). -/
@[expose] public def VkCad3dU32x8Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ ws : List (BitVec 32), ws.length = 8 ∧ array (t := i32) base ws m) ⋆
              VkCad3dU32x8Slots (base + 32#64) n

/-- Owned 32-byte `BrepAtotalBndFace` at `p`. -/
@[expose] public def VkCad3dBndFaceAt (p : BitVec 64) (f : AtotalBndFaceModel)
    (m : Mem 64) : Prop :=
  f.outId < 2 ^ 32 ∧ f.sheetId < 2 ^ 32 ∧ f.surfId < 2 ^ 32 ∧
  f.cellIn < 2 ^ 32 ∧ f.cellOut < 2 ^ 32 ∧ vkCad3dInI32 f.orient ∧ f.uvLoopId < 2 ^ 32 ∧
  array (t := i32) p
    [ BitVec.ofNat 32 f.outId, BitVec.ofNat 32 f.sheetId, BitVec.ofNat 32 f.surfId,
      BitVec.ofNat 32 f.cellIn, BitVec.ofNat 32 f.cellOut, BitVec.ofInt 32 f.orient,
      BitVec.ofNat 32 f.uvLoopId, f.flags ] m

/-- Owned contiguous array of 32-byte `BrepAtotalBndFace`s. -/
@[expose] public def VkCad3dBndFaceArrayAt (base : BitVec 64) :
    List AtotalBndFaceModel → Mem 64 → Prop
  | [] => emp
  | f :: rest => VkCad3dBndFaceAt base f ⋆ VkCad3dBndFaceArrayAt (base + 32#64) rest

/-- Owned 32-byte `BrepAtotalPinchTwin` at `p`. -/
@[expose] public def VkCad3dPinchTwinAt (p : BitVec 64) (t : AtotalPinchTwinModel)
    (m : Mem 64) : Prop :=
  t.branchId < 2 ^ 32 ∧ t.slotIdx < 2 ^ 32 ∧ t.sectorIdx < 2 ^ 32 ∧ t.faceId < 2 ^ 32 ∧
  t.twinSlot < 2 ^ 32 ∧ t.twinSec < 2 ^ 32 ∧ t.shellPair < 2 ^ 32 ∧ vkCad3dInI32 t.orient ∧
  array (t := i32) p
    [ BitVec.ofNat 32 t.branchId, BitVec.ofNat 32 t.slotIdx, BitVec.ofNat 32 t.sectorIdx,
      BitVec.ofNat 32 t.faceId, BitVec.ofNat 32 t.twinSlot, BitVec.ofNat 32 t.twinSec,
      BitVec.ofNat 32 t.shellPair, BitVec.ofInt 32 t.orient ] m

/-- Owned contiguous array of 32-byte `BrepAtotalPinchTwin`s. -/
@[expose] public def VkCad3dPinchTwinArrayAt (base : BitVec 64) :
    List AtotalPinchTwinModel → Mem 64 → Prop
  | [] => emp
  | t :: rest => VkCad3dPinchTwinAt base t ⋆ VkCad3dPinchTwinArrayAt (base + 32#64) rest

/-- Read-only 128-byte `BrepAtotalJetSector` at `p`. -/
@[expose] public def VkCad3dJetSectorRoAt (p : BitVec 64) (s : AtotalJetSectorModel)
    (m : Mem 64) : Prop :=
  vkCad3dInI64 s.tx ∧ vkCad3dInI64 s.ty ∧ s.jetC.length = 8 ∧
  (∀ k : Nat, k < 8 → vkCad3dInI64 (s.jetC.getD k 0)) ∧
  s.jetOrd < 2 ^ 32 ∧ s.surfId < 2 ^ 32 ∧ s.sideFlag < 2 ^ 32 ∧
  s.cellBelow < 2 ^ 32 ∧ s.cellAbove < 2 ^ 32 ∧ s.faceId < 2 ^ 32 ∧
  s.orientBit < 2 ^ 32 ∧ s.branchId < 2 ^ 32 ∧ s.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 s.tx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.ty) ∧
  (∀ k : Nat, k < 8 →
    loadVal m i64 (p + 16#64 + BitVec.ofNat 64 (8 * k)) =
      some (BitVec.ofInt 64 (s.jetC.getD k 0))) ∧
  loadVal m i32 (p + 80#64) = some (BitVec.ofNat 32 s.jetOrd) ∧
  loadVal m i32 (p + 84#64) = some (BitVec.ofNat 32 s.surfId) ∧
  loadVal m i32 (p + 88#64) = some (BitVec.ofNat 32 s.sideFlag) ∧
  loadVal m i32 (p + 92#64) = some (BitVec.ofNat 32 s.cellBelow) ∧
  loadVal m i32 (p + 96#64) = some (BitVec.ofNat 32 s.cellAbove) ∧
  loadVal m i32 (p + 100#64) = some (BitVec.ofNat 32 s.faceId) ∧
  loadVal m i32 (p + 104#64) = some (BitVec.ofNat 32 s.orientBit) ∧
  loadVal m i32 (p + 108#64) = some s.flags ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 s.branchId) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 s.pad)

/-- Read-only 32-byte `BrepAtotalBranch` at `p`. -/
@[expose] public def VkCad3dBranchRoAt (p : BitVec 64) (b : AtotalBranchModel)
    (m : Mem 64) : Prop :=
  b.branchId < 2 ^ 32 ∧ b.sectorFirst < 2 ^ 32 ∧ b.sectorDeg < 2 ^ 32 ∧
  b.v0 < 2 ^ 32 ∧ b.v1 < 2 ^ 32 ∧ b.pad < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 b.branchId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 b.sectorFirst) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 b.sectorDeg) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 b.v0) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 b.v1) ∧
  loadVal m i32 (p + 20#64) = some b.flags ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 b.pad)

/-- Read-only 32-byte `BrepAtotalVertStar` at `p`. -/
@[expose] public def VkCad3dVertStarRoAt (p : BitVec 64) (v : AtotalVertStarModel)
    (m : Mem 64) : Prop :=
  v.vertId < 2 ^ 32 ∧ v.surfValence < 2 ^ 32 ∧ v.incFirst < 2 ^ 32 ∧
  v.incCount < 2 ^ 32 ∧ v.vertKind < 2 ^ 32 ∧ v.pad < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 v.vertId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 v.surfValence) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 v.incFirst) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 v.incCount) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 v.vertKind) ∧
  loadVal m i32 (p + 20#64) = some v.flags ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 v.pad)

/-- Read-only 32-byte `BrepAtotalVertIncid` at `p`. -/
@[expose] public def VkCad3dVertIncidRoAt (p : BitVec 64) (inc : AtotalVertIncidModel)
    (m : Mem 64) : Prop :=
  inc.vertId < 2 ^ 32 ∧ inc.branchId < 2 ^ 32 ∧ inc.sheetId < 2 ^ 32 ∧
  inc.dirIn < 2 ^ 32 ∧ inc.pairIdx < 2 ^ 32 ∧ inc.pad < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 inc.vertId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 inc.branchId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 inc.sheetId) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 inc.dirIn) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 inc.pairIdx) ∧
  loadVal m i32 (p + 20#64) = some inc.flags ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 inc.pad)

/-- Read-only 112-byte `BrepVkcad3dRegIn` header + backing arrays at `p`. -/
@[expose] public def VkCad3dRegInRoAt (p : BitVec 64)
    (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel)
    (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel)
    (verts : List AtotalVertStarModel) (incids : List AtotalVertIncidModel)
    (op : Nat) (m : Mem 64) : Prop :=
  ∃ aPtr sPtr bPtr scPtr vPtr iPtr : BitVec 64,
    (adjs.length > 0 → aPtr ≠ 0#64) ∧ (sheets.length > 0 → sPtr ≠ 0#64) ∧
    (branches.length > 0 → bPtr ≠ 0#64) ∧ (sectors.length > 0 → scPtr ≠ 0#64) ∧
    (verts.length > 0 → vPtr ≠ 0#64) ∧ (incids.length > 0 → iPtr ≠ 0#64) ∧
    adjs.length < 2 ^ 58 ∧ sheets.length < 2 ^ 58 ∧ branches.length < 2 ^ 58 ∧
    sectors.length < 2 ^ 56 ∧ verts.length < 2 ^ 58 ∧ incids.length < 2 ^ 58 ∧ op < 2 ^ 64 ∧
    loadVal m i64 p = some aPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 adjs.length) ∧
    loadVal m i64 (p + 16#64) = some sPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 sheets.length) ∧
    loadVal m i64 (p + 32#64) = some bPtr ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 branches.length) ∧
    loadVal m i64 (p + 48#64) = some scPtr ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 sectors.length) ∧
    loadVal m i64 (p + 64#64) = some vPtr ∧
    loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 verts.length) ∧
    loadVal m i64 (p + 80#64) = some iPtr ∧
    loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 incids.length) ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 op) ∧
    (∀ (i : Nat) (hi : i < adjs.length),
      VkCad3dAdjRoAt (aPtr + BitVec.ofNat 64 (32 * i)) (adjs[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sheets.length),
      VkCad3dSheetRoAt (sPtr + BitVec.ofNat 64 (32 * i)) (sheets[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < branches.length),
      VkCad3dBranchRoAt (bPtr + BitVec.ofNat 64 (32 * i)) (branches[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sectors.length),
      VkCad3dJetSectorRoAt (scPtr + BitVec.ofNat 64 (128 * i)) (sectors[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < verts.length),
      VkCad3dVertStarRoAt (vPtr + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < incids.length),
      VkCad3dVertIncidRoAt (iPtr + BitVec.ofNat 64 (32 * i)) (incids[i]'hi) m)

/-- Owned 64-byte `BrepVkcad3dRegOut` header at `p`. -/
@[expose] public def VkCad3dRegOutHdrAt (p bfPtr twPtr : BitVec 64)
    (bCap nBnd tCap nTw nKill pad : Nat) (m : Mem 64) : Prop :=
  bCap < 2 ^ 64 ∧ nBnd < 2 ^ 64 ∧ tCap < 2 ^ 64 ∧ nTw < 2 ^ 64 ∧
  nKill < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
  (cell64 p bfPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 bCap) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 nBnd) ⋆ cell64 (p + 24#64) twPtr ⋆
   cell64 (p + 32#64) (BitVec.ofNat 64 tCap) ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 nTw) ⋆
   cell64 (p + 48#64) (BitVec.ofNat 64 nKill) ⋆ cell64 (p + 56#64) (BitVec.ofNat 64 pad)) m

/-! ## 4. Group 4 Layout Predicates (`PrimDesc`, `PolyShell`/`Bsp3D`/`Pbt`, `Seg2D`/`Loop2D`) -/

/-- Read-only 192-byte `BrepVkcad3dPrimDesc` at `p`. -/
@[expose] public def VkCad3dPrimDescRoAt (p : BitVec 64) (d : VkCad3dPrimDescModel)
    (m : Mem 64) : Prop :=
  d.kind < 2 ^ 64 ∧ d.frameScale < 2 ^ 64 ∧
  vkCad3dInI64 d.cx ∧ vkCad3dInI64 d.cy ∧ vkCad3dInI64 d.cz ∧
  vkCad3dInI64 d.ux ∧ vkCad3dInI64 d.uy ∧ vkCad3dInI64 d.uz ∧
  vkCad3dInI64 d.vx ∧ vkCad3dInI64 d.vy ∧ vkCad3dInI64 d.vz ∧
  vkCad3dInI64 d.wx ∧ vkCad3dInI64 d.wy ∧ vkCad3dInI64 d.wz ∧
  vkCad3dInI64 d.r1 ∧ vkCad3dInI64 d.r2 ∧ vkCad3dInI64 d.z0 ∧ vkCad3dInI64 d.z1 ∧
  vkCad3dInI64 d.bminX ∧ vkCad3dInI64 d.bminY ∧ vkCad3dInI64 d.bminZ ∧
  vkCad3dInI64 d.bmaxX ∧ vkCad3dInI64 d.bmaxY ∧ vkCad3dInI64 d.bmaxZ ∧
  loadVal m i64 p = some (BitVec.ofNat 64 d.kind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 d.frameScale) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 d.cx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 d.cy) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 d.cz) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 d.ux) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 d.uy) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 d.uz) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 d.vx) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 d.vy) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 d.vz) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 d.wx) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 d.wy) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 d.wz) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 d.r1) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 d.r2) ∧
  loadVal m i64 (p + 128#64) = some (BitVec.ofInt 64 d.z0) ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofInt 64 d.z1) ∧
  loadVal m i64 (p + 144#64) = some (BitVec.ofInt 64 d.bminX) ∧
  loadVal m i64 (p + 152#64) = some (BitVec.ofInt 64 d.bminY) ∧
  loadVal m i64 (p + 160#64) = some (BitVec.ofInt 64 d.bminZ) ∧
  loadVal m i64 (p + 168#64) = some (BitVec.ofInt 64 d.bmaxX) ∧
  loadVal m i64 (p + 176#64) = some (BitVec.ofInt 64 d.bmaxY) ∧
  loadVal m i64 (p + 184#64) = some (BitVec.ofInt 64 d.bmaxZ)

/-- Owned 32-byte `BrepVkcad3dPbtNum` at `p`. -/
@[expose] public def VkCad3dPbtNumAt (p : BitVec 64) (n : VkCad3dPbtNumModel)
    (m : Mem 64) : Prop :=
  n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64 ∧
  (cell64 p (BitVec.ofNat 64 n.off) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n.len) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 n.neg) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 n.pad)) m

/-- Owned 128-byte `BrepVkcad3dPbtHomPt` at `p`. -/
@[expose] public def VkCad3dPbtHomPtAt (p : BitVec 64) (v : VkCad3dPbtHomPtModel)
    (m : Mem 64) : Prop :=
  (VkCad3dPbtNumAt p v.x ⋆ VkCad3dPbtNumAt (p + 32#64) v.y ⋆
   VkCad3dPbtNumAt (p + 64#64) v.z ⋆ VkCad3dPbtNumAt (p + 96#64) v.w) m

/-- Owned contiguous array of 128-byte `BrepVkcad3dPbtHomPt`s. -/
@[expose] public def VkCad3dPbtHomPtArrayAt (base : BitVec 64) :
    List VkCad3dPbtHomPtModel → Mem 64 → Prop
  | [] => emp
  | v :: rest => VkCad3dPbtHomPtAt base v ⋆ VkCad3dPbtHomPtArrayAt (base + 128#64) rest

/-- Writable uninitialized `n` 128-byte `BrepVkcad3dPbtHomPt` slots. -/
@[expose] public def VkCad3dPbtHomPtSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkCad3dWord64Slots base 16 ⋆ VkCad3dPbtHomPtSlots (base + 128#64) n

/-- Owned 128-byte `BrepVkcad3dPbtPlane` at `p`. -/
@[expose] public def VkCad3dPbtPlaneAt (p : BitVec 64) (pl : VkCad3dPbtPlaneModel)
    (m : Mem 64) : Prop :=
  (VkCad3dPbtNumAt p pl.a ⋆ VkCad3dPbtNumAt (p + 32#64) pl.b ⋆
   VkCad3dPbtNumAt (p + 64#64) pl.c ⋆ VkCad3dPbtNumAt (p + 96#64) pl.d) m

/-- Owned contiguous array of 128-byte `BrepVkcad3dPbtPlane`s. -/
@[expose] public def VkCad3dPbtPlaneArrayAt (base : BitVec 64) :
    List VkCad3dPbtPlaneModel → Mem 64 → Prop
  | [] => emp
  | pl :: rest => VkCad3dPbtPlaneAt base pl ⋆ VkCad3dPbtPlaneArrayAt (base + 128#64) rest

/-- Owned 64-byte `BrepVkcad3dPbtBspNode` at `p`. -/
@[expose] public def VkCad3dPbtBspNodeAt (p : BitVec 64) (nd : VkCad3dPbtBspNodeModel)
    (m : Mem 64) : Prop :=
  nd.isLeaf < 2 ^ 64 ∧ nd.solid < 2 ^ 64 ∧ nd.planeId < 2 ^ 64 ∧
  nd.childNeg < 2 ^ 64 ∧ nd.childPos < 2 ^ 64 ∧
  (cell64 p (BitVec.ofNat 64 nd.isLeaf) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 nd.solid) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 nd.planeId) ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 nd.childNeg) ⋆
   cell64 (p + 32#64) (BitVec.ofNat 64 nd.childPos) ⋆
   cell64 (p + 40#64) 0#64 ⋆ cell64 (p + 48#64) 0#64 ⋆ cell64 (p + 56#64) 0#64) m

/-- Owned contiguous array of 64-byte `BrepVkcad3dPbtBspNode`s. -/
@[expose] public def VkCad3dPbtBspNodeArrayAt (base : BitVec 64) :
    List VkCad3dPbtBspNodeModel → Mem 64 → Prop
  | [] => emp
  | nd :: rest => VkCad3dPbtBspNodeAt base nd ⋆ VkCad3dPbtBspNodeArrayAt (base + 64#64) rest

/-- Owned 64-byte `BrepVkcad3dPbtPoly` at `p`. -/
@[expose] public def VkCad3dPbtPolyAt (p : BitVec 64) (po : VkCad3dPbtPolyModel)
    (m : Mem 64) : Prop :=
  po.planeId < 2 ^ 64 ∧ po.vStart < 2 ^ 64 ∧ po.vCount < 2 ^ 64 ∧
  po.srcSolid < 2 ^ 64 ∧ po.faceId < 2 ^ 64 ∧ po.flipped < 2 ^ 64 ∧
  (cell64 p (BitVec.ofNat 64 po.planeId) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 po.vStart) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 po.vCount) ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 po.srcSolid) ⋆
   cell64 (p + 32#64) (BitVec.ofNat 64 po.faceId) ⋆
   cell64 (p + 40#64) (BitVec.ofNat 64 po.flipped) ⋆
   cell64 (p + 48#64) 0#64 ⋆ cell64 (p + 56#64) 0#64) m

/-- Owned contiguous array of 64-byte `BrepVkcad3dPbtPoly`s. -/
@[expose] public def VkCad3dPbtPolyArrayAt (base : BitVec 64) :
    List VkCad3dPbtPolyModel → Mem 64 → Prop
  | [] => emp
  | po :: rest => VkCad3dPbtPolyAt base po ⋆ VkCad3dPbtPolyArrayAt (base + 64#64) rest

/-- Writable uninitialized `n` 64-byte `u64[8]` slots. -/
@[expose] public def VkCad3dU64x8Slots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkCad3dWord64Slots base 8 ⋆ VkCad3dU64x8Slots (base + 64#64) n

/-- Owned 32-byte `BrepVkcad3dPbtArena` header + backing limb buffer at `arPtr`. -/
@[expose] public def VkCad3dPbtArenaAt (arPtr limbsPtr tmpPtr : BitVec 64)
    (limbs : List Nat) (cap : Nat) (m : Mem 64) : Prop :=
  limbs.length ≤ cap ∧ cap < 2 ^ 60 ∧ limbsPtr ≠ 0#64 ∧
  (cell64 arPtr limbsPtr ⋆ cell64 (arPtr + 8#64) (BitVec.ofNat 64 limbs.length) ⋆
   cell64 (arPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ cell64 (arPtr + 24#64) tmpPtr ⋆
   VkCad3dWord64ArrayAt limbsPtr limbs ⋆
   VkCad3dWord64Slots (limbsPtr + BitVec.ofNat 64 (8 * limbs.length)) (cap - limbs.length)) m

/-- Read-only `BrepVkcad3dPromoteIn` bundle + backing shell/BSP arrays at `p`. -/
@[expose] public def VkCad3dPromoteInRoAt (p : BitVec 64) (hdr : VkCad3dPolyHdrModel)
    (verts : List VkCad3dPolyVertModel) (surfs : List VkCad3dPolySurfModel)
    (faces : List VkCad3dPolyFaceModel) (loops : List VkCad3dPolyLoopModel)
    (hes : List VkCad3dPolyHeModel) (bspNodes : List VkCad3dBspNodeModel)
    (vCap sCap fCap lCap hCap solidId : Nat) (m : Mem 64) : Prop :=
  ∃ hPtr bPtr bnPtr vp sp fp lp hp : BitVec 64,
    hPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ bnPtr ≠ 0#64 ∧
    vp ≠ 0#64 ∧ sp ≠ 0#64 ∧ fp ≠ 0#64 ∧ lp ≠ 0#64 ∧ hp ≠ 0#64 ∧
    verts.length = hdr.nVerts ∧ surfs.length = hdr.nSurfs ∧ faces.length = hdr.nFaces ∧
    loops.length = hdr.nLoops ∧ hes.length = hdr.nHes ∧
    vCap < 2 ^ 64 ∧ sCap < 2 ^ 64 ∧ fCap < 2 ^ 64 ∧ lCap < 2 ^ 64 ∧ hCap < 2 ^ 64 ∧
    hdr.nVerts < 2 ^ 58 ∧ hdr.nSurfs < 2 ^ 57 ∧ hdr.nFaces < 2 ^ 58 ∧
    hdr.nLoops < 2 ^ 58 ∧ hdr.nHes < 2 ^ 57 ∧ bspNodes.length < 2 ^ 57 ∧ solidId < 2 ^ 64 ∧
    loadVal m i64 p = some hPtr ∧ loadVal m i64 (p + 8#64) = some bPtr ∧
    loadVal m i64 (p + 16#64) = some bnPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 bspNodes.length) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 solidId) ∧
    loadVal m i64 hPtr = some (BitVec.ofNat 64 hdr.nVerts) ∧
    loadVal m i64 (hPtr + 8#64) = some (BitVec.ofNat 64 hdr.nSurfs) ∧
    loadVal m i64 (hPtr + 16#64) = some (BitVec.ofNat 64 hdr.nFaces) ∧
    loadVal m i64 (hPtr + 24#64) = some (BitVec.ofNat 64 hdr.nLoops) ∧
    loadVal m i64 (hPtr + 32#64) = some (BitVec.ofNat 64 hdr.nHes) ∧
    loadVal m i64 bPtr = some vp ∧ loadVal m i64 (bPtr + 8#64) = some (BitVec.ofNat 64 vCap) ∧
    loadVal m i64 (bPtr + 16#64) = some sp ∧
    loadVal m i64 (bPtr + 24#64) = some (BitVec.ofNat 64 sCap) ∧
    loadVal m i64 (bPtr + 32#64) = some fp ∧
    loadVal m i64 (bPtr + 40#64) = some (BitVec.ofNat 64 fCap) ∧
    loadVal m i64 (bPtr + 48#64) = some lp ∧
    loadVal m i64 (bPtr + 56#64) = some (BitVec.ofNat 64 lCap) ∧
    loadVal m i64 (bPtr + 64#64) = some hp ∧
    loadVal m i64 (bPtr + 72#64) = some (BitVec.ofNat 64 hCap) ∧
    (∀ (i : Nat) (hi : i < verts.length),
      let v := verts[i]'hi
      vkCad3dInI64 v.x ∧ vkCad3dInI64 v.y ∧ vkCad3dInI64 v.z ∧ vkCad3dInI64 v.w ∧
      loadVal m i64 (vp + BitVec.ofNat 64 (32 * i)) = some (BitVec.ofInt 64 v.x) ∧
      loadVal m i64 (vp + BitVec.ofNat 64 (32 * i) + 8#64) = some (BitVec.ofInt 64 v.y) ∧
      loadVal m i64 (vp + BitVec.ofNat 64 (32 * i) + 16#64) = some (BitVec.ofInt 64 v.z) ∧
      loadVal m i64 (vp + BitVec.ofNat 64 (32 * i) + 24#64) = some (BitVec.ofInt 64 v.w)) ∧
    (∀ (i : Nat) (hi : i < surfs.length),
      let s := surfs[i]'hi
      vkCad3dInI64 s.p0 ∧ vkCad3dInI64 s.p1 ∧ vkCad3dInI64 s.p2 ∧
      vkCad3dInI64 s.p3 ∧ vkCad3dInI64 s.orient ∧
      loadVal m i64 (sp + BitVec.ofNat 64 (64 * i) + 8#64) = some (BitVec.ofInt 64 s.p0) ∧
      loadVal m i64 (sp + BitVec.ofNat 64 (64 * i) + 16#64) = some (BitVec.ofInt 64 s.p1) ∧
      loadVal m i64 (sp + BitVec.ofNat 64 (64 * i) + 24#64) = some (BitVec.ofInt 64 s.p2) ∧
      loadVal m i64 (sp + BitVec.ofNat 64 (64 * i) + 32#64) = some (BitVec.ofInt 64 s.p3) ∧
      loadVal m i64 (sp + BitVec.ofNat 64 (64 * i) + 40#64) = some (BitVec.ofInt 64 s.orient)) ∧
    (∀ (i : Nat) (hi : i < faces.length),
      let f := faces[i]'hi
      f.surfId < 2 ^ 64 ∧ f.firstLoop < 2 ^ 64 ∧ f.nLoops < 2 ^ 64 ∧
      loadVal m i64 (fp + BitVec.ofNat 64 (32 * i)) = some (BitVec.ofNat 64 f.surfId) ∧
      loadVal m i64 (fp + BitVec.ofNat 64 (32 * i) + 8#64) = some (BitVec.ofNat 64 f.firstLoop) ∧
      loadVal m i64 (fp + BitVec.ofNat 64 (32 * i) + 16#64) = some (BitVec.ofNat 64 f.nLoops)) ∧
    (∀ (i : Nat) (hi : i < loops.length),
      let l := loops[i]'hi
      l.firstHe < 2 ^ 64 ∧ l.nHes < 2 ^ 64 ∧
      loadVal m i64 (lp + BitVec.ofNat 64 (32 * i) + 8#64) = some (BitVec.ofNat 64 l.firstHe) ∧
      loadVal m i64 (lp + BitVec.ofNat 64 (32 * i) + 16#64) = some (BitVec.ofNat 64 l.nHes)) ∧
    (∀ (i : Nat) (hi : i < hes.length),
      let h := hes[i]'hi
      h.v0 < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
      loadVal m i64 (hp + BitVec.ofNat 64 (48 * i)) = some (BitVec.ofNat 64 h.v0) ∧
      loadVal m i64 (hp + BitVec.ofNat 64 (48 * i) + 24#64) = some (BitVec.ofNat 64 h.next)) ∧
    (∀ (i : Nat) (hi : i < bspNodes.length),
      let b := bspNodes[i]'hi
      vkCad3dInI64 b.a ∧ vkCad3dInI64 b.b ∧ vkCad3dInI64 b.c ∧ vkCad3dInI64 b.d ∧
      b.isLeaf < 2 ^ 64 ∧ b.solid < 2 ^ 64 ∧ b.childNeg < 2 ^ 64 ∧ b.childPos < 2 ^ 64 ∧
      loadVal m i64 (bnPtr + BitVec.ofNat 64 (64 * i)) = some (BitVec.ofInt 64 b.a) ∧
      loadVal m i64 (bnPtr + BitVec.ofNat 64 (64 * i) + 8#64) = some (BitVec.ofInt 64 b.b) ∧
      loadVal m i64 (bnPtr + BitVec.ofNat 64 (64 * i) + 16#64) = some (BitVec.ofInt 64 b.c) ∧
      loadVal m i64 (bnPtr + BitVec.ofNat 64 (64 * i) + 24#64) = some (BitVec.ofInt 64 b.d) ∧
      loadVal m i64 (bnPtr + BitVec.ofNat 64 (64 * i) + 32#64) = some (BitVec.ofNat 64 b.isLeaf) ∧
      loadVal m i64 (bnPtr + BitVec.ofNat 64 (64 * i) + 40#64) = some (BitVec.ofNat 64 b.solid) ∧
      loadVal m i64 (bnPtr + BitVec.ofNat 64 (64 * i) + 48#64) =
        some (BitVec.ofNat 64 b.childNeg) ∧
      loadVal m i64 (bnPtr + BitVec.ofNat 64 (64 * i) + 56#64) =
        some (BitVec.ofNat 64 b.childPos))

/-- Read-only view of `BrepVkcad3dPolyBufs.{verts,hes}` + elements for `promote_loop_verts`. -/
@[expose] public def VkCad3dPromoteLoopBufsRoAt (bPtr : BitVec 64)
    (verts : List VkCad3dPolyVertModel) (hes : List VkCad3dPolyHeModel) (m : Mem 64) : Prop :=
  ∃ vp hp : BitVec 64,
    vp ≠ 0#64 ∧ hp ≠ 0#64 ∧ verts.length < 2 ^ 58 ∧ hes.length < 2 ^ 57 ∧
    loadVal m i64 bPtr = some vp ∧ loadVal m i64 (bPtr + 64#64) = some hp ∧
    (∀ (i : Nat) (hi : i < verts.length),
      let v := verts[i]'hi
      vkCad3dInI64 v.x ∧ vkCad3dInI64 v.y ∧ vkCad3dInI64 v.z ∧ vkCad3dInI64 v.w ∧
      loadVal m i64 (vp + BitVec.ofNat 64 (32 * i)) = some (BitVec.ofInt 64 v.x) ∧
      loadVal m i64 (vp + BitVec.ofNat 64 (32 * i) + 8#64) = some (BitVec.ofInt 64 v.y) ∧
      loadVal m i64 (vp + BitVec.ofNat 64 (32 * i) + 16#64) = some (BitVec.ofInt 64 v.z) ∧
      loadVal m i64 (vp + BitVec.ofNat 64 (32 * i) + 24#64) = some (BitVec.ofInt 64 v.w)) ∧
    (∀ (i : Nat) (hi : i < hes.length),
      let h := hes[i]'hi
      h.v0 < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
      loadVal m i64 (hp + BitVec.ofNat 64 (48 * i)) = some (BitVec.ofNat 64 h.v0) ∧
      loadVal m i64 (hp + BitVec.ofNat 64 (48 * i) + 24#64) = some (BitVec.ofNat 64 h.next))

/-- Read-only 80-byte `BrepVkcad3dSeg2D` at `p`. -/
@[expose] public def VkCad3dSeg2DRoAt (p : BitVec 64) (s : VkCad3dSeg2DModel)
    (m : Mem 64) : Prop :=
  s.kind < 2 ^ 64 ∧ s.loopId < 2 ^ 64 ∧
  vkCad3dInI64 s.x0 ∧ vkCad3dInI64 s.y0 ∧ vkCad3dInI64 s.x1 ∧ vkCad3dInI64 s.y1 ∧
  vkCad3dInI64 s.cx ∧ vkCad3dInI64 s.cy ∧ vkCad3dInI64 s.r ∧ s.ccw < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 s.kind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 s.loopId) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.x0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.y0) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.x1) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.y1) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.cx) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 s.cy) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 s.r) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 s.ccw)

/-- Read-only 32-byte `BrepVkcad3dLoop2D` at `p`. -/
@[expose] public def VkCad3dLoop2DRoAt (p : BitVec 64) (l : VkCad3dLoop2DModel)
    (m : Mem 64) : Prop :=
  l.segStart < 2 ^ 64 ∧ l.segCount < 2 ^ 64 ∧ l.isHole < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 l.segStart) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 l.segCount) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 l.isHole)

/-! ## 5. Group 1 Specs (`1`–`6`, 100% Tier-1 Full Functional) -/

/-- 1. `brep_vkcad3d_umul64_hi`: exact unsigned 64×64 high word. -/
@[expose] public def vkCad3dUmul64HiSpec : Spec [i64, i64] [i64] :=
  fun (ua, ub, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkCad3dUmul64Hi ua.toNat ub.toNat), ()) m

/-- 2. `brep_vkcad3d_mul128_hi`: exact signed 64×64 high word. -/
@[expose] public def vkCad3dMul128HiSpec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkCad3dMul128Hi a.toInt b.toInt), ()) m

/-- 3. `brep_vkcad3d_cmp_mul128`: exact `sign(a*b - c*d) ∈ {-1, 0, +1}`. -/
@[expose] public def vkCad3dCmpMul128Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (a, b, c, d, ()) m Q _ =>
    Q (BitVec.ofInt 64 (vkCad3dCmpMul128 a.toInt b.toInt c.toInt d.toInt), ()) m

/-- 4. `brep_vkcad3d_check_surf`: returns `1` iff `VkabSurfValid s`, else `3`. -/
@[expose] public def vkCad3dCheckSurfSpec : Spec [i64] [i64] :=
  fun (sPtr, ()) m Q _ =>
    (sPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (sPtr ≠ 0#64 ∧ ∃ s : VkabSurfModel, VkCad3dSurfRoAt sPtr s m ∧
      ∀ rc : BitVec 64,
        (rc = BitVec.ofNat 64 vkCad3dOk ∨ rc = BitVec.ofNat 64 vkCad3dErrDegenerate) →
        (rc = BitVec.ofNat 64 vkCad3dOk ↔ VkabSurfValid s) →
        Q (rc, ()) m)

/-- 5. `brep_vkcad3d_eval_surf_sign_q`: exact sign at `(px/q, py/q, pz/q)` (`1 ≤ q ≤ 4`). -/
@[expose] public def vkCad3dEvalSurfSignQSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (sPtr, px, py, pz, qBv, inwBv, ()) m Q _ =>
    ((sPtr = 0#64 ∨ qBv = 0#64 ∨ qBv.toNat > vkCad3dMaxQ ∨ inwBv.toNat > 1) ∧
      Q (BitVec.ofInt 64 vkCad3dEvalErr, ()) m) ∨
    (sPtr ≠ 0#64 ∧ 1 ≤ qBv.toNat ∧ qBv.toNat ≤ vkCad3dMaxQ ∧ inwBv.toNat ≤ 1 ∧
      ∃ s : VkabSurfModel, VkCad3dSurfRoAt sPtr s m ∧
        let ok := VkabSurfValid s ∧
          vkCad3dInScaledQ qBv.toNat px.toInt ∧
          vkCad3dInScaledQ qBv.toNat py.toInt ∧
          vkCad3dInScaledQ qBv.toNat pz.toInt
        ∀ res : BitVec 64,
          (ok → res = BitVec.ofInt 64
            (vkCad3dSurfEvalSignQ s px.toInt py.toInt pz.toInt qBv.toNat inwBv.toNat)) →
          (¬ ok → res = BitVec.ofInt 64 vkCad3dEvalErr) →
          Q (res, ()) m)

/-- 6. `brep_vkcad3d_classify_csg_q`: exact bottom-up CSG sign `{-1, 0, +1}` at `pt`. -/
@[expose] public def vkCad3dClassifyCsgQSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (solPtr, ptPtr, scrPtr, scrCapBv, outPtr, ()) m Q _ =>
    ((solPtr = 0#64 ∨ ptPtr = 0#64 ∨ scrPtr = 0#64 ∨ outPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (solPtr ≠ 0#64 ∧ ptPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (sol : VkabSolidDescModel) (pt : VkCad3dRatPt3Model) (R : Mem 64 → Prop),
        (VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆ VkCad3dWord64Slots outPtr 1 ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 → VkCad3dSolidDescRoAt solPtr sol m1 ∧ VkCad3dRatPt3RoAt ptPtr pt m1) ∧
        let ok := VkCad3dSolidDescValid sol ∧ vkCad3dRatPt3Valid pt ∧
          sol.nodes.length ≤ scrCapBv.toNat
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
          (rc = 1#64 ↔ ok) →
          (rc = 1#64 →
            (VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆
             cell64 outPtr (BitVec.ofInt 64 (vkCad3dClassifyCsgQ sol pt)) ⋆ R) m') →
          (rc ≠ 1#64 →
            (VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆ VkCad3dWord64Slots outPtr 1 ⋆ R) m') →
          Q (rc, ()) m')

/-! ## 6. Group 2 Specs (`7`–`10`, 100% Tier-1 Full Functional) -/

/-- 7. `brep_vkcad3d_project_z_pair`: exact pairwise z-projection & critical x-events. -/
@[expose] public def vkCad3dProjectZPairSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (saPtr, sbPtr, evPtr, evCapBv, infoPtr, ()) m Q _ =>
    ((saPtr = 0#64 ∨ sbPtr = 0#64 ∨ evPtr = 0#64 ∨ infoPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (saPtr ≠ 0#64 ∧ sbPtr ≠ 0#64 ∧ evPtr ≠ 0#64 ∧ infoPtr ≠ 0#64 ∧
      ∃ (sa sb : VkabSurfModel) (R : Mem 64 → Prop),
        evCapBv.toNat < 2 ^ 58 ∧
        (VkCad3dRatEventSlots evPtr evCapBv.toNat ⋆ VkCad3dProjInfoSlot infoPtr ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 → VkCad3dSurfRoAt saPtr sa m1 ∧ VkCad3dSurfRoAt sbPtr sb m1) ∧
        let evs := vkCad3dProjectZPairEvents sa sb
        let info := vkCad3dProjectZPairInfo sa sb
        let ok := VkabSurfValid sa ∧ VkabSurfValid sb ∧ evs.length ≤ evCapBv.toNat
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
          (rc = 1#64 ↔ ok) →
          (rc = 1#64 →
            (VkCad3dRatEventArrayAt evPtr evs ⋆
             VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * evs.length))
               (evCapBv.toNat - evs.length) ⋆
             VkCad3dProjInfoAt infoPtr info ⋆ R) m') →
          (rc ≠ 1#64 → m' = m) →
          Q (rc, ()) m')

/-- 8. `brep_vkcad3d_collect_x_events`: exact full solid-pair x-event collector. -/
@[expose] public def vkCad3dCollectXEventsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (aPtr, bPtr, exPtr, nExBv, bufPtr, ()) m Q _ =>
    ((aPtr = 0#64 ∨ bPtr = 0#64 ∨ bufPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ bufPtr ≠ 0#64 ∧
      ∃ (solA solB : VkabSolidDescModel) (extra : List VkCad3dRatEventModel)
        (evPtr projPtr : BitVec 64) (cap initCnt p0 p1 : Nat) (R : Mem 64 → Prop),
        evPtr ≠ 0#64 ∧ projPtr ≠ 0#64 ∧ (extra.length > 0 → exPtr ≠ 0#64) ∧
        nExBv.toNat = extra.length ∧ cap < 2 ^ 58 ∧ evPtr.toNat + 32 * cap < 2 ^ 64 ∧
        (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
         VkCad3dRatEventSlots evPtr cap ⋆ VkCad3dProjInfoSlot projPtr ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 →
          VkCad3dSolidDescRoAt aPtr solA m1 ∧ VkCad3dSolidDescRoAt bPtr solB m1 ∧
          ∀ (k : Nat) (hk : k < extra.length),
            VkCad3dRatEventRoAt (exPtr + BitVec.ofNat 64 (32 * k)) (extra[k]'hk) m1) ∧
        let res := vkCad3dCollectXEvents solA solB extra
        let ok := 1 ≤ solA.surfs.length ∧ solA.surfs.length ≤ vkCad3dMaxSurfsProj ∧
          1 ≤ solB.surfs.length ∧ solB.surfs.length ≤ vkCad3dMaxSurfsProj ∧
          extra.length ≤ vkCad3dMaxEvents ∧ cap ≤ vkCad3dMaxEvents ∧
          (∀ s ∈ solA.surfs, VkabSurfValid s) ∧ (∀ s ∈ solB.surfs, VkabSurfValid s) ∧
          (∀ e ∈ extra, vkCad3dRatEventValid e) ∧ res.length ≤ cap
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
          (rc = 1#64 ↔ ok) →
          (rc = 1#64 →
            (VkCad3dEventBufAt bufPtr evPtr projPtr cap res.length p0 p1 ⋆
             VkCad3dRatEventArrayAt evPtr res ⋆
             VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * res.length))
               (cap - res.length) ⋆ VkCad3dProjInfoSlot projPtr ⋆ R) m') →
          (rc ≠ 1#64 →
            (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
             VkCad3dRatEventSlots evPtr cap ⋆ VkCad3dProjInfoSlot projPtr ⋆ R) m') →
          Q (rc, ()) m')

/-- 9. `brep_vkcad3d_sort_dedup_events`: exact 128-bit in-place sort & deduplication. -/
@[expose] public def vkCad3dSortDedupEventsSpec : Spec [i64] [i64] :=
  fun (bufPtr, ()) m Q _ =>
    (bufPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (bufPtr ≠ 0#64 ∧
      ∃ (evPtr projPtr : BitVec 64) (evs : List VkCad3dRatEventModel)
        (cap p0 p1 : Nat) (R : Mem 64 → Prop),
        evPtr ≠ 0#64 ∧ evs.length ≤ cap ∧ cap < 2 ^ 58 ∧
        (VkCad3dEventBufAt bufPtr evPtr projPtr cap evs.length p0 p1 ⋆
         VkCad3dRatEventArrayAt evPtr evs ⋆
         VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * evs.length))
           (cap - evs.length) ⋆ R) m ∧
        let res := vkCad3dSortDedupEvents evs
        let ok := 1 ≤ evs.length ∧ cap ≤ vkCad3dMaxEvents ∧
          ∀ e ∈ evs, vkCad3dRatEventValid e
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 3#64) →
          (rc = 1#64 ↔ ok) →
          (rc = 1#64 →
            (VkCad3dEventBufAt bufPtr evPtr projPtr cap res.length p0 p1 ⋆
             VkCad3dRatEventArrayAt evPtr res ⋆
             VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * res.length))
               (cap - res.length) ⋆ R) m') →
          (rc ≠ 1#64 → m' = m) →
          Q (rc, ()) m')

/-- 10. `brep_vkcad3d_build_base_2d`: exact `1D → 2D` base complex & `q = 2` samples. -/
@[expose] public def vkCad3dBuildBase2DSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (fPtr, nFBv, bOutPtr, sOutPtr, capBv, nOutPtr, ()) m Q _ =>
    ((fPtr = 0#64 ∨ bOutPtr = 0#64 ∨ sOutPtr = 0#64 ∨ nOutPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (fPtr ≠ 0#64 ∧ bOutPtr ≠ 0#64 ∧ sOutPtr ≠ 0#64 ∧ nOutPtr ≠ 0#64 ∧
      ∃ (fibers : List VkCad3dFiber2DInModel) (R : Mem 64 → Prop),
        nFBv.toNat = fibers.length ∧ capBv.toNat < 2 ^ 58 ∧
        (VkCad3dBaseCell2DSlots bOutPtr capBv.toNat ⋆
         VkCad3dBaseSample2DSlots sOutPtr capBv.toNat ⋆
         VkCad3dWord64Slots nOutPtr 1 ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 →
          ∀ (f : Nat) (hf : f < fibers.length),
            VkCad3dFiber2DRoAt (fPtr + BitVec.ofNat 64 (32 * f)) (fibers[f]'hf) m1) ∧
        let res := vkCad3dBuildBase2D fibers
        let ok := VkCad3dFibersValid fibers ∧ capBv.toNat ≤ vkCad3dMaxBase ∧
          res.1.length ≤ capBv.toNat
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
          (rc = 1#64 ↔ ok) →
          (rc = 1#64 →
            (VkCad3dBaseCell2DArrayAt bOutPtr res.1 ⋆
             VkCad3dBaseCell2DSlots (bOutPtr + BitVec.ofNat 64 (32 * res.1.length))
               (capBv.toNat - res.1.length) ⋆
             VkCad3dBaseSample2DArrayAt sOutPtr res.2 ⋆
             VkCad3dBaseSample2DSlots (sOutPtr + BitVec.ofNat 64 (48 * res.2.length))
               (capBv.toNat - res.2.length) ⋆
             cell64 nOutPtr (BitVec.ofNat 64 res.1.length) ⋆ R) m') →
          (rc ≠ 1#64 → m' = m) →
          Q (rc, ()) m')

/-! ## 7. Group 3 Specs (`11`–`16`, 100% Tier-1 Full Functional) -/

/-- Owned 112-byte `BrepVkcad3dLiftCtx` header at `p`. -/
@[expose] public def VkCad3dLiftCtxHdrAt (p aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr
    ptPtr sgnPtr : BitVec 64) (nBase cCap sCap lastLen pad : Nat) (m : Mem 64) : Prop :=
  nBase < 2 ^ 64 ∧ cCap < 2 ^ 64 ∧ sCap < 2 ^ 64 ∧ lastLen < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
  (cell64 p aPtr ⋆ cell64 (p + 8#64) bPtr ⋆ cell64 (p + 16#64) basePtr ⋆
   cell64 (p + 24#64) sampPtr ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nBase) ⋆
   cell64 (p + 40#64) zPtr ⋆ cell64 (p + 48#64) c3Ptr ⋆
   cell64 (p + 56#64) (BitVec.ofNat 64 cCap) ⋆ cell64 (p + 64#64) scrPtr ⋆
   cell64 (p + 72#64) (BitVec.ofNat 64 sCap) ⋆ cell64 (p + 80#64) ptPtr ⋆
   cell64 (p + 88#64) sgnPtr ⋆ cell64 (p + 96#64) (BitVec.ofNat 64 lastLen) ⋆
   cell64 (p + 104#64) (BitVec.ofNat 64 pad)) m

/-- 11. `brep_vkcad3d_lift_one_stack`: exact cylindrical stack lifting & CSG classification. -/
@[expose] public def vkCad3dLiftOneStackSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, bIdxBv, sfBv, ()) m Q _ =>
    (ctxPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (ctxPtr ≠ 0#64 ∧
      ∃ (aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr : BitVec 64)
        (solA solB : VkabSolidDescModel) (base : List AtotalBaseCell2DModel)
        (samps : List VkCad3dBaseSample2DModel) (zStacks : List VkCad3dZStackInModel)
        (cCap sCap lastLen pad : Nat) (R : Mem 64 → Prop),
        aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ basePtr ≠ 0#64 ∧ sampPtr ≠ 0#64 ∧ zPtr ≠ 0#64 ∧
        c3Ptr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧ ptPtr ≠ 0#64 ∧ sgnPtr ≠ 0#64 ∧ sgnPtr + 8#64 ≠ 0#64 ∧
        samps.length = base.length ∧ zStacks.length = base.length ∧
        cCap < 2 ^ 57 ∧ sfBv.toNat ≤ cCap ∧
        (VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
           base.length cCap sCap lastLen pad ⋆
         VkCad3dBaseCell2DArrayAt basePtr base ⋆
         VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)) (cCap - sfBv.toNat) ⋆
         VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
         VkCad3dWord64Slots sgnPtr 2 ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 →
          VkCad3dSolidDescRoAt aPtr solA m1 ∧ VkCad3dSolidDescRoAt bPtr solB m1 ∧
          (∀ (i : Nat) (hi : i < samps.length),
            VkCad3dBaseSample2DRoAt (sampPtr + BitVec.ofNat 64 (48 * i)) (samps[i]'hi) m1) ∧
          (∀ (i : Nat) (hi : i < zStacks.length),
            VkCad3dZStackRoAt (zPtr + BitVec.ofNat 64 (16 * i)) (zStacks[i]'hi) m1)) ∧
        let bIdx := bIdxBv.toNat
        let sm := samps.getD bIdx default
        let zs := zStacks.getD bIdx default
        let sl := 2 * zs.roots.length + 1
        let preOk := 1 ≤ base.length ∧ base.length ≤ vkCad3dMaxBase ∧ bIdx < base.length ∧
          cCap ≤ vkCad3dMaxCells ∧ sm.q = 2 ∧
          (-32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
          (-32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768 ∧
          VkCad3dZStackValid zs ∧ sfBv.toNat + sl ≤ cCap ∧
          (zs.roots.length > 0 →
            VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
            solA.nodes.length ≤ sCap ∧ solB.nodes.length ≤ sCap)
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
          (rc = 1#64 ↔
            preOk ∧ (vkCad3dLiftOneStack solA solB sm zs bIdx sfBv.toNat).isSome) →
          (rc = 1#64 →
            ∃ cs : List AtotalCadCell3Model,
              vkCad3dLiftOneStack solA solB sm zs bIdx sfBv.toNat = some cs ∧
              cs.length = sl ∧
              let bc := base.getD bIdx default
              let base' := base.set bIdx { bc with stackFirst := sfBv.toNat, stackLen := sl }
              (VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
                 base.length cCap sCap sl pad ⋆
               VkCad3dBaseCell2DArrayAt basePtr base' ⋆
               VkCad3dCell3ArrayAt (c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)) cs ⋆
               VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * (sfBv.toNat + sl)))
                 (cCap - (sfBv.toNat + sl)) ⋆
               VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
               VkCad3dWord64Slots sgnPtr 2 ⋆ R) m') →
          (rc ≠ 1#64 →
            (VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
               base.length cCap sCap lastLen pad ⋆
             VkCad3dBaseCell2DArrayAt basePtr base ⋆
             VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)) (cCap - sfBv.toNat) ⋆
             VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
             VkCad3dWord64Slots sgnPtr 2 ⋆ R) m') →
          Q (rc, ()) m')

/-- Owned 96-byte `BrepVkcad3dAdjSheetOut` header at `p`. -/
@[expose] public def VkCad3dAdjSheetOutHdrAt (p aPtr sPtr eaPtr esPtr : BitVec 64)
    (aCap nA sCap nS nEa nEs p0 p1 : Nat) (m : Mem 64) : Prop :=
  aCap < 2 ^ 64 ∧ nA < 2 ^ 64 ∧ sCap < 2 ^ 64 ∧ nS < 2 ^ 64 ∧
  nEa < 2 ^ 64 ∧ nEs < 2 ^ 64 ∧ p0 < 2 ^ 64 ∧ p1 < 2 ^ 64 ∧
  (cell64 p aPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 aCap) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 nA) ⋆ cell64 (p + 24#64) sPtr ⋆
   cell64 (p + 32#64) (BitVec.ofNat 64 sCap) ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 nS) ⋆
   cell64 (p + 48#64) eaPtr ⋆ cell64 (p + 56#64) (BitVec.ofNat 64 nEa) ⋆
   cell64 (p + 64#64) esPtr ⋆ cell64 (p + 72#64) (BitVec.ofNat 64 nEs) ⋆
   cell64 (p + 80#64) (BitVec.ofNat 64 p0) ⋆ cell64 (p + 88#64) (BitVec.ofNat 64 p1)) m

/-- Stack-partition validity checked by `brep_vkcad3d_build_adjs_and_sheets`. -/
@[expose] public def VkCad3dBasePartitionOk (base : List AtotalBaseCell2DModel)
    (nCells : Nat) : Prop :=
  1 ≤ base.length ∧ base.length ≤ vkCad3dMaxBase ∧
  1 ≤ nCells ∧ nCells ≤ vkCad3dMaxCells ∧
  (∀ (b : Nat) (hb : b < base.length),
    let bc := base[b]'hb
    bc.baseId = b ∧ bc.dim2 ≤ 2 ∧ bc.flags = atotalFlagActive ∧
    bc.stackFirst = atotalStackPrefixSum base b ∧
    1 ≤ bc.stackLen ∧ bc.stackLen % 2 = 1 ∧ bc.stackFirst + bc.stackLen ≤ nCells) ∧
  atotalStackPrefixSum base base.length = nCells

/-- 12a. Internal `brep_vkcad3d_validate_adjs_sheets`: read-only partition/extra/cap validator. -/
@[expose] public def vkCad3dValidateAdjsSheetsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (basePtr, nbBv, c3Ptr, ncBv, outPtr, ()) m Q _ =>
    ((basePtr = 0#64 ∨ c3Ptr = 0#64 ∨ outPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkCad3dErrCertFail, ()) m) ∨
    (basePtr ≠ 0#64 ∧ c3Ptr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
        (exAdjs : List AtotalCadAdjModel) (exSheets : List AtotalSheetModel)
        (aPtr sPtr eaPtr esPtr : BitVec 64) (aCap initNa sCap initNs p0 p1 : Nat)
        (R : Mem 64 → Prop),
        nbBv.toNat = base.length ∧ ncBv.toNat = cells.length ∧
        aCap < 2 ^ 58 ∧ sCap < 2 ^ 58 ∧
        (exAdjs.length > 0 → eaPtr ≠ 0#64) ∧ (exSheets.length > 0 → esPtr ≠ 0#64) ∧
        (aCap > 0 → aPtr ≠ 0#64) ∧ (sCap > 0 → sPtr ≠ 0#64) ∧
        (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
           exAdjs.length exSheets.length p0 p1 ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 →
          (∀ (b : Nat) (hb : b < base.length),
            VkCad3dBaseCell2DRoAt (basePtr + BitVec.ofNat 64 (32 * b)) (base[b]'hb) m1) ∧
          (∀ (c : Nat) (hc : c < cells.length),
            VkCad3dCell3RoAt (c3Ptr + BitVec.ofNat 64 (64 * c)) (cells[c]'hc) m1) ∧
          (∀ (i : Nat) (hi : i < exAdjs.length),
            VkCad3dAdjRoAt (eaPtr + BitVec.ofNat 64 (32 * i)) (exAdjs[i]'hi) m1) ∧
          (∀ (i : Nat) (hi : i < exSheets.length),
            VkCad3dSheetRoAt (esPtr + BitVec.ofNat 64 (32 * i)) (exSheets[i]'hi) m1)) ∧
        let res := vkCad3dBuildAdjsAndSheets base cells exAdjs exSheets
        let ok := VkCad3dBasePartitionOk base cells.length ∧
          VkCad3dExtraAdjsValid base cells exAdjs ∧
          (∀ (a : Nat) (ha : a < exAdjs.length),
            (cells.getD (exAdjs[a]'ha).lowCell default).baseId < base.length) ∧
          VkCad3dExtraSheetsValid cells.length exSheets ∧
          aCap ≤ vkCad3dMaxAdjs ∧ sCap ≤ vkCad3dMaxSheets ∧
          res.1.length ≤ aCap ∧ res.2.length ≤ sCap
        ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ ok) → Q (rc, ()) m)

/-- 12. `brep_vkcad3d_build_adjs_and_sheets`: exact lower-dim closure adjs & 2D sheets. -/
@[expose] public def vkCad3dBuildAdjsAndSheetsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (basePtr, nbBv, c3Ptr, ncBv, outPtr, ()) m Q _ =>
    ((basePtr = 0#64 ∨ c3Ptr = 0#64 ∨ outPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkCad3dErrCertFail, ()) m) ∨
    (basePtr ≠ 0#64 ∧ c3Ptr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
        (exAdjs : List AtotalCadAdjModel) (exSheets : List AtotalSheetModel)
        (aPtr sPtr eaPtr esPtr : BitVec 64) (aCap initNa sCap initNs p0 p1 : Nat)
        (R : Mem 64 → Prop),
        nbBv.toNat = base.length ∧ ncBv.toNat = cells.length ∧
        aCap < 2 ^ 58 ∧ sCap < 2 ^ 58 ∧
        (exAdjs.length > 0 → eaPtr ≠ 0#64) ∧ (exSheets.length > 0 → esPtr ≠ 0#64) ∧
        (aCap > 0 → aPtr ≠ 0#64) ∧ (sCap > 0 → sPtr ≠ 0#64) ∧
        (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
           exAdjs.length exSheets.length p0 p1 ⋆
         VkCad3dAdjSlots aPtr aCap ⋆ VkCad3dU32x8Slots sPtr sCap ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 →
          (∀ (b : Nat) (hb : b < base.length),
            VkCad3dBaseCell2DRoAt (basePtr + BitVec.ofNat 64 (32 * b)) (base[b]'hb) m1) ∧
          (∀ (c : Nat) (hc : c < cells.length),
            VkCad3dCell3RoAt (c3Ptr + BitVec.ofNat 64 (64 * c)) (cells[c]'hc) m1) ∧
          (∀ (i : Nat) (hi : i < exAdjs.length),
            VkCad3dAdjRoAt (eaPtr + BitVec.ofNat 64 (32 * i)) (exAdjs[i]'hi) m1) ∧
          (∀ (i : Nat) (hi : i < exSheets.length),
            VkCad3dSheetRoAt (esPtr + BitVec.ofNat 64 (32 * i)) (exSheets[i]'hi) m1)) ∧
        let res := vkCad3dBuildAdjsAndSheets base cells exAdjs exSheets
        let ok := VkCad3dBasePartitionOk base cells.length ∧
          VkCad3dExtraAdjsValid base cells exAdjs ∧
          (∀ (a : Nat) (ha : a < exAdjs.length),
            (cells.getD (exAdjs[a]'ha).lowCell default).baseId < base.length) ∧
          VkCad3dExtraSheetsValid cells.length exSheets ∧
          aCap ≤ vkCad3dMaxAdjs ∧ sCap ≤ vkCad3dMaxSheets ∧
          res.1.length ≤ aCap ∧ res.2.length ≤ sCap
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
          (rc = 1#64 ↔ ok) →
          (rc = 1#64 →
            (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap res.1.length sCap
               res.2.length exAdjs.length exSheets.length p0 p1 ⋆
             VkCad3dAdjArrayAt aPtr res.1 ⋆
             VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * res.1.length)) (aCap - res.1.length) ⋆
             VkCad3dSheetArrayAt sPtr res.2 ⋆
             VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * res.2.length))
               (sCap - res.2.length) ⋆ R) m') →
          (rc ≠ 1#64 → m' = m) →
          Q (rc, ()) m')

/-- 13. `brep_vkcad3d_regularize_and_extract`: exact Requicha `cl(int(RawOp))` & 2-chain bnd. -/
@[expose] public def vkCad3dRegularizeAndExtractSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (basePtr, nbBv, c3Ptr, ncBv, rinPtr, routPtr, ()) m Q _ =>
    ((basePtr = 0#64 ∨ c3Ptr = 0#64 ∨ rinPtr = 0#64 ∨ routPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkCad3dErrCertFail, ()) m) ∨
    (basePtr ≠ 0#64 ∧ c3Ptr ≠ 0#64 ∧ rinPtr ≠ 0#64 ∧ routPtr ≠ 0#64 ∧
      ∃ (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
        (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel)
        (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel)
        (verts : List AtotalVertStarModel) (incids : List AtotalVertIncidModel)
        (bfPtr twPtr : BitVec 64) (op bCap initNb tCap initNt initKill pad : Nat)
        (R : Mem 64 → Prop),
        nbBv.toNat = base.length ∧ ncBv.toNat = cells.length ∧
        bCap < 2 ^ 58 ∧ (bCap > 0 → bfPtr ≠ 0#64) ∧
        (VkCad3dCell3ArrayAt c3Ptr cells ⋆
         VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap initNb tCap initNt initKill pad ⋆
         VkCad3dU32x8Slots bfPtr bCap ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 →
          (∀ (b : Nat) (hb : b < base.length),
            VkCad3dBaseCell2DRoAt (basePtr + BitVec.ofNat 64 (32 * b)) (base[b]'hb) m1) ∧
          VkCad3dRegInRoAt rinPtr adjs sheets branches sectors verts incids op m1) ∧
        let cells' := atotalRegularizeBool3D base cells adjs op
        let bnd := atotalExtractRegBoundary cells' sheets
        let killed := vkCad3dCountKilledLow base cells'
        let ok := op ≤ 2 ∧ 1 ≤ base.length ∧ base.length ≤ vkCad3dMaxBase ∧
          1 ≤ cells.length ∧ cells.length ≤ vkCad3dMaxCells ∧
          adjs.length ≤ vkCad3dMaxAdjs ∧ sheets.length ≤ vkCad3dMaxSheets ∧
          bCap ≤ vkCad3dMaxSheets ∧
          (∀ (c : Nat) (hc : c < cells.length),
            (cells[c]'hc).baseId < base.length ∧ (cells[c]'hc).inA ≤ 1 ∧ (cells[c]'hc).inB ≤ 1) ∧
          (∀ (a : Nat) (ha : a < adjs.length),
            (adjs[a]'ha).lowCell < cells.length ∧ (adjs[a]'ha).openCell < cells.length) ∧
          AtotalSheetsWf cells' sheets ∧ bnd.length ≤ bCap
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
          (rc = 1#64 ↔ ok) →
          (rc = 1#64 →
            (VkCad3dCell3ArrayAt c3Ptr cells' ⋆
             VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap bnd.length tCap initNt killed pad ⋆
             VkCad3dBndFaceArrayAt bfPtr bnd ⋆
             VkCad3dU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * bnd.length))
               (bCap - bnd.length) ⋆ R) m') →
          (rc ≠ 1#64 →
            ∃ cs : List AtotalCadCell3Model, cs.length = cells.length ∧
              (VkCad3dCell3ArrayAt c3Ptr cs ⋆
               VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap initNb tCap initNt initKill pad ⋆
               VkCad3dU32x8Slots bfPtr bCap ⋆ R) m') →
          Q (rc, ()) m')

/-- 14. `brep_vkcad3d_jet_lt`: exact order-8 strict contact-jet comparator. -/
@[expose] public def vkCad3dJetLtSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ sa sb : AtotalJetSectorModel,
      VkCad3dJetSectorRoAt aPtr sa m ∧ VkCad3dJetSectorRoAt bPtr sb m ∧
      atotalJetValid sa ∧ atotalJetValid sb ∧
      Q ((if atotalJetLtBool sa sb then 1#64 else 0#64), ()) m

/-- 15a. Internal `brep_vkcad3d_check_branch_rings`: read-only branch ring & cap validator. -/
@[expose] public def vkCad3dCheckBranchRingsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (c3Ptr, ncBv, rinPtr, tCapBv, twPtrU, ()) m Q _ =>
    ∃ (cells : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel)
      (sheets : List AtotalSheetModel) (branches : List AtotalBranchModel)
      (sectors : List AtotalJetSectorModel) (verts : List AtotalVertStarModel)
      (incids : List AtotalVertIncidModel) (op : Nat),
      ncBv.toNat = cells.length ∧ (tCapBv.toNat > 0 → twPtrU ≠ 0#64) ∧
      (∀ (c : Nat) (hc : c < cells.length),
        VkCad3dCell3RoAt (c3Ptr + BitVec.ofNat 64 (64 * c)) (cells[c]'hc) m) ∧
      VkCad3dRegInRoAt rinPtr adjs sheets branches sectors verts incids op m ∧
      let twins := atotalDecomposeAllPinches cells branches sectors
      let ok := 1 ≤ cells.length ∧ cells.length ≤ vkCad3dMaxCells ∧
        sheets.length ≤ atotalMaxSheets ∧ incids.length ≤ atotalMaxIncids ∧
        AtotalBranchesWf branches sectors.length verts.length ∧
        VkCad3dAllBranchRingsWf cells branches sectors ∧
        tCapBv.toNat ≤ vkCad3dMaxSectors ∧ twins.length ≤ tCapBv.toNat
      ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ ok) → Q (rc, ()) m

/-- 15b. Internal `brep_vkcad3d_check_vert_stars`: read-only vertex-star link-balance validator. -/
@[expose] public def vkCad3dCheckVertStarsSpec : Spec [i64, i64, i64] [i64] :=
  fun (c3Ptr, ncBv, rinPtr, ()) m Q _ =>
    ∃ (cells : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel)
      (sheets : List AtotalSheetModel) (branches : List AtotalBranchModel)
      (sectors : List AtotalJetSectorModel) (verts : List AtotalVertStarModel)
      (incids : List AtotalVertIncidModel) (op : Nat),
      ncBv.toNat = cells.length ∧
      1 ≤ cells.length ∧ cells.length ≤ vkCad3dMaxCells ∧
      sheets.length ≤ atotalMaxSheets ∧ branches.length ≤ atotalMaxBranches ∧
      verts.length ≤ atotalMaxVerts ∧ incids.length ≤ atotalMaxIncids ∧
      (∀ (c : Nat) (hc : c < cells.length),
        VkCad3dCell3RoAt (c3Ptr + BitVec.ofNat 64 (64 * c)) (cells[c]'hc) m) ∧
      VkCad3dRegInRoAt rinPtr adjs sheets branches sectors verts incids op m ∧
      ∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ AtotalVertStarsOk cells sheets branches.length verts incids) → Q (rc, ()) m

/-- 15. `brep_vkcad3d_verify_pinch_and_stars`: exact `2k`-sheet pinches & `d ≥ 3` stars. -/
@[expose] public def vkCad3dVerifyPinchAndStarsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (c3Ptr, ncBv, rinPtr, routPtr, ()) m Q _ =>
    ((c3Ptr = 0#64 ∨ rinPtr = 0#64 ∨ routPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkCad3dErrCertFail, ()) m) ∨
    (c3Ptr ≠ 0#64 ∧ rinPtr ≠ 0#64 ∧ routPtr ≠ 0#64 ∧
      ∃ (cells : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel)
        (sheets : List AtotalSheetModel) (branches : List AtotalBranchModel)
        (sectors : List AtotalJetSectorModel) (verts : List AtotalVertStarModel)
        (incids : List AtotalVertIncidModel) (bfPtr twPtr : BitVec 64)
        (op bCap nBnd tCap initNt nKill pad : Nat) (R : Mem 64 → Prop),
        ncBv.toNat = cells.length ∧ tCap < 2 ^ 58 ∧ (tCap > 0 → twPtr ≠ 0#64) ∧
        (VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap nBnd tCap initNt nKill pad ⋆
         VkCad3dU32x8Slots twPtr tCap ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 →
          (∀ (c : Nat) (hc : c < cells.length),
            VkCad3dCell3RoAt (c3Ptr + BitVec.ofNat 64 (64 * c)) (cells[c]'hc) m1) ∧
          VkCad3dRegInRoAt rinPtr adjs sheets branches sectors verts incids op m1) ∧
        let twins := atotalDecomposeAllPinches cells branches sectors
        let ok := 1 ≤ cells.length ∧ cells.length ≤ vkCad3dMaxCells ∧
          AtotalBranchesWf branches sectors.length verts.length ∧
          VkCad3dAllBranchRingsWf cells branches sectors ∧
          AtotalVertStarsOk cells sheets branches.length verts incids ∧
          tCap ≤ vkCad3dMaxSectors ∧ twins.length ≤ tCap
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
          (rc = 1#64 ↔ ok) →
          (rc = 1#64 →
            (VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap nBnd tCap twins.length nKill pad ⋆
             VkCad3dPinchTwinArrayAt twPtr twins ⋆
             VkCad3dU32x8Slots (twPtr + BitVec.ofNat 64 (32 * twins.length))
               (tCap - twins.length) ⋆ R) m') →
          (rc ≠ 1#64 → m' = m) →
          Q (rc, ()) m')

/-- Owned 128-byte `BrepVkcad3dPipelineCtx` header at `p`. -/
@[expose] public def VkCad3dPipelineCtxHdrAt (p fPtr lPtr asPtr riPtr roPtr smPtr evPtr exPtr :
    BitVec 64) (nF bCap nbOut ncOut op nEx fl pad : Nat) (m : Mem 64) : Prop :=
  nF < 2 ^ 64 ∧ bCap < 2 ^ 64 ∧ nbOut < 2 ^ 64 ∧ ncOut < 2 ^ 64 ∧
  op < 2 ^ 64 ∧ nEx < 2 ^ 64 ∧ fl < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
  (cell64 p fPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 nF) ⋆ cell64 (p + 16#64) lPtr ⋆
   cell64 (p + 24#64) asPtr ⋆ cell64 (p + 32#64) riPtr ⋆ cell64 (p + 40#64) roPtr ⋆
   cell64 (p + 48#64) smPtr ⋆ cell64 (p + 56#64) (BitVec.ofNat 64 bCap) ⋆
   cell64 (p + 64#64) (BitVec.ofNat 64 nbOut) ⋆ cell64 (p + 72#64) (BitVec.ofNat 64 ncOut) ⋆
   cell64 (p + 80#64) (BitVec.ofNat 64 op) ⋆ cell64 (p + 88#64) evPtr ⋆
   cell64 (p + 96#64) exPtr ⋆ cell64 (p + 104#64) (BitVec.ofNat 64 nEx) ⋆
   cell64 (p + 112#64) (BitVec.ofNat 64 fl) ⋆ cell64 (p + 120#64) (BitVec.ofNat 64 pad)) m

/-- 16. `brep_vkcad3d_build_and_regularize`: CPS top-level 1-arg pipeline orchestrator spec.
Validates, lifts, regularizes, and verifies **caller-supplied** 2D fiber (`ctx->fibers`), 3D
z-root (`lift_ctx->z_stacks`), and extra adjacency/sheet/branch/vertex topology tables. When
`ctx->ev_buf ≠ NULL`, Stage 1 populates candidate x-events into `ctx->ev_buf`, while Stage 2
reads `ctx->fibers` directly (not `ctx->ev_buf`). Unbounded top/bottom z-sectors default to
outside (`sigma_a = 1, sigma_b = 1, in_a = 0, in_b = 0`). -/
@[expose] public def vkCad3dBuildAndRegularizeSpec : Spec [i64] [i64] :=
  fun (ctxPtr, ()) m Q _ =>
    (ctxPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (ctxPtr ≠ 0#64 ∧ ctxPtr + 64#64 ≠ 0#64 ∧
      ∃ (fPtr lPtr asPtr riPtr roPtr smPtr evPtr exPtr : BitVec 64)
        (nF bCap nbOut ncOut op nEx fl pad : Nat) (R : Mem 64 → Prop),
        (VkCad3dPipelineCtxHdrAt ctxPtr fPtr lPtr asPtr riPtr roPtr smPtr evPtr exPtr
           nF bCap nbOut ncOut op nEx fl pad ⋆ R) m ∧
        (((fl ≠ vkCad3dCtxActive ∨ op > 2) ∧ Q (BitVec.ofNat 64 vkCad3dErrCertFail, ()) m) ∨
         (fl = vkCad3dCtxActive ∧ op ≤ 2 ∧
          (((lPtr = 0#64 ∨ asPtr = 0#64 ∨ riPtr = 0#64 ∨ roPtr = 0#64 ∨ smPtr = 0#64) ∧
            Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
           (lPtr ≠ 0#64 ∧ asPtr ≠ 0#64 ∧ riPtr ≠ 0#64 ∧ roPtr ≠ 0#64 ∧ smPtr ≠ 0#64 ∧
            ∃ basePtr : BitVec 64, loadVal m i64 (lPtr + 16#64) = some basePtr ∧
            ((basePtr = 0#64 ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
             (basePtr ≠ 0#64 ∧
              let afterStage1 (m1 : Mem 64) : Prop :=
                loadVal m1 i64 ctxPtr = some fPtr ∧
                loadVal m1 i64 (ctxPtr + 8#64) = some (BitVec.ofNat 64 nF) ∧
                loadVal m1 i64 (lPtr + 16#64) = some basePtr ∧
                loadVal m1 i64 (ctxPtr + 48#64) = some smPtr ∧
                loadVal m1 i64 (ctxPtr + 56#64) = some (BitVec.ofNat 64 bCap) ∧
                vkCad3dBuildBase2DSpec
                  (fPtr, BitVec.ofNat 64 nF, basePtr, smPtr, BitVec.ofNat 64 bCap,
                   ctxPtr + 64#64, ()) m1
                  (fun (rc2, ()) m2 =>
                    if rc2 = 1#64 then
                      ∃ (nb : Nat) (R2 : Mem 64 → Prop),
                        nb < 2 ^ 64 ∧
                        loadVal m2 i64 (ctxPtr + 64#64) = some (BitVec.ofNat 64 nb) ∧
                        loadVal m2 i64 (ctxPtr + 48#64) = some smPtr ∧
                        (VkCad3dWord64Slots (lPtr + 24#64) 2 ⋆ R2) m2 ∧
                        ∀ m3, (cell64 (lPtr + 24#64) smPtr ⋆
                               cell64 (lPtr + 32#64) (BitVec.ofNat 64 nb) ⋆ R2) m3 →
                          ∃ (inv : Nat → Nat → Mem 64 → Prop),
                            inv 0 0 m3 ∧
                            ∀ b cur mS, inv b cur mS →
                              (b < nb →
                                vkCad3dLiftOneStackSpec (lPtr, BitVec.ofNat 64 b,
                                  BitVec.ofNat 64 cur, ()) mS
                                  (fun (rc3, ()) mS' =>
                                    if rc3 = 1#64 then
                                      ∃ sl : Nat, sl < 2 ^ 64 ∧ cur + sl < 2 ^ 64 ∧
                                        loadVal mS' i64 (lPtr + 96#64) = some (BitVec.ofNat 64 sl) ∧
                                        inv (b + 1) (cur + sl) mS'
                                    else Q (rc3, ()) mS')
                                  (fun _ _ _ _ => False)) ∧
                              (b = nb →
                                ∃ (c3Ptr baseP' : BitVec 64) (R3 : Mem 64 → Prop),
                                  (VkCad3dWord64Slots (ctxPtr + 72#64) 1 ⋆ R3) mS ∧
                                  ∀ m4, (cell64 (ctxPtr + 72#64) (BitVec.ofNat 64 cur) ⋆ R3) m4 →
                                    loadVal m4 i64 (lPtr + 16#64) = some baseP' ∧
                                    loadVal m4 i64 (lPtr + 48#64) = some c3Ptr ∧
                                    loadVal m4 i64 (ctxPtr + 24#64) = some asPtr ∧
                                    vkCad3dBuildAdjsAndSheetsSpec
                                      (baseP', BitVec.ofNat 64 nb, c3Ptr, BitVec.ofNat 64 cur,
                                       asPtr, ()) m4
                                      (fun (rc4, ()) m5 =>
                                        if rc4 = 1#64 then
                                          ∃ (adP shP : BitVec 64) (naV nsV : Nat)
                                            (R4 : Mem 64 → Prop),
                                            naV < 2 ^ 64 ∧ nsV < 2 ^ 64 ∧
                                            (VkCad3dWord64Slots riPtr 4 ⋆
                                             VkCad3dWord64Slots (riPtr + 96#64) 1 ⋆ R4) m5 ∧
                                            (∀ mx P, (P ⋆ R4) mx →
                                              loadVal mx i64 (ctxPtr + 24#64) = some asPtr ∧
                                              loadVal mx i64 (ctxPtr + 32#64) = some riPtr ∧
                                              loadVal mx i64 (ctxPtr + 80#64) =
                                                some (BitVec.ofNat 64 op) ∧
                                              loadVal mx i64 asPtr = some adP ∧
                                              loadVal mx i64 (asPtr + 16#64) =
                                                some (BitVec.ofNat 64 naV) ∧
                                              loadVal mx i64 (asPtr + 24#64) = some shP ∧
                                              loadVal mx i64 (asPtr + 40#64) =
                                                some (BitVec.ofNat 64 nsV)) ∧
                                            ∀ m6,
                                              (cell64 riPtr adP ⋆
                                               cell64 (riPtr + 8#64) (BitVec.ofNat 64 naV) ⋆
                                               cell64 (riPtr + 16#64) shP ⋆
                                               cell64 (riPtr + 24#64) (BitVec.ofNat 64 nsV) ⋆
                                               cell64 (riPtr + 96#64) (BitVec.ofNat 64 op) ⋆ R4)
                                                m6 →
                                              loadVal m6 i64 (lPtr + 16#64) = some baseP' ∧
                                              loadVal m6 i64 (lPtr + 48#64) = some c3Ptr ∧
                                              loadVal m6 i64 (ctxPtr + 32#64) = some riPtr ∧
                                              loadVal m6 i64 (ctxPtr + 40#64) = some roPtr ∧
                                              vkCad3dRegularizeAndExtractSpec
                                                (baseP', BitVec.ofNat 64 nb, c3Ptr,
                                                 BitVec.ofNat 64 cur, riPtr, roPtr, ()) m6
                                                (fun (rc5, ()) m7 =>
                                                  if rc5 = 1#64 then
                                                    loadVal m7 i64 (lPtr + 48#64) = some c3Ptr ∧
                                                    loadVal m7 i64 (ctxPtr + 32#64) = some riPtr ∧
                                                    loadVal m7 i64 (ctxPtr + 40#64) = some roPtr ∧
                                                    vkCad3dVerifyPinchAndStarsSpec
                                                      (c3Ptr, BitVec.ofNat 64 cur, riPtr,
                                                       roPtr, ()) m7 Q (fun _ _ _ _ => False)
                                                  else Q (rc5, ()) m7)
                                                (fun _ _ _ _ => False)
                                        else Q (rc4, ()) m5)
                                      (fun _ _ _ _ => False))
                    else Q (rc2, ()) m2)
                  (fun _ _ _ _ => False)
              if evPtr = 0#64 then afterStage1 m
              else
                ∃ saP sbP : BitVec 64,
                  loadVal m i64 lPtr = some saP ∧ loadVal m i64 (lPtr + 8#64) = some sbP ∧
                  vkCad3dCollectXEventsSpec
                    (saP, sbP, exPtr, BitVec.ofNat 64 nEx, evPtr, ()) m
                    (fun (rc0, ()) m0 =>
                      if rc0 = 1#64 then
                        loadVal m0 i64 (ctxPtr + 88#64) = some evPtr ∧
                        vkCad3dSortDedupEventsSpec (evPtr, ()) m0
                          (fun (rc1, ()) m1 =>
                            if rc1 = 1#64 then afterStage1 m1 else Q (rc1, ()) m1)
                          (fun _ _ _ _ => False)
                      else Q (rc0, ()) m0)
                    (fun _ _ _ _ => False))))))))

/-! ## 8. Group 4 Specs (`17`–`22`, Gap-4a Verified Host-Glue Replacements, 100% Tier-1) -/

/-- 17. `brep_vkcad3d_pt_in_convex_prim`: exact zero-`sqrt` point-in-convex-primitive check. -/
@[expose] public def vkCad3dPtInConvexPrimSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aPtr, px, py, pz, margin, scBv, ()) m Q _ =>
    ∃ a : VkCad3dPrimDescModel,
      VkCad3dPrimDescRoAt aPtr a m ∧
      vkCad3dPrimValidA a ∧
      (1 ≤ scBv.toNat → scBv.toNat ≤ vkabFrameScaleMax →
        -(32768 * (scBv.toNat : Int)) ≤ px.toInt ∧ px.toInt ≤ 32768 * (scBv.toNat : Int) ∧
        -(32768 * (scBv.toNat : Int)) ≤ py.toInt ∧ py.toInt ≤ 32768 * (scBv.toNat : Int) ∧
        -(32768 * (scBv.toNat : Int)) ≤ pz.toInt ∧ pz.toInt ≤ 32768 * (scBv.toNat : Int)) ∧
      Q ((if vkCad3dPtInConvexPrimBool a px.toInt py.toInt pz.toInt margin.toInt scBv.toNat
          then 1#64 else 0#64), ()) m

/-- 18a0. Internal `brep_vkcad3d_check_prim_coords`: single-primitive scale & scalar coords. -/
@[expose] public def vkCad3dCheckPrimCoordsSpec : Spec [i64] [i64] :=
  fun (pPtr, ()) m Q _ =>
    (pPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (pPtr ≠ 0#64 ∧
      ∃ p : VkCad3dPrimDescModel,
        VkCad3dPrimDescRoAt pPtr p m ∧
        ∀ rc : BitVec 64,
          (rc = 1#64 ∨ rc = 3#64) →
          (rc = 1#64 ↔ vkCad3dPrimCoordsBounded p) →
          Q (rc, ()) m)

/-- 18a. Internal `brep_vkcad3d_check_prim_bounds`: primitive bounds & ortho-frame validator. -/
@[expose] public def vkCad3dCheckPrimBoundsSpec : Spec [i64, i64, i64] [i64] :=
  fun (aPtr, bPtr, epsBv, ()) m Q _ =>
    ((aPtr = 0#64 ∨ bPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧
      ∃ a b : VkCad3dPrimDescModel,
        VkCad3dPrimDescRoAt aPtr a m ∧ VkCad3dPrimDescRoAt bPtr b m ∧
        ∀ rc : BitVec 64,
          (rc = 1#64 ∨ rc = 3#64) →
          (rc = 1#64 ↔
            0 ≤ epsBv.toInt ∧ epsBv.toInt ≤ vkCad3dCoordBound ∧
            vkCad3dPrimValidA a ∧ vkCad3dPrimCoordsBounded b ∧ b.kind ≤ vkCad3dPrimTorus) →
          Q (rc, ()) m)

/-- 18. `brep_vkcad3d_check_convex_containment`: exact closed-form `B ⊂ int(A)` check. -/
@[expose] public def vkCad3dCheckConvexContainmentSpec : Spec [i64, i64, i64] [i64] :=
  fun (aPtr, bPtr, epsBv, ()) m Q _ =>
    ((aPtr = 0#64 ∨ bPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧
      ∃ a b : VkCad3dPrimDescModel,
        VkCad3dPrimDescRoAt aPtr a m ∧ VkCad3dPrimDescRoAt bPtr b m ∧
        ∀ rc : BitVec 64,
          (rc = 1#64 ∨ rc = 3#64) →
          (rc = 1#64 ↔ VkCad3dConvexContained a b epsBv.toInt) →
          Q (rc, ()) m)

/-- 19. `brep_vkcad3d_pbt_push_i64`: exact base-`2^32` signed `i64` limb push. -/
@[expose] public def vkCad3dPbtPushI64Spec : Spec [i64, i64, i64] [i64] :=
  fun (arPtr, vBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (limbs : List Nat) (cap : Nat) (R : Mem 64 → Prop),
      (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr limbs cap ⋆
       VkCad3dWord64Slots outPtr 4 ⋆ R) m ∧
      let (limbs', num) := vkCad3dPbtPushI64 limbs vBv.toInt
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        (rc = 1#64 ↔ limbs'.length ≤ cap) →
        (rc = 1#64 →
          (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr limbs' cap ⋆
           VkCad3dPbtNumAt outPtr num ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- Owned 80-byte `BrepVkcad3dPromoteOut` + `BrepVkcad3dPbtCtx` + backing arenas. -/
@[expose] public def VkCad3dPromoteOutStateAt (outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr
    ptmpPtr plPtr pndPtr ppPtr : BitVec 64)
    (limbs : List Nat) (lCap : Nat) (pVerts : List VkCad3dPbtHomPtModel) (vCap eCap : Nat)
    (planes : List VkCad3dPbtPlaneModel) (plCap : Nat)
    (pNodes : List VkCad3dPbtBspNodeModel) (pnCap : Nat)
    (pPolys : List VkCad3dPbtPolyModel) (ppCap nPolys padC padO : Nat) (m : Mem 64) : Prop :=
  vPtr ≠ 0#64 ∧ ctxPtr ≠ 0#64 ∧ arPtr ≠ 0#64 ∧ plPtr ≠ 0#64 ∧ pndPtr ≠ 0#64 ∧ ppPtr ≠ 0#64 ∧
  pVerts.length ≤ vCap ∧ vCap < 2 ^ 56 ∧ eCap < 2 ^ 64 ∧
  planes.length ≤ plCap ∧ plCap < 2 ^ 56 ∧ pNodes.length ≤ pnCap ∧ pnCap < 2 ^ 57 ∧
  pPolys.length ≤ ppCap ∧ ppCap < 2 ^ 57 ∧ nPolys < 2 ^ 64 ∧
  padC < 2 ^ 64 ∧ padO < 2 ^ 64 ∧
  (cell64 outPtr ctxPtr ⋆ cell64 (outPtr + 8#64) plPtr ⋆
   cell64 (outPtr + 16#64) (BitVec.ofNat 64 plCap) ⋆
   cell64 (outPtr + 24#64) (BitVec.ofNat 64 planes.length) ⋆
   cell64 (outPtr + 32#64) pndPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 pnCap) ⋆
   cell64 (outPtr + 48#64) ppPtr ⋆ cell64 (outPtr + 56#64) (BitVec.ofNat 64 ppCap) ⋆
   cell64 (outPtr + 64#64) (BitVec.ofNat 64 nPolys) ⋆
   cell64 (outPtr + 72#64) (BitVec.ofNat 64 padO) ⋆
   cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
   cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 pVerts.length) ⋆
   cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 vCap) ⋆ cell64 (ctxPtr + 32#64) evalPtr ⋆
   cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 eCap) ⋆ cell64 (ctxPtr + 48#64) ptmpPtr ⋆
   cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 padC) ⋆
   VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr limbs lCap ⋆
   VkCad3dPbtHomPtArrayAt vPtr pVerts ⋆
   VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * pVerts.length)) (vCap - pVerts.length) ⋆
   VkCad3dPbtPlaneArrayAt plPtr planes ⋆
   VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * planes.length)) (plCap - planes.length) ⋆
   VkCad3dPbtBspNodeArrayAt pndPtr pNodes ⋆
   VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * pNodes.length)) (pnCap - pNodes.length) ⋆
   VkCad3dPbtPolyArrayAt ppPtr pPolys ⋆
   VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * pPolys.length)) (ppCap - pPolys.length)) m

/-- 20a. Internal `brep_vkcad3d_promote_bsp_nodes`: header/cap check & BSP node promoter. -/
@[expose] public def vkCad3dPromoteBspNodesSpec : Spec [i64, i64] [i64] :=
  fun (inpPtr, outPtr, ()) m Q _ =>
    ((inpPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (inpPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (hdr : VkCad3dPolyHdrModel) (verts : List VkCad3dPolyVertModel)
        (surfs : List VkCad3dPolySurfModel) (faces : List VkCad3dPolyFaceModel)
        (loops : List VkCad3dPolyLoopModel) (hes : List VkCad3dPolyHeModel)
        (bspNodes : List VkCad3dBspNodeModel) (vCap sCap fCap lCap hCap solidId : Nat)
        (ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr : BitVec 64)
        (initLimbs : List Nat) (limCap : Nat) (initVerts : List VkCad3dPbtHomPtModel)
        (pvCap eCap : Nat) (initPlanes : List VkCad3dPbtPlaneModel)
        (plCap pnCap ppCap initNp padC padO : Nat) (R : Mem 64 → Prop),
        (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
           plPtr pndPtr ppPtr initLimbs limCap initVerts pvCap eCap initPlanes plCap [] pnCap
           [] ppCap initNp padC padO ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 →
          VkCad3dPromoteInRoAt inpPtr hdr verts surfs faces loops hes bspNodes
            vCap sCap fCap lCap hCap solidId m1) ∧
        let baseOk := 1 ≤ bspNodes.length ∧ bspNodes.length ≤ vkCad3dMaxPoly ∧
          1 ≤ hdr.nFaces ∧ hdr.nFaces ≤ vkCad3dMaxPoly ∧
          hdr.nVerts ≤ vCap ∧ hdr.nSurfs ≤ sCap ∧ hdr.nFaces ≤ fCap ∧
          hdr.nLoops ≤ lCap ∧ hdr.nHes ≤ hCap ∧ solidId ≤ 1 ∧
          bspNodes.length ≤ pnCap ∧ hdr.nFaces ≤ ppCap
        let mNodes := vkCad3dPromoteNodesAux initLimbs initPlanes bspNodes
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
          (rc = 1#64 ↔
            baseOk ∧ ∃ l1 pl1 pns1, mNodes = some (l1, pl1, pns1) ∧
              l1.length ≤ limCap ∧ pl1.length ≤ plCap) →
          (rc = 1#64 →
            ∃ l1 pl1 pns1, mNodes = some (l1, pl1, pns1) ∧
              (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
                 plPtr pndPtr ppPtr l1 limCap initVerts pvCap eCap pl1 plCap
                 pns1 pnCap [] ppCap initNp padC padO ⋆ R) m') →
          (rc ≠ 1#64 →
            ∃ (ls' : List Nat) (vs' : List VkCad3dPbtHomPtModel)
              (pls' : List VkCad3dPbtPlaneModel) (pns' : List VkCad3dPbtBspNodeModel)
              (pps' : List VkCad3dPbtPolyModel) (np' : Nat),
              (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
                 plPtr pndPtr ppPtr ls' limCap vs' pvCap eCap pls' plCap
                 pns' pnCap pps' ppCap np' padC padO ⋆ R) m') →
          Q (rc, ()) m')

/-- 20b. Internal `brep_vkcad3d_promote_loop_verts`: single face loop vertex promoter. -/
@[expose] public def vkCad3dPromoteLoopVertsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (bPtr, nvBv, nhBv, firstHeBv, nheBv, ctxPtr, ()) m Q _ =>
    ∃ (verts : List VkCad3dPolyVertModel) (hes : List VkCad3dPolyHeModel)
      (arPtr limbsPtr tmpPtr vPtr : BitVec 64)
      (initLimbs : List Nat) (limCap : Nat) (initVerts : List VkCad3dPbtHomPtModel)
      (pvCap : Nat) (R : Mem 64 → Prop),
      nvBv.toNat = verts.length ∧ nhBv.toNat = hes.length ∧
      initVerts.length ≤ pvCap ∧ pvCap < 2 ^ 56 ∧
      (cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
       cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 initVerts.length) ⋆
       cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆
       VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr initLimbs limCap ⋆
       VkCad3dPbtHomPtArrayAt vPtr initVerts ⋆
       VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * initVerts.length))
         (pvCap - initVerts.length) ⋆ R) m ∧
      (∀ m1 P, (P ⋆ R) m1 → VkCad3dPromoteLoopBufsRoAt bPtr verts hes m1) ∧
      let mLoop := vkCad3dPromoteLoopVerts verts hes initLimbs initVerts firstHeBv.toNat nheBv.toNat
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          3 ≤ nheBv.toNat ∧ nheBv.toNat ≤ vkCad3dMaxPoly ∧
          ∃ lB vB, mLoop = some (lB, vB) ∧ lB.length ≤ limCap ∧ vB.length ≤ pvCap) →
        (rc = 1#64 →
          ∃ lB vB, mLoop = some (lB, vB) ∧
            (cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
             cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vB.length) ⋆
             cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆
             VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr lB limCap ⋆
             VkCad3dPbtHomPtArrayAt vPtr vB ⋆
             VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vB.length))
               (pvCap - vB.length) ⋆ R) m') →
        (rc ≠ 1#64 →
          ∃ (ls' : List Nat) (vs' : List VkCad3dPbtHomPtModel),
            vs'.length ≤ pvCap ∧
            (cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
             cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs'.length) ⋆
             cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆
             VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls' limCap ⋆
             VkCad3dPbtHomPtArrayAt vPtr vs' ⋆
             VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs'.length))
               (pvCap - vs'.length) ⋆ R) m') →
        Q (rc, ()) m'

/-- 20. `brep_vkcad3d_promote_poly_to_pbt`: exact verified `VkPolyShell`+`Bsp3D`→`PbtArena`. -/
@[expose] public def vkCad3dPromotePolyToPbtSpec : Spec [i64, i64] [i64] :=
  fun (inpPtr, outPtr, ()) m Q _ =>
    ((inpPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (inpPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      ∃ (hdr : VkCad3dPolyHdrModel) (verts : List VkCad3dPolyVertModel)
        (surfs : List VkCad3dPolySurfModel) (faces : List VkCad3dPolyFaceModel)
        (loops : List VkCad3dPolyLoopModel) (hes : List VkCad3dPolyHeModel)
        (bspNodes : List VkCad3dBspNodeModel) (vCap sCap fCap lCap hCap solidId : Nat)
        (ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr : BitVec 64)
        (initLimbs : List Nat) (limCap : Nat) (initVerts : List VkCad3dPbtHomPtModel)
        (pvCap eCap : Nat) (initPlanes : List VkCad3dPbtPlaneModel)
        (plCap pnCap ppCap initNp padC padO : Nat) (R : Mem 64 → Prop),
        (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
           plPtr pndPtr ppPtr initLimbs limCap initVerts pvCap eCap initPlanes plCap [] pnCap
           [] ppCap initNp padC padO ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 →
          VkCad3dPromoteInRoAt inpPtr hdr verts surfs faces loops hes bspNodes
            vCap sCap fCap lCap hCap solidId m1) ∧
        let baseOk := 1 ≤ bspNodes.length ∧ bspNodes.length ≤ vkCad3dMaxPoly ∧
          1 ≤ hdr.nFaces ∧ hdr.nFaces ≤ vkCad3dMaxPoly ∧
          hdr.nVerts ≤ vCap ∧ hdr.nSurfs ≤ sCap ∧ hdr.nFaces ≤ fCap ∧
          hdr.nLoops ≤ lCap ∧ hdr.nHes ≤ hCap ∧ solidId ≤ 1 ∧
          bspNodes.length ≤ pnCap ∧ hdr.nFaces ≤ ppCap
        let mRes := vkCad3dPromotePolyToPbt verts surfs faces loops hes bspNodes solidId
          initLimbs initVerts initPlanes
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
          (rc = 1#64 ↔
            baseOk ∧ ∃ res : VkCad3dPromoteRes, mRes = some res ∧
              res.limbs.length ≤ limCap ∧ res.verts.length ≤ pvCap ∧
              res.planes.length ≤ plCap) →
          (rc = 1#64 →
            ∃ res : VkCad3dPromoteRes, mRes = some res ∧
              (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
                 plPtr pndPtr ppPtr res.limbs limCap res.verts pvCap eCap res.planes plCap
                 res.pbtNodes pnCap res.pbtPolys ppCap res.pbtPolys.length padC padO ⋆ R) m') →
          (rc ≠ 1#64 →
            ∃ (ls' : List Nat) (vs' : List VkCad3dPbtHomPtModel)
              (pls' : List VkCad3dPbtPlaneModel) (pns' : List VkCad3dPbtBspNodeModel)
              (pps' : List VkCad3dPbtPolyModel) (np' : Nat),
              (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
                 plPtr pndPtr ppPtr ls' limCap vs' pvCap eCap pls' plCap
                 pns' pnCap pps' ppCap np' padC padO ⋆ R) m') →
          Q (rc, ()) m')

/-- 21. `brep_vkcad3d_seg2d_pair_ok`: exact 2D line/arc/circle pairwise disjointness check. -/
@[expose] public def vkCad3dSeg2dPairOkSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (aPtr, bPtr, adjBv, twoBv, ()) m Q _ =>
    ∃ sa sb : VkCad3dSeg2DModel,
      VkCad3dSeg2DRoAt aPtr sa m ∧ VkCad3dSeg2DRoAt bPtr sb m ∧
      sa.kind ≤ vkCad3dSegCircle ∧ sb.kind ≤ vkCad3dSegCircle ∧
      vkCad3dInCoord sa.x0 ∧ vkCad3dInCoord sa.y0 ∧
      vkCad3dInCoord sa.x1 ∧ vkCad3dInCoord sa.y1 ∧
      vkCad3dInCoord sa.cx ∧ vkCad3dInCoord sa.cy ∧
      vkCad3dInCoord sb.x0 ∧ vkCad3dInCoord sb.y0 ∧
      vkCad3dInCoord sb.x1 ∧ vkCad3dInCoord sb.y1 ∧
      vkCad3dInCoord sb.cx ∧ vkCad3dInCoord sb.cy ∧
      (sa.kind ≠ vkCad3dSegLine → 0 < sa.r ∧ sa.r ≤ vkCad3dCoordBound) ∧
      (sb.kind ≠ vkCad3dSegLine → 0 < sb.r ∧ sb.r ≤ vkCad3dCoordBound) ∧
      Q ((if vkCad3dSeg2dPairOk sa sb (adjBv != 0#64) (twoBv != 0#64) then 1#64 else 0#64), ()) m

/-- 22. `brep_vkcad3d_check_2d_loop_simple`: exact 2D loop simplicity & hole-nesting checker. -/
@[expose] public def vkCad3dCheck2dLoopSimpleSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (lpPtr, nLpBv, sgPtr, nSgBv, reqPosBv, ()) m Q _ =>
    ((lpPtr = 0#64 ∨ sgPtr = 0#64) ∧ Q (BitVec.ofNat 64 vkCad3dErrCertFail, ()) m) ∨
    (lpPtr ≠ 0#64 ∧ sgPtr ≠ 0#64 ∧
      ∃ (loops : List VkCad3dLoop2DModel) (segs : List VkCad3dSeg2DModel),
        nLpBv.toNat = loops.length ∧ nSgBv.toNat = segs.length ∧
        loops.length < 2 ^ 58 ∧ segs.length < 2 ^ 56 ∧
        (∀ (l : Nat) (hl : l < loops.length),
          VkCad3dLoop2DRoAt (lpPtr + BitVec.ofNat 64 (32 * l)) (loops[l]'hl) m) ∧
        (∀ (i : Nat) (hi : i < segs.length),
          sgPtr + BitVec.ofNat 64 (80 * i) ≠ 0#64 ∧
          VkCad3dSeg2DRoAt (sgPtr + BitVec.ofNat 64 (80 * i)) (segs[i]'hi) m) ∧
        ∀ rc : BitVec 64,
          (rc = 1#64 ∨ rc = 6#64) →
          (rc = 1#64 ↔ VkCad3dLoops2DSimple loops segs reqPosBv.toNat) →
          Q (rc, ()) m)

/-! ## 8b. Group 5 Layout Predicates & Total-Correctness Specs (`23`–`30`, Autonomous CAD) -/

/-- Owned contiguous array of signed 64-bit integers (`i64[0..xs.length)`). -/
@[expose] public def VkCad3dI64ArrayAt (base : BitVec 64) : List Int → Mem 64 → Prop
  | [] => emp
  | v :: rest =>
      (fun m => vkCad3dInI64 v ∧ cell64 base (BitVec.ofInt 64 v) m) ⋆
      VkCad3dI64ArrayAt (base + 8#64) rest

/-- Owned 32-byte `BrepVkcad3dFiber2DIn` header at `p` (pointing to `yPtr`). -/
@[expose] public def VkCad3dFiber2DAt (p yPtr : BitVec 64) (sxQ : Int) (dimX ny : Nat)
    (m : Mem 64) : Prop :=
  vkCad3dInI64 sxQ ∧ dimX < 2 ^ 64 ∧ ny < 2 ^ 64 ∧
  (cell64 p (BitVec.ofInt 64 sxQ) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 dimX) ⋆
   cell64 (p + 16#64) yPtr ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 ny)) m

/-- Writable uninitialized `n` 32-byte `BrepVkcad3dFiber2DIn` slots. -/
@[expose] public def VkCad3dFiber2DSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkCad3dWord64Slots base 4 ⋆ VkCad3dFiber2DSlots (base + 32#64) n

/-- Owned 16-byte `BrepVkcad3dZRoot` at `p`. -/
@[expose] public def VkCad3dZRootAt (p : BitVec 64) (r : VkCad3dZRootModel) (m : Mem 64) : Prop :=
  vkCad3dInI64 r.zVal ∧ r.surfId < 2 ^ 64 ∧
  (cell64 p (BitVec.ofInt 64 r.zVal) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r.surfId)) m

/-- Owned contiguous array of 16-byte `BrepVkcad3dZRoot`s. -/
@[expose] public def VkCad3dZRootArrayAt (base : BitVec 64) :
    List VkCad3dZRootModel → Mem 64 → Prop
  | [] => emp
  | r :: rest => VkCad3dZRootAt base r ⋆ VkCad3dZRootArrayAt (base + 16#64) rest

/-- Writable uninitialized `n` 16-byte `BrepVkcad3dZRoot` slots. -/
@[expose] public def VkCad3dZRootSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkCad3dWord64Slots base 2 ⋆ VkCad3dZRootSlots (base + 16#64) n

/-- Owned 16-byte `BrepVkcad3dZStackIn` header at `p`. -/
@[expose] public def VkCad3dZStackHdrAt (p rPtr : BitVec 64) (nr : Nat) (m : Mem 64) : Prop :=
  nr < 2 ^ 64 ∧ (cell64 p rPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 nr)) m

/-- Writable uninitialized `n` 16-byte `BrepVkcad3dZStackIn` header slots. -/
@[expose] public def VkCad3dZStackHdrSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkCad3dWord64Slots base 2 ⋆ VkCad3dZStackHdrSlots (base + 16#64) n

/-- Owned 112-byte `BrepVkcad3dAutoCtx` header at `p`. -/
@[expose] public def VkCad3dAutoCtxHdrAt (p pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr
    xIntsPtr : BitVec 64) (fCap yCap yUsed zsCap zCap zUsed xCap nxOut : Nat)
    (m : Mem 64) : Prop :=
  fCap < 2 ^ 64 ∧ yCap < 2 ^ 64 ∧ yUsed < 2 ^ 64 ∧ zsCap < 2 ^ 64 ∧
  zCap < 2 ^ 64 ∧ zUsed < 2 ^ 64 ∧ xCap < 2 ^ 64 ∧ nxOut < 2 ^ 64 ∧
  (cell64 p pctxPtr ⋆ cell64 (p + 8#64) fBufPtr ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 fCap) ⋆ cell64 (p + 24#64) yPoolPtr ⋆
   cell64 (p + 32#64) (BitVec.ofNat 64 yCap) ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 yUsed) ⋆
   cell64 (p + 48#64) zsBufPtr ⋆ cell64 (p + 56#64) (BitVec.ofNat 64 zsCap) ⋆
   cell64 (p + 64#64) zPoolPtr ⋆ cell64 (p + 72#64) (BitVec.ofNat 64 zCap) ⋆
   cell64 (p + 80#64) (BitVec.ofNat 64 zUsed) ⋆ cell64 (p + 88#64) xIntsPtr ⋆
   cell64 (p + 96#64) (BitVec.ofNat 64 xCap) ⋆
   cell64 (p + 104#64) (BitVec.ofNat 64 nxOut)) m

/-- Packed owned fiber table `fibers_buf[0..fs.length)` + contiguous `y_pool` backing slices. -/
@[expose] public def VkCad3dAutoFibersPackAt (fPtr yPtr : BitVec 64) :
    List VkCad3dFiber2DInModel → Mem 64 → Prop
  | [] => emp
  | fi :: rest =>
      VkCad3dFiber2DAt fPtr yPtr fi.sxQ fi.dimX fi.yVals.length ⋆
      VkCad3dI64ArrayAt yPtr fi.yVals ⋆
      VkCad3dAutoFibersPackAt (fPtr + 32#64)
        (yPtr + BitVec.ofNat 64 (8 * fi.yVals.length)) rest

/-- Exact total `y_pool` elements consumed by `fs`. -/
@[expose] public def vkCad3dFibersYTotal (fs : List VkCad3dFiber2DInModel) : Nat :=
  fs.foldl (fun acc fi => acc + fi.yVals.length) 0

/-- 23. `brep_vkcad3d_isqrt64`: exact floor integer square root for all `u64`. -/
@[expose] public def vkCad3dIsqrt64Spec : Spec [i64] [i64] :=
  fun (nBv, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkCad3dIsqrt64 nBv.toNat), ()) m

/-- 24. `brep_vkcad3d_floor_div`: exact floor division `floor(num / den)` for `|num| < 2^62`. -/
@[expose] public def vkCad3dFloorDivSpec : Spec [i64, i64] [i64] :=
  fun (numBv, denBv, ()) m Q _ =>
    -(2 ^ 62 : Int) < numBv.toInt ∧ numBv.toInt < 2 ^ 62 ∧
    Q (BitVec.ofInt 64 (vkCad3dFloorDiv numBv.toInt denBv.toNat), ()) m

/-- 25. `brep_vkcad3d_sort_dedup_i64`: exact in-place sort & deduplication of `i64[0..n)`. -/
@[expose] public def vkCad3dSortDedupI64Spec : Spec [i64, i64] [i64] :=
  fun (arrPtr, nBv, ()) m Q _ =>
    ∃ (xs : List Int) (R : Mem 64 → Prop),
      nBv.toNat = xs.length ∧ xs.length < 2 ^ 60 ∧
      (VkCad3dI64ArrayAt arrPtr xs ⋆ R) m ∧
      let res := vkCad3dSortDedupI64 xs
      ∀ m' : Mem 64,
        (VkCad3dI64ArrayAt arrPtr res ⋆
         VkCad3dWord64Slots (arrPtr + BitVec.ofNat 64 (8 * res.length))
           (xs.length - res.length) ⋆ R) m' →
        Q (BitVec.ofNat 64 res.length, ()) m'

/-- 26. `brep_vkcad3d_collect_fiber_y`: exact autonomous `y`-event collector for one solid. -/
@[expose] public def vkCad3dCollectFiberYSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (solPtr, sxBv, yOutPtr, yCapBv, curNBv, ()) m Q _ =>
    ∃ (sol : VkabSolidDescModel) (pref : List Int) (R : Mem 64 → Prop),
      sol.surfs.length ≤ vkCad3dMaxSurfsProj ∧ sol.nodes.length ≤ vkabMaxNodes ∧
      (∀ s ∈ sol.surfs, VkabSurfValid s) ∧
      (∀ nd ∈ sol.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
        vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi) ∧
      -(32768 : Int) ≤ sxBv.toInt ∧ sxBv.toInt ≤ 32768 ∧
      curNBv.toNat = pref.length ∧ pref.length ≤ yCapBv.toNat ∧ yCapBv.toNat < 2 ^ 60 ∧
      (VkCad3dI64ArrayAt yOutPtr pref ⋆
       VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * pref.length))
         (yCapBv.toNat - pref.length) ⋆ R) m ∧
      (∀ m1 P, (P ⋆ R) m1 → VkCad3dSolidDescRoAt solPtr sol m1) ∧
      let supp := vkCad3dAutoSolidSupported sol = true
      let ys := vkCad3dCollectFiberY sol sxBv.toInt
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (¬ supp → rc = 18446744073709551614#64 → m' = m → Q (rc, ()) m') ∧
        (supp → pref.length + ys.length ≤ yCapBv.toNat →
          rc = BitVec.ofNat 64 (pref.length + ys.length) →
          (VkCad3dI64ArrayAt yOutPtr (pref ++ ys) ⋆
           VkCad3dWord64Slots (yOutPtr + BitVec.ofNat 64 (8 * (pref.length + ys.length)))
             (yCapBv.toNat - (pref.length + ys.length)) ⋆ R) m' → Q (rc, ()) m') ∧
        (supp → yCapBv.toNat < pref.length + ys.length →
          rc = 18446744073709551615#64 →
          (VkCad3dWord64Slots yOutPtr yCapBv.toNat ⋆ R) m' → Q (rc, ()) m')

/-- 27. `brep_vkcad3d_build_autonomous_fibers`: total-correctness Stage-2 fiber builder. -/
@[expose] public def vkCad3dBuildAutonomousFibersSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (saPtr, sbPtr, evBufPtr, actxPtr, outNfPtr, ()) m Q _ =>
    ((saPtr = 0#64 ∨ sbPtr = 0#64 ∨ evBufPtr = 0#64 ∨ actxPtr = 0#64 ∨ outNfPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (saPtr ≠ 0#64 ∧ sbPtr ≠ 0#64 ∧ evBufPtr ≠ 0#64 ∧ actxPtr ≠ 0#64 ∧ outNfPtr ≠ 0#64 ∧
      ∃ (solA solB : VkabSolidDescModel) (evs : List VkCad3dRatEventModel)
        (evArrPtr ptmpPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr : BitVec 64)
        (evCap fCap yCap yUsed0 zsCap zCap zUsed0 xCap nxOut0 : Nat) (R : Mem 64 → Prop),
        fBufPtr ≠ 0#64 ∧ yPoolPtr ≠ 0#64 ∧ xIntsPtr ≠ 0#64 ∧ evArrPtr ≠ 0#64 ∧
        0 < solA.surfs.length ∧ solA.surfs.length ≤ vkCad3dMaxSurfsProj ∧
        0 < solB.surfs.length ∧ solB.surfs.length ≤ vkCad3dMaxSurfsProj ∧
        0 < solA.nodes.length ∧ solA.nodes.length ≤ vkabMaxNodes ∧
        0 < solB.nodes.length ∧ solB.nodes.length ≤ vkabMaxNodes ∧
        (∀ s ∈ solA.surfs, VkabSurfValid s) ∧ (∀ s ∈ solB.surfs, VkabSurfValid s) ∧
        (∀ nd ∈ solA.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
          vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi) ∧
        (∀ nd ∈ solB.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
          vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi) ∧
        0 < evs.length ∧ evs.length ≤ vkCad3dMaxEvents ∧
        (∀ e ∈ evs, vkCad3dRatEventValid e) ∧
        fCap ≤ vkCad3dMaxFibers ∧ xCap ≤ 2 * vkCad3dMaxEvents ∧ yCap < 2 ^ 60 ∧
        (VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
           fCap yCap yUsed0 zsCap zCap zUsed0 xCap nxOut0 ⋆
         VkCad3dFiber2DSlots fBufPtr fCap ⋆
         VkCad3dWord64Slots yPoolPtr yCap ⋆
         VkCad3dWord64Slots xIntsPtr xCap ⋆
         VkCad3dWord64Slots outNfPtr 1 ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 →
          VkCad3dSolidDescRoAt saPtr solA m1 ∧ VkCad3dSolidDescRoAt sbPtr solB m1 ∧
          loadVal m1 i64 evBufPtr = some evArrPtr ∧
          loadVal m1 i64 (evBufPtr + 8#64) = some (BitVec.ofNat 64 evCap) ∧
          loadVal m1 i64 (evBufPtr + 16#64) = some (BitVec.ofNat 64 evs.length) ∧
          loadVal m1 i64 (evBufPtr + 24#64) = some ptmpPtr ∧
          ∀ (k : Nat) (hk : k < evs.length),
            VkCad3dRatEventRoAt (evArrPtr + BitVec.ofNat 64 (32 * k)) (evs[k]'hk) m1) ∧
        let supp := vkCad3dAutoSolidSupported solA = true ∧ vkCad3dAutoSolidSupported solB = true
        let rawX := vkCad3dExtractXInts evs
        let xInts := vkCad3dSortDedupI64 rawX
        let fibers := vkCad3dBuildAutonomousFibers solA solB evs
        let yNeed := vkCad3dFibersYTotal fibers
        let maxRawYOk := ∀ (f : Nat) (hf : f < fibers.length),
          f % 2 = 0 →
          let prefY := vkCad3dFibersYTotal (fibers.take f)
          let sx := (fibers[f]'hf).sxQ
          prefY + (vkCad3dCollectFiberY solA sx).length +
            (vkCad3dCollectFiberY solB sx).length ≤ yCap ∧
          (fibers[f]'hf).yVals.length ≤ vkCad3dMaxYPerFiber
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
          (rc = 1#64 ↔
            supp ∧ 0 < rawX.length ∧ rawX.length ≤ xCap ∧
            fibers.length ≤ vkCad3dMaxFibers ∧ fibers.length ≤ fCap ∧ maxRawYOk) →
          (rc = 1#64 →
            (VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
               fCap yCap yNeed zsCap zCap zUsed0 xCap xInts.length ⋆
             VkCad3dAutoFibersPackAt fBufPtr yPoolPtr fibers ⋆
             VkCad3dFiber2DSlots (fBufPtr + BitVec.ofNat 64 (32 * fibers.length))
               (fCap - fibers.length) ⋆
             VkCad3dWord64Slots (yPoolPtr + BitVec.ofNat 64 (8 * yNeed)) (yCap - yNeed) ⋆
             VkCad3dI64ArrayAt xIntsPtr xInts ⋆
             VkCad3dWord64Slots (xIntsPtr + BitVec.ofNat 64 (8 * xInts.length))
               (xCap - xInts.length) ⋆
             cell64 outNfPtr (BitVec.ofNat 64 fibers.length) ⋆ R) m') →
          (rc ≠ 1#64 →
            ∃ yU' nx',
              (VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
                 fCap yCap yU' zsCap zCap zUsed0 xCap nx' ⋆
               VkCad3dFiber2DSlots fBufPtr fCap ⋆
               VkCad3dWord64Slots yPoolPtr yCap ⋆
               VkCad3dWord64Slots xIntsPtr xCap ⋆
               VkCad3dWord64Slots outNfPtr 1 ⋆ R) m') →
          Q (rc, ()) m')

/-- 28. `brep_vkcad3d_collect_cell_z`: exact autonomous `z`-root collector for one solid. -/
@[expose] public def vkCad3dCollectCellZSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (solPtr, sxBv, syBv, zOutPtr, zCapBv, curNBv, ()) m Q _ =>
    ∃ (sol : VkabSolidDescModel) (pref : List VkCad3dZRootModel) (R : Mem 64 → Prop),
      sol.surfs.length ≤ vkCad3dMaxSurfsProj ∧ sol.nodes.length ≤ vkabMaxNodes ∧
      (∀ s ∈ sol.surfs, VkabSurfValid s ∧ s.surfId < 2 ^ 32) ∧
      (∀ nd ∈ sol.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
        vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi) ∧
      -(32768 : Int) ≤ sxBv.toInt ∧ sxBv.toInt ≤ 32768 ∧
      -(32768 : Int) ≤ syBv.toInt ∧ syBv.toInt ≤ 32768 ∧
      curNBv.toNat = pref.length ∧ pref.length ≤ zCapBv.toNat ∧ zCapBv.toNat < 2 ^ 59 ∧
      (VkCad3dZRootArrayAt zOutPtr pref ⋆
       VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * pref.length))
         (zCapBv.toNat - pref.length) ⋆ R) m ∧
      (∀ m1 P, (P ⋆ R) m1 → VkCad3dSolidDescRoAt solPtr sol m1) ∧
      let supp := vkCad3dAutoSolidSupported sol = true
      let zs := vkCad3dCollectCellZ sol sxBv.toInt syBv.toInt
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (¬ supp → rc = 18446744073709551614#64 → m' = m → Q (rc, ()) m') ∧
        (supp → pref.length + zs.length ≤ zCapBv.toNat →
          rc = BitVec.ofNat 64 (pref.length + zs.length) →
          (VkCad3dZRootArrayAt zOutPtr (pref ++ zs) ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * (pref.length + zs.length)))
             (zCapBv.toNat - (pref.length + zs.length)) ⋆ R) m' → Q (rc, ()) m') ∧
        (supp → zCapBv.toNat < pref.length + zs.length →
          rc = 18446744073709551615#64 →
          (VkCad3dZRootSlots zOutPtr zCapBv.toNat ⋆ R) m' → Q (rc, ()) m')

/-- 29. `brep_vkcad3d_solve_z_stack_autonomous`: total-correctness Stage-3 z-stack solver. -/
@[expose] public def vkCad3dSolveZStackAutoSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (saPtr, sbPtr, sampPtr, zOutPtr, zCapBv, outNrPtr, ()) m Q _ =>
    ((saPtr = 0#64 ∨ sbPtr = 0#64 ∨ sampPtr = 0#64 ∨ outNrPtr = 0#64) ∧
      Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (saPtr ≠ 0#64 ∧ sbPtr ≠ 0#64 ∧ sampPtr ≠ 0#64 ∧ outNrPtr ≠ 0#64 ∧
      ∃ (solA solB : VkabSolidDescModel) (sm : VkCad3dBaseSample2DModel) (R : Mem 64 → Prop),
        (0 < zCapBv.toNat → zOutPtr ≠ 0#64) ∧ zCapBv.toNat < 2 ^ 59 ∧
        0 < solA.surfs.length ∧ solA.surfs.length ≤ vkCad3dMaxSurfsProj ∧
        0 < solB.surfs.length ∧ solB.surfs.length ≤ vkCad3dMaxSurfsProj ∧
        0 < solA.nodes.length ∧ solA.nodes.length ≤ vkabMaxNodes ∧
        0 < solB.nodes.length ∧ solB.nodes.length ≤ vkabMaxNodes ∧
        (∀ s ∈ solA.surfs, VkabSurfValid s ∧ s.surfId < 2 ^ 32) ∧
        (∀ s ∈ solB.surfs, VkabSurfValid s ∧ s.surfId < 2 ^ 32) ∧
        (∀ nd ∈ solA.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
          vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi) ∧
        (∀ nd ∈ solB.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
          vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi) ∧
        sm.q = 2 ∧ -(32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
        -(32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768 ∧
        (VkCad3dZRootSlots zOutPtr zCapBv.toNat ⋆ VkCad3dWord64Slots outNrPtr 1 ⋆ R) m ∧
        (∀ m1 P, (P ⋆ R) m1 →
          VkCad3dSolidDescRoAt saPtr solA m1 ∧ VkCad3dSolidDescRoAt sbPtr solB m1 ∧
          VkCad3dBaseSample2DRoAt sampPtr sm m1) ∧
        let supp := vkCad3dAutoSolidSupported solA = true ∧ vkCad3dAutoSolidSupported solB = true
        let rawZ := if sm.dim2 < 2 then []
          else vkCad3dCollectCellZ solA sm.sxQ sm.syQ ++ vkCad3dCollectCellZ solB sm.sxQ sm.syQ
        let res := vkCad3dSolveZStackAuto solA solB sm
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
          (rc = 1#64 ↔
            (sm.dim2 < 2 ∨ supp) ∧
            rawZ.length ≤ zCapBv.toNat ∧ res.roots.length ≤ vkCad3dMaxZRoots) →
          (¬ (sm.dim2 < 2) → ¬ supp →
            (vkCad3dAutoSolidSupported solA = true →
              (vkCad3dCollectCellZ solA sm.sxQ sm.syQ).length ≤ zCapBv.toNat) →
            rc = 3#64) →
          (rc = 1#64 →
            (VkCad3dZRootArrayAt zOutPtr res.roots ⋆
             VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * res.roots.length))
               (zCapBv.toNat - res.roots.length) ⋆
             cell64 outNrPtr (BitVec.ofNat 64 res.roots.length) ⋆ R) m') →
          (rc ≠ 1#64 →
            (VkCad3dZRootSlots zOutPtr zCapBv.toNat ⋆ VkCad3dWord64Slots outNrPtr 1 ⋆ R) m') →
          Q (rc, ()) m')

/-- 30. `brep_vkcad3d_build_autonomous`: top-level 1-arg self-contained autonomous 3D Collins CAD
pipeline CPS contract composing Stages 1–4 with ZERO caller-supplied fibers or z-root tables. -/
@[expose] public def vkCad3dBuildAutonomousSpec : Spec [i64] [i64] :=
  fun (actxPtr, ()) m Q _ =>
    (actxPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
    (actxPtr ≠ 0#64 ∧
      ∃ (pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr : BitVec 64)
        (fCap yCap yU0 zsCap zCap zU0 xCap nx0 : Nat) (R0 : Mem 64 → Prop),
        (VkCad3dAutoCtxHdrAt actxPtr pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
           fCap yCap yU0 zsCap zCap zU0 xCap nx0 ⋆ R0) m ∧
        ((pctxPtr = 0#64 ∧ Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
         (pctxPtr ≠ 0#64 ∧
          ∃ (fPtr0 lPtr asPtr riPtr roPtr smPtr evPtr exPtr : BitVec 64)
            (nF0 bCap nbOut0 ncOut0 op nEx fl pad : Nat) (R1 : Mem 64 → Prop),
            pctxPtr + 8#64 ≠ 0#64 ∧ pctxPtr + 64#64 ≠ 0#64 ∧
            (VkCad3dPipelineCtxHdrAt pctxPtr fPtr0 lPtr asPtr riPtr roPtr smPtr evPtr exPtr
               nF0 bCap nbOut0 ncOut0 op nEx fl pad ⋆ R1) m ∧
            (((fl ≠ vkCad3dCtxActive ∨ 2 < op) ∧
              Q (BitVec.ofNat 64 vkCad3dErrCertFail, ()) m) ∨
             (fl = vkCad3dCtxActive ∧ op ≤ 2 ∧
              (((lPtr = 0#64 ∨ asPtr = 0#64 ∨ riPtr = 0#64 ∨ roPtr = 0#64 ∨
                 smPtr = 0#64 ∨ evPtr = 0#64 ∨ fBufPtr = 0#64 ∨ yPoolPtr = 0#64 ∨
                 zsBufPtr = 0#64 ∨ zPoolPtr = 0#64 ∨ xIntsPtr = 0#64) ∧
                Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
               (lPtr ≠ 0#64 ∧ asPtr ≠ 0#64 ∧ riPtr ≠ 0#64 ∧ roPtr ≠ 0#64 ∧
                smPtr ≠ 0#64 ∧ evPtr ≠ 0#64 ∧ fBufPtr ≠ 0#64 ∧ yPoolPtr ≠ 0#64 ∧
                zsBufPtr ≠ 0#64 ∧ zPoolPtr ≠ 0#64 ∧ xIntsPtr ≠ 0#64 ∧
                ∃ (saPtr sbPtr basePtr : BitVec 64),
                  loadVal m i64 lPtr = some saPtr ∧
                  loadVal m i64 (lPtr + 8#64) = some sbPtr ∧
                  loadVal m i64 (lPtr + 16#64) = some basePtr ∧
                  (((basePtr = 0#64 ∨ saPtr = 0#64 ∨ sbPtr = 0#64) ∧
                    Q (BitVec.ofNat 64 vkCad3dErrDegenerate, ()) m) ∨
                   (basePtr ≠ 0#64 ∧ saPtr ≠ 0#64 ∧ sbPtr ≠ 0#64 ∧
                    let postExit (nb zu cur : Nat) (mS : Mem 64) : Prop :=
                      ∃ (c3Ptr baseP' : BitVec 64) (R5 : Mem 64 → Prop),
                        zu < 2 ^ 64 ∧ cur < 2 ^ 64 ∧
                        (VkCad3dWord64Slots (actxPtr + 80#64) 1 ⋆
                         VkCad3dWord64Slots (pctxPtr + 72#64) 1 ⋆ R5) mS ∧
                        ∀ m6,
                          (cell64 (actxPtr + 80#64) (BitVec.ofNat 64 zu) ⋆
                           cell64 (pctxPtr + 72#64) (BitVec.ofNat 64 cur) ⋆ R5) m6 →
                          loadVal m6 i64 (lPtr + 16#64) = some baseP' ∧
                          loadVal m6 i64 (lPtr + 48#64) = some c3Ptr ∧
                          loadVal m6 i64 (pctxPtr + 24#64) = some asPtr ∧
                          vkCad3dBuildAdjsAndSheetsSpec
                            (baseP', BitVec.ofNat 64 nb, c3Ptr,
                             BitVec.ofNat 64 cur, asPtr, ()) m6
                            (fun (rc4, ()) m7 =>
                              if rc4 = 1#64 then
                                ∃ (adP shP : BitVec 64) (naV nsV : Nat)
                                  (R6 : Mem 64 → Prop),
                                  naV < 2 ^ 64 ∧ nsV < 2 ^ 64 ∧
                                  (VkCad3dWord64Slots riPtr 4 ⋆
                                   VkCad3dWord64Slots (riPtr + 96#64) 1 ⋆ R6) m7 ∧
                                  (∀ mx P, (P ⋆ R6) mx →
                                    loadVal mx i64 (pctxPtr + 24#64) = some asPtr ∧
                                    loadVal mx i64 (pctxPtr + 32#64) = some riPtr ∧
                                    loadVal mx i64 (pctxPtr + 80#64) =
                                      some (BitVec.ofNat 64 op) ∧
                                    loadVal mx i64 asPtr = some adP ∧
                                    loadVal mx i64 (asPtr + 16#64) =
                                      some (BitVec.ofNat 64 naV) ∧
                                    loadVal mx i64 (asPtr + 24#64) = some shP ∧
                                    loadVal mx i64 (asPtr + 40#64) =
                                      some (BitVec.ofNat 64 nsV)) ∧
                                  ∀ m8,
                                    (cell64 riPtr adP ⋆
                                     cell64 (riPtr + 8#64) (BitVec.ofNat 64 naV) ⋆
                                     cell64 (riPtr + 16#64) shP ⋆
                                     cell64 (riPtr + 24#64) (BitVec.ofNat 64 nsV) ⋆
                                     cell64 (riPtr + 96#64) (BitVec.ofNat 64 op) ⋆
                                     R6) m8 →
                                    loadVal m8 i64 (lPtr + 16#64) = some baseP' ∧
                                    loadVal m8 i64 (lPtr + 48#64) = some c3Ptr ∧
                                    loadVal m8 i64 (pctxPtr + 32#64) = some riPtr ∧
                                    loadVal m8 i64 (pctxPtr + 40#64) = some roPtr ∧
                                    vkCad3dRegularizeAndExtractSpec
                                      (baseP', BitVec.ofNat 64 nb, c3Ptr,
                                       BitVec.ofNat 64 cur, riPtr, roPtr, ()) m8
                                      (fun (rc5, ()) m9 =>
                                        if rc5 = 1#64 then
                                          loadVal m9 i64 (lPtr + 48#64) = some c3Ptr ∧
                                          loadVal m9 i64 (pctxPtr + 32#64) = some riPtr ∧
                                          loadVal m9 i64 (pctxPtr + 40#64) = some roPtr ∧
                                          vkCad3dVerifyPinchAndStarsSpec
                                            (c3Ptr, BitVec.ofNat 64 cur,
                                             riPtr, roPtr, ()) m9 Q
                                            (fun _ _ _ _ => False)
                                        else Q (rc5, ()) m9)
                                      (fun _ _ _ _ => False)
                              else Q (rc4, ()) m7)
                            (fun _ _ _ _ => False)
                    let postStep (inv : Nat → Nat → Nat → Mem 64 → Prop)
                        (b zu cur : Nat) (mS : Mem 64) : Prop :=
                      zu ≤ zCap ∧
                      loadVal mS i64 lPtr = some saPtr ∧
                      loadVal mS i64 (lPtr + 8#64) = some sbPtr ∧
                      loadVal mS i64 (pctxPtr + 48#64) = some smPtr ∧
                      vkCad3dSolveZStackAutoSpec
                        (saPtr, sbPtr, smPtr + BitVec.ofNat 64 (48 * b),
                         zPoolPtr + BitVec.ofNat 64 (16 * zu),
                         BitVec.ofNat 64 (zCap - zu),
                         zsBufPtr + BitVec.ofNat 64 (16 * b) + 8#64, ()) mS
                        (fun (rcz, ()) mS1 =>
                          if rcz = 1#64 then
                            ∃ (nr : Nat) (RS : Mem 64 → Prop),
                              nr < 2 ^ 64 ∧ zu + nr ≤ zCap ∧
                              (VkCad3dWord64Slots
                                (zsBufPtr + BitVec.ofNat 64 (16 * b)) 1 ⋆ RS) mS1 ∧
                              ∀ mS2,
                                (cell64 (zsBufPtr + BitVec.ofNat 64 (16 * b))
                                   (zPoolPtr + BitVec.ofNat 64 (16 * zu)) ⋆ RS) mS2 →
                                loadVal mS2 i64
                                  (zsBufPtr + BitVec.ofNat 64 (16 * b) + 8#64) =
                                  some (BitVec.ofNat 64 nr) ∧
                                vkCad3dLiftOneStackSpec
                                  (lPtr, BitVec.ofNat 64 b, BitVec.ofNat 64 cur, ()) mS2
                                  (fun (rcl, ()) mS3 =>
                                    if rcl = 1#64 then
                                      ∃ sl : Nat,
                                        sl < 2 ^ 64 ∧ cur + sl < 2 ^ 64 ∧
                                        loadVal mS3 i64 (lPtr + 96#64) =
                                          some (BitVec.ofNat 64 sl) ∧
                                        inv (b + 1) (zu + nr) (cur + sl) mS3
                                    else Q (rcl, ()) mS3)
                                  (fun _ _ _ _ => False)
                          else Q (rcz, ()) mS1)
                        (fun _ _ _ _ => False)
                    let postBase (rc3 : BitVec 64) (m4 : Mem 64) : Prop :=
                      if rc3 = 1#64 then
                        ∃ nb : Nat,
                          nb < 2 ^ 64 ∧
                          loadVal m4 i64 (pctxPtr + 64#64) = some (BitVec.ofNat 64 nb) ∧
                          loadVal m4 i64 (actxPtr + 56#64) =
                            some (BitVec.ofNat 64 zsCap) ∧
                          ((zsCap < nb ∧
                            Q (BitVec.ofNat 64 vkCad3dErrCapacity, ()) m4) ∨
                           (nb ≤ zsCap ∧
                            ∃ R4 : Mem 64 → Prop,
                              (VkCad3dWord64Slots (lPtr + 24#64) 3 ⋆ R4) m4 ∧
                              (∀ mx P, (P ⋆ R4) mx →
                                loadVal mx i64 (pctxPtr + 48#64) = some smPtr ∧
                                loadVal mx i64 (actxPtr + 48#64) = some zsBufPtr) ∧
                              ∀ m5,
                                (cell64 (lPtr + 24#64) smPtr ⋆
                                 cell64 (lPtr + 32#64) (BitVec.ofNat 64 nb) ⋆
                                 cell64 (lPtr + 40#64) zsBufPtr ⋆ R4) m5 →
                                loadVal m5 i64 (actxPtr + 48#64) = some zsBufPtr ∧
                                loadVal m5 i64 (actxPtr + 64#64) = some zPoolPtr ∧
                                loadVal m5 i64 (actxPtr + 72#64) =
                                  some (BitVec.ofNat 64 zCap) ∧
                                ∃ (inv : Nat → Nat → Nat → Mem 64 → Prop),
                                  inv 0 0 0 m5 ∧
                                  ∀ b zu cur mS, inv b zu cur mS →
                                    (b < nb → postStep inv b zu cur mS) ∧
                                    (b = nb → postExit nb zu cur mS)))
                      else Q (rc3, ()) m4
                    let postFib (rc2 : BitVec 64) (m2 : Mem 64) : Prop :=
                      if rc2 = 1#64 then
                        ∃ (nF : Nat) (R2 : Mem 64 → Prop),
                          nF < 2 ^ 64 ∧
                          (VkCad3dWord64Slots pctxPtr 1 ⋆ R2) m2 ∧
                          (∀ mx P, (P ⋆ R2) mx →
                            loadVal mx i64 (actxPtr + 8#64) = some fBufPtr) ∧
                          ∀ m3, (cell64 pctxPtr fBufPtr ⋆ R2) m3 →
                            loadVal m3 i64 (actxPtr + 8#64) = some fBufPtr ∧
                            loadVal m3 i64 (pctxPtr + 8#64) = some (BitVec.ofNat 64 nF) ∧
                            loadVal m3 i64 (lPtr + 16#64) = some basePtr ∧
                            loadVal m3 i64 (pctxPtr + 48#64) = some smPtr ∧
                            loadVal m3 i64 (pctxPtr + 56#64) =
                              some (BitVec.ofNat 64 bCap) ∧
                            vkCad3dBuildBase2DSpec
                              (fBufPtr, BitVec.ofNat 64 nF, basePtr, smPtr,
                               BitVec.ofNat 64 bCap, pctxPtr + 64#64, ()) m3
                              (fun (rc3, ()) m4 => postBase rc3 m4)
                              (fun _ _ _ _ => False)
                      else Q (rc2, ()) m2
                    vkCad3dCollectXEventsSpec
                      (saPtr, sbPtr, exPtr, BitVec.ofNat 64 nEx, evPtr, ()) m
                      (fun (rc0, ()) m0 =>
                        if rc0 = 1#64 then
                          loadVal m0 i64 (pctxPtr + 88#64) = some evPtr ∧
                          vkCad3dSortDedupEventsSpec (evPtr, ()) m0
                            (fun (rc1, ()) m1 =>
                              if rc1 = 1#64 then
                                loadVal m1 i64 lPtr = some saPtr ∧
                                loadVal m1 i64 (lPtr + 8#64) = some sbPtr ∧
                                loadVal m1 i64 (pctxPtr + 88#64) = some evPtr ∧
                                vkCad3dBuildAutonomousFibersSpec
                                  (saPtr, sbPtr, evPtr, actxPtr, pctxPtr + 8#64, ()) m1
                                  (fun (rc2, ()) m2 => postFib rc2 m2)
                                  (fun _ _ _ _ => False)
                              else Q (rc1, ()) m1)
                            (fun _ _ _ _ => False)
                        else Q (rc0, ()) m0)
                      (fun _ _ _ _ => False))))))))))

/-! ## 9. Canonical 37-Entry Spec Table (Matching `brepVKernelCad3DMod.fns` Order) -/

/-- Exact canonical `SpecEntry` table for all `37` pure-GPR functions in `brepVKernelCad3DMod`
(`22` public exports + `15` internal decomposition helpers). -/
@[expose] public def vkCad3dSpecs : List SpecEntry :=
  [ ⟨"brep_vkcad3d_umul64_hi", [i64, i64], [i64], vkCad3dUmul64HiSpec, false⟩
  , ⟨"brep_vkcad3d_mul128_hi", [i64, i64], [i64], vkCad3dMul128HiSpec, false⟩
  , ⟨"brep_vkcad3d_cmp_mul128", [i64, i64, i64, i64], [i64], vkCad3dCmpMul128Spec, false⟩
  , ⟨"brep_vkcad3d_check_surf", [i64], [i64], vkCad3dCheckSurfSpec, false⟩
  , ⟨"brep_vkcad3d_eval_surf_sign_q", [i64, i64, i64, i64, i64, i64], [i64],
      vkCad3dEvalSurfSignQSpec, false⟩
  , ⟨"brep_vkcad3d_classify_csg_q", [i64, i64, i64, i64, i64], [i64],
      vkCad3dClassifyCsgQSpec, false⟩
  , ⟨"brep_vkcad3d_project_z_pair", [i64, i64, i64, i64, i64], [i64],
      vkCad3dProjectZPairSpec, false⟩
  , ⟨"brep_vkcad3d_collect_x_events", [i64, i64, i64, i64, i64], [i64],
      vkCad3dCollectXEventsSpec, false⟩
  , ⟨"brep_vkcad3d_sort_dedup_events", [i64], [i64], vkCad3dSortDedupEventsSpec, false⟩
  , ⟨"brep_vkcad3d_build_base_2d", [i64, i64, i64, i64, i64, i64], [i64],
      vkCad3dBuildBase2DSpec, false⟩
  , ⟨"brep_vkcad3d_lift_one_stack", [i64, i64, i64], [i64], vkCad3dLiftOneStackSpec, false⟩
  , ⟨"brep_vkcad3d_validate_adjs_sheets", [i64, i64, i64, i64, i64], [i64],
      vkCad3dValidateAdjsSheetsSpec, false⟩
  , ⟨"brep_vkcad3d_build_adjs_and_sheets", [i64, i64, i64, i64, i64], [i64],
      vkCad3dBuildAdjsAndSheetsSpec, false⟩
  , ⟨"brep_vkcad3d_regularize_and_extract", [i64, i64, i64, i64, i64, i64], [i64],
      vkCad3dRegularizeAndExtractSpec, false⟩
  , ⟨"brep_vkcad3d_jet_lt", [i64, i64], [i64], vkCad3dJetLtSpec, false⟩
  , ⟨"brep_vkcad3d_check_branch_rings", [i64, i64, i64, i64, i64], [i64],
      vkCad3dCheckBranchRingsSpec, false⟩
  , ⟨"brep_vkcad3d_check_vert_stars", [i64, i64, i64], [i64],
      vkCad3dCheckVertStarsSpec, false⟩
  , ⟨"brep_vkcad3d_verify_pinch_and_stars", [i64, i64, i64, i64], [i64],
      vkCad3dVerifyPinchAndStarsSpec, false⟩
  , ⟨"brep_vkcad3d_build_and_regularize", [i64], [i64], vkCad3dBuildAndRegularizeSpec, false⟩
  , ⟨"brep_vkcad3d_pt_in_convex_prim", [i64, i64, i64, i64, i64, i64], [i64],
      vkCad3dPtInConvexPrimSpec, false⟩
  , ⟨"brep_vkcad3d_check_prim_coords", [i64], [i64], vkCad3dCheckPrimCoordsSpec, false⟩
  , ⟨"brep_vkcad3d_check_prim_bounds", [i64, i64, i64], [i64],
      vkCad3dCheckPrimBoundsSpec, false⟩
  , ⟨"brep_vkcad3d_check_convex_containment", [i64, i64, i64], [i64],
      vkCad3dCheckConvexContainmentSpec, false⟩
  , ⟨"brep_vkcad3d_pbt_push_i64", [i64, i64, i64], [i64], vkCad3dPbtPushI64Spec, false⟩
  , ⟨"brep_vkcad3d_promote_bsp_nodes", [i64, i64], [i64], vkCad3dPromoteBspNodesSpec, false⟩
  , ⟨"brep_vkcad3d_promote_loop_verts", [i64, i64, i64, i64, i64, i64], [i64],
      vkCad3dPromoteLoopVertsSpec, false⟩
  , ⟨"brep_vkcad3d_promote_poly_to_pbt", [i64, i64], [i64], vkCad3dPromotePolyToPbtSpec, false⟩
  , ⟨"brep_vkcad3d_seg2d_pair_ok", [i64, i64, i64, i64], [i64], vkCad3dSeg2dPairOkSpec, false⟩
  , ⟨"brep_vkcad3d_check_2d_loop_simple", [i64, i64, i64, i64, i64], [i64],
      vkCad3dCheck2dLoopSimpleSpec, false⟩
  , ⟨"brep_vkcad3d_isqrt64", [i64], [i64], vkCad3dIsqrt64Spec, false⟩
  , ⟨"brep_vkcad3d_floor_div", [i64, i64], [i64], vkCad3dFloorDivSpec, false⟩
  , ⟨"brep_vkcad3d_sort_dedup_i64", [i64, i64], [i64], vkCad3dSortDedupI64Spec, false⟩
  , ⟨"brep_vkcad3d_collect_fiber_y", [i64, i64, i64, i64, i64], [i64],
      vkCad3dCollectFiberYSpec, false⟩
  , ⟨"brep_vkcad3d_build_autonomous_fibers", [i64, i64, i64, i64, i64], [i64],
      vkCad3dBuildAutonomousFibersSpec, false⟩
  , ⟨"brep_vkcad3d_collect_cell_z", [i64, i64, i64, i64, i64, i64], [i64],
      vkCad3dCollectCellZSpec, false⟩
  , ⟨"brep_vkcad3d_solve_z_stack_autonomous", [i64, i64, i64, i64, i64, i64], [i64],
      vkCad3dSolveZStackAutoSpec, false⟩
  , ⟨"brep_vkcad3d_build_autonomous", [i64], [i64], vkCad3dBuildAutonomousSpec, false⟩ ]

end LeanQbe.T.Examples.BRep.Spec
