/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticXform

/-!
# Arch-Free `Spec.XFree` Total-Correctness Separation-Logic Contracts for Stage P2
  (`BRep/Spec/VKernelAnalyticXform.lean`)

Exit-insensitive (`Spec.XFree`) total-correctness separation-logic contracts for all `40`
pure-GPR dual-arch (`Amd64` + `Arm64`) functions in `BRep/Src/VKernelAnalyticXform.lean`:
* Every exported function proves a **two-way biconditional** (`rc = 1#64 ↔ ValidInput ∧ CapOk`)
  with explicit frame `R`, establishing BOTH soundness AND total completeness (every valid
  bounded input with sufficient caller buffer capacity provably returns `1#64` and writes the
  exact transformed/promoted output!).

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-`Spec` imports,
`0` blanket `public section`, `<= 12` conjuncts per `pre`/`post`, all public decls prefixed
`vkax*` / `Vkax*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Slot & Read-Only / Owned Memory Predicates -/

/-- Exact contiguous `n`-word `u64` writable slot array at `p`. -/
@[expose] public def VkaxWord64Slots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ w : BitVec 64, cell64 p w m) ⋆ VkaxWord64Slots (p + 8#64) n

/-- Contiguous array of `cnt` elements of fixed `stride` bytes described by `elemAt`. -/
@[expose] public def VkaxArrayAt {α : Type} (stride : Nat) (elemAt : BitVec 64 → α → Mem 64 → Prop)
    (base : BitVec 64) : List α → Mem 64 → Prop
  | [] => emp
  | x :: xs => elemAt base x ⋆ VkaxArrayAt stride elemAt (base + BitVec.ofNat 64 stride) xs

/-- Writable uninitialized array of `cnt` elements of `wordsPerElem` 64-bit words. -/
@[expose] public def VkaxArraySlots (wordsPerElem : Nat) (base : BitVec 64) :
    Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
    VkaxWord64Slots base wordsPerElem ⋆
    VkaxArraySlots wordsPerElem (base + BitVec.ofNat 64 (8 * wordsPerElem)) n

/-- Read-only 128-byte `BrepVkaxMat3` at `p`. -/
@[expose] public def VkaxMat3RoAt (p : BitVec 64) (mat : VkaxMat3Model) (m : Mem 64) : Prop :=
  vkabInI64 mat.m00 ∧ vkabInI64 mat.m01 ∧ vkabInI64 mat.m02 ∧
  vkabInI64 mat.m10 ∧ vkabInI64 mat.m11 ∧ vkabInI64 mat.m12 ∧
  vkabInI64 mat.m20 ∧ vkabInI64 mat.m21 ∧ vkabInI64 mat.m22 ∧
  vkabInI64 mat.s ∧ vkabInI64 mat.tx ∧ vkabInI64 mat.ty ∧ vkabInI64 mat.tz ∧
  loadVal m i64 p = some (BitVec.ofInt 64 mat.m00) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 mat.m01) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 mat.m02) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 mat.m10) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 mat.m11) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 mat.m12) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 mat.m20) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 mat.m21) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 mat.m22) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 mat.s) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 mat.tx) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 mat.ty) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 mat.tz)

/-- Read-only 24-byte `BrepVkabStepVec3` at `p`. -/
@[expose] public def VkaxStepVec3RoAt (p : BitVec 64) (v : VkabStepVec3Model)
    (m : Mem 64) : Prop :=
  vkabInI64 v.xS ∧ vkabInI64 v.yS ∧ vkabInI64 v.zS ∧
  loadVal m i64 p = some (BitVec.ofInt 64 v.xS) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.yS) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 v.zS)

/-- Owned 24-byte `BrepVkabStepVec3` at `p`. -/
@[expose] public def VkaxStepVec3At (p : BitVec 64) (v : VkabStepVec3Model) : Mem 64 → Prop :=
  fun m =>
    vkabInI64 v.xS ∧ vkabInI64 v.yS ∧ vkabInI64 v.zS ∧
    (cell64 p (BitVec.ofInt 64 v.xS) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 v.yS) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 v.zS)) m

/-- Field-range invariant for `VkabSurfModel`. -/
@[expose] public def VkaxSurfInRange (s : VkabSurfModel) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind < 2 ^ 32 ∧ s.frameScale < 2 ^ 64 ∧
  vkabInI64 s.cx ∧ vkabInI64 s.cy ∧ vkabInI64 s.cz ∧
  vkabInI64 s.ux ∧ vkabInI64 s.uy ∧ vkabInI64 s.uz ∧
  vkabInI64 s.vx ∧ vkabInI64 s.vy ∧ vkabInI64 s.vz ∧
  vkabInI64 s.wx ∧ vkabInI64 s.wy ∧ vkabInI64 s.wz ∧
  vkabInI64 s.r1 ∧ vkabInI64 s.r2

/-- Read-only 128-byte `BrepVkabSurf` at `p`. -/
@[expose] public def VkaxSurfRoAt (p : BitVec 64) (s : VkabSurfModel) (m : Mem 64) : Prop :=
  VkaxSurfInRange s ∧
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

/-- Owned 128-byte `BrepVkabSurf` at `p`. -/
@[expose] public def VkaxSurfAt (p : BitVec 64) (s : VkabSurfModel) : Mem 64 → Prop :=
  fun m =>
    VkaxSurfInRange s ∧
    (cell (t := i32) p (BitVec.ofNat 32 s.surfId) ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.kind) ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 s.cx) ⋆
     cell64 (p + 24#64) (BitVec.ofInt 64 s.cy) ⋆
     cell64 (p + 32#64) (BitVec.ofInt 64 s.cz) ⋆
     cell64 (p + 40#64) (BitVec.ofInt 64 s.ux) ⋆
     cell64 (p + 48#64) (BitVec.ofInt 64 s.uy) ⋆
     cell64 (p + 56#64) (BitVec.ofInt 64 s.uz) ⋆
     cell64 (p + 64#64) (BitVec.ofInt 64 s.vx) ⋆
     cell64 (p + 72#64) (BitVec.ofInt 64 s.vy) ⋆
     cell64 (p + 80#64) (BitVec.ofInt 64 s.vz) ⋆
     cell64 (p + 88#64) (BitVec.ofInt 64 s.wx) ⋆
     cell64 (p + 96#64) (BitVec.ofInt 64 s.wy) ⋆
     cell64 (p + 104#64) (BitVec.ofInt 64 s.wz) ⋆
     cell64 (p + 112#64) (BitVec.ofInt 64 s.r1) ⋆
     cell64 (p + 120#64) (BitVec.ofInt 64 s.r2)) m

/-- Writable uninitialized 128-byte `BrepVkabSurf` slot at `p` (two `i32` + fifteen `i64`). -/
@[expose] public def VkaxSurfSlot (p : BitVec 64) : Mem 64 → Prop :=
  (fun m => ∃ w0 : BitVec 32, cell (t := i32) p w0 m) ⋆
  (fun m => ∃ w1 : BitVec 32, cell (t := i32) (p + 4#64) w1 m) ⋆
  VkaxWord64Slots (p + 8#64) 15

/-- Writable `n`-element `BrepVkabSurf` slot array at `base`. -/
@[expose] public def VkaxSurfSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkaxSurfSlot base ⋆ VkaxSurfSlots (base + 128#64) n

/-- Read-only 64-byte `BrepVkabCsgNode` at `p`. -/
@[expose] public def VkaxCsgNodeRoAt (p : BitVec 64) (nd : VkabCsgNodeModel)
    (m : Mem 64) : Prop :=
  nd.op < 2 ^ 64 ∧ nd.leftIdx < 2 ^ 64 ∧ nd.rightIdx < 2 ^ 64 ∧ nd.hasSlab < 2 ^ 64 ∧
  vkabInI64 nd.zLo ∧ vkabInI64 nd.zHi ∧
  loadVal m i64 p = some (BitVec.ofNat 64 nd.op) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 nd.leftIdx) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 nd.rightIdx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 nd.hasSlab) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 nd.zLo) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 nd.zHi)

/-- Owned 64-byte `BrepVkabCsgNode` at `p`. -/
@[expose] public def VkaxCsgNodeAt (p : BitVec 64) (nd : VkabCsgNodeModel) : Mem 64 → Prop :=
  fun m =>
    nd.op < 2 ^ 64 ∧ nd.leftIdx < 2 ^ 64 ∧ nd.rightIdx < 2 ^ 64 ∧ nd.hasSlab < 2 ^ 64 ∧
    vkabInI64 nd.zLo ∧ vkabInI64 nd.zHi ∧
    (cell64 p (BitVec.ofNat 64 nd.op) ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 nd.leftIdx) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 nd.rightIdx) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 nd.hasSlab) ⋆
     cell64 (p + 32#64) (BitVec.ofInt 64 nd.zLo) ⋆
     cell64 (p + 40#64) (BitVec.ofInt 64 nd.zHi) ⋆
     cell64 (p + 48#64) 0#64 ⋆ cell64 (p + 56#64) 0#64) m

/-- Read-only 32-byte `BrepVkabSolidDesc` + backing arrays at `p`. -/
@[expose] public def VkaxSolidDescRoAt (p : BitVec 64) (sol : VkabSolidDescModel)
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
      VkaxSurfRoAt (sPtr + BitVec.ofNat 64 (128 * i)) (sol.surfs[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sol.nodes.length),
      VkaxCsgNodeRoAt (nPtr + BitVec.ofNat 64 (64 * i)) (sol.nodes[i]'hi) m)

/-- Read-only 48-byte `BrepVkaxCsgOut` header pointers + capacities at `p`. -/
@[expose] public def VkaxCsgOutHdrRoAt (p sPtr nPtr outSolPtr : BitVec 64)
    (sCap nCap : Nat) (m : Mem 64) : Prop :=
  sPtr ≠ 0#64 ∧ nPtr ≠ 0#64 ∧ outSolPtr ≠ 0#64 ∧
  sCap < 2 ^ 56 ∧ nCap < 2 ^ 57 ∧
  (∀ i, i < sCap → sPtr + BitVec.ofNat 64 (128 * i) ≠ 0#64) ∧
  loadVal m i64 p = some sPtr ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 sCap) ∧
  loadVal m i64 (p + 16#64) = some nPtr ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 nCap) ∧
  loadVal m i64 (p + 32#64) = some outSolPtr

/-- Writable slots owned by `BrepVkaxCsgOut`. -/
@[expose] public def VkaxCsgOutSlots (sPtr nPtr outSolPtr : BitVec 64)
    (sCap nCap : Nat) : Mem 64 → Prop :=
  VkaxSurfSlots sPtr sCap ⋆ VkaxArraySlots 8 nPtr nCap ⋆ VkaxWord64Slots outSolPtr 4

/-- Owned output written by `brep_vkax_xform_csg` / `brep_vkax_promote_poly_to_csg`. -/
@[expose] public def VkaxCsgOutWritten (sPtr nPtr outSolPtr : BitVec 64)
    (sol : VkabSolidDescModel) (sCap nCap : Nat) : Mem 64 → Prop :=
  VkaxArrayAt 128 VkaxSurfAt sPtr sol.surfs ⋆
  VkaxSurfSlots (sPtr + BitVec.ofNat 64 (128 * sol.surfs.length)) (sCap - sol.surfs.length) ⋆
  VkaxArrayAt 64 VkaxCsgNodeAt nPtr sol.nodes ⋆
  VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * sol.nodes.length)) (nCap - sol.nodes.length) ⋆
  cell64 outSolPtr sPtr ⋆
  cell64 (outSolPtr + 8#64) (BitVec.ofNat 64 sol.surfs.length) ⋆
  cell64 (outSolPtr + 16#64) nPtr ⋆
  cell64 (outSolPtr + 24#64) (BitVec.ofNat 64 sol.nodes.length)

/-! ## 2. Shell Memory Predicates (`VkabShellModel` & `VkPolyShellModel` & `Bsp3D`) -/

/-- Read-only 72-byte `BrepVkabStepFrame` at `p`. -/
@[expose] public def VkaxStepFrameRoAt (p : BitVec 64) (fr : VkabStepFrameModel)
    (m : Mem 64) : Prop :=
  VkaxStepVec3RoAt p fr.orig m ∧
  VkaxStepVec3RoAt (p + 24#64) fr.ax m ∧
  VkaxStepVec3RoAt (p + 48#64) fr.refDir m

/-- Owned 72-byte `BrepVkabStepFrame` at `p`. -/
@[expose] public def VkaxStepFrameAt (p : BitVec 64) (fr : VkabStepFrameModel) : Mem 64 → Prop :=
  VkaxStepVec3At p fr.orig ⋆ VkaxStepVec3At (p + 24#64) fr.ax ⋆
  VkaxStepVec3At (p + 48#64) fr.refDir

/-- Read-only 32-byte `BrepVkabStepVert` at `p`. -/
@[expose] public def VkaxStepVertRoAt (p : BitVec 64) (v : VkabStepVertModel)
    (m : Mem 64) : Prop :=
  v.geomVertId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 v.geomVertId) ∧
  VkaxStepVec3RoAt (p + 8#64) v.pt m

/-- Owned 32-byte `BrepVkabStepVert` at `p`. -/
@[expose] public def VkaxStepVertAt (p : BitVec 64) (v : VkabStepVertModel) : Mem 64 → Prop :=
  fun m =>
    v.geomVertId < 2 ^ 64 ∧
    (cell64 p (BitVec.ofNat 64 v.geomVertId) ⋆ VkaxStepVec3At (p + 8#64) v.pt) m

/-- Read-only 32-byte `BrepVkabStepCtrlPt` at `p`. -/
@[expose] public def VkaxStepCtrlPtRoAt (p : BitVec 64) (c : VkabStepCtrlPtModel)
    (m : Mem 64) : Prop :=
  c.wS < 2 ^ 64 ∧ VkaxStepVec3RoAt p c.pt m ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 c.wS)

/-- Owned 32-byte `BrepVkabStepCtrlPt` at `p`. -/
@[expose] public def VkaxStepCtrlPtAt (p : BitVec 64) (c : VkabStepCtrlPtModel) : Mem 64 → Prop :=
  fun m =>
    c.wS < 2 ^ 64 ∧ (VkaxStepVec3At p c.pt ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 c.wS)) m

/-- Read-only 16-byte `BrepVkabStepKnot` at `p`. -/
@[expose] public def VkaxStepKnotRoAt (p : BitVec 64) (k : VkabStepKnotModel)
    (m : Mem 64) : Prop :=
  vkabInI64 k.uS ∧ k.mult < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 k.uS) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 k.mult)

/-- Owned 16-byte `BrepVkabStepKnot` at `p`. -/
@[expose] public def VkaxStepKnotAt (p : BitVec 64) (k : VkabStepKnotModel) : Mem 64 → Prop :=
  fun m =>
    vkabInI64 k.uS ∧ k.mult < 2 ^ 64 ∧
    (cell64 p (BitVec.ofInt 64 k.uS) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 k.mult)) m

/-- Read-only 16-byte `BrepVkabStepPt2` at `p`. -/
@[expose] public def VkaxStepPt2RoAt (p : BitVec 64) (pt : VkabStepPt2Model)
    (m : Mem 64) : Prop :=
  vkabInI64 pt.uS ∧ vkabInI64 pt.vS ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.uS) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.vS)

/-- Owned 16-byte `BrepVkabStepPt2` at `p`. -/
@[expose] public def VkaxStepPt2At (p : BitVec 64) (pt : VkabStepPt2Model) : Mem 64 → Prop :=
  fun m =>
    vkabInI64 pt.uS ∧ vkabInI64 pt.vS ∧
    (cell64 p (BitVec.ofInt 64 pt.uS) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 pt.vS)) m

/-- Read-only 32-byte `BrepVkabStepPcurve` at `p`. -/
@[expose] public def VkaxStepPcurveRoAt (p : BitVec 64) (pc : VkabStepPcurveModel)
    (m : Mem 64) : Prop :=
  pc.faceId < 2 ^ 32 ∧ pc.deg < 2 ^ 32 ∧ pc.ptStart < 2 ^ 32 ∧
  pc.ptCnt < 2 ^ 32 ∧ pc.knotStart < 2 ^ 32 ∧ pc.knotCnt < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 pc.faceId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 pc.deg) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 pc.ptStart) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 pc.ptCnt) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 pc.knotStart) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 pc.knotCnt)

/-- Owned 32-byte `BrepVkabStepPcurve` at `p`. -/
@[expose] public def VkaxStepPcurveAt (p : BitVec 64) (pc : VkabStepPcurveModel) :
    Mem 64 → Prop :=
  fun m =>
    pc.faceId < 2 ^ 32 ∧ pc.deg < 2 ^ 32 ∧ pc.ptStart < 2 ^ 32 ∧
    pc.ptCnt < 2 ^ 32 ∧ pc.knotStart < 2 ^ 32 ∧ pc.knotCnt < 2 ^ 32 ∧
    (cell (t := i32) p (BitVec.ofNat 32 pc.faceId) ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 pc.deg) ⋆
     cell (t := i32) (p + 8#64) (BitVec.ofNat 32 pc.ptStart) ⋆
     cell (t := i32) (p + 12#64) (BitVec.ofNat 32 pc.ptCnt) ⋆
     cell (t := i32) (p + 16#64) (BitVec.ofNat 32 pc.knotStart) ⋆
     cell (t := i32) (p + 20#64) (BitVec.ofNat 32 pc.knotCnt) ⋆
     cell64 (p + 24#64) 0#64) m

/-- Writable uninitialized 32-byte `BrepVkabStepPcurve` slot at `p`. -/
@[expose] public def VkaxStepPcurveSlot (p : BitVec 64) : Mem 64 → Prop :=
  (fun m => ∃ w : BitVec 32, cell (t := i32) p w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 4#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 8#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 12#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 16#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 20#64) w m) ⋆
  (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m)

/-- Read-only 144-byte `BrepVkabStepEdge` at `p`. -/
@[expose] public def VkaxStepEdgeRoAt (p : BitVec 64) (ed : VkabStepEdgeModel)
    (m : Mem 64) : Prop :=
  ed.geomEdgeId < 2 ^ 32 ∧ ed.curveKind < 2 ^ 32 ∧ ed.vStart < 2 ^ 32 ∧ ed.vEnd < 2 ^ 32 ∧
  ed.hePos < 2 ^ 32 ∧ ed.heNeg < 2 ^ 32 ∧ ed.bsDeg < 2 ^ 32 ∧ ed.bsCtrlSt < 2 ^ 32 ∧
  ed.bsCtrlCnt < 2 ^ 32 ∧ ed.bsKnotSt < 2 ^ 32 ∧ ed.bsKnotCnt < 2 ^ 32 ∧
  ed.pcStart < 2 ^ 32 ∧ ed.pcCnt < 2 ^ 32 ∧ ed.param0S < 2 ^ 64 ∧ ed.param1S < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 ed.geomEdgeId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 ed.curveKind) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 ed.vStart) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 ed.vEnd) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 ed.hePos) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 ed.heNeg) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 ed.bsDeg) ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 ed.bsCtrlSt) ∧
  loadVal m i32 (p + 32#64) = some (BitVec.ofNat 32 ed.bsCtrlCnt) ∧
  loadVal m i32 (p + 36#64) = some (BitVec.ofNat 32 ed.bsKnotSt) ∧
  loadVal m i32 (p + 40#64) = some (BitVec.ofNat 32 ed.bsKnotCnt) ∧
  loadVal m i32 (p + 44#64) = some (BitVec.ofNat 32 ed.pcStart) ∧
  loadVal m i32 (p + 48#64) = some (BitVec.ofNat 32 ed.pcCnt) ∧
  VkaxStepFrameRoAt (p + 56#64) ed.frame m ∧
  loadVal m i64 (p + 128#64) = some (BitVec.ofNat 64 ed.param0S) ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofNat 64 ed.param1S)

/-- Owned 144-byte `BrepVkabStepEdge` at `p`. -/
@[expose] public def VkaxStepEdgeAt (p : BitVec 64) (ed : VkabStepEdgeModel) : Mem 64 → Prop :=
  fun m =>
    ed.geomEdgeId < 2 ^ 32 ∧ ed.curveKind < 2 ^ 32 ∧ ed.vStart < 2 ^ 32 ∧ ed.vEnd < 2 ^ 32 ∧
    ed.hePos < 2 ^ 32 ∧ ed.heNeg < 2 ^ 32 ∧ ed.bsDeg < 2 ^ 32 ∧ ed.bsCtrlSt < 2 ^ 32 ∧
    ed.bsCtrlCnt < 2 ^ 32 ∧ ed.bsKnotSt < 2 ^ 32 ∧ ed.bsKnotCnt < 2 ^ 32 ∧
    ed.pcStart < 2 ^ 32 ∧ ed.pcCnt < 2 ^ 32 ∧ ed.param0S < 2 ^ 64 ∧ ed.param1S < 2 ^ 64 ∧
    (cell (t := i32) p (BitVec.ofNat 32 ed.geomEdgeId) ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 ed.curveKind) ⋆
     cell (t := i32) (p + 8#64) (BitVec.ofNat 32 ed.vStart) ⋆
     cell (t := i32) (p + 12#64) (BitVec.ofNat 32 ed.vEnd) ⋆
     cell (t := i32) (p + 16#64) (BitVec.ofNat 32 ed.hePos) ⋆
     cell (t := i32) (p + 20#64) (BitVec.ofNat 32 ed.heNeg) ⋆
     cell (t := i32) (p + 24#64) (BitVec.ofNat 32 ed.bsDeg) ⋆
     cell (t := i32) (p + 28#64) (BitVec.ofNat 32 ed.bsCtrlSt) ⋆
     cell (t := i32) (p + 32#64) (BitVec.ofNat 32 ed.bsCtrlCnt) ⋆
     cell (t := i32) (p + 36#64) (BitVec.ofNat 32 ed.bsKnotSt) ⋆
     cell (t := i32) (p + 40#64) (BitVec.ofNat 32 ed.bsKnotCnt) ⋆
     cell (t := i32) (p + 44#64) (BitVec.ofNat 32 ed.pcStart) ⋆
     cell (t := i32) (p + 48#64) (BitVec.ofNat 32 ed.pcCnt) ⋆
     cell (t := i32) (p + 52#64) 0#32 ⋆
     VkaxStepFrameAt (p + 56#64) ed.frame ⋆
     cell64 (p + 128#64) (BitVec.ofNat 64 ed.param0S) ⋆
     cell64 (p + 136#64) (BitVec.ofNat 64 ed.param1S)) m

/-- Writable uninitialized 144-byte `BrepVkabStepEdge` slot at `p`. -/
@[expose] public def VkaxStepEdgeSlot (p : BitVec 64) : Mem 64 → Prop :=
  (fun m => ∃ w : BitVec 32, cell (t := i32) p w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 4#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 8#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 12#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 16#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 20#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 24#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 28#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 32#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 36#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 40#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 44#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 48#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 52#64) w m) ⋆
  VkaxWord64Slots (p + 56#64) 11

/-- Read-only 32-byte `BrepVkabStepHe` at `p`. -/
@[expose] public def VkaxStepHeRoAt (p : BitVec 64) (he : VkabStepHeModel) (m : Mem 64) : Prop :=
  he.geomEdgeId < 2 ^ 32 ∧ he.sense < 2 ^ 32 ∧ he.loopId < 2 ^ 32 ∧
  he.twin < 2 ^ 32 ∧ he.next < 2 ^ 32 ∧ he.prev < 2 ^ 32 ∧ he.shellId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 he.geomEdgeId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 he.sense) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 he.loopId) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 he.twin) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 he.next) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 he.prev) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 he.shellId)

/-- Owned 32-byte `BrepVkabStepHe` at `p`. -/
@[expose] public def VkaxStepHeAt (p : BitVec 64) (he : VkabStepHeModel) : Mem 64 → Prop :=
  fun m =>
    he.geomEdgeId < 2 ^ 32 ∧ he.sense < 2 ^ 32 ∧ he.loopId < 2 ^ 32 ∧
    he.twin < 2 ^ 32 ∧ he.next < 2 ^ 32 ∧ he.prev < 2 ^ 32 ∧ he.shellId < 2 ^ 32 ∧
    (cell (t := i32) p (BitVec.ofNat 32 he.geomEdgeId) ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 he.sense) ⋆
     cell (t := i32) (p + 8#64) (BitVec.ofNat 32 he.loopId) ⋆
     cell (t := i32) (p + 12#64) (BitVec.ofNat 32 he.twin) ⋆
     cell (t := i32) (p + 16#64) (BitVec.ofNat 32 he.next) ⋆
     cell (t := i32) (p + 20#64) (BitVec.ofNat 32 he.prev) ⋆
     cell (t := i32) (p + 24#64) (BitVec.ofNat 32 he.shellId) ⋆
     cell (t := i32) (p + 28#64) 0#32) m

/-- Writable uninitialized 32-byte `BrepVkabStepHe` slot at `p` (`8` `i32` cells). -/
@[expose] public def VkaxStepHeSlot (p : BitVec 64) : Mem 64 → Prop :=
  (fun m => ∃ w : BitVec 32, cell (t := i32) p w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 4#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 8#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 12#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 16#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 20#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 24#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 28#64) w m)

/-- Read-only 16-byte `BrepVkabStepLoop` at `p`. -/
@[expose] public def VkaxStepLoopRoAt (p : BitVec 64) (lp : VkabStepLoopModel)
    (m : Mem 64) : Prop :=
  lp.heStart < 2 ^ 32 ∧ lp.heCnt < 2 ^ 32 ∧ lp.isOuter < 2 ^ 32 ∧ lp.faceId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 lp.heStart) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 lp.heCnt) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 lp.isOuter) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 lp.faceId)

/-- Owned 16-byte `BrepVkabStepLoop` at `p`. -/
@[expose] public def VkaxStepLoopAt (p : BitVec 64) (lp : VkabStepLoopModel) : Mem 64 → Prop :=
  fun m =>
    lp.heStart < 2 ^ 32 ∧ lp.heCnt < 2 ^ 32 ∧ lp.isOuter < 2 ^ 32 ∧ lp.faceId < 2 ^ 32 ∧
    (cell (t := i32) p (BitVec.ofNat 32 lp.heStart) ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 lp.heCnt) ⋆
     cell (t := i32) (p + 8#64) (BitVec.ofNat 32 lp.isOuter) ⋆
     cell (t := i32) (p + 12#64) (BitVec.ofNat 32 lp.faceId)) m

/-- Writable uninitialized 16-byte `BrepVkabStepLoop` slot at `p`. -/
@[expose] public def VkaxStepLoopSlot (p : BitVec 64) : Mem 64 → Prop :=
  (fun m => ∃ w : BitVec 32, cell (t := i32) p w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 4#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 8#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 12#64) w m)

/-- Read-only 64-byte `BrepVkabFace` at `p`. -/
@[expose] public def VkaxFaceRoAt (p : BitVec 64) (fc : VkabFaceModel) (m : Mem 64) : Prop :=
  fc.faceId < 2 ^ 64 ∧ fc.shellId < 2 ^ 64 ∧ fc.surfId < 2 ^ 64 ∧ fc.orient < 2 ^ 64 ∧
  fc.loopStart < 2 ^ 64 ∧ fc.loopCnt < 2 ^ 64 ∧ fc.coneROrigS < 2 ^ 64 ∧ fc.coneSemiS < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 fc.faceId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 fc.shellId) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 fc.surfId) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 fc.orient) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 fc.loopStart) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 fc.loopCnt) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 fc.coneROrigS) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 fc.coneSemiS)

/-- Owned 64-byte `BrepVkabFace` at `p`. -/
@[expose] public def VkaxFaceAt (p : BitVec 64) (fc : VkabFaceModel) : Mem 64 → Prop :=
  fun m =>
    fc.faceId < 2 ^ 64 ∧ fc.shellId < 2 ^ 64 ∧ fc.surfId < 2 ^ 64 ∧ fc.orient < 2 ^ 64 ∧
    fc.loopStart < 2 ^ 64 ∧ fc.loopCnt < 2 ^ 64 ∧ fc.coneROrigS < 2 ^ 64 ∧ fc.coneSemiS < 2 ^ 64 ∧
    (cell64 p (BitVec.ofNat 64 fc.faceId) ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 fc.shellId) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 fc.surfId) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 fc.orient) ⋆
     cell64 (p + 32#64) (BitVec.ofNat 64 fc.loopStart) ⋆
     cell64 (p + 40#64) (BitVec.ofNat 64 fc.loopCnt) ⋆
     cell64 (p + 48#64) (BitVec.ofNat 64 fc.coneROrigS) ⋆
     cell64 (p + 56#64) (BitVec.ofNat 64 fc.coneSemiS)) m

/-- Read-only 32-byte `BrepVkabStepShell` at `p`. -/
@[expose] public def VkaxStepShellRoAt (p : BitVec 64) (sh : VkabStepShellModel)
    (m : Mem 64) : Prop :=
  sh.shellId < 2 ^ 32 ∧ sh.solidId < 2 ^ 32 ∧ sh.isVoid < 2 ^ 32 ∧
  sh.faceStart < 2 ^ 32 ∧ sh.faceCnt < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 sh.shellId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 sh.solidId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 sh.isVoid) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 sh.faceStart) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 sh.faceCnt)

/-- Owned 32-byte `BrepVkabStepShell` at `p`. -/
@[expose] public def VkaxStepShellAt (p : BitVec 64) (sh : VkabStepShellModel) : Mem 64 → Prop :=
  fun m =>
    sh.shellId < 2 ^ 32 ∧ sh.solidId < 2 ^ 32 ∧ sh.isVoid < 2 ^ 32 ∧
    sh.faceStart < 2 ^ 32 ∧ sh.faceCnt < 2 ^ 32 ∧
    (cell (t := i32) p (BitVec.ofNat 32 sh.shellId) ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 sh.solidId) ⋆
     cell (t := i32) (p + 8#64) (BitVec.ofNat 32 sh.isVoid) ⋆
     cell (t := i32) (p + 12#64) (BitVec.ofNat 32 sh.faceStart) ⋆
     cell (t := i32) (p + 16#64) (BitVec.ofNat 32 sh.faceCnt) ⋆
     cell (t := i32) (p + 20#64) 0#32 ⋆ cell64 (p + 24#64) 0#64) m

/-- Writable uninitialized 32-byte `BrepVkabStepShell` slot at `p`. -/
@[expose] public def VkaxStepShellSlot (p : BitVec 64) : Mem 64 → Prop :=
  (fun m => ∃ w : BitVec 32, cell (t := i32) p w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 4#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 8#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 12#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 16#64) w m) ⋆
  (fun m => ∃ w : BitVec 32, cell (t := i32) (p + 20#64) w m) ⋆
  (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m)

/-- Read-only 16-byte `BrepVkabStepSolid` at `p`. -/
@[expose] public def VkaxStepSolidRoAt (p : BitVec 64) (so : VkabStepSolidModel)
    (m : Mem 64) : Prop :=
  so.solidId < 2 ^ 32 ∧ so.shellStart < 2 ^ 32 ∧ so.shellCnt < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 so.solidId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 so.shellStart) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 so.shellCnt)

/-- Owned 16-byte `BrepVkabStepSolid` at `p`. -/
@[expose] public def VkaxStepSolidAt (p : BitVec 64) (so : VkabStepSolidModel) : Mem 64 → Prop :=
  fun m =>
    so.solidId < 2 ^ 32 ∧ so.shellStart < 2 ^ 32 ∧ so.shellCnt < 2 ^ 32 ∧
    (cell (t := i32) p (BitVec.ofNat 32 so.solidId) ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 so.shellStart) ⋆
     cell (t := i32) (p + 8#64) (BitVec.ofNat 32 so.shellCnt) ⋆
     cell (t := i32) (p + 12#64) 0#32) m

/-- Read-only 112-byte `BrepVkabShellHdr` at `p`. -/
@[expose] public def VkaxShellHdrRoAt (p : BitVec 64) (h : VkabShellHdrModel)
    (m : Mem 64) : Prop :=
  h.nVerts < 2 ^ 64 ∧ h.nSurfs < 2 ^ 64 ∧ h.nCtrlPts < 2 ^ 64 ∧ h.nKnots < 2 ^ 64 ∧
  h.nPcurvePts < 2 ^ 64 ∧ h.nPcurves < 2 ^ 64 ∧ h.nEdges < 2 ^ 64 ∧ h.nHes < 2 ^ 64 ∧
  h.nLoops < 2 ^ 64 ∧ h.nFaces < 2 ^ 64 ∧ h.nShells < 2 ^ 64 ∧ h.nSolids < 2 ^ 64 ∧
  h.coordScale < 2 ^ 64 ∧ h.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 h.nVerts) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 h.nSurfs) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 h.nCtrlPts) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 h.nKnots) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 h.nPcurvePts) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 h.nPcurves) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 h.nEdges) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 h.nHes) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofNat 64 h.nLoops) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 h.nFaces) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofNat 64 h.nShells) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 h.nSolids) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 h.coordScale) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 h.flags)

/-- Owned 112-byte `BrepVkabShellHdr` at `p`. -/
@[expose] public def VkaxShellHdrAt (p : BitVec 64) (h : VkabShellHdrModel) : Mem 64 → Prop :=
  fun m =>
    h.nVerts < 2 ^ 64 ∧ h.nSurfs < 2 ^ 64 ∧ h.nCtrlPts < 2 ^ 64 ∧ h.nKnots < 2 ^ 64 ∧
    h.nPcurvePts < 2 ^ 64 ∧ h.nPcurves < 2 ^ 64 ∧ h.nEdges < 2 ^ 64 ∧ h.nHes < 2 ^ 64 ∧
    h.nLoops < 2 ^ 64 ∧ h.nFaces < 2 ^ 64 ∧ h.nShells < 2 ^ 64 ∧ h.nSolids < 2 ^ 64 ∧
    h.coordScale < 2 ^ 64 ∧ h.flags < 2 ^ 64 ∧
    (cell64 p (BitVec.ofNat 64 h.nVerts) ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 h.nSurfs) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 h.nCtrlPts) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 h.nKnots) ⋆
     cell64 (p + 32#64) (BitVec.ofNat 64 h.nPcurvePts) ⋆
     cell64 (p + 40#64) (BitVec.ofNat 64 h.nPcurves) ⋆
     cell64 (p + 48#64) (BitVec.ofNat 64 h.nEdges) ⋆
     cell64 (p + 56#64) (BitVec.ofNat 64 h.nHes) ⋆
     cell64 (p + 64#64) (BitVec.ofNat 64 h.nLoops) ⋆
     cell64 (p + 72#64) (BitVec.ofNat 64 h.nFaces) ⋆
     cell64 (p + 80#64) (BitVec.ofNat 64 h.nShells) ⋆
     cell64 (p + 88#64) (BitVec.ofNat 64 h.nSolids) ⋆
     cell64 (p + 96#64) (BitVec.ofNat 64 h.coordScale) ⋆
     cell64 (p + 104#64) (BitVec.ofNat 64 h.flags)) m

/-- Pointer bundle for the 12 arrays of `BrepVkabShellBufs` / `BrepVkaxShellMutBufs`. -/
public structure VkaxShellPtrs where
  verts     : BitVec 64
  surfs     : BitVec 64
  ctrlPts   : BitVec 64
  knots     : BitVec 64
  pcurvePts : BitVec 64
  pcurves   : BitVec 64
  edges     : BitVec 64
  hes       : BitVec 64
  loops     : BitVec 64
  faces     : BitVec 64
  shells    : BitVec 64
  solids    : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- Non-NULL & cap-bound descriptor validity for `VkaxShellPtrs` + `VkaxShellCaps`. -/
@[expose] public def VkaxShellBufsDescRoAt (p : BitVec 64) (ptrs : VkaxShellPtrs)
    (caps : VkaxShellCaps) (m : Mem 64) : Prop :=
  ptrs.verts ≠ 0#64 ∧ ptrs.surfs ≠ 0#64 ∧ ptrs.edges ≠ 0#64 ∧ ptrs.hes ≠ 0#64 ∧
  ptrs.loops ≠ 0#64 ∧ ptrs.faces ≠ 0#64 ∧ ptrs.shells ≠ 0#64 ∧ ptrs.solids ≠ 0#64 ∧
  caps.vertsCap < 2 ^ 56 ∧ caps.surfsCap < 2 ^ 56 ∧ caps.ctrlCap < 2 ^ 56 ∧
  caps.knotsCap < 2 ^ 56 ∧ caps.pcurvePtCap < 2 ^ 56 ∧ caps.pcurvesCap < 2 ^ 56 ∧
  caps.edgesCap < 2 ^ 56 ∧ caps.hesCap < 2 ^ 56 ∧ caps.loopsCap < 2 ^ 56 ∧
  caps.facesCap < 2 ^ 56 ∧ caps.shellsCap < 2 ^ 56 ∧ caps.solidsCap < 2 ^ 56 ∧
  (∀ i, i < caps.surfsCap → ptrs.surfs + BitVec.ofNat 64 (128 * i) ≠ 0#64) ∧
  loadVal m i64 p = some ptrs.verts ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 caps.vertsCap) ∧
  loadVal m i64 (p + 16#64) = some ptrs.surfs ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 caps.surfsCap) ∧
  loadVal m i64 (p + 32#64) = some ptrs.ctrlPts ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 caps.ctrlCap) ∧
  loadVal m i64 (p + 48#64) = some ptrs.knots ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 caps.knotsCap) ∧
  loadVal m i64 (p + 64#64) = some ptrs.pcurvePts ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 caps.pcurvePtCap) ∧
  loadVal m i64 (p + 80#64) = some ptrs.pcurves ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 caps.pcurvesCap) ∧
  loadVal m i64 (p + 96#64) = some ptrs.edges ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 caps.edgesCap) ∧
  loadVal m i64 (p + 112#64) = some ptrs.hes ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 caps.hesCap) ∧
  loadVal m i64 (p + 128#64) = some ptrs.loops ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofNat 64 caps.loopsCap) ∧
  loadVal m i64 (p + 144#64) = some ptrs.faces ∧
  loadVal m i64 (p + 152#64) = some (BitVec.ofNat 64 caps.facesCap) ∧
  loadVal m i64 (p + 160#64) = some ptrs.shells ∧
  loadVal m i64 (p + 168#64) = some (BitVec.ofNat 64 caps.shellsCap) ∧
  loadVal m i64 (p + 176#64) = some ptrs.solids ∧
  loadVal m i64 (p + 184#64) = some (BitVec.ofNat 64 caps.solidsCap)

/-- Read-only backing arrays of a `VkabShellModel` referenced by `ptrs`. -/
@[expose] public def VkaxShellArraysRoAt (ptrs : VkaxShellPtrs) (sh : VkabShellModel)
    (m : Mem 64) : Prop :=
  sh.verts.length = sh.hdr.nVerts ∧ sh.surfs.length = sh.hdr.nSurfs ∧
  sh.ctrlPts.length = sh.hdr.nCtrlPts ∧ sh.knots.length = sh.hdr.nKnots ∧
  sh.pcurvePts.length = sh.hdr.nPcurvePts ∧ sh.pcurves.length = sh.hdr.nPcurves ∧
  sh.edges.length = sh.hdr.nEdges ∧ sh.hes.length = sh.hdr.nHes ∧
  sh.loops.length = sh.hdr.nLoops ∧ sh.faces.length = sh.hdr.nFaces ∧
  sh.shells.length = sh.hdr.nShells ∧ sh.solids.length = sh.hdr.nSolids ∧
  (sh.ctrlPts.length > 0 → ptrs.ctrlPts ≠ 0#64) ∧
  (sh.knots.length > 0 → ptrs.knots ≠ 0#64) ∧
  (sh.pcurvePts.length > 0 → ptrs.pcurvePts ≠ 0#64) ∧
  (sh.pcurves.length > 0 → ptrs.pcurves ≠ 0#64) ∧
  (∀ (i : Nat) (hi : i < sh.verts.length),
    VkaxStepVertRoAt (ptrs.verts + BitVec.ofNat 64 (32 * i)) (sh.verts[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sh.surfs.length),
    ptrs.surfs + BitVec.ofNat 64 (128 * i) ≠ 0#64 ∧
    VkaxSurfRoAt (ptrs.surfs + BitVec.ofNat 64 (128 * i)) (sh.surfs[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sh.ctrlPts.length),
    VkaxStepCtrlPtRoAt (ptrs.ctrlPts + BitVec.ofNat 64 (32 * i)) (sh.ctrlPts[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sh.knots.length),
    VkaxStepKnotRoAt (ptrs.knots + BitVec.ofNat 64 (16 * i)) (sh.knots[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sh.pcurvePts.length),
    VkaxStepPt2RoAt (ptrs.pcurvePts + BitVec.ofNat 64 (16 * i)) (sh.pcurvePts[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sh.pcurves.length),
    VkaxStepPcurveRoAt (ptrs.pcurves + BitVec.ofNat 64 (32 * i)) (sh.pcurves[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sh.edges.length),
    VkaxStepEdgeRoAt (ptrs.edges + BitVec.ofNat 64 (144 * i)) (sh.edges[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sh.hes.length),
    VkaxStepHeRoAt (ptrs.hes + BitVec.ofNat 64 (32 * i)) (sh.hes[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sh.loops.length),
    VkaxStepLoopRoAt (ptrs.loops + BitVec.ofNat 64 (16 * i)) (sh.loops[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sh.faces.length),
    VkaxFaceRoAt (ptrs.faces + BitVec.ofNat 64 (64 * i)) (sh.faces[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sh.shells.length),
    VkaxStepShellRoAt (ptrs.shells + BitVec.ofNat 64 (32 * i)) (sh.shells[i]'hi) m) ∧
  (∀ (i : Nat) (hi : i < sh.solids.length),
    VkaxStepSolidRoAt (ptrs.solids + BitVec.ofNat 64 (16 * i)) (sh.solids[i]'hi) m)

/-- Writable array of `n` fixed-stride custom slots. -/
@[expose] public def VkaxSlotArray (stride : Nat) (slot : BitVec 64 → Mem 64 → Prop)
    (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => slot base ⋆ VkaxSlotArray stride slot (base + BitVec.ofNat 64 stride) n

/-- Writable first-4 geometric target slots (`verts..knots`). -/
@[expose] public def VkaxShellGeom1Slots (ptrs : VkaxShellPtrs) (caps : VkaxShellCaps) :
    Mem 64 → Prop :=
  VkaxArraySlots 4 ptrs.verts caps.vertsCap ⋆
  VkaxSurfSlots ptrs.surfs caps.surfsCap ⋆
  VkaxArraySlots 4 ptrs.ctrlPts caps.ctrlCap ⋆
  VkaxArraySlots 2 ptrs.knots caps.knotsCap

/-- Writable geometric target slots for `brep_vkax_xform_shell_geom` (`verts..edges`). -/
@[expose] public def VkaxShellGeomSlots (ptrs : VkaxShellPtrs) (caps : VkaxShellCaps) :
    Mem 64 → Prop :=
  VkaxArraySlots 4 ptrs.verts caps.vertsCap ⋆
  VkaxSurfSlots ptrs.surfs caps.surfsCap ⋆
  VkaxArraySlots 4 ptrs.ctrlPts caps.ctrlCap ⋆
  VkaxArraySlots 2 ptrs.knots caps.knotsCap ⋆
  VkaxArraySlots 2 ptrs.pcurvePts caps.pcurvePtCap ⋆
  VkaxSlotArray 32 VkaxStepPcurveSlot ptrs.pcurves caps.pcurvesCap ⋆
  VkaxSlotArray 144 VkaxStepEdgeSlot ptrs.edges caps.edgesCap

/-- Writable topological tail target slots (`loops..solids`). -/
@[expose] public def VkaxShellTailSlots (ptrs : VkaxShellPtrs) (caps : VkaxShellCaps) :
    Mem 64 → Prop :=
  VkaxSlotArray 16 VkaxStepLoopSlot ptrs.loops caps.loopsCap ⋆
  VkaxArraySlots 8 ptrs.faces caps.facesCap ⋆
  VkaxSlotArray 32 VkaxStepShellSlot ptrs.shells caps.shellsCap ⋆
  VkaxSlotArray 16 VkaxStepLoopSlot ptrs.solids caps.solidsCap

/-- Writable topological target slots (`hes..solids`). -/
@[expose] public def VkaxShellTopoSlots (ptrs : VkaxShellPtrs) (caps : VkaxShellCaps) :
    Mem 64 → Prop :=
  VkaxSlotArray 32 VkaxStepHeSlot ptrs.hes caps.hesCap ⋆
  VkaxSlotArray 16 VkaxStepLoopSlot ptrs.loops caps.loopsCap ⋆
  VkaxArraySlots 8 ptrs.faces caps.facesCap ⋆
  VkaxSlotArray 32 VkaxStepShellSlot ptrs.shells caps.shellsCap ⋆
  VkaxSlotArray 16 VkaxStepLoopSlot ptrs.solids caps.solidsCap

/-- Owned written first-4 geometric arrays (`verts..knots`) + trailing capacity slots. -/
@[expose] public def VkaxShellGeom1Written (ptrs : VkaxShellPtrs) (sh : VkabShellModel)
    (caps : VkaxShellCaps) : Mem 64 → Prop :=
  VkaxArrayAt 32 VkaxStepVertAt ptrs.verts sh.verts ⋆
  VkaxArraySlots 4 (ptrs.verts + BitVec.ofNat 64 (32 * sh.verts.length))
    (caps.vertsCap - sh.verts.length) ⋆
  VkaxArrayAt 128 VkaxSurfAt ptrs.surfs sh.surfs ⋆
  VkaxSurfSlots (ptrs.surfs + BitVec.ofNat 64 (128 * sh.surfs.length))
    (caps.surfsCap - sh.surfs.length) ⋆
  VkaxArrayAt 32 VkaxStepCtrlPtAt ptrs.ctrlPts sh.ctrlPts ⋆
  VkaxArraySlots 4 (ptrs.ctrlPts + BitVec.ofNat 64 (32 * sh.ctrlPts.length))
    (caps.ctrlCap - sh.ctrlPts.length) ⋆
  VkaxArrayAt 16 VkaxStepKnotAt ptrs.knots sh.knots ⋆
  VkaxArraySlots 2 (ptrs.knots + BitVec.ofNat 64 (16 * sh.knots.length))
    (caps.knotsCap - sh.knots.length)

/-- Owned written geometric arrays (`verts..edges`) + trailing capacity slots. -/
@[expose] public def VkaxShellGeomWritten (ptrs : VkaxShellPtrs) (sh : VkabShellModel)
    (caps : VkaxShellCaps) : Mem 64 → Prop :=
  VkaxArrayAt 32 VkaxStepVertAt ptrs.verts sh.verts ⋆
  VkaxArraySlots 4 (ptrs.verts + BitVec.ofNat 64 (32 * sh.verts.length))
    (caps.vertsCap - sh.verts.length) ⋆
  VkaxArrayAt 128 VkaxSurfAt ptrs.surfs sh.surfs ⋆
  VkaxSurfSlots (ptrs.surfs + BitVec.ofNat 64 (128 * sh.surfs.length))
    (caps.surfsCap - sh.surfs.length) ⋆
  VkaxArrayAt 32 VkaxStepCtrlPtAt ptrs.ctrlPts sh.ctrlPts ⋆
  VkaxArraySlots 4 (ptrs.ctrlPts + BitVec.ofNat 64 (32 * sh.ctrlPts.length))
    (caps.ctrlCap - sh.ctrlPts.length) ⋆
  VkaxArrayAt 16 VkaxStepKnotAt ptrs.knots sh.knots ⋆
  VkaxArraySlots 2 (ptrs.knots + BitVec.ofNat 64 (16 * sh.knots.length))
    (caps.knotsCap - sh.knots.length) ⋆
  VkaxArrayAt 16 VkaxStepPt2At ptrs.pcurvePts sh.pcurvePts ⋆
  VkaxArraySlots 2 (ptrs.pcurvePts + BitVec.ofNat 64 (16 * sh.pcurvePts.length))
    (caps.pcurvePtCap - sh.pcurvePts.length) ⋆
  VkaxArrayAt 32 VkaxStepPcurveAt ptrs.pcurves sh.pcurves ⋆
  VkaxSlotArray 32 VkaxStepPcurveSlot (ptrs.pcurves + BitVec.ofNat 64 (32 * sh.pcurves.length))
    (caps.pcurvesCap - sh.pcurves.length) ⋆
  VkaxArrayAt 144 VkaxStepEdgeAt ptrs.edges sh.edges ⋆
  VkaxSlotArray 144 VkaxStepEdgeSlot (ptrs.edges + BitVec.ofNat 64 (144 * sh.edges.length))
    (caps.edgesCap - sh.edges.length)

/-- Owned written topological tail arrays (`loops..solids`) + trailing capacity slots. -/
@[expose] public def VkaxShellTailWritten (ptrs : VkaxShellPtrs) (sh : VkabShellModel)
    (caps : VkaxShellCaps) : Mem 64 → Prop :=
  VkaxArrayAt 16 VkaxStepLoopAt ptrs.loops sh.loops ⋆
  VkaxSlotArray 16 VkaxStepLoopSlot (ptrs.loops + BitVec.ofNat 64 (16 * sh.loops.length))
    (caps.loopsCap - sh.loops.length) ⋆
  VkaxArrayAt 64 VkaxFaceAt ptrs.faces sh.faces ⋆
  VkaxArraySlots 8 (ptrs.faces + BitVec.ofNat 64 (64 * sh.faces.length))
    (caps.facesCap - sh.faces.length) ⋆
  VkaxArrayAt 32 VkaxStepShellAt ptrs.shells sh.shells ⋆
  VkaxSlotArray 32 VkaxStepShellSlot (ptrs.shells + BitVec.ofNat 64 (32 * sh.shells.length))
    (caps.shellsCap - sh.shells.length) ⋆
  VkaxArrayAt 16 VkaxStepSolidAt ptrs.solids sh.solids ⋆
  VkaxSlotArray 16 VkaxStepLoopSlot (ptrs.solids + BitVec.ofNat 64 (16 * sh.solids.length))
    (caps.solidsCap - sh.solids.length)

/-- Owned written topological arrays (`hes..solids`) + trailing capacity slots. -/
@[expose] public def VkaxShellTopoWritten (ptrs : VkaxShellPtrs) (sh : VkabShellModel)
    (caps : VkaxShellCaps) : Mem 64 → Prop :=
  VkaxArrayAt 32 VkaxStepHeAt ptrs.hes sh.hes ⋆
  VkaxSlotArray 32 VkaxStepHeSlot (ptrs.hes + BitVec.ofNat 64 (32 * sh.hes.length))
    (caps.hesCap - sh.hes.length) ⋆
  VkaxArrayAt 16 VkaxStepLoopAt ptrs.loops sh.loops ⋆
  VkaxSlotArray 16 VkaxStepLoopSlot (ptrs.loops + BitVec.ofNat 64 (16 * sh.loops.length))
    (caps.loopsCap - sh.loops.length) ⋆
  VkaxArrayAt 64 VkaxFaceAt ptrs.faces sh.faces ⋆
  VkaxArraySlots 8 (ptrs.faces + BitVec.ofNat 64 (64 * sh.faces.length))
    (caps.facesCap - sh.faces.length) ⋆
  VkaxArrayAt 32 VkaxStepShellAt ptrs.shells sh.shells ⋆
  VkaxSlotArray 32 VkaxStepShellSlot (ptrs.shells + BitVec.ofNat 64 (32 * sh.shells.length))
    (caps.shellsCap - sh.shells.length) ⋆
  VkaxArrayAt 16 VkaxStepSolidAt ptrs.solids sh.solids ⋆
  VkaxSlotArray 16 VkaxStepLoopSlot (ptrs.solids + BitVec.ofNat 64 (16 * sh.solids.length))
    (caps.solidsCap - sh.solids.length)

/-- Read-only 64-byte `BrepBsp3DNode` / `BrepVkaxBspNode` at `p`. -/
@[expose] public def VkaxBspNodeRoAt (p : BitVec 64) (nd : Bsp3DNodeModel) (m : Mem 64) : Prop :=
  vkabInI64 nd.a ∧ vkabInI64 nd.b ∧ vkabInI64 nd.c ∧ vkabInI64 nd.d ∧
  nd.isLeaf < 2 ^ 64 ∧ nd.solid < 2 ^ 64 ∧ nd.childNeg < 2 ^ 64 ∧ nd.childPos < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 nd.a) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 nd.b) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 nd.c) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 nd.d) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nd.isLeaf) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 nd.solid) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 nd.childNeg) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 nd.childPos)

/-- Read-only 32-byte `VkPolyVert` at `p`. -/
@[expose] public def VkaxPolyVertRoAt (p : BitVec 64) (v : VkPolyVertModel) (m : Mem 64) : Prop :=
  vkabInI64 v.x ∧ vkabInI64 v.y ∧ vkabInI64 v.z ∧ vkabInI64 v.w ∧
  loadVal m i64 p = some (BitVec.ofInt 64 v.x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 v.z) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 v.w)

/-- Read-only 64-byte `VkPolySurf` at `p`. -/
@[expose] public def VkaxPolySurfRoAt (p : BitVec 64) (s : VkPolySurfModel) (m : Mem 64) : Prop :=
  s.kind < 2 ^ 64 ∧ vkabInI64 s.p0 ∧ vkabInI64 s.p1 ∧ vkabInI64 s.p2 ∧
  vkabInI64 s.p3 ∧ vkabInI64 s.orient ∧ s.tag0 < 2 ^ 64 ∧ s.tag1 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 s.kind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.p0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.p1) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.p2) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.p3) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.orient)

/-- Read-only 32-byte `VkPolyFace` at `p`. -/
@[expose] public def VkaxPolyFaceRoAt (p : BitVec 64) (f : VkPolyFaceModel) (m : Mem 64) : Prop :=
  f.surfId < 2 ^ 64 ∧ f.firstLoop < 2 ^ 64 ∧ f.nLoops < 2 ^ 64 ∧ f.topoTag < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 f.surfId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 f.firstLoop) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 f.nLoops)

/-- Read-only 32-byte `VkPolyLoop` at `p`. -/
@[expose] public def VkaxPolyLoopRoAt (p : BitVec 64) (lp : VkPolyLoopModel) (m : Mem 64) : Prop :=
  lp.faceId < 2 ^ 64 ∧ lp.firstHe < 2 ^ 64 ∧ lp.nHes < 2 ^ 64 ∧ lp.isHole < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 lp.faceId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 lp.firstHe) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 lp.nHes) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 lp.isHole)

/-- Read-only 48-byte `VkPolyHe` at `p`. -/
@[expose] public def VkaxPolyHeRoAt (p : BitVec 64) (he : VkPolyHeModel) (m : Mem 64) : Prop :=
  he.v0 < 2 ^ 64 ∧ he.v1 < 2 ^ 64 ∧ he.twin < 2 ^ 64 ∧
  he.next < 2 ^ 64 ∧ he.prev < 2 ^ 64 ∧ he.loopId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 he.v0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 he.v1) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 he.twin) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 he.next) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 he.prev) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 he.loopId)

/-- Read-only 48-byte `BrepVkaxPromoteCsgIn` + BSP & optional vertex array at `p`. -/
@[expose] public def VkaxPromoteCsgInRoAt (p : BitVec 64) (verts : List VkPolyVertModel)
    (bspNodes : List Bsp3DNodeModel) (gridDen : Nat) (m : Mem 64) : Prop :=
  ∃ shHdrPtr shBufsPtr vPtr bspPtr : BitVec 64,
    bspPtr ≠ 0#64 ∧ bspNodes.length < 2 ^ 56 ∧ gridDen < 2 ^ 64 ∧ verts.length < 2 ^ 56 ∧
    loadVal m i64 p = some shHdrPtr ∧
    loadVal m i64 (p + 8#64) = some shBufsPtr ∧
    loadVal m i64 (p + 16#64) = some bspPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 bspNodes.length) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 gridDen) ∧
    (shHdrPtr = 0#64 → verts = []) ∧
    (shHdrPtr ≠ 0#64 →
      shBufsPtr ≠ 0#64 ∧ (verts.length > 0 → vPtr ≠ 0#64) ∧
      ∃ vCap : Nat, verts.length ≤ vCap ∧ vCap < 2 ^ 56 ∧
      loadVal m i64 shHdrPtr = some (BitVec.ofNat 64 verts.length) ∧
      loadVal m i64 shBufsPtr = some vPtr ∧
      loadVal m i64 (shBufsPtr + 8#64) = some (BitVec.ofNat 64 vCap) ∧
      ∀ (i : Nat) (hi : i < verts.length),
        VkaxPolyVertRoAt (vPtr + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < bspNodes.length),
      VkaxBspNodeRoAt (bspPtr + BitVec.ofNat 64 (64 * i)) (bspNodes[i]'hi) m)

/-- Read-only `VkPolyShellModel` + scratch descriptor at `BrepVkaxPromoteShellIn`. -/
@[expose] public def VkaxPromoteShellInRoAt (p scrPtr : BitVec 64) (scrCap : Nat)
    (sh : VkPolyShellModel) (m : Mem 64) : Prop :=
  ∃ hdrPtr bufsPtr vP sP fP lP hP : BitVec 64,
    ∃ vCap sCap fCap lCap hCap : Nat,
    hdrPtr ≠ 0#64 ∧ bufsPtr ≠ 0#64 ∧ scrPtr ≠ 0#64 ∧
    vP ≠ 0#64 ∧ sP ≠ 0#64 ∧ fP ≠ 0#64 ∧ lP ≠ 0#64 ∧ hP ≠ 0#64 ∧
    sh.hdr.nVerts = sh.verts.length ∧ sh.hdr.nSurfs = sh.surfs.length ∧
    sh.hdr.nFaces = sh.faces.length ∧ sh.hdr.nLoops = sh.loops.length ∧
    sh.hdr.nHes = sh.hes.length ∧
    sh.verts.length ≤ vCap ∧ sh.surfs.length ≤ sCap ∧ sh.faces.length ≤ fCap ∧
    sh.loops.length ≤ lCap ∧ sh.hes.length ≤ hCap ∧
    vCap < 2 ^ 56 ∧ sCap < 2 ^ 56 ∧ fCap < 2 ^ 56 ∧ lCap < 2 ^ 56 ∧ hCap < 2 ^ 56 ∧
    scrCap < 2 ^ 56 ∧ vkabInI64 sh.hdr.scaleDen ∧ sh.hdr.nShells < 2 ^ 64 ∧ sh.hdr.flags < 2 ^ 64 ∧
    loadVal m i64 p = some hdrPtr ∧
    loadVal m i64 (p + 8#64) = some bufsPtr ∧
    loadVal m i64 (p + 16#64) = some scrPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 scrCap) ∧
    loadVal m i64 hdrPtr = some (BitVec.ofNat 64 sh.hdr.nVerts) ∧
    loadVal m i64 (hdrPtr + 8#64) = some (BitVec.ofNat 64 sh.hdr.nSurfs) ∧
    loadVal m i64 (hdrPtr + 16#64) = some (BitVec.ofNat 64 sh.hdr.nFaces) ∧
    loadVal m i64 (hdrPtr + 24#64) = some (BitVec.ofNat 64 sh.hdr.nLoops) ∧
    loadVal m i64 (hdrPtr + 32#64) = some (BitVec.ofNat 64 sh.hdr.nHes) ∧
    loadVal m i64 (hdrPtr + 40#64) = some (BitVec.ofInt 64 sh.hdr.scaleDen) ∧
    loadVal m i64 (hdrPtr + 48#64) = some (BitVec.ofNat 64 sh.hdr.nShells) ∧
    loadVal m i64 (hdrPtr + 56#64) = some (BitVec.ofNat 64 sh.hdr.flags) ∧
    loadVal m i64 bufsPtr = some vP ∧
    loadVal m i64 (bufsPtr + 8#64) = some (BitVec.ofNat 64 vCap) ∧
    loadVal m i64 (bufsPtr + 16#64) = some sP ∧
    loadVal m i64 (bufsPtr + 24#64) = some (BitVec.ofNat 64 sCap) ∧
    loadVal m i64 (bufsPtr + 32#64) = some fP ∧
    loadVal m i64 (bufsPtr + 40#64) = some (BitVec.ofNat 64 fCap) ∧
    loadVal m i64 (bufsPtr + 48#64) = some lP ∧
    loadVal m i64 (bufsPtr + 56#64) = some (BitVec.ofNat 64 lCap) ∧
    loadVal m i64 (bufsPtr + 64#64) = some hP ∧
    loadVal m i64 (bufsPtr + 72#64) = some (BitVec.ofNat 64 hCap) ∧
    (∀ (i : Nat) (hi : i < sh.verts.length),
      VkaxPolyVertRoAt (vP + BitVec.ofNat 64 (32 * i)) (sh.verts[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.surfs.length),
      VkaxPolySurfRoAt (sP + BitVec.ofNat 64 (64 * i)) (sh.surfs[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.faces.length),
      VkaxPolyFaceRoAt (fP + BitVec.ofNat 64 (32 * i)) (sh.faces[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.loops.length),
      VkaxPolyLoopRoAt (lP + BitVec.ofNat 64 (32 * i)) (sh.loops[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sh.hes.length),
      VkaxPolyHeRoAt (hP + BitVec.ofNat 64 (48 * i)) (sh.hes[i]'hi) m)

/-! ## 3. All `40` `Spec.XFree` Total-Correctness Contracts (`vkax*Spec`) -/

/-- Owned `BrepVkabSurf` without origin cells `(cx, cy, cz)`. -/
@[expose] public def VkaxSurfFrameOnlyAt (p : BitVec 64) (s : VkabSurfModel) : Mem 64 → Prop :=
  fun m =>
    VkaxSurfInRange s ∧
    (cell (t := i32) p (BitVec.ofNat 32 s.surfId) ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.kind) ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
     VkaxWord64Slots (p + 16#64) 3 ⋆
     cell64 (p + 40#64) (BitVec.ofInt 64 s.ux) ⋆
     cell64 (p + 48#64) (BitVec.ofInt 64 s.uy) ⋆
     cell64 (p + 56#64) (BitVec.ofInt 64 s.uz) ⋆
     cell64 (p + 64#64) (BitVec.ofInt 64 s.vx) ⋆
     cell64 (p + 72#64) (BitVec.ofInt 64 s.vy) ⋆
     cell64 (p + 80#64) (BitVec.ofInt 64 s.vz) ⋆
     cell64 (p + 88#64) (BitVec.ofInt 64 s.wx) ⋆
     cell64 (p + 96#64) (BitVec.ofInt 64 s.wy) ⋆
     cell64 (p + 104#64) (BitVec.ofInt 64 s.wz) ⋆
     cell64 (p + 112#64) (BitVec.ofInt 64 s.r1) ⋆
     cell64 (p + 120#64) (BitVec.ofInt 64 s.r2)) m

/-- 1. `brep_vkax_gcd_u64` exact Euclidean GCD contract. -/
@[expose] public def vkaxGcdU64Spec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    Q (BitVec.ofNat 64 (Nat.gcd args.1.toNat args.2.1.toNat), ()) m

/-- 1b. `brep_vkax_gcd_abs` exact Euclidean GCD of `u64 a` and `|b|` (`|b| < 2^62`). -/
@[expose] public def vkaxGcdAbsSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    -(2 ^ 62 : Int) ≤ args.2.1.toInt ∧ args.2.1.toInt < 2 ^ 62 ∧
    Q (BitVec.ofNat 64 (Nat.gcd args.1.toNat args.2.1.toInt.natAbs), ()) m

/-- 2. `brep_vkax_isqrt_u64` exact integer square root contract (`n < 2^32`). -/
@[expose] public def vkaxIsqrtU64Spec : Spec [i64] [i64] :=
  fun args m Q _ =>
    args.1.toNat < 2 ^ 32 ∧
    Q (BitVec.ofNat 64 (vkaxIsqrt args.1.toNat), ()) m

/-- 3. `brep_vkax_mat_det_sign` exact rigid/mirror matrix classifier contract. -/
@[expose] public def vkaxMatDetSignSpec : Spec [i64] [i64] :=
  fun args m Q _ =>
    (args.1 = 0#64 ∧ Q (0#64, ()) m) ∨
    (∃ mat : VkaxMat3Model,
      args.1 ≠ 0#64 ∧ VkaxMat3RoAt args.1 mat m ∧
      ∀ res,
        (VkaxRigidMatOk mat → res = BitVec.ofInt 64 (vkaxMatDetSign mat)) →
        (¬ VkaxRigidMatOk mat → res = 0#64) →
        Q (res, ()) m)

/-- 4. **[EXPORT 1]** `brep_vkax_check_rigid_mat` total-correctness contract. -/
@[expose] public def vkaxCheckRigidMatSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    ((args.1 = 0#64 ∨ args.2.1 = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (mat : VkaxMat3Model) (R : Mem 64 → Prop),
      args.1 ≠ 0#64 ∧ args.2.1 ≠ 0#64 ∧
      ((fun m0 => ∃ w, cell64 args.2.1 w m0) ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt args.1 mat mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ VkaxRigidMatOk mat) →
        (rc = 1#64 → (cell64 args.2.1 (BitVec.ofInt 64 (vkaxMatDetSign mat)) ⋆ R) m') →
        (rc ≠ 1#64 → ((fun m0 => ∃ w, cell64 args.2.1 w m0) ⋆ R) m') →
        Q (rc, ()) m')

/-- 5. `brep_vkax_check_surf` exact `VkabSurfValid` biconditional contract. -/
@[expose] public def vkaxCheckSurfSpec : Spec [i64] [i64] :=
  fun args m Q _ =>
    (args.1 = 0#64 ∧ Q (3#64, ()) m) ∨
    (∃ s : VkabSurfModel,
      args.1 ≠ 0#64 ∧ VkaxSurfRoAt args.1 s m ∧
      ∀ rc, (rc = 1#64 ↔ VkabSurfValid s) → Q (rc, ()) m)

/-- 6. `brep_vkax_sdiv_pos` exact signed magnitude division by positive `d`. -/
@[expose] public def vkaxSDivPosSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    -(2 ^ 62 : Int) ≤ args.1.toInt ∧ args.1.toInt < 2 ^ 62 ∧
    0 < args.2.1.toNat ∧
    Q (BitVec.ofInt 64 (vkaxSDivPos args.1.toInt args.2.1.toNat), ()) m

/-- 7. `brep_vkax_xform_step_pt` total-correctness scaled-point transform contract. -/
@[expose] public def vkaxXformStepPtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let matPtr := args.1; let inPtr := args.2.1
    let cs := args.2.2.1; let outPtr := args.2.2.2.1
    ∃ (mat : VkaxMat3Model) (pt : VkabStepVec3Model) (R : Mem 64 → Prop),
      VkaxRigidMatOk mat ∧ 1 ≤ cs.toInt ∧ cs.toInt ≤ (vkabMaxScaleMul : Int) ∧
      (VkaxWord64Slots outPtr 3 ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxStepVec3RoAt inPtr pt mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ VkaxXformStepPtOk mat pt cs.toInt) →
        (rc = 1#64 → (VkaxStepVec3At outPtr (vkaxXformStepPt mat pt cs.toInt) ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxWord64Slots outPtr 3 ⋆ R) m') →
        Q (rc, ()) m'

/-- 8. `brep_vkax_xform_dir3` total-correctness direction transform contract. -/
@[expose] public def vkaxXformDir3Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let matPtr := args.1; let inPtr := args.2.1
    let fl := args.2.2.1; let outPtr := args.2.2.2.1
    ∃ (mat : VkaxMat3Model) (d : VkabStepVec3Model) (R : Mem 64 → Prop),
      VkaxRigidMatOk mat ∧ (fl.toInt = 1 ∨ fl.toInt = -1) ∧
      (VkaxWord64Slots outPtr 3 ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxStepVec3RoAt inPtr d mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ VkaxXformDir3Ok mat d fl.toInt) →
        (rc = 1#64 → (VkaxStepVec3At outPtr (vkaxXformDir3 mat d fl.toInt) ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxWord64Slots outPtr 3 ⋆ R) m') →
        Q (rc, ()) m'

/-- 8a. `brep_vkax_mat_mul_axis` exact 3x3 matrix-vector product stored at `out3[0..2]`. -/
@[expose] public def vkaxMatMulAxisSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let matPtr := args.1; let x := args.2.1.toInt; let y := args.2.2.1.toInt
    let z := args.2.2.2.1.toInt; let outPtr := args.2.2.2.2.1
    ∃ (mat : VkaxMat3Model) (R : Mem 64 → Prop),
      VkaxRigidMatOk mat ∧ vkabInFrame x ∧ vkabInFrame y ∧ vkabInFrame z ∧
      (VkaxWord64Slots outPtr 3 ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt matPtr mat mR) ∧
      ∀ m',
        let (rx, ry, rz) := vkaxMatMulVec mat x y z
        (VkaxStepVec3At outPtr ⟨rx, ry, rz⟩ ⋆ R) m' → Q (1#64, ()) m'

/-- 8b. `brep_vkax_xform_surf_frame` exact surface frame `(u,v,w)` & `frame_scale` helper. -/
@[expose] public def vkaxXformSurfFrameSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let matPtr := args.1; let ds := args.2.1; let inPtr := args.2.2.1; let outPtr := args.2.2.2.1
    ∃ (mat : VkaxMat3Model) (s : VkabSurfModel) (R : Mem 64 → Prop),
      VkaxRigidMatOk mat ∧ ds.toInt = vkaxMatDetSign mat ∧ VkabSurfValid s ∧
      (VkaxSurfSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxSurfRoAt inPtr s mR) ∧
      ∀ rc m',
        let s' := vkaxXformSurf mat s
        let fsOk : Prop := 1 ≤ s'.frameScale ∧ s'.frameScale ≤ vkabFrameScaleMax
        (rc = 1#64 ↔ fsOk) →
        (rc = 1#64 → (VkaxSurfFrameOnlyAt outPtr { s' with cx := 0, cy := 0, cz := 0 } ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxSurfSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 9. **[EXPORT 2]** `brep_vkax_xform_surf` total-correctness analytic surface contract. -/
@[expose] public def vkaxXformSurfSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let matPtr := args.1; let inPtr := args.2.1; let outPtr := args.2.2.1
    ((matPtr = 0#64 ∨ inPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (mat : VkaxMat3Model) (s : VkabSurfModel) (R : Mem 64 → Prop),
      matPtr ≠ 0#64 ∧ inPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (VkaxSurfSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxSurfRoAt inPtr s mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ VkaxXformSurfOk mat s) →
        (rc = 1#64 → (VkaxSurfAt outPtr (vkaxXformSurf mat s) ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxSurfSlot outPtr ⋆ R) m') →
        Q (rc, ()) m')

/-- 10. **[EXPORT 3]** `brep_vkax_xform_csg` total-correctness CSG DAG transform contract. -/
@[expose] public def vkaxXformCsgSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let matPtr := args.1; let inSolPtr := args.2.1; let outPtr := args.2.2.1
    ((matPtr = 0#64 ∨ inSolPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (mat : VkaxMat3Model) (sol : VkabSolidDescModel)
       (sPtr nPtr outSolPtr : BitVec 64) (sCap nCap : Nat) (R : Mem 64 → Prop),
      matPtr ≠ 0#64 ∧ inSolPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxSolidDescRoAt inSolPtr sol mR ∧
        VkaxCsgOutHdrRoAt outPtr sPtr nPtr outSolPtr sCap nCap mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ VkaxXformCsgOk mat sol sCap nCap) →
        (rc = 1#64 →
          (VkaxCsgOutWritten sPtr nPtr outSolPtr (vkaxXformCsg mat sol) sCap nCap ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ R) m') →
        Q (rc, ()) m')

/-- 10b. `brep_vkax_pcurve_pt_kind` read-only surface-kind classifier for pcurve point `ptIdx`. -/
@[expose] public def vkaxPcurvePtKindSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let hdrPtr := args.1; let inBPtr := args.2.1; let ptIdx := args.2.2.1.toNat
    ∃ (sh : VkabShellModel) (inP : VkaxShellPtrs) (inC : VkaxShellCaps),
      VkaxShellHdrOk sh ∧ VkaxShellHdrRoAt hdrPtr sh.hdr m ∧
      VkaxShellBufsDescRoAt inBPtr inP inC m ∧ VkaxShellArraysRoAt inP sh m ∧
      Q (BitVec.ofNat 64 (vkaxPcurvePtKind sh ptIdx), ()) m

/-- 10c. `brep_vkax_mirror_he_idx` read-only closed-form loop-slice reversal involution `π(h)`. -/
@[expose] public def vkaxMirrorHeIdxSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let hdrPtr := args.1; let inBPtr := args.2.1; let h := args.2.2.1.toNat
    ∃ (sh : VkabShellModel) (inP : VkaxShellPtrs) (inC : VkaxShellCaps),
      VkaxShellHdrOk sh ∧ VkaxShellHdrRoAt hdrPtr sh.hdr m ∧
      VkaxShellBufsDescRoAt inBPtr inP inC m ∧ VkaxShellArraysRoAt inP sh m ∧
      Q (match vkaxMirrorHeIdx? sh h with
         | some idx => BitVec.ofNat 64 idx
         | none => 0#64 - 1#64, ()) m

/-- 11a. `brep_vkax_xform_shell_geom1` internal verts/surfs/ctrlPts/knots transform contract. -/
@[expose] public def vkaxXformShellGeom1Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let matPtr := args.1; let hdrPtr := args.2.1
    let inBPtr := args.2.2.1; let outBPtr := args.2.2.2.1
    ∃ (mat : VkaxMat3Model) (sh : VkabShellModel) (inP outP : VkaxShellPtrs)
      (inC outC : VkaxShellCaps) (R : Mem 64 → Prop),
      matPtr ≠ 0#64 ∧ VkaxRigidMatOk mat ∧ VkaxShellHdrOk sh ∧
      VkaxShellCapsOk sh.hdr inC ∧ VkaxShellCapsOk sh.hdr outC ∧
      (VkaxShellGeom1Slots outP outC ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxShellHdrRoAt hdrPtr sh.hdr mR ∧
        VkaxShellBufsDescRoAt inBPtr inP inC mR ∧ VkaxShellArraysRoAt inP sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) ∧
      ∀ rc m',
        let cs : Int := (sh.hdr.coordScale : Int)
        let g1Ok : Prop :=
          (∀ v ∈ sh.verts, VkaxXformStepPtOk mat v.pt cs) ∧
          (∀ s ∈ sh.surfs, VkaxXformSurfOk mat s) ∧
          (∀ c ∈ sh.ctrlPts, VkaxXformStepPtOk mat c.pt cs)
        (rc = 1#64 ↔ g1Ok) →
        (rc = 1#64 → (VkaxShellGeom1Written outP (vkaxXformShell mat sh) outC ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxShellGeom1Slots outP outC ⋆ R) m') →
        Q (rc, ()) m'

/-- 11b0. `brep_vkax_xform_edge_frame` internal single-edge STEP frame transform/copy contract. -/
@[expose] public def vkaxXformEdgeFrameSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let matPtr := args.1; let ds := args.2.1; let cs := args.2.2.1
    let inEPtr := args.2.2.2.1; let outEPtr := args.2.2.2.2.1
    ∃ (mat : VkaxMat3Model) (sh : VkabShellModel) (ed : VkabStepEdgeModel) (R : Mem 64 → Prop),
      VkaxRigidMatOk mat ∧ ds.toInt = vkaxMatDetSign mat ∧
      1 ≤ cs.toInt ∧ cs.toInt ≤ (vkabMaxScaleMul : Int) ∧
      (VkaxWord64Slots (outEPtr + 56#64) 11 ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxStepEdgeRoAt inEPtr ed mR) ∧
      ∀ rc m',
        let outEd := vkaxXformStepEdge mat sh cs.toInt ed
        let frOk : Prop :=
          vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveEllipse →
            let axF : Int := if ds.toInt < 0 ∧ ed.curveKind ≠ vkabCurveLine then -1 else 1
            let refF : Int := if ds.toInt < 0 ∧ ed.curveKind = vkabCurveLine then -1 else 1
            VkaxXformStepPtOk mat ed.frame.orig cs.toInt ∧
            VkaxXformDir3Ok mat ed.frame.ax axF ∧ VkaxXformDir3Ok mat ed.frame.refDir refF
        (rc = 1#64 ↔ frOk) →
        (rc = 1#64 →
          ((VkaxStepFrameAt (outEPtr + 56#64) outEd.frame ⋆
            cell64 (outEPtr + 128#64) (BitVec.ofNat 64 ed.param0S) ⋆
            cell64 (outEPtr + 136#64) (BitVec.ofNat 64 ed.param1S)) ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxWord64Slots (outEPtr + 56#64) 11 ⋆ R) m') →
        Q (rc, ()) m'

/-- 11b. `brep_vkax_xform_shell_edges` internal STEP edges array transform contract. -/
@[expose] public def vkaxXformShellEdgesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let matPtr := args.1; let ds := args.2.1; let hdrPtr := args.2.2.1
    let inBPtr := args.2.2.2.1; let outBPtr := args.2.2.2.2.1
    ∃ (mat : VkaxMat3Model) (sh : VkabShellModel) (inP outP : VkaxShellPtrs)
      (inC outC : VkaxShellCaps) (R : Mem 64 → Prop),
      VkaxRigidMatOk mat ∧ ds.toInt = vkaxMatDetSign mat ∧ VkaxShellHdrOk sh ∧
      VkaxShellCapsOk sh.hdr inC ∧ VkaxShellCapsOk sh.hdr outC ∧
      (VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxShellHdrRoAt hdrPtr sh.hdr mR ∧
        VkaxShellBufsDescRoAt inBPtr inP inC mR ∧ VkaxShellArraysRoAt inP sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) ∧
      ∀ rc m',
        let cs : Int := (sh.hdr.coordScale : Int)
        let edsOk : Prop :=
          ∀ ed ∈ sh.edges,
            (ds.toInt < 0 → (vkaxMirrorHeIdx? sh ed.heNeg).isSome = true ∧
              (vkaxMirrorHeIdx? sh ed.hePos).isSome = true) ∧
            (vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveEllipse →
              let axF : Int := if ds.toInt < 0 ∧ ed.curveKind ≠ vkabCurveLine then -1 else 1
              let refF : Int := if ds.toInt < 0 ∧ ed.curveKind = vkabCurveLine then -1 else 1
              VkaxXformStepPtOk mat ed.frame.orig cs ∧
              VkaxXformDir3Ok mat ed.frame.ax axF ∧ VkaxXformDir3Ok mat ed.frame.refDir refF)
        (rc = 1#64 ↔ edsOk) →
        (rc = 1#64 →
          let outSh := vkaxXformShell mat sh
          ((VkaxArrayAt 144 VkaxStepEdgeAt outP.edges outSh.edges ⋆
            VkaxSlotArray 144 VkaxStepEdgeSlot
              (outP.edges + BitVec.ofNat 64 (144 * outSh.edges.length))
              (outC.edgesCap - outSh.edges.length)) ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 11. `brep_vkax_xform_shell_geom` internal shell geometry transform contract. -/
@[expose] public def vkaxXformShellGeomSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let matPtr := args.1; let ds := args.2.1; let hdrPtr := args.2.2.1
    let inBPtr := args.2.2.2.1; let outBPtr := args.2.2.2.2.1
    ∃ (mat : VkaxMat3Model) (sh : VkabShellModel) (inP outP : VkaxShellPtrs)
      (inC outC : VkaxShellCaps) (R : Mem 64 → Prop),
      matPtr ≠ 0#64 ∧ VkaxRigidMatOk mat ∧ ds.toInt = vkaxMatDetSign mat ∧
      VkaxShellHdrOk sh ∧ VkaxShellCapsOk sh.hdr inC ∧ VkaxShellCapsOk sh.hdr outC ∧
      (sh.ctrlPts.length > 0 → outP.ctrlPts ≠ 0#64) ∧
      (sh.knots.length > 0 → outP.knots ≠ 0#64) ∧
      (sh.pcurvePts.length > 0 → outP.pcurvePts ≠ 0#64) ∧
      (sh.pcurves.length > 0 → outP.pcurves ≠ 0#64) ∧
      (VkaxShellGeomSlots outP outC ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxShellHdrRoAt hdrPtr sh.hdr mR ∧
        VkaxShellBufsDescRoAt inBPtr inP inC mR ∧ VkaxShellArraysRoAt inP sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) ∧
      ∀ rc m',
        let cs : Int := (sh.hdr.coordScale : Int)
        let geomOk : Prop :=
          (∀ v ∈ sh.verts, VkaxXformStepPtOk mat v.pt cs) ∧
          (∀ s ∈ sh.surfs, VkaxXformSurfOk mat s) ∧
          (∀ c ∈ sh.ctrlPts, VkaxXformStepPtOk mat c.pt cs) ∧
          (ds.toInt < 0 → ∀ (i : Nat) (hi : i < sh.pcurvePts.length),
            let pk := vkaxPcurvePtKind sh i
            let p := sh.pcurvePts[i]'hi
            pk < 2 ∧ (if pk = 1 then vkaxInStepCoord p.uS else vkaxInStepCoord p.vS)) ∧
          (∀ ed ∈ sh.edges,
            (ds.toInt < 0 → (vkaxMirrorHeIdx? sh ed.heNeg).isSome = true ∧
              (vkaxMirrorHeIdx? sh ed.hePos).isSome = true) ∧
            (vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveEllipse →
              let axF : Int := if ds.toInt < 0 ∧ ed.curveKind ≠ vkabCurveLine then -1 else 1
              let refF : Int := if ds.toInt < 0 ∧ ed.curveKind = vkabCurveLine then -1 else 1
              VkaxXformStepPtOk mat ed.frame.orig cs ∧
              VkaxXformDir3Ok mat ed.frame.ax axF ∧ VkaxXformDir3Ok mat ed.frame.refDir refF))
        (rc = 1#64 ↔ geomOk) →
        (rc = 1#64 → (VkaxShellGeomWritten outP (vkaxXformShell mat sh) outC ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxShellGeomSlots outP outC ⋆ R) m') →
        Q (rc, ()) m'

/-- 12a. `brep_vkax_xform_shell_hes` internal half-edges transform contract. -/
@[expose] public def vkaxXformShellHesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let ds := args.1; let hdrPtr := args.2.1; let inBPtr := args.2.2.1; let outBPtr := args.2.2.2.1
    ∃ (mat : VkaxMat3Model) (sh : VkabShellModel) (inP outP : VkaxShellPtrs)
      (inC outC : VkaxShellCaps) (R : Mem 64 → Prop),
      ds.toInt = vkaxMatDetSign mat ∧ VkaxShellHdrOk sh ∧
      VkaxShellCapsOk sh.hdr inC ∧ VkaxShellCapsOk sh.hdr outC ∧
      (VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆ R) m ∧
      (∀ mR, R mR → VkaxShellHdrRoAt hdrPtr sh.hdr mR ∧
        VkaxShellBufsDescRoAt inBPtr inP inC mR ∧ VkaxShellArraysRoAt inP sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) ∧
      ∀ rc m',
        let hesOk : Prop :=
          if vkaxMatDetSign mat < 0 then
            ∀ (i : Nat), i < sh.hes.length →
              ∃ src, vkaxMirrorHeIdx? sh i = some src ∧
                let he := sh.hes.getD src default
                he.sense ≤ 1 ∧ (vkaxMirrorHeIdx? sh he.twin).isSome = true ∧
                (vkaxMirrorHeIdx? sh he.prev).isSome = true ∧
                (vkaxMirrorHeIdx? sh he.next).isSome = true
          else ∀ he ∈ sh.hes, he.sense ≤ 1
        (rc = 1#64 ↔ hesOk) →
        (rc = 1#64 →
          let outSh := vkaxXformShell mat sh
          ((VkaxArrayAt 32 VkaxStepHeAt outP.hes outSh.hes ⋆
            VkaxSlotArray 32 VkaxStepHeSlot
              (outP.hes + BitVec.ofNat 64 (32 * outSh.hes.length))
              (outC.hesCap - outSh.hes.length)) ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 12b. `brep_vkax_xform_shell_tail` internal loops/faces/shells/solids + `out_hdr` copy. -/
@[expose] public def vkaxXformShellTailSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inHPtr := args.1; let inBPtr := args.2.1
    let outBPtr := args.2.2.1; let outHPtr := args.2.2.2.1
    ∃ (sh : VkabShellModel) (inP outP : VkaxShellPtrs)
      (inC outC : VkaxShellCaps) (R : Mem 64 → Prop),
      VkaxShellHdrOk sh ∧ VkaxShellCapsOk sh.hdr inC ∧ VkaxShellCapsOk sh.hdr outC ∧
      ((VkaxShellTailSlots outP outC ⋆ VkaxWord64Slots outHPtr 14) ⋆ R) m ∧
      (∀ mR, R mR → VkaxShellHdrRoAt inHPtr sh.hdr mR ∧
        VkaxShellBufsDescRoAt inBPtr inP inC mR ∧ VkaxShellArraysRoAt inP sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) ∧
      ∀ m',
        ((VkaxShellTailWritten outP sh outC ⋆ VkaxShellHdrAt outHPtr sh.hdr) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 12c. `brep_vkax_check_shell_in_bufs` read-only input shell buffer pointer/capacity check. -/
@[expose] public def vkaxCheckShellInBufsSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    let hdrPtr := args.1; let inBPtr := args.2.1
    ∃ (sh : VkabShellModel) (inP : VkaxShellPtrs) (inC : VkaxShellCaps),
      VkaxShellHdrOk sh ∧ VkaxShellHdrRoAt hdrPtr sh.hdr m ∧
      VkaxShellBufsDescRoAt inBPtr inP inC m ∧ VkaxShellArraysRoAt inP sh m ∧
      ∀ rc, (rc = 1#64 ↔ VkaxShellCapsOk sh.hdr inC) → Q (rc, ()) m

/-- 12d. `brep_vkax_check_shell_out_bufs` read-only output shell buffer pointer/capacity check. -/
@[expose] public def vkaxCheckShellOutBufsSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    let hdrPtr := args.1; let outBPtr := args.2.1
    ∃ (sh : VkabShellModel) (outP : VkaxShellPtrs) (outC : VkaxShellCaps),
      VkaxShellHdrOk sh ∧ VkaxShellHdrRoAt hdrPtr sh.hdr m ∧
      VkaxShellBufsDescRoAt outBPtr outP outC m ∧
      (sh.ctrlPts.length > 0 → outP.ctrlPts ≠ 0#64) ∧
      (sh.knots.length > 0 → outP.knots ≠ 0#64) ∧
      (sh.pcurvePts.length > 0 → outP.pcurvePts ≠ 0#64) ∧
      (sh.pcurves.length > 0 → outP.pcurves ≠ 0#64) ∧
      ∀ rc, (rc = 1#64 ↔ VkaxShellCapsOk sh.hdr outC) → Q (rc, ()) m

/-- 12. **[EXPORT 4]** `brep_vkax_xform_shell` total-correctness `VkabShellModel` contract. -/
@[expose] public def vkaxXformShellSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let matPtr := args.1; let inHPtr := args.2.1; let inBPtr := args.2.2.1
    let outBPtr := args.2.2.2.1; let outHPtr := args.2.2.2.2.1
    ((matPtr = 0#64 ∨ inHPtr = 0#64 ∨ inBPtr = 0#64 ∨ outBPtr = 0#64 ∨ outHPtr = 0#64) ∧
      Q (3#64, ()) m) ∨
    (∃ (mat : VkaxMat3Model) (sh : VkabShellModel) (inP outP : VkaxShellPtrs)
       (inC outC : VkaxShellCaps) (R : Mem 64 → Prop),
      matPtr ≠ 0#64 ∧ inHPtr ≠ 0#64 ∧ inBPtr ≠ 0#64 ∧ outBPtr ≠ 0#64 ∧ outHPtr ≠ 0#64 ∧
      (sh.ctrlPts.length > 0 → outP.ctrlPts ≠ 0#64) ∧
      (sh.knots.length > 0 → outP.knots ≠ 0#64) ∧
      (sh.pcurvePts.length > 0 → outP.pcurvePts ≠ 0#64) ∧
      (sh.pcurves.length > 0 → outP.pcurves ≠ 0#64) ∧
      ((VkaxShellGeomSlots outP outC ⋆ VkaxShellTopoSlots outP outC ⋆
        VkaxWord64Slots outHPtr 14) ⋆ R) m ∧
      (∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxShellHdrRoAt inHPtr sh.hdr mR ∧
        VkaxShellBufsDescRoAt inBPtr inP inC mR ∧ VkaxShellArraysRoAt inP sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ VkaxXformShellOk mat sh inC outC) →
        (rc = 1#64 →
          ((VkaxShellGeomWritten outP (vkaxXformShell mat sh) outC ⋆
            VkaxShellTopoWritten outP (vkaxXformShell mat sh) outC ⋆
            VkaxShellHdrAt outHPtr sh.hdr) ⋆ R) m') →
        (rc ≠ 1#64 →
          ((VkaxShellGeomSlots outP outC ⋆ VkaxShellTopoSlots outP outC ⋆
            VkaxWord64Slots outHPtr 14) ⋆ R) m') →
        Q (rc, ()) m')

/-- 13. `brep_vkax_build_plane_frame` exact right-handed plane frame builder contract. -/
@[expose] public def vkaxBuildPlaneFrameSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let a := args.1.toInt; let b := args.2.1.toInt; let c := args.2.2.1.toInt
    let sid := args.2.2.2.1.toNat; let outPtr := args.2.2.2.2.1
    ∃ R : Mem 64 → Prop,
      sid < 2 ^ 32 ∧ (VkaxSurfSlot outPtr ⋆ R) m ∧
      ∀ rc m',
        let (na, nb, nc) := vkaxReduceNormal a b c
        let ok : Prop :=
          -bsp3dCoordBound ≤ a ∧ a ≤ bsp3dCoordBound ∧
          -bsp3dCoordBound ≤ b ∧ b ≤ bsp3dCoordBound ∧
          -bsp3dCoordBound ≤ c ∧ c ≤ bsp3dCoordBound ∧
          (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
          vkabInFrame na ∧ vkabInFrame nb ∧ vkabInFrame nc
        (rc = 1#64 ↔ ok) →
        (rc = 1#64 → (VkaxSurfFrameOnlyAt outPtr (vkaxBuildPlaneFrame a b c sid 0 0 0) ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxSurfSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 14. `brep_vkax_find_orig_axis` exact axis-intercept origin finder contract. -/
@[expose] public def vkaxFindOrigAxisSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let a := args.1.toInt; let b := args.2.1.toInt
    let c := args.2.2.1.toInt; let d := args.2.2.2.1.toInt
    let outPtr := args.2.2.2.2.1
    ∃ R : Mem 64 → Prop,
      -bsp3dCoordBound ≤ a ∧ a ≤ bsp3dCoordBound ∧
      -bsp3dCoordBound ≤ b ∧ b ≤ bsp3dCoordBound ∧
      -bsp3dCoordBound ≤ c ∧ c ≤ bsp3dCoordBound ∧
      -bsp3dPlaneDBound ≤ d ∧ d ≤ bsp3dPlaneDBound ∧
      (VkaxWord64Slots (outPtr + 16#64) 3 ⋆ R) m ∧
      ∀ rc m',
        (rc = 1#64 ↔ (vkaxFindOrigAxis? a b c d).isSome = true) →
        (rc = 1#64 →
          let (ox, oy, oz) := (vkaxFindOrigAxis? a b c d).getD (0, 0, 0)
          (VkaxStepVec3At (outPtr + 16#64) ⟨ox, oy, oz⟩ ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxWord64Slots (outPtr + 16#64) 3 ⋆ R) m') →
        Q (rc, ()) m'

/-- 15. `brep_vkax_find_plane_orig` exact vertex-scan + axis-intercept origin finder contract. -/
@[expose] public def vkaxFindPlaneOrigSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let vPtr := args.1; let nv := args.2.1.toNat
    let plPtr := args.2.2.1; let outPtr := args.2.2.2.1
    ∃ (verts : List VkPolyVertModel) (nd : Bsp3DNodeModel) (R : Mem 64 → Prop),
      verts.length = nv ∧ (vPtr = 0#64 → verts = []) ∧ nv ≤ vkabMaxCount ∧
      nd.plane.Bounded ∧
      (VkaxWord64Slots (outPtr + 16#64) 3 ⋆ R) m ∧
      (∀ mR, R mR → VkaxBspNodeRoAt plPtr nd mR ∧
        (vPtr ≠ 0#64 → ∀ (i : Nat) (hi : i < verts.length),
          VkaxPolyVertRoAt (vPtr + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) mR)) ∧
      ∀ rc m',
        (rc = 1#64 ↔ (vkaxFindPlaneOrig? verts nd.a nd.b nd.c nd.d).isSome = true) →
        (rc = 1#64 →
          let (ox, oy, oz) := (vkaxFindPlaneOrig? verts nd.a nd.b nd.c nd.d).getD (0, 0, 0)
          (VkaxStepVec3At (outPtr + 16#64) ⟨ox, oy, oz⟩ ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxWord64Slots (outPtr + 16#64) 3 ⋆ R) m') →
        Q (rc, ()) m'

/-- 16a. `brep_vkax_promote_csg_check_bsp` read-only flat `Bsp3DFlatWf` validation contract. -/
@[expose] public def vkaxPromoteCsgCheckBspSpec : Spec [i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1
    ∃ (verts : List VkPolyVertModel) (bspNodes : List Bsp3DNodeModel) (gridDen : Nat),
      0 < bspNodes.length ∧ bspNodes.length ≤ vkaxMaxBspNodes ∧
      VkaxPromoteCsgInRoAt inPtr verts bspNodes gridDen m ∧
      ∀ rc,
        (rc = 1#64 ↔ Bsp3DFlatWf bspNodes) → Q (rc, ()) m

/-- 16b0. `brep_vkax_store_csg_node` zero-slab `BrepVkabCsgNode` writer at `nodes[idx]`. -/
@[expose] public def vkaxStoreCsgNodeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let nodesPtr := args.1; let idx := args.2.1; let op := args.2.2.1
    let lidx := args.2.2.2.1; let ridx := args.2.2.2.2.1
    ∃ R : Mem 64 → Prop,
      idx.toNat < 2 ^ 57 ∧
      (VkaxWord64Slots (nodesPtr + BitVec.ofNat 64 (64 * idx.toNat)) 8 ⋆ R) m ∧
      ∀ m',
        (VkaxCsgNodeAt (nodesPtr + BitVec.ofNat 64 (64 * idx.toNat))
          ⟨op.toNat, lidx.toNat, ridx.toNat, 0, 0, 0⟩ ⋆ R) m' →
        Q (1#64, ()) m'

/-- 16b. `brep_vkax_promote_csg_init` writes canonical `surfs[0]` and `nodes[0..3]`. -/
@[expose] public def vkaxPromoteCsgInitSpec : Spec [i64] [i64] :=
  fun args m Q _ =>
    let outPtr := args.1
    ∃ (sPtr nPtr outSolPtr : BitVec 64) (sCap nCap : Nat) (R : Mem 64 → Prop),
      1 ≤ sCap ∧ 4 ≤ nCap ∧
      ((VkaxSurfSlot sPtr ⋆ VkaxArraySlots 8 nPtr 4) ⋆ R) m ∧
      (∀ mR, R mR → VkaxCsgOutHdrRoAt outPtr sPtr nPtr outSolPtr sCap nCap mR) ∧
      ∀ m',
        ((VkaxSurfAt sPtr (vkaxCanonPlaneSurf 0) ⋆
          VkaxArrayAt 64 VkaxCsgNodeAt nPtr vkaxConstCsgNodes) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 16c. `brep_vkax_promote_csg_leaf5` writes dummy `surfs[sid]` and 5 constant nodes. -/
@[expose] public def vkaxPromoteCsgLeaf5Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let outPtr := args.1; let sid := args.2.1; let base := args.2.2.1; let solid := args.2.2.2.1
    ∃ (sPtr nPtr outSolPtr : BitVec 64) (sCap nCap : Nat) (R : Mem 64 → Prop),
      sid.toNat < 2 ^ 32 ∧ sid.toNat < sCap ∧ base.toNat + 5 ≤ nCap ∧
      ((VkaxSurfSlot (sPtr + BitVec.ofNat 64 (128 * sid.toNat)) ⋆
        VkaxArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * base.toNat)) 5) ⋆ R) m ∧
      (∀ mR, R mR → VkaxCsgOutHdrRoAt outPtr sPtr nPtr outSolPtr sCap nCap mR) ∧
      ∀ m',
        let cidx : Nat := if solid.toNat = 1 then 2 else 3
        let nd5 : List VkabCsgNodeModel := List.replicate 5 ⟨vkabCsgUnion, cidx, cidx, 0, 0, 0⟩
        ((VkaxSurfAt (sPtr + BitVec.ofNat 64 (128 * sid.toNat)) (vkaxCanonPlaneSurf sid.toNat) ⋆
          VkaxArrayAt 64 VkaxCsgNodeAt (nPtr + BitVec.ofNat 64 (64 * base.toNat)) nd5) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 16. **[EXPORT 5]** `brep_vkax_promote_poly_to_csg` total-correctness BSP->CSG contract. -/
@[expose] public def vkaxPromotePolyToCsgSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let outPtr := args.2.1
    ((inPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (verts : List VkPolyVertModel) (bspNodes : List Bsp3DNodeModel) (gridDen : Nat)
       (sPtr nPtr outSolPtr : BitVec 64) (sCap nCap : Nat) (R : Mem 64 → Prop),
      inPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ R) m ∧
      (∀ mR, R mR → VkaxPromoteCsgInRoAt inPtr verts bspNodes gridDen mR ∧
        VkaxCsgOutHdrRoAt outPtr sPtr nPtr outSolPtr sCap nCap mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ VkaxPromoteCsgOk verts bspNodes gridDen sCap nCap) →
        (rc = 1#64 →
          (VkaxCsgOutWritten sPtr nPtr outSolPtr
            (vkaxPromotePolyToCsg verts bspNodes) sCap nCap ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxCsgOutSlots sPtr nPtr outSolPtr sCap nCap ⋆ R) m') →
        Q (rc, ()) m')

/-- 17a. `brep_vkax_promote_check_hes` read-only watertight half-edge topological validator. -/
@[expose] public def vkaxPromoteCheckHesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let sbPtr := args.1; let nv := args.2.1.toNat
    let nhe := args.2.2.1.toNat; let nl := args.2.2.2.1.toNat
    ∃ (sh : VkPolyShellModel) (hP : BitVec 64),
      sh.hes.length = nhe ∧ nhe ≤ vkabMaxCount ∧ nv ≤ vkabMaxCount ∧ nl ≤ vkabMaxCount ∧
      loadVal m i64 (sbPtr + 64#64) = some hP ∧
      (∀ (i : Nat) (hi : i < sh.hes.length),
        VkaxPolyHeRoAt (hP + BitVec.ofNat 64 (48 * i)) (sh.hes[i]'hi) m) ∧
      ∀ rc,
        let heTopoOk : Prop :=
          ∀ (h : Nat) (hh : h < sh.hes.length),
            let he := sh.hes[h]'hh
            he.v0 < nv ∧ he.v1 < nv ∧ he.v0 ≠ he.v1 ∧ he.loopId < nl ∧
            he.twin < nhe ∧ he.twin ≠ h ∧ he.next < nhe ∧ he.next ≠ h ∧
            he.prev < nhe ∧ he.prev ≠ h ∧
            let tw := sh.hes.getD he.twin default
            let nx := sh.hes.getD he.next default
            let pv := sh.hes.getD he.prev default
            tw.twin = h ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
            nx.prev = h ∧ pv.next = h ∧ nx.v0 = he.v1 ∧ nx.loopId = he.loopId
        (rc = 1#64 ↔ heTopoOk) → Q (rc, ()) m

/-- 17b. `brep_vkax_promote_emit_hes` emits `out_bufs->hes[0..n_hes)` from `sb->hes` & scratch. -/
@[expose] public def vkaxPromoteEmitHesSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let outBPtr := args.2.1; let nhe := args.2.2.1.toNat
    ∃ (sh : VkPolyShellModel) (scrPtr : BitVec 64) (scrCap : Nat)
      (outP : VkaxShellPtrs) (outC : VkaxShellCaps) (R : Mem 64 → Prop),
      sh.hdr.nHes = nhe ∧ nhe ≤ vkabMaxCount ∧ sh.hdr.nLoops ≤ vkabMaxCount ∧
      nhe ≤ outC.hesCap ∧
      (∀ (h : Nat) (hh : h < sh.hes.length),
        let he := sh.hes[h]'hh
        he.loopId < sh.hdr.nLoops ∧ he.twin < nhe ∧ he.next < nhe ∧ he.prev < nhe) ∧
      (VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆ R) m ∧
      (∀ mR, R mR → VkaxPromoteShellInRoAt inPtr scrPtr scrCap sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR ∧
        ∀ (h : Nat), h < sh.hes.length →
          loadVal mR i64 (scrPtr + BitVec.ofNat 64 (8 * h)) =
            some (BitVec.ofNat 64 (vkaxPromoteHeEdgeId sh.hes h))) ∧
      ∀ m',
        let outSh := vkaxPromotePolyShell sh
        ((VkaxArrayAt 32 VkaxStepHeAt outP.hes outSh.hes ⋆
          VkaxSlotArray 32 VkaxStepHeSlot
            (outP.hes + BitVec.ofNat 64 (32 * outSh.hes.length))
            (outC.hesCap - outSh.hes.length)) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 17c. `brep_vkax_store_line_edge` emits one canonical LINE `BrepVkabStepEdge` at `edges[ne]`. -/
@[expose] public def vkaxStoreLineEdgeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let sbPtr := args.1; let outBPtr := args.2.1
    let ne := args.2.2.1; let h := args.2.2.2.1; let tw := args.2.2.2.2.1
    ∃ (sh : VkPolyShellModel) (vP hP : BitVec 64)
      (outP : VkaxShellPtrs) (outC : VkaxShellCaps) (R : Mem 64 → Prop),
      h.toNat < sh.hes.length ∧ ne.toNat < outC.edgesCap ∧
      sh.hdr.nVerts = sh.verts.length ∧
      ne.toNat < 2 ^ 32 ∧ h.toNat < 2 ^ 32 ∧ tw.toNat < 2 ^ 32 ∧
      sh.verts.length ≤ vkabMaxCount ∧ 1 ≤ sh.hdr.scaleDen ∧ sh.hdr.scaleDen ≤ vkabMaxScaleMul ∧
      let he := sh.hes.getD h.toNat default
      he.v0 < sh.verts.length ∧ he.v1 < sh.verts.length ∧ he.twin = tw.toNat ∧
      (∀ v ∈ sh.verts, vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z) ∧
      (VkaxStepEdgeSlot (outP.edges + BitVec.ofNat 64 (144 * ne.toNat)) ⋆ R) m ∧
      (∀ mR, R mR →
        loadVal mR i64 sbPtr = some vP ∧ loadVal mR i64 (sbPtr + 64#64) = some hP ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR ∧
        VkaxPolyHeRoAt (hP + BitVec.ofNat 64 (48 * h.toNat)) he mR ∧
        VkaxPolyVertRoAt (vP + BitVec.ofNat 64 (32 * he.v0)) (sh.verts.getD he.v0 default) mR ∧
        VkaxPolyVertRoAt (vP + BitVec.ofNat 64 (32 * he.v1)) (sh.verts.getD he.v1 default) mR ∧
        VkaxStepVertRoAt (outP.verts + BitVec.ofNat 64 (32 * he.v0))
          ((vkaxPromotePolyShell sh).verts.getD he.v0 default) mR) ∧
      ∀ rc m',
        let v0 := sh.verts.getD he.v0 default
        let v1 := sh.verts.getD he.v1 default
        let dx0 := v1.x - v0.x; let dy0 := v1.y - v0.y; let dz0 := v1.z - v0.z
        let g := Nat.gcd dx0.natAbs (Nat.gcd dy0.natAbs dz0.natAbs)
        let dx := if 1 < g then vkaxSDivPos dx0 g else dx0
        let dy := if 1 < g then vkaxSDivPos dy0 g else dy0
        let dz := if 1 < g then vkaxSDivPos dz0 g else dz0
        let (rx, ry, rz) := if dx ≠ 0 ∨ dy ≠ 0 then (-dy, dx, (0 : Int)) else (1, 0, 0)
        let ed : VkabStepEdgeModel :=
          { geomEdgeId := ne.toNat, curveKind := vkabCurveLine, vStart := he.v0, vEnd := he.v1
            hePos := h.toNat, heNeg := tw.toNat
            bsDeg := 0, bsCtrlSt := 0, bsCtrlCnt := 0, bsKnotSt := 0, bsKnotCnt := 0
            pcStart := 0, pcCnt := 0
            frame :=
              { orig := { xS := v0.x * sh.hdr.scaleDen, yS := v0.y * sh.hdr.scaleDen,
                          zS := v0.z * sh.hdr.scaleDen }
                ax := { xS := dx, yS := dy, zS := dz }
                refDir := { xS := rx, yS := ry, zS := rz } }
            param0S := 1, param1S := 0 }
        (rc = 1#64 ↔ (dx0 ≠ 0 ∨ dy0 ≠ 0 ∨ dz0 ≠ 0)) →
        (rc = 1#64 → (VkaxStepEdgeAt (outP.edges + BitVec.ofNat 64 (144 * ne.toNat)) ed ⋆ R) m') →
        (rc ≠ 1#64 → (VkaxStepEdgeSlot (outP.edges + BitVec.ofNat 64 (144 * ne.toNat)) ⋆ R) m') →
        Q (rc, ()) m'

/-- 17. `brep_vkax_promote_poly_edges` internal edge/half-edge promoter contract. -/
@[expose] public def vkaxPromotePolyEdgesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let outBPtr := args.2.1
    let nv := args.2.2.1.toNat; let nhe := args.2.2.2.1.toNat; let nl := args.2.2.2.2.1.toNat
    ∃ (sh : VkPolyShellModel) (scrPtr : BitVec 64) (scrCap : Nat)
      (outP : VkaxShellPtrs) (outC : VkaxShellCaps) (R : Mem 64 → Prop),
      nv = sh.hdr.nVerts ∧ nhe = sh.hdr.nHes ∧ nl = sh.hdr.nLoops ∧
      1 ≤ nv ∧ nv ≤ vkabMaxCount ∧ 2 ≤ nhe ∧ nhe ≤ vkabMaxCount ∧ nhe % 2 = 0 ∧
      1 ≤ nl ∧ nl ≤ vkabMaxCount ∧ 1 ≤ sh.hdr.scaleDen ∧ sh.hdr.scaleDen ≤ vkabMaxScaleMul ∧
      nhe ≤ scrCap ∧ nhe / 2 ≤ outC.edgesCap ∧ nhe ≤ outC.hesCap ∧
      (∀ v ∈ sh.verts, v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z) ∧
      ((VkaxWord64Slots scrPtr scrCap ⋆
        VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆
        VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap) ⋆ R) m ∧
      (∀ mR, R mR → VkaxPromoteShellInRoAt inPtr scrPtr scrCap sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR ∧
        ∀ (i : Nat), i < sh.verts.length →
          VkaxStepVertRoAt (outP.verts + BitVec.ofNat 64 (32 * i))
            ((vkaxPromotePolyShell sh).verts.getD i default) mR) ∧
      ∀ rc m',
        let edgeOk : Prop :=
          (∀ (h : Nat) (hh : h < sh.hes.length),
            let he := sh.hes[h]'hh
            he.v0 < nv ∧ he.v1 < nv ∧ he.v0 ≠ he.v1 ∧ he.loopId < nl ∧
            he.twin < nhe ∧ he.twin ≠ h ∧ he.next < nhe ∧ he.next ≠ h ∧
            he.prev < nhe ∧ he.prev ≠ h ∧
            let tw := sh.hes.getD he.twin default
            let nx := sh.hes.getD he.next default
            let pv := sh.hes.getD he.prev default
            tw.twin = h ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
            nx.prev = h ∧ pv.next = h ∧ nx.v0 = he.v1 ∧ nx.loopId = he.loopId ∧
            let v0 := sh.verts.getD he.v0 default
            let v1 := sh.verts.getD he.v1 default
            v1.x ≠ v0.x ∨ v1.y ≠ v0.y ∨ v1.z ≠ v0.z)
        (rc = 1#64 ↔ edgeOk) →
        (rc = 1#64 →
          let outSh := vkaxPromotePolyShell sh
          ((VkaxWord64Slots scrPtr scrCap ⋆
            VkaxArrayAt 144 VkaxStepEdgeAt outP.edges outSh.edges ⋆
            VkaxSlotArray 144 VkaxStepEdgeSlot
              (outP.edges + BitVec.ofNat 64 (144 * outSh.edges.length))
              (outC.edgesCap - outSh.edges.length) ⋆
            VkaxArrayAt 32 VkaxStepHeAt outP.hes outSh.hes ⋆
            VkaxSlotArray 32 VkaxStepHeSlot
              (outP.hes + BitVec.ofNat 64 (32 * outSh.hes.length))
              (outC.hesCap - outSh.hes.length)) ⋆ R) m') →
        (rc ≠ 1#64 →
          ((VkaxWord64Slots scrPtr scrCap ⋆
            VkaxSlotArray 144 VkaxStepEdgeSlot outP.edges outC.edgesCap ⋆
            VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap) ⋆ R) m') →
        Q (rc, ()) m'

/-- 18a. `brep_vkax_promote_shell_topo` validates & emits `out_bufs->{loops,faces}`. -/
@[expose] public def vkaxPromoteShellTopoSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let shPtr := args.1; let sbPtr := args.2.1; let outBPtr := args.2.2.1
    ∃ (sh : VkPolyShellModel) (inPtr scrPtr : BitVec 64) (scrCap : Nat)
      (outP : VkaxShellPtrs) (outC : VkaxShellCaps) (R : Mem 64 → Prop),
      1 ≤ sh.hdr.nSurfs ∧ sh.hdr.nSurfs ≤ vkabMaxCount ∧
      1 ≤ sh.hdr.nFaces ∧ sh.hdr.nFaces ≤ vkabMaxCount ∧
      1 ≤ sh.hdr.nLoops ∧ sh.hdr.nLoops ≤ vkabMaxCount ∧
      2 ≤ sh.hdr.nHes ∧ sh.hdr.nHes ≤ vkabMaxCount ∧
      sh.hdr.nLoops ≤ outC.loopsCap ∧ sh.hdr.nFaces ≤ outC.facesCap ∧
      (∀ (h : Nat) (hh : h < sh.hes.length), (sh.hes[h]'hh).next < sh.hdr.nHes) ∧
      (∀ (h1 h2 : Nat), h1 < sh.hes.length → h2 < sh.hes.length →
        (sh.hes.getD h1 default).next = (sh.hes.getD h2 default).next → h1 = h2) ∧
      ((VkaxSlotArray 16 VkaxStepLoopSlot outP.loops outC.loopsCap ⋆
        VkaxArraySlots 8 outP.faces outC.facesCap) ⋆ R) m ∧
      (∀ mR, R mR →
        loadVal mR i64 inPtr = some shPtr ∧ loadVal mR i64 (inPtr + 8#64) = some sbPtr ∧
        VkaxPromoteShellInRoAt inPtr scrPtr scrCap sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) ∧
      ∀ rc m',
        let topoOk : Prop :=
          (∀ (l : Nat) (hl : l < sh.loops.length),
            let lp := sh.loops[l]'hl
            lp.faceId < sh.hdr.nFaces ∧ 2 ≤ lp.nHes ∧
            lp.firstHe = (sh.loops.take l).foldl (fun a x => a + x.nHes) 0 ∧
            lp.firstHe + lp.nHes ≤ sh.hdr.nHes ∧ lp.isHole ≤ 1 ∧
            (∀ k, k < lp.nHes →
              let cur := vkPolyHeWalk sh.hes lp.firstHe k
              lp.firstHe ≤ cur ∧ cur < lp.firstHe + lp.nHes ∧
              (0 < k → cur ≠ lp.firstHe) ∧ (sh.hes.getD cur default).loopId = l) ∧
            vkPolyHeWalk sh.hes lp.firstHe lp.nHes = lp.firstHe) ∧
          vkPolySumLoopHes sh.loops = sh.hdr.nHes ∧
          (∀ (f : Nat) (hf : f < sh.faces.length),
            let fc := sh.faces[f]'hf
            fc.surfId < sh.hdr.nSurfs ∧ 1 ≤ fc.nLoops ∧
            fc.firstLoop = (sh.faces.take f).foldl (fun a x => a + x.nLoops) 0 ∧
            fc.firstLoop + fc.nLoops ≤ sh.hdr.nLoops ∧
            (sh.loops.getD fc.firstLoop default).isHole = 0 ∧
            (∀ k, k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).faceId = f ∧
              (1 ≤ k → (sh.loops.getD (fc.firstLoop + k) default).isHole = 1))) ∧
          vkPolySumFaceLoops sh.faces = sh.hdr.nLoops
        (rc = 1#64 ↔ topoOk) →
        (rc = 1#64 →
          let outSh := vkaxPromotePolyShell sh
          ((VkaxArrayAt 16 VkaxStepLoopAt outP.loops outSh.loops ⋆
            VkaxSlotArray 16 VkaxStepLoopSlot
              (outP.loops + BitVec.ofNat 64 (16 * outSh.loops.length))
              (outC.loopsCap - outSh.loops.length) ⋆
            VkaxArrayAt 64 VkaxFaceAt outP.faces outSh.faces ⋆
            VkaxArraySlots 8 (outP.faces + BitVec.ofNat 64 (64 * outSh.faces.length))
              (outC.facesCap - outSh.faces.length)) ⋆ R) m') →
        (rc ≠ 1#64 →
          ((VkaxSlotArray 16 VkaxStepLoopSlot outP.loops outC.loopsCap ⋆
            VkaxArraySlots 8 outP.faces outC.facesCap) ⋆ R) m') →
        Q (rc, ()) m'

/-- 18b. `brep_vkax_promote_shell_epilogue` emits `shells[0]`, `solids[0]`, and `out_hdr`. -/
@[expose] public def vkaxPromoteShellEpilogueSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let shPtr := args.1; let outBPtr := args.2.1; let outHPtr := args.2.2.1
    ∃ (sh : VkPolyShellModel) (inPtr scrPtr : BitVec 64) (scrCap : Nat)
      (outP : VkaxShellPtrs) (outC : VkaxShellCaps) (R : Mem 64 → Prop),
      sh.hdr.nVerts ≤ vkabMaxCount ∧ sh.hdr.nSurfs ≤ vkabMaxCount ∧
      sh.hdr.nFaces ≤ vkabMaxCount ∧ sh.hdr.nLoops ≤ vkabMaxCount ∧
      sh.hdr.nHes ≤ vkabMaxCount ∧ 1 ≤ sh.hdr.scaleDen ∧ sh.hdr.scaleDen ≤ vkabMaxScaleMul ∧
      1 ≤ outC.shellsCap ∧ 1 ≤ outC.solidsCap ∧
      ((VkaxSlotArray 32 VkaxStepShellSlot outP.shells outC.shellsCap ⋆
        VkaxSlotArray 16 VkaxStepLoopSlot outP.solids outC.solidsCap ⋆
        VkaxWord64Slots outHPtr 14) ⋆ R) m ∧
      (∀ mR, R mR →
        loadVal mR i64 inPtr = some shPtr ∧
        VkaxPromoteShellInRoAt inPtr scrPtr scrCap sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) ∧
      ∀ m',
        let outSh := vkaxPromotePolyShell sh
        ((VkaxArrayAt 32 VkaxStepShellAt outP.shells outSh.shells ⋆
          VkaxSlotArray 32 VkaxStepShellSlot (outP.shells + 32#64) (outC.shellsCap - 1) ⋆
          VkaxArrayAt 16 VkaxStepSolidAt outP.solids outSh.solids ⋆
          VkaxSlotArray 16 VkaxStepLoopSlot (outP.solids + 16#64) (outC.solidsCap - 1) ⋆
          VkaxShellHdrAt outHPtr outSh.hdr) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 18c. `brep_vkax_promote_shell_vs` promotes poly vertices & planar surfaces. -/
@[expose] public def vkaxPromoteShellVsSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let shPtr := args.1; let sbPtr := args.2.1; let outBPtr := args.2.2.1
    ∃ (sh : VkPolyShellModel) (inPtr scrPtr : BitVec 64) (scrCap : Nat)
      (outP : VkaxShellPtrs) (outC : VkaxShellCaps) (R : Mem 64 → Prop),
      1 ≤ sh.hdr.nVerts ∧ sh.hdr.nVerts ≤ vkabMaxCount ∧
      1 ≤ sh.hdr.nSurfs ∧ sh.hdr.nSurfs ≤ vkabMaxCount ∧
      1 ≤ sh.hdr.scaleDen ∧ sh.hdr.scaleDen ≤ vkabMaxScaleMul ∧
      sh.hdr.nVerts ≤ outC.vertsCap ∧ sh.hdr.nSurfs ≤ outC.surfsCap ∧
      ((VkaxArraySlots 4 outP.verts outC.vertsCap ⋆
        VkaxSurfSlots outP.surfs outC.surfsCap) ⋆ R) m ∧
      (∀ mR, R mR →
        loadVal mR i64 inPtr = some shPtr ∧ loadVal mR i64 (inPtr + 8#64) = some sbPtr ∧
        VkaxPromoteShellInRoAt inPtr scrPtr scrCap sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) ∧
      ∀ rc m',
        let vsOk : Prop :=
          (∀ v ∈ sh.verts, v.w = 1 ∧ vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z) ∧
          (∀ sf ∈ sh.surfs, sf.kind = vkPolySurfPlane ∧ (sf.orient = 1 ∨ sf.orient = -1) ∧
            VkaxPlanePromotable sh.verts sf.toPlane3D)
        (rc = 1#64 ↔ vsOk) →
        (rc = 1#64 →
          let outSh := vkaxPromotePolyShell sh
          ((VkaxArrayAt 32 VkaxStepVertAt outP.verts outSh.verts ⋆
            VkaxArraySlots 4 (outP.verts + BitVec.ofNat 64 (32 * outSh.verts.length))
              (outC.vertsCap - outSh.verts.length) ⋆
            VkaxArrayAt 128 VkaxSurfAt outP.surfs outSh.surfs ⋆
            VkaxSurfSlots (outP.surfs + BitVec.ofNat 64 (128 * outSh.surfs.length))
              (outC.surfsCap - outSh.surfs.length)) ⋆ R) m') →
        (rc ≠ 1#64 →
          ((VkaxArraySlots 4 outP.verts outC.vertsCap ⋆
            VkaxSurfSlots outP.surfs outC.surfsCap) ⋆ R) m') →
        Q (rc, ()) m'

/-- 18. **[EXPORT 6]** `brep_vkax_promote_poly_shell` total-correctness shell promoter contract. -/
@[expose] public def vkaxPromotePolyShellSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let outBPtr := args.2.1; let outHPtr := args.2.2.1
    ((inPtr = 0#64 ∨ outBPtr = 0#64 ∨ outHPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (sh : VkPolyShellModel) (scrPtr : BitVec 64) (scrCap : Nat)
       (outP : VkaxShellPtrs) (outC : VkaxShellCaps) (R : Mem 64 → Prop),
      inPtr ≠ 0#64 ∧ outBPtr ≠ 0#64 ∧ outHPtr ≠ 0#64 ∧
      ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomSlots outP outC ⋆
        VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14) ⋆ R) m ∧
      (∀ mR, R mR → VkaxPromoteShellInRoAt inPtr scrPtr scrCap sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ VkaxPromoteShellOk sh scrCap outC) →
        (rc = 1#64 →
          let outSh := vkaxPromotePolyShell sh
          ((VkaxWord64Slots scrPtr scrCap ⋆
            VkaxShellGeomWritten outP outSh outC ⋆
            VkaxShellTopoWritten outP outSh outC ⋆
            VkaxShellHdrAt outHPtr outSh.hdr) ⋆ R) m') →
        (rc ≠ 1#64 →
          ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomSlots outP outC ⋆
            VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14) ⋆ R) m') →
        Q (rc, ()) m')

/-! ## 4. Canonical Spec Table (`40` functions, exact `brepVKernelAnalyticXform_fns` order) -/

@[expose] public def vkaxSpecs : List SpecEntry :=
  [ ⟨"brep_vkax_gcd_u64",           [i64, i64],                [i64], vkaxGcdU64Spec,         false⟩
  , ⟨"brep_vkax_gcd_abs",           [i64, i64],                [i64], vkaxGcdAbsSpec,         false⟩
  , ⟨"brep_vkax_isqrt_u64",         [i64],                     [i64], vkaxIsqrtU64Spec,       false⟩
  , ⟨"brep_vkax_mat_det_sign",      [i64],                     [i64], vkaxMatDetSignSpec,     false⟩
  , ⟨"brep_vkax_check_rigid_mat",   [i64, i64],                [i64], vkaxCheckRigidMatSpec,  false⟩
  , ⟨"brep_vkax_check_surf",        [i64],                     [i64], vkaxCheckSurfSpec,      false⟩
  , ⟨"brep_vkax_sdiv_pos",          [i64, i64],                [i64], vkaxSDivPosSpec,        false⟩
  , ⟨"brep_vkax_xform_step_pt",     [i64, i64, i64, i64],      [i64], vkaxXformStepPtSpec,    false⟩
  , ⟨"brep_vkax_xform_dir3",        [i64, i64, i64, i64],      [i64], vkaxXformDir3Spec,      false⟩
  , ⟨"brep_vkax_mat_mul_axis",      [i64, i64, i64, i64, i64], [i64], vkaxMatMulAxisSpec,     false⟩
  , ⟨"brep_vkax_xform_surf_frame",  [i64, i64, i64, i64],      [i64], vkaxXformSurfFrameSpec, false⟩
  , ⟨"brep_vkax_xform_surf",        [i64, i64, i64],           [i64], vkaxXformSurfSpec,      false⟩
  , ⟨"brep_vkax_xform_csg",         [i64, i64, i64],           [i64], vkaxXformCsgSpec,       false⟩
  , ⟨"brep_vkax_pcurve_pt_kind",    [i64, i64, i64],           [i64], vkaxPcurvePtKindSpec,   false⟩
  , ⟨"brep_vkax_mirror_he_idx",     [i64, i64, i64],           [i64], vkaxMirrorHeIdxSpec,    false⟩
  , ⟨"brep_vkax_xform_shell_geom1", [i64, i64, i64, i64],      [i64],
      vkaxXformShellGeom1Spec, false⟩
  , ⟨"brep_vkax_xform_edge_frame",  [i64, i64, i64, i64, i64], [i64],
      vkaxXformEdgeFrameSpec, false⟩
  , ⟨"brep_vkax_xform_shell_edges", [i64, i64, i64, i64, i64], [i64],
      vkaxXformShellEdgesSpec, false⟩
  , ⟨"brep_vkax_xform_shell_geom",  [i64, i64, i64, i64, i64], [i64], vkaxXformShellGeomSpec, false⟩
  , ⟨"brep_vkax_xform_shell_hes",   [i64, i64, i64, i64],      [i64], vkaxXformShellHesSpec,  false⟩
  , ⟨"brep_vkax_xform_shell_tail",  [i64, i64, i64, i64],      [i64], vkaxXformShellTailSpec, false⟩
  , ⟨"brep_vkax_check_shell_in_bufs", [i64, i64],              [i64],
      vkaxCheckShellInBufsSpec, false⟩
  , ⟨"brep_vkax_check_shell_out_bufs", [i64, i64],             [i64],
      vkaxCheckShellOutBufsSpec, false⟩
  , ⟨"brep_vkax_xform_shell",       [i64, i64, i64, i64, i64], [i64], vkaxXformShellSpec,     false⟩
  , ⟨"brep_vkax_build_plane_frame", [i64, i64, i64, i64, i64], [i64],
      vkaxBuildPlaneFrameSpec, false⟩
  , ⟨"brep_vkax_find_orig_axis",    [i64, i64, i64, i64, i64], [i64], vkaxFindOrigAxisSpec,   false⟩
  , ⟨"brep_vkax_find_plane_orig",   [i64, i64, i64, i64],      [i64], vkaxFindPlaneOrigSpec,  false⟩
  , ⟨"brep_vkax_promote_csg_check_bsp", [i64],                 [i64],
      vkaxPromoteCsgCheckBspSpec, false⟩
  , ⟨"brep_vkax_store_csg_node",    [i64, i64, i64, i64, i64], [i64], vkaxStoreCsgNodeSpec,   false⟩
  , ⟨"brep_vkax_promote_csg_init",  [i64],                     [i64], vkaxPromoteCsgInitSpec, false⟩
  , ⟨"brep_vkax_promote_csg_leaf5", [i64, i64, i64, i64],      [i64],
      vkaxPromoteCsgLeaf5Spec, false⟩
  , ⟨"brep_vkax_promote_poly_to_csg", [i64, i64], [i64], vkaxPromotePolyToCsgSpec, false⟩
  , ⟨"brep_vkax_promote_check_hes", [i64, i64, i64, i64],      [i64],
      vkaxPromoteCheckHesSpec, false⟩
  , ⟨"brep_vkax_promote_emit_hes",  [i64, i64, i64],           [i64], vkaxPromoteEmitHesSpec, false⟩
  , ⟨"brep_vkax_store_line_edge",   [i64, i64, i64, i64, i64], [i64], vkaxStoreLineEdgeSpec,  false⟩
  , ⟨"brep_vkax_promote_poly_edges", [i64, i64, i64, i64, i64], [i64],
      vkaxPromotePolyEdgesSpec, false⟩
  , ⟨"brep_vkax_promote_shell_topo", [i64, i64, i64],          [i64],
      vkaxPromoteShellTopoSpec, false⟩
  , ⟨"brep_vkax_promote_shell_epilogue", [i64, i64, i64],      [i64],
      vkaxPromoteShellEpilogueSpec, false⟩
  , ⟨"brep_vkax_promote_shell_vs",  [i64, i64, i64],           [i64], vkaxPromoteShellVsSpec, false⟩
  , ⟨"brep_vkax_promote_poly_shell", [i64, i64, i64], [i64], vkaxPromotePolyShellSpec, false⟩ ]

end LeanQbe.T.Examples.BRep.Spec
