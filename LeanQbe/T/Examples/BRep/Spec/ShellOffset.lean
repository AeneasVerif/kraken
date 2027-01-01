/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.ShellOffset

/-!
# Arch-Free `Spec.XFree` Total-Correctness Separation-Logic Contracts for
  `NativeBRepShellOffset` (`BRep/Spec/ShellOffset.lean`)

Exit-insensitive (`Spec.XFree`) total-correctness separation-logic contracts for all `19`
pure-GPR dual-arch (`Amd64` + `Arm64`) functions in `BRep/Src/ShellOffset.lean`:
* Every exported function proves a **two-way biconditional** (`rc = 1#64 ↔ ValidInput ∧ CapOk`)
  with explicit frame `R`, establishing BOTH soundness AND total completeness.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-`Spec` imports,
`0` blanket `public section`, `<= 12` conjuncts per `pre`/`post`, all public decls prefixed
`shoff*` / `Shoff*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Slot & Read-Only / Owned Memory Predicates -/

/-- Exact contiguous `n`-word `u64` writable slot array at `p`. -/
@[expose] public def ShoffWord64Slots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => (fun m => ∃ w : BitVec 64, cell64 p w m) ⋆ ShoffWord64Slots (p + 8#64) n

/-- Contiguous array of `cnt` elements of fixed `stride` bytes described by `elemAt`. -/
@[expose] public def ShoffArrayAt {α : Type} (stride : Nat)
    (elemAt : BitVec 64 → α → Mem 64 → Prop) (base : BitVec 64) : List α → Mem 64 → Prop
  | [] => emp
  | x :: xs => elemAt base x ⋆ ShoffArrayAt stride elemAt (base + BitVec.ofNat 64 stride) xs

/-- Writable uninitialized array of `cnt` elements of `wordsPerElem` 64-bit words. -/
@[expose] public def ShoffArraySlots (wordsPerElem : Nat) (base : BitVec 64) :
    Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
    ShoffWord64Slots base wordsPerElem ⋆
    ShoffArraySlots wordsPerElem (base + BitVec.ofNat 64 (8 * wordsPerElem)) n

/-- Field-range invariant for `VkabSurfModel`. -/
@[expose] public def ShoffSurfInRange (s : VkabSurfModel) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind < 2 ^ 32 ∧ s.frameScale < 2 ^ 64 ∧
  vkabInI64 s.cx ∧ vkabInI64 s.cy ∧ vkabInI64 s.cz ∧
  vkabInI64 s.ux ∧ vkabInI64 s.uy ∧ vkabInI64 s.uz ∧
  vkabInI64 s.vx ∧ vkabInI64 s.vy ∧ vkabInI64 s.vz ∧
  vkabInI64 s.wx ∧ vkabInI64 s.wy ∧ vkabInI64 s.wz ∧
  vkabInI64 s.r1 ∧ vkabInI64 s.r2

/-- Read-only 128-byte `BrepVkabSurf` at `p`. -/
@[expose] public def ShoffSurfRoAt (p : BitVec 64) (s : VkabSurfModel) (m : Mem 64) : Prop :=
  ShoffSurfInRange s ∧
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
@[expose] public def ShoffSurfAt (p : BitVec 64) (s : VkabSurfModel) : Mem 64 → Prop :=
  fun m =>
    ShoffSurfInRange s ∧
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

/-- Writable uninitialized 128-byte `BrepVkabSurf` slot at `p`. -/
@[expose] public def ShoffSurfSlot (p : BitVec 64) : Mem 64 → Prop :=
  (fun m => ∃ w0 : BitVec 32, cell (t := i32) p w0 m) ⋆
  (fun m => ∃ w1 : BitVec 32, cell (t := i32) (p + 4#64) w1 m) ⋆
  ShoffWord64Slots (p + 8#64) 15

/-- Writable `n`-element `BrepVkabSurf` slot array at `base`. -/
@[expose] public def ShoffSurfSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => ShoffSurfSlot base ⋆ ShoffSurfSlots (base + 128#64) n

/-- Read-only 64-byte `BrepVkabCsgNode` at `p`. -/
@[expose] public def ShoffCsgNodeRoAt (p : BitVec 64) (nd : VkabCsgNodeModel)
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
@[expose] public def ShoffCsgNodeAt (p : BitVec 64) (nd : VkabCsgNodeModel) : Mem 64 → Prop :=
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
@[expose] public def ShoffSolidDescRoAt (p : BitVec 64) (sol : VkabSolidDescModel)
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
      ShoffSurfRoAt (sPtr + BitVec.ofNat 64 (128 * i)) (sol.surfs[i]'hi) m) ∧
    (∀ (i : Nat) (hi : i < sol.nodes.length),
      ShoffCsgNodeRoAt (nPtr + BitVec.ofNat 64 (64 * i)) (sol.nodes[i]'hi) m)

/-- Read-only 48-byte `BrepShoffCsgOut` header pointers + capacities at `p`. -/
@[expose] public def ShoffCsgOutHdrRoAt (p sPtr nPtr outSolPtr : BitVec 64)
    (sCap nCap : Nat) (m : Mem 64) : Prop :=
  sPtr ≠ 0#64 ∧ nPtr ≠ 0#64 ∧ outSolPtr ≠ 0#64 ∧
  sCap < 2 ^ 56 ∧ nCap < 2 ^ 57 ∧
  (∀ i, i < sCap → sPtr + BitVec.ofNat 64 (128 * i) ≠ 0#64) ∧
  loadVal m i64 p = some sPtr ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 sCap) ∧
  loadVal m i64 (p + 16#64) = some nPtr ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 nCap) ∧
  loadVal m i64 (p + 32#64) = some outSolPtr

/-- Writable slots owned by `BrepShoffCsgOut`. -/
@[expose] public def ShoffCsgOutSlots (sPtr nPtr outSolPtr : BitVec 64)
    (sCap nCap : Nat) : Mem 64 → Prop :=
  ShoffSurfSlots sPtr sCap ⋆ ShoffArraySlots 8 nPtr nCap ⋆ ShoffWord64Slots outSolPtr 4

/-- Owned output written by `brep_shoff_offset_csg_solid`. -/
@[expose] public def ShoffCsgOutWritten (sPtr nPtr outSolPtr : BitVec 64)
    (sol : VkabSolidDescModel) (sCap nCap : Nat) : Mem 64 → Prop :=
  ShoffArrayAt 128 ShoffSurfAt sPtr sol.surfs ⋆
  ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * sol.surfs.length)) (sCap - sol.surfs.length) ⋆
  ShoffArrayAt 64 ShoffCsgNodeAt nPtr sol.nodes ⋆
  ShoffArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * sol.nodes.length)) (nCap - sol.nodes.length) ⋆
  cell64 outSolPtr sPtr ⋆
  cell64 (outSolPtr + 8#64) (BitVec.ofNat 64 sol.surfs.length) ⋆
  cell64 (outSolPtr + 16#64) nPtr ⋆
  cell64 (outSolPtr + 24#64) (BitVec.ofNat 64 sol.nodes.length)

/-- Read-only 48-byte `BrepShoffWireSeg2D` at `p`. -/
@[expose] public def ShoffWireSegRoAt (p : BitVec 64) (s : ShoffWireSeg2DModel)
    (m : Mem 64) : Prop :=
  vkabInI64 s.vx ∧ vkabInI64 s.vy ∧ vkabInI64 s.nx ∧ vkabInI64 s.ny ∧
  s.nScale < 2 ^ 64 ∧ vkabInI64 s.arcR ∧
  loadVal m i64 p = some (BitVec.ofInt 64 s.vx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.vy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.nx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.ny) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 s.nScale) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.arcR)

/-- Read-only contiguous array of `BrepShoffWireSeg2D` at `base`. -/
@[expose] public def ShoffWireSegsRoAt (base : BitVec 64) (segs : List ShoffWireSeg2DModel)
    (m : Mem 64) : Prop :=
  segs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < segs.length),
    ShoffWireSegRoAt (base + BitVec.ofNat 64 (48 * i)) (segs[i]'hi) m

/-- Owned 32-byte `BrepShoffWireOutPt` at `p`. -/
@[expose] public def ShoffWireOutPtAt (p : BitVec 64) (pt : ShoffWireOutPtModel) :
    Mem 64 → Prop :=
  fun m =>
    vkabInI64 pt.xNum ∧ vkabInI64 pt.yNum ∧ pt.den < 2 ^ 64 ∧ vkabInI64 pt.arcR ∧
    (cell64 p (BitVec.ofInt 64 pt.xNum) ⋆
     cell64 (p + 8#64) (BitVec.ofInt 64 pt.yNum) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 pt.den) ⋆
     cell64 (p + 24#64) (BitVec.ofInt 64 pt.arcR)) m

/-- Read-only `pts` & `pts_cap` prefix of `BrepShoffWireOut` at `p`. -/
@[expose] public def ShoffWireOutHdrRoAt (p ptsPtr : BitVec 64) (ptsCap : Nat)
    (m : Mem 64) : Prop :=
  ptsPtr ≠ 0#64 ∧ ptsCap < 2 ^ 58 ∧
  loadVal m i64 p = some ptsPtr ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 ptsCap)

/-- Writable slots of `BrepShoffWireOut` (tail 4 words + `ptsCap` output points). -/
@[expose] public def ShoffWireOutSlots (outPtr ptsPtr : BitVec 64) (ptsCap : Nat) :
    Mem 64 → Prop :=
  ShoffWord64Slots (outPtr + 16#64) 4 ⋆ ShoffArraySlots 4 ptsPtr ptsCap

/-- Owned written output of `brep_shoff_offset_2d_wire_miter`. -/
@[expose] public def ShoffWireOutWritten (outPtr ptsPtr : BitVec 64) (ptsCap : Nat)
    (res : ShoffWireOutModel) : Mem 64 → Prop :=
  fun m =>
    res.pts.length < 2 ^ 64 ∧ res.commonDen < 2 ^ 64 ∧
    res.area2.lo < 2 ^ 64 ∧ vkabInI64 res.area2.hi ∧
    (cell64 (outPtr + 16#64) (BitVec.ofNat 64 res.pts.length) ⋆
     cell64 (outPtr + 24#64) (BitVec.ofNat 64 res.commonDen) ⋆
     cell64 (outPtr + 32#64) (BitVec.ofNat 64 res.area2.lo) ⋆
     cell64 (outPtr + 40#64) (BitVec.ofInt 64 res.area2.hi) ⋆
     ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr res.pts ⋆
     ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * res.pts.length))
       (ptsCap - res.pts.length)) m

/-- Read-only 96-byte `BrepShoffBoxShellIn` at `p`. -/
@[expose] public def ShoffBoxShellInRoAt (p : BitVec 64) (inp : ShoffBoxShellInModel)
    (m : Mem 64) : Prop :=
  vkabInI64 inp.xmin ∧ vkabInI64 inp.xmax ∧ vkabInI64 inp.ymin ∧ vkabInI64 inp.ymax ∧
  vkabInI64 inp.zmin ∧ vkabInI64 inp.zmax ∧ vkabInI64 inp.wallT ∧
  inp.openMask < 2 ^ 64 ∧ vkabInI64 inp.lipH ∧ vkabInI64 inp.lipW ∧
  loadVal m i64 p = some (BitVec.ofInt 64 inp.xmin) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 inp.xmax) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 inp.ymin) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 inp.ymax) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 inp.zmin) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 inp.zmax) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 inp.wallT) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 inp.openMask) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 inp.lipH) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 inp.lipW)

/-- Owned 128-byte `BrepShoffBoxShellOut` at `p`. -/
@[expose] public def ShoffBoxShellOutAt (p : BitVec 64) (o : ShoffBoxShellOutModel) :
    Mem 64 → Prop :=
  fun m =>
    vkabInI64 o.inXmin ∧ vkabInI64 o.inXmax ∧ vkabInI64 o.inYmin ∧ vkabInI64 o.inYmax ∧
    vkabInI64 o.inZmin ∧ vkabInI64 o.inZmax ∧ vkabInI64 o.lipXmin ∧ vkabInI64 o.lipXmax ∧
    vkabInI64 o.lipYmin ∧ vkabInI64 o.lipYmax ∧ vkabInI64 o.lipZmin ∧ vkabInI64 o.lipZmax ∧
    o.volOuter < 2 ^ 64 ∧ o.volInner < 2 ^ 64 ∧ o.volShell < 2 ^ 64 ∧ o.minWallClr < 2 ^ 64 ∧
    (cell64 p (BitVec.ofInt 64 o.inXmin) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 o.inXmax) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 o.inYmin) ⋆
     cell64 (p + 24#64) (BitVec.ofInt 64 o.inYmax) ⋆
     cell64 (p + 32#64) (BitVec.ofInt 64 o.inZmin) ⋆
     cell64 (p + 40#64) (BitVec.ofInt 64 o.inZmax) ⋆
     cell64 (p + 48#64) (BitVec.ofInt 64 o.lipXmin) ⋆
     cell64 (p + 56#64) (BitVec.ofInt 64 o.lipXmax) ⋆
     cell64 (p + 64#64) (BitVec.ofInt 64 o.lipYmin) ⋆
     cell64 (p + 72#64) (BitVec.ofInt 64 o.lipYmax) ⋆
     cell64 (p + 80#64) (BitVec.ofInt 64 o.lipZmin) ⋆
     cell64 (p + 88#64) (BitVec.ofInt 64 o.lipZmax) ⋆
     cell64 (p + 96#64) (BitVec.ofNat 64 o.volOuter) ⋆
     cell64 (p + 104#64) (BitVec.ofNat 64 o.volInner) ⋆
     cell64 (p + 112#64) (BitVec.ofNat 64 o.volShell) ⋆
     cell64 (p + 120#64) (BitVec.ofNat 64 o.minWallClr)) m

/-- Read-only 80-byte `BrepShoffDraftSpec` at `p`. -/
@[expose] public def ShoffDraftSpecRoAt (p : BitVec 64) (dr : ShoffDraftSpecModel)
    (m : Mem 64) : Prop :=
  vkabInI64 dr.partX ∧ vkabInI64 dr.partY ∧ vkabInI64 dr.partZ ∧
  vkabInI64 dr.pullX ∧ vkabInI64 dr.pullY ∧ vkabInI64 dr.pullZ ∧
  dr.pullS < 2 ^ 64 ∧ vkabInI64 dr.dNum ∧ vkabInI64 dr.dDen ∧
  loadVal m i64 p = some (BitVec.ofInt 64 dr.partX) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 dr.partY) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 dr.partZ) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 dr.pullX) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 dr.pullY) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 dr.pullZ) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 dr.pullS) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 dr.dNum) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 dr.dDen)

/-- Writable 176-byte `BrepShoffDraftConeOut` slot at `p`. -/
@[expose] public def ShoffDraftConeOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  ShoffSurfSlot p ⋆ ShoffWord64Slots (p + 128#64) 6

/-- Owned 176-byte `BrepShoffDraftConeOut` at `p`. -/
@[expose] public def ShoffDraftConeOutAt (p : BitVec 64) (o : ShoffDraftConeOutModel) :
    Mem 64 → Prop :=
  fun m =>
    vkabInI64 o.cPartX ∧ vkabInI64 o.cPartY ∧ vkabInI64 o.cPartZ ∧
    vkabInI64 o.rBotNum ∧ vkabInI64 o.rTopNum ∧ o.rDen < 2 ^ 64 ∧
    (ShoffSurfAt p o.cone ⋆
     cell64 (p + 128#64) (BitVec.ofInt 64 o.cPartX) ⋆
     cell64 (p + 136#64) (BitVec.ofInt 64 o.cPartY) ⋆
     cell64 (p + 144#64) (BitVec.ofInt 64 o.cPartZ) ⋆
     cell64 (p + 152#64) (BitVec.ofInt 64 o.rBotNum) ⋆
     cell64 (p + 160#64) (BitVec.ofInt 64 o.rTopNum) ⋆
     cell64 (p + 168#64) (BitVec.ofNat 64 o.rDen)) m

/-! ## 2. Function Specifications (`1`..`19`) -/

/-- 1. `brep_shoff_gcd_u64` exact Euclidean GCD contract. -/
@[expose] public def shoffGcdU64Spec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    Q (BitVec.ofNat 64 (Nat.gcd args.1.toNat args.2.1.toNat), ()) m

/-- 2. `brep_shoff_gcd_abs` exact `gcd(a, |b|)` contract. -/
@[expose] public def shoffGcdAbsSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    let a := args.1; let b := args.2.1
    b.toInt ≠ -(2 ^ 63 : Int) ∧
    Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toInt.natAbs), ()) m

/-- 3. `brep_shoff_isqrt_u64` exact `floor(sqrt(n))` contract for `n < 2^32`. -/
@[expose] public def shoffIsqrtU64Spec : Spec [i64] [i64] :=
  fun args m Q _ =>
    let n := args.1
    n.toNat < 2 ^ 32 ∧
    Q (BitVec.ofNat 64 (shoffIsqrt n.toNat), ()) m

/-- 4. `brep_shoff_sdiv_pos` exact signed truncation-toward-zero division by positive `d`. -/
@[expose] public def shoffSDivPosSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    let v := args.1; let d := args.2.1
    (-(2 ^ 62 : Int)) ≤ v.toInt ∧ v.toInt < 2 ^ 62 ∧ 1 ≤ d.toNat ∧
    Q (BitVec.ofInt 64 (shoffSDivPos v.toInt d.toNat), ()) m

/-- 5. `brep_shoff_umul64_hi` exact unsigned 64x64 high word contract. -/
@[expose] public def shoffUmul64HiSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    Q (BitVec.ofNat 64 (vkabUmul64Hi args.1.toNat args.2.1.toNat), ()) m

/-- 6. `brep_shoff_mul128_hi` exact signed 64x64 high word contract. -/
@[expose] public def shoffMul128HiSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    Q (BitVec.ofInt 64 (vkabMul128Hi args.1.toInt args.2.1.toInt), ()) m

/-- 7. `brep_shoff_check_surf` exact `VkabSurfValid` decider contract. -/
@[expose] public def shoffCheckSurfSpec : Spec [i64] [i64] :=
  fun args m Q _ =>
    let p := args.1
    (p = 0#64 ∧ Q (3#64, ()) m) ∨
    (∃ s : VkabSurfModel,
      p ≠ 0#64 ∧ ShoffSurfRoAt p s m ∧
      ∀ rc, (rc = 1#64 ↔ VkabSurfValid s) → (rc ≠ 1#64 → rc = 3#64) → Q (rc, ()) m)

/-- 8. `brep_shoff_check_draft_spec` exact `ShoffDraftSpecValid` decider contract. -/
@[expose] public def shoffCheckDraftSpecSpec : Spec [i64] [i64] :=
  fun args m Q _ =>
    let p := args.1
    (p = 0#64 ∧ Q (3#64, ()) m) ∨
    (∃ dr : ShoffDraftSpecModel,
      p ≠ 0#64 ∧ ShoffDraftSpecRoAt p dr m ∧
      ∀ rc, (rc = 1#64 ↔ ShoffDraftSpecValid dr) → (rc ≠ 1#64 → rc = 3#64) → Q (rc, ()) m)

/-- 9. **[EXPORT 1]** `brep_shoff_offset_analytic_surf` total-correctness contract. -/
@[expose] public def shoffOffsetSurfSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let tNum := args.2.1; let tDen := args.2.2.1; let outPtr := args.2.2.2.1
    ((inPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (s : VkabSurfModel) (R : Mem 64 → Prop),
      inPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (ShoffSurfSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → ShoffSurfRoAt inPtr s mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ ShoffOffsetSurfOk s tNum.toInt tDen.toNat) →
        (rc = 1#64 → (ShoffSurfAt outPtr (shoffOffsetSurf s tNum.toInt tDen.toNat) ⋆ R) m') →
        (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffSurfSlot outPtr ⋆ R) m') →
        Q (rc, ()) m')

/-- 10. `brep_shoff_offset_csg_nodes` internal CSG node loop contract. -/
@[expose] public def shoffOffsetCsgNodesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let tNum := args.2.1; let tDen := args.2.2.1; let outPtr := args.2.2.2.1
    ∃ (sol : VkabSolidDescModel) (sPtr nPtr solPtr : BitVec 64)
      (sCap nCap : Nat) (R : Mem 64 → Prop),
      let outSurfs := sol.surfs.map (fun s => shoffOffsetSurf s tNum.toInt tDen.toNat)
      let outNodes := sol.nodes.map (shoffOffsetCsgNode sol.surfs tNum.toInt tDen.toNat)
      let nodesOk := ∀ (j : Nat) (hj : j < sol.nodes.length),
        ShoffOffsetCsgNodeOk sol.surfs tNum.toInt tDen.toNat j (sol.nodes[j]'hj)
      vkabInCoord tNum.toInt ∧ 1 ≤ tDen.toNat ∧ tDen.toNat ≤ vkabFrameScaleMax ∧
      0 < sol.surfs.length ∧ sol.surfs.length ≤ sCap ∧
      sol.nodes.length ≤ vkabMaxNodes ∧ sol.nodes.length ≤ nCap ∧
      (∀ (i : Nat) (hi : i < sol.surfs.length),
        ShoffOffsetSurfOk (sol.surfs[i]'hi) tNum.toInt tDen.toNat) ∧
      (ShoffArraySlots 8 nPtr nCap ⋆ R) m ∧
      (∀ mR, R mR → ShoffSolidDescRoAt inPtr sol mR ∧
        ShoffCsgOutHdrRoAt outPtr sPtr nPtr solPtr sCap nCap mR ∧
        ∀ (i : Nat) (_hi : i < sol.surfs.length),
          ShoffSurfRoAt (sPtr + BitVec.ofNat 64 (128 * i)) (outSurfs.getD i default) mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ nodesOk) →
        (rc = 1#64 →
          ((ShoffArrayAt 64 ShoffCsgNodeAt nPtr outNodes ⋆
            ShoffArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * sol.nodes.length))
              (nCap - sol.nodes.length)) ⋆ R) m') →
        (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffArraySlots 8 nPtr nCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 11. **[EXPORT 2]** `brep_shoff_offset_csg_solid` total-correctness CSG offset contract. -/
@[expose] public def shoffOffsetCsgSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let tNum := args.2.1; let tDen := args.2.2.1; let outPtr := args.2.2.2.1
    ((inPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (sol : VkabSolidDescModel) (sPtr nPtr solPtr : BitVec 64)
       (sCap nCap : Nat) (R : Mem 64 → Prop),
      inPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (ShoffCsgOutSlots sPtr nPtr solPtr sCap nCap ⋆ R) m ∧
      (∀ mR, R mR → ShoffSolidDescRoAt inPtr sol mR ∧
        ShoffCsgOutHdrRoAt outPtr sPtr nPtr solPtr sCap nCap mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ ShoffOffsetCsgOk sol tNum.toInt tDen.toNat sCap nCap) →
        (rc = 1#64 →
          (ShoffCsgOutWritten sPtr nPtr solPtr
            (shoffOffsetCsg sol tNum.toInt tDen.toNat) sCap nCap ⋆ R) m') →
        (rc ≠ 1#64 → (ShoffCsgOutSlots sPtr nPtr solPtr sCap nCap ⋆ R) m') →
        Q (rc, ()) m')

/-- 12. `brep_shoff_wire_check_in` exact input validator contract. -/
@[expose] public def shoffWireCheckInSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let segsPtr := args.1; let nSegs := args.2.1; let tNum := args.2.2.1; let tDen := args.2.2.2.1
    ∃ segs : List ShoffWireSeg2DModel,
      nSegs.toNat = segs.length ∧ ShoffWireSegsRoAt segsPtr segs m ∧
      ∀ rc, (rc = 1#64 ↔ ShoffWireInputValid segs tNum.toInt tDen.toNat) →
        (rc ≠ 1#64 → rc = 3#64) → Q (rc, ()) m

/-- 13. `brep_shoff_wire_pass1` exact Cramer miter intersection & LCM pass contract. -/
@[expose] public def shoffWirePass1Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let segsPtr := args.1; let nSegs := args.2.1
    let tNum := args.2.2.1; let tDen := args.2.2.2.1; let ptsPtr := args.2.2.2.2.1
    ∃ (segs : List ShoffWireSeg2DModel) (ptsCap : Nat) (R : Mem 64 → Prop),
      let rawPts := (List.range segs.length).map (shoffWireMiterRaw segs tNum.toInt tDen.toNat)
      let resL := shoffWireLcmPrefix segs tNum.toInt tDen.toNat segs.length
      nSegs.toNat = segs.length ∧ segs.length ≤ ptsCap ∧
      ShoffWireInputValid segs tNum.toInt tDen.toNat ∧
      (ShoffArraySlots 4 ptsPtr ptsCap ⋆ R) m ∧
      (∀ mR, R mR → ShoffWireSegsRoAt segsPtr segs mR) ∧
      ∀ rc m',
        (rc ≠ 0#64 ↔ ShoffWirePass1Ok segs tNum.toInt tDen.toNat) →
        (rc ≠ 0#64 →
          rc = BitVec.ofNat 64 resL ∧
          ((ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr rawPts ⋆
            ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * segs.length))
              (ptsCap - segs.length)) ⋆ R) m') →
        (rc = 0#64 → (ShoffArraySlots 4 ptsPtr ptsCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 14. `brep_shoff_wire_pass2` exact rescaling, non-inversion, & 128-bit area pass contract. -/
@[expose] public def shoffWirePass2Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let segsPtr := args.1; let nSegs := args.2.1; let comL := args.2.2.1; let outPtr := args.2.2.2.1
    ∃ (segs : List ShoffWireSeg2DModel) (tNum : Int) (tDen ptsCap : Nat)
      (ptsPtr : BitVec 64) (R : Mem 64 → Prop),
      let rawPts := (List.range segs.length).map (shoffWireMiterRaw segs tNum tDen)
      let resL := shoffWireLcmPrefix segs tNum tDen segs.length
      nSegs.toNat = segs.length ∧ segs.length ≤ ptsCap ∧
      comL = BitVec.ofNat 64 resL ∧
      ShoffWireInputValid segs tNum tDen ∧ ShoffWirePass1Ok segs tNum tDen ∧
      ((ShoffWord64Slots (outPtr + 16#64) 4 ⋆
        ShoffArrayAt 32 ShoffWireOutPtAt ptsPtr rawPts ⋆
        ShoffArraySlots 4 (ptsPtr + BitVec.ofNat 64 (32 * segs.length))
          (ptsCap - segs.length)) ⋆ R) m ∧
      (∀ mR, R mR → ShoffWireSegsRoAt segsPtr segs mR ∧
        ShoffWireOutHdrRoAt outPtr ptsPtr ptsCap mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ ShoffWirePass2Ok segs tNum tDen) →
        (rc = 1#64 →
          (ShoffWireOutWritten outPtr ptsPtr ptsCap (shoffOffsetWire2D segs tNum tDen) ⋆ R) m') →
        (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffWireOutSlots outPtr ptsPtr ptsCap ⋆ R) m') →
        Q (rc, ()) m'

/-- 15. **[EXPORT 3]** `brep_shoff_offset_2d_wire_miter` total-correctness contract. -/
@[expose] public def shoffOffsetWire2DSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let segsPtr := args.1; let nSegs := args.2.1
    let tNum := args.2.2.1; let tDen := args.2.2.2.1; let outPtr := args.2.2.2.2.1
    ((segsPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (segs : List ShoffWireSeg2DModel) (ptsPtr : BitVec 64) (ptsCap : Nat)
       (R : Mem 64 → Prop),
      segsPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ nSegs.toNat = segs.length ∧
      (ShoffWireOutSlots outPtr ptsPtr ptsCap ⋆ R) m ∧
      (∀ mR, R mR → ShoffWireSegsRoAt segsPtr segs mR ∧
        ShoffWireOutHdrRoAt outPtr ptsPtr ptsCap mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ ShoffWireOffsetOk segs tNum.toInt tDen.toNat ptsCap) →
        (rc = 1#64 →
          (ShoffWireOutWritten outPtr ptsPtr ptsCap
            (shoffOffsetWire2D segs tNum.toInt tDen.toNat) ⋆ R) m') →
        (rc ≠ 1#64 → (ShoffWireOutSlots outPtr ptsPtr ptsCap ⋆ R) m') →
        Q (rc, ()) m')

/-- 16. **[EXPORT 4]** `brep_shoff_shell_box_wall_cavities` total-correctness contract. -/
@[expose] public def shoffShellBoxSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let outPtr := args.2.1
    ((inPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (inp : ShoffBoxShellInModel) (R : Mem 64 → Prop),
      inPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (ShoffWord64Slots outPtr 16 ⋆ R) m ∧
      (∀ mR, R mR → ShoffBoxShellInRoAt inPtr inp mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ ShoffBoxShellOk inp) →
        (rc = 1#64 → (ShoffBoxShellOutAt outPtr (shoffShellBox inp) ⋆ R) m') →
        (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffWord64Slots outPtr 16 ⋆ R) m') →
        Q (rc, ()) m')

/-- 17. `brep_shoff_draft_plane_frame` exact frame builder contract. -/
@[expose] public def shoffDraftPlaneFrameSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let drPtr := args.2.1; let hBv := args.2.2.1; let outPtr := args.2.2.2.1
    ∃ (s : VkabSurfModel) (dr : ShoffDraftSpecModel) (R : Mem 64 → Prop),
      let h := hBv.toNat
      let h2 := dr.dNum.natAbs * dr.dNum.natAbs + dr.dDen.natAbs * dr.dDen.natAbs
      let out := shoffDraftPlane s dr
      VkabSurfValid s ∧ ShoffDraftSpecValid dr ∧
      h = shoffIsqrt h2 ∧ h * h = h2 ∧ 1 ≤ h ∧ h ≤ vkabFrameScaleMax ∧
      ((ShoffWord64Slots (outPtr + 8#64) 1 ⋆ ShoffWord64Slots (outPtr + 40#64) 9) ⋆ R) m ∧
      (∀ mR, R mR → ShoffSurfRoAt inPtr s mR ∧ ShoffDraftSpecRoAt drPtr dr mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ (1 ≤ out.frameScale ∧ out.frameScale ≤ vkabFrameScaleMax)) →
        (rc = 1#64 →
          ((cell64 (outPtr + 8#64) (BitVec.ofNat 64 out.frameScale) ⋆
            cell64 (outPtr + 40#64) (BitVec.ofInt 64 out.ux) ⋆
            cell64 (outPtr + 48#64) (BitVec.ofInt 64 out.uy) ⋆
            cell64 (outPtr + 56#64) (BitVec.ofInt 64 out.uz) ⋆
            cell64 (outPtr + 64#64) (BitVec.ofInt 64 out.vx) ⋆
            cell64 (outPtr + 72#64) (BitVec.ofInt 64 out.vy) ⋆
            cell64 (outPtr + 80#64) (BitVec.ofInt 64 out.vz) ⋆
            cell64 (outPtr + 88#64) (BitVec.ofInt 64 out.wx) ⋆
            cell64 (outPtr + 96#64) (BitVec.ofInt 64 out.wy) ⋆
            cell64 (outPtr + 104#64) (BitVec.ofInt 64 out.wz)) ⋆ R) m') →
        (rc ≠ 1#64 → rc = 3#64 ∧
          ((ShoffWord64Slots (outPtr + 8#64) 1 ⋆ ShoffWord64Slots (outPtr + 40#64) 9) ⋆ R) m') →
        Q (rc, ()) m'

/-- 18. **[EXPORT 5]** `brep_shoff_draft_plane_face` total-correctness contract. -/
@[expose] public def shoffDraftPlaneSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let drPtr := args.2.1; let outPtr := args.2.2.1
    ((inPtr = 0#64 ∨ drPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (s : VkabSurfModel) (dr : ShoffDraftSpecModel) (R : Mem 64 → Prop),
      inPtr ≠ 0#64 ∧ drPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (ShoffSurfSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → ShoffSurfRoAt inPtr s mR ∧ ShoffDraftSpecRoAt drPtr dr mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ ShoffDraftPlaneOk s dr) →
        (rc = 1#64 → (ShoffSurfAt outPtr (shoffDraftPlane s dr) ⋆ R) m') →
        (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffSurfSlot outPtr ⋆ R) m') →
        Q (rc, ()) m')

/-- 19. **[EXPORT 6]** `brep_shoff_draft_cyl_to_cone` total-correctness contract. -/
@[expose] public def shoffDraftCylToConeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let inPtr := args.1; let drPtr := args.2.1
    let hBot := args.2.2.1; let hTop := args.2.2.2.1; let outPtr := args.2.2.2.2.1
    ((inPtr = 0#64 ∨ drPtr = 0#64 ∨ outPtr = 0#64) ∧ Q (3#64, ()) m) ∨
    (∃ (s : VkabSurfModel) (dr : ShoffDraftSpecModel) (R : Mem 64 → Prop),
      inPtr ≠ 0#64 ∧ drPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧
      (ShoffDraftConeOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → ShoffSurfRoAt inPtr s mR ∧ ShoffDraftSpecRoAt drPtr dr mR) ∧
      ∀ rc m',
        (rc = 1#64 ↔ ShoffDraftCylToConeOk s dr hBot.toInt hTop.toInt) →
        (rc = 1#64 →
          (ShoffDraftConeOutAt outPtr (shoffDraftCylToCone s dr hBot.toInt hTop.toInt) ⋆ R) m') →
        (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffDraftConeOutSlot outPtr ⋆ R) m') →
        Q (rc, ()) m')

/-! ## 3. Canonical Spec Table (`19` functions, exact `brepShellOffset_fns` order) -/

@[expose] public def shoffSpecs : List SpecEntry :=
  [ ⟨"brep_shoff_gcd_u64",                 [i64, i64],                [i64],
      shoffGcdU64Spec,         false⟩
  , ⟨"brep_shoff_gcd_abs",                 [i64, i64],                [i64],
      shoffGcdAbsSpec,         false⟩
  , ⟨"brep_shoff_isqrt_u64",               [i64],                     [i64],
      shoffIsqrtU64Spec,       false⟩
  , ⟨"brep_shoff_sdiv_pos",                [i64, i64],                [i64],
      shoffSDivPosSpec,        false⟩
  , ⟨"brep_shoff_umul64_hi",               [i64, i64],                [i64],
      shoffUmul64HiSpec,       false⟩
  , ⟨"brep_shoff_mul128_hi",               [i64, i64],                [i64],
      shoffMul128HiSpec,       false⟩
  , ⟨"brep_shoff_check_surf",              [i64],                     [i64],
      shoffCheckSurfSpec,      false⟩
  , ⟨"brep_shoff_check_draft_spec",        [i64],                     [i64],
      shoffCheckDraftSpecSpec, false⟩
  , ⟨"brep_shoff_offset_analytic_surf",    [i64, i64, i64, i64],      [i64],
      shoffOffsetSurfSpec,     false⟩
  , ⟨"brep_shoff_offset_csg_nodes",        [i64, i64, i64, i64],      [i64],
      shoffOffsetCsgNodesSpec, false⟩
  , ⟨"brep_shoff_offset_csg_solid",        [i64, i64, i64, i64],      [i64],
      shoffOffsetCsgSpec,      false⟩
  , ⟨"brep_shoff_wire_check_in",           [i64, i64, i64, i64],      [i64],
      shoffWireCheckInSpec,    false⟩
  , ⟨"brep_shoff_wire_pass1",              [i64, i64, i64, i64, i64], [i64],
      shoffWirePass1Spec,      false⟩
  , ⟨"brep_shoff_wire_pass2",              [i64, i64, i64, i64],      [i64],
      shoffWirePass2Spec,      false⟩
  , ⟨"brep_shoff_offset_2d_wire_miter",    [i64, i64, i64, i64, i64], [i64],
      shoffOffsetWire2DSpec,   false⟩
  , ⟨"brep_shoff_shell_box_wall_cavities", [i64, i64],                [i64],
      shoffShellBoxSpec,       false⟩
  , ⟨"brep_shoff_draft_plane_frame",       [i64, i64, i64, i64],      [i64],
      shoffDraftPlaneFrameSpec, false⟩
  , ⟨"brep_shoff_draft_plane_face",        [i64, i64, i64],           [i64],
      shoffDraftPlaneSpec,     false⟩
  , ⟨"brep_shoff_draft_cyl_to_cone",       [i64, i64, i64, i64, i64], [i64],
      shoffDraftCylToConeSpec, false⟩ ]

end LeanQbe.T.Examples.BRep.Spec
