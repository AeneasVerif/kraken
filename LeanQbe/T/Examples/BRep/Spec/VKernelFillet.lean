/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.VKernelFillet
public import LeanQbe.T.Examples.BRep.Ref.VKernelFilletV2

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Stage V5b Rolling-Ball Fillet Producer
  (`BRep/Spec/VKernelFillet.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `24` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions in `BRep/Src/VKernelFillet.lean` (`12` public exports + `8` internal
sequential emitters).

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-`Spec` imports,
`0` blanket `public section`, all public declarations prefixed `vkFillet*` / `VkFillet*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range, Read-Only, & Separation-Logic Heap Predicates -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def vkFilletInI64Range (v : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63

/-- Exact read-only layout of one 64-byte `BrepVkFilletPlane` at `p`. -/
@[expose] public def VkFilletPlaneRoAt (p : BitVec 64) (pl : VkFilletPlaneModel)
    (m : Mem 64) : Prop :=
  vkFilletInI64Range pl.nx ∧ vkFilletInI64Range pl.ny ∧ vkFilletInI64Range pl.nz ∧
  vkFilletInI64Range pl.normS ∧ vkFilletInI64Range pl.d ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pl.nx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pl.ny) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pl.nz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 pl.normS) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 pl.d)

/-- Exact read-only layout of one 144-byte `BrepVkFilletCylOut` at `p`. -/
@[expose] public def VkFilletCylOutRoAt (p : BitVec 64) (c : VkFilletCylOutModel)
    (m : Mem 64) : Prop :=
  c.surfKind < 2 ^ 64 ∧ vkFilletInI64Range c.orient ∧ vkFilletInI64Range c.radius ∧
  vkFilletInI64Range c.denom ∧ vkFilletInI64Range c.c0x ∧ vkFilletInI64Range c.c0y ∧
  vkFilletInI64Range c.c0z ∧ vkFilletInI64Range c.ax ∧ vkFilletInI64Range c.ay ∧
  vkFilletInI64Range c.az ∧ vkFilletInI64Range c.t1x ∧ vkFilletInI64Range c.t1y ∧
  vkFilletInI64Range c.t1z ∧ vkFilletInI64Range c.t1Denom ∧ vkFilletInI64Range c.t2x ∧
  vkFilletInI64Range c.t2y ∧ vkFilletInI64Range c.t2z ∧ vkFilletInI64Range c.t2Denom ∧
  loadVal m i64 p = some (BitVec.ofNat 64 c.surfKind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 c.orient) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 c.radius) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 c.denom) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 c.c0x) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 c.c0y) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 c.c0z) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 c.ax) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 c.ay) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 c.az) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 c.t1x) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 c.t1y) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 c.t1z) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 c.t1Denom) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 c.t2x) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 c.t2y) ∧
  loadVal m i64 (p + 128#64) = some (BitVec.ofInt 64 c.t2z) ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofInt 64 c.t2Denom)

/-- Owned 144-byte `BrepVkFilletCylOut` at `p`. -/
@[expose] public def VkFilletCylOutAt (p : BitVec 64) (c : VkFilletCylOutModel) :
    Mem 64 → Prop :=
  fun m =>
    c.surfKind < 2 ^ 64 ∧ vkFilletInI64Range c.orient ∧ vkFilletInI64Range c.radius ∧
    vkFilletInI64Range c.denom ∧ vkFilletInI64Range c.c0x ∧ vkFilletInI64Range c.c0y ∧
    vkFilletInI64Range c.c0z ∧ vkFilletInI64Range c.ax ∧ vkFilletInI64Range c.ay ∧
    vkFilletInI64Range c.az ∧ vkFilletInI64Range c.t1x ∧ vkFilletInI64Range c.t1y ∧
    vkFilletInI64Range c.t1z ∧ vkFilletInI64Range c.t1Denom ∧ vkFilletInI64Range c.t2x ∧
    vkFilletInI64Range c.t2y ∧ vkFilletInI64Range c.t2z ∧ vkFilletInI64Range c.t2Denom ∧
    array64 p
      [ BitVec.ofNat 64 c.surfKind, BitVec.ofInt 64 c.orient, BitVec.ofInt 64 c.radius
      , BitVec.ofInt 64 c.denom, BitVec.ofInt 64 c.c0x, BitVec.ofInt 64 c.c0y
      , BitVec.ofInt 64 c.c0z, BitVec.ofInt 64 c.ax, BitVec.ofInt 64 c.ay
      , BitVec.ofInt 64 c.az, BitVec.ofInt 64 c.t1x, BitVec.ofInt 64 c.t1y
      , BitVec.ofInt 64 c.t1z, BitVec.ofInt 64 c.t1Denom, BitVec.ofInt 64 c.t2x
      , BitVec.ofInt 64 c.t2y, BitVec.ofInt 64 c.t2z, BitVec.ofInt 64 c.t2Denom ] m

/-- Writable uninitialized 144-byte `BrepVkFilletCylOut` slot at `p`. -/
@[expose] public def VkFilletCylOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 18 ∧ array64 p ws m

/-- Exact read-only layout of one 64-byte `BrepVkFilletTorusIn` at `p`. -/
@[expose] public def VkFilletTorusInRoAt (p : BitVec 64) (inp : VkFilletTorusInModel)
    (m : Mem 64) : Prop :=
  vkFilletInI64Range inp.z0 ∧ vkFilletInI64Range inp.planeNz ∧
  vkFilletInI64Range inp.cx ∧ vkFilletInI64Range inp.cy ∧
  vkFilletInI64Range inp.rCyl ∧ vkFilletInI64Range inp.cylOut ∧
  vkFilletInI64Range inp.radius ∧ vkFilletInI64Range inp.convex ∧
  loadVal m i64 p = some (BitVec.ofInt 64 inp.z0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 inp.planeNz) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 inp.cx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 inp.cy) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 inp.rCyl) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 inp.cylOut) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 inp.radius) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 inp.convex)

/-- Exact read-only layout of one 128-byte `BrepVkFilletTorusOut` at `p`. -/
@[expose] public def VkFilletTorusOutRoAt (p : BitVec 64) (t : VkFilletTorusOutModel)
    (m : Mem 64) : Prop :=
  t.surfKind < 2 ^ 64 ∧ vkFilletInI64Range t.orient ∧ vkFilletInI64Range t.cx ∧
  vkFilletInI64Range t.cy ∧ vkFilletInI64Range t.cz ∧ vkFilletInI64Range t.rMaj ∧
  vkFilletInI64Range t.rMin ∧ vkFilletInI64Range t.ring1Z ∧ vkFilletInI64Range t.ring1Rho ∧
  vkFilletInI64Range t.ring2Z ∧ vkFilletInI64Range t.ring2Rho ∧ vkFilletInI64Range t.planeNz ∧
  vkFilletInI64Range t.cylOut ∧ t.nonSpindle < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 t.surfKind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 t.orient) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 t.cx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 t.cy) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 t.cz) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 t.rMaj) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 t.rMin) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 t.ring1Z) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 t.ring1Rho) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 t.ring2Z) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 t.ring2Rho) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 t.planeNz) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 t.cylOut) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 t.nonSpindle)

/-- Owned 128-byte `BrepVkFilletTorusOut` at `p`. -/
@[expose] public def VkFilletTorusOutAt (p : BitVec 64) (t : VkFilletTorusOutModel) :
    Mem 64 → Prop :=
  fun m =>
    t.surfKind < 2 ^ 64 ∧ vkFilletInI64Range t.orient ∧ vkFilletInI64Range t.cx ∧
    vkFilletInI64Range t.cy ∧ vkFilletInI64Range t.cz ∧ vkFilletInI64Range t.rMaj ∧
    vkFilletInI64Range t.rMin ∧ vkFilletInI64Range t.ring1Z ∧ vkFilletInI64Range t.ring1Rho ∧
    vkFilletInI64Range t.ring2Z ∧ vkFilletInI64Range t.ring2Rho ∧ vkFilletInI64Range t.planeNz ∧
    vkFilletInI64Range t.cylOut ∧ t.nonSpindle < 2 ^ 64 ∧ t.pad0 < 2 ^ 64 ∧ t.pad1 < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 t.surfKind, BitVec.ofInt 64 t.orient, BitVec.ofInt 64 t.cx
      , BitVec.ofInt 64 t.cy, BitVec.ofInt 64 t.cz, BitVec.ofInt 64 t.rMaj
      , BitVec.ofInt 64 t.rMin, BitVec.ofInt 64 t.ring1Z, BitVec.ofInt 64 t.ring1Rho
      , BitVec.ofInt 64 t.ring2Z, BitVec.ofInt 64 t.ring2Rho, BitVec.ofInt 64 t.planeNz
      , BitVec.ofInt 64 t.cylOut, BitVec.ofNat 64 t.nonSpindle
      , BitVec.ofNat 64 t.pad0, BitVec.ofNat 64 t.pad1 ] m

/-- Writable uninitialized 128-byte `BrepVkFilletTorusOut` slot at `p`. -/
@[expose] public def VkFilletTorusOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 16 ∧ array64 p ws m

/-- Exact read-only layout of one 192-byte `BrepVkFilletSphereOut` at `p`. -/
@[expose] public def VkFilletSphereOutRoAt (p : BitVec 64) (s : VkFilletSphereOutModel)
    (m : Mem 64) : Prop :=
  s.surfKind < 2 ^ 64 ∧ vkFilletInI64Range s.orient ∧ vkFilletInI64Range s.radius ∧
  vkFilletInI64Range s.denom ∧ vkFilletInI64Range s.cx ∧ vkFilletInI64Range s.cy ∧
  vkFilletInI64Range s.cz ∧ vkFilletInI64Range s.p1x ∧ vkFilletInI64Range s.p1y ∧
  vkFilletInI64Range s.p1z ∧ vkFilletInI64Range s.p1Denom ∧ vkFilletInI64Range s.p2x ∧
  vkFilletInI64Range s.p2y ∧ vkFilletInI64Range s.p2z ∧ vkFilletInI64Range s.p2Denom ∧
  vkFilletInI64Range s.p3x ∧ vkFilletInI64Range s.p3y ∧ vkFilletInI64Range s.p3z ∧
  vkFilletInI64Range s.p3Denom ∧ vkFilletInI64Range s.detRaw ∧
  loadVal m i64 p = some (BitVec.ofNat 64 s.surfKind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.orient) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.radius) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.denom) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.cx) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.cy) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.cz) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 s.p1x) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 s.p1y) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 s.p1z) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 s.p1Denom) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 s.p2x) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 s.p2y) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 s.p2z) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 s.p2Denom) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 s.p3x) ∧
  loadVal m i64 (p + 128#64) = some (BitVec.ofInt 64 s.p3y) ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofInt 64 s.p3z) ∧
  loadVal m i64 (p + 144#64) = some (BitVec.ofInt 64 s.p3Denom) ∧
  loadVal m i64 (p + 152#64) = some (BitVec.ofInt 64 s.detRaw)

/-- Owned 192-byte `BrepVkFilletSphereOut` at `p`. -/
@[expose] public def VkFilletSphereOutAt (p : BitVec 64) (s : VkFilletSphereOutModel) :
    Mem 64 → Prop :=
  fun m =>
    s.surfKind < 2 ^ 64 ∧ vkFilletInI64Range s.orient ∧ vkFilletInI64Range s.radius ∧
    vkFilletInI64Range s.denom ∧ vkFilletInI64Range s.cx ∧ vkFilletInI64Range s.cy ∧
    vkFilletInI64Range s.cz ∧ vkFilletInI64Range s.p1x ∧ vkFilletInI64Range s.p1y ∧
    vkFilletInI64Range s.p1z ∧ vkFilletInI64Range s.p1Denom ∧ vkFilletInI64Range s.p2x ∧
    vkFilletInI64Range s.p2y ∧ vkFilletInI64Range s.p2z ∧ vkFilletInI64Range s.p2Denom ∧
    vkFilletInI64Range s.p3x ∧ vkFilletInI64Range s.p3y ∧ vkFilletInI64Range s.p3z ∧
    vkFilletInI64Range s.p3Denom ∧ vkFilletInI64Range s.detRaw ∧
    s.pad0 < 2 ^ 64 ∧ s.pad1 < 2 ^ 64 ∧ s.pad2 < 2 ^ 64 ∧ s.pad3 < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 s.surfKind, BitVec.ofInt 64 s.orient, BitVec.ofInt 64 s.radius
      , BitVec.ofInt 64 s.denom, BitVec.ofInt 64 s.cx, BitVec.ofInt 64 s.cy
      , BitVec.ofInt 64 s.cz, BitVec.ofInt 64 s.p1x, BitVec.ofInt 64 s.p1y
      , BitVec.ofInt 64 s.p1z, BitVec.ofInt 64 s.p1Denom, BitVec.ofInt 64 s.p2x
      , BitVec.ofInt 64 s.p2y, BitVec.ofInt 64 s.p2z, BitVec.ofInt 64 s.p2Denom
      , BitVec.ofInt 64 s.p3x, BitVec.ofInt 64 s.p3y, BitVec.ofInt 64 s.p3z
      , BitVec.ofInt 64 s.p3Denom, BitVec.ofInt 64 s.detRaw
      , BitVec.ofNat 64 s.pad0, BitVec.ofNat 64 s.pad1
      , BitVec.ofNat 64 s.pad2, BitVec.ofNat 64 s.pad3 ] m

/-- Writable uninitialized 192-byte `BrepVkFilletSphereOut` slot at `p`. -/
@[expose] public def VkFilletSphereOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 24 ∧ array64 p ws m

/-- Exact read-only layout of one 64-byte `BrepVkFilletBox` at `p`. -/
@[expose] public def VkFilletBoxRoAt (p : BitVec 64) (b : VkFilletBoxModel)
    (m : Mem 64) : Prop :=
  vkFilletInI64Range b.x0 ∧ vkFilletInI64Range b.x1 ∧
  vkFilletInI64Range b.y0 ∧ vkFilletInI64Range b.y1 ∧
  vkFilletInI64Range b.z0 ∧ vkFilletInI64Range b.z1 ∧
  vkFilletInI64Range b.r ∧ b.mode < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 b.x0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 b.x1) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 b.y0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 b.y1) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 b.z0) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 b.z1) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 b.r) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 b.mode)

/-- Owned 32-byte `BrepVkFilletVert` at `p`. -/
@[expose] public def VkFilletVertAt (p : BitVec 64) (v : VkFilletVertModel) : Mem 64 → Prop :=
  fun m =>
    vkFilletInI64Range v.x ∧ vkFilletInI64Range v.y ∧
    vkFilletInI64Range v.z ∧ v.pad < 2 ^ 64 ∧
    array64 p [BitVec.ofInt 64 v.x, BitVec.ofInt 64 v.y,
      BitVec.ofInt 64 v.z, BitVec.ofNat 64 v.pad] m

/-- Writable uninitialized 32-byte `BrepVkFilletVert` slot at `p`. -/
@[expose] public def VkFilletVertSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 p ws m

/-- Owned contiguous array of `BrepVkFilletVert` (stride `32`). -/
@[expose] public def VkFilletVertArrayAt (p : BitVec 64) :
    List VkFilletVertModel → Mem 64 → Prop
  | [] => emp
  | v :: rest => VkFilletVertAt p v ⋆ VkFilletVertArrayAt (p + 32#64) rest

/-- Owned contiguous writable array of `n` `BrepVkFilletVert` slots (stride `32`). -/
@[expose] public def VkFilletVertSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkFilletVertSlot p ⋆ VkFilletVertSlots (p + 32#64) n

/-- Owned 128-byte `BrepVkFilletSurf` at `p`. -/
@[expose] public def VkFilletSurfAt (p : BitVec 64) (s : VkFilletSurfModel) : Mem 64 → Prop :=
  fun m =>
    s.kind < 2 ^ 64 ∧ vkFilletInI64Range s.orient ∧ vkFilletInI64Range s.ox ∧
    vkFilletInI64Range s.oy ∧ vkFilletInI64Range s.oz ∧ vkFilletInI64Range s.ax ∧
    vkFilletInI64Range s.ay ∧ vkFilletInI64Range s.az ∧ vkFilletInI64Range s.rx ∧
    vkFilletInI64Range s.ry ∧ vkFilletInI64Range s.rz ∧ vkFilletInI64Range s.rMaj ∧
    vkFilletInI64Range s.rMin ∧ vkFilletInI64Range s.spanLo ∧
    vkFilletInI64Range s.spanHi ∧ s.tag < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 s.kind, BitVec.ofInt 64 s.orient, BitVec.ofInt 64 s.ox
      , BitVec.ofInt 64 s.oy, BitVec.ofInt 64 s.oz, BitVec.ofInt 64 s.ax
      , BitVec.ofInt 64 s.ay, BitVec.ofInt 64 s.az, BitVec.ofInt 64 s.rx
      , BitVec.ofInt 64 s.ry, BitVec.ofInt 64 s.rz, BitVec.ofInt 64 s.rMaj
      , BitVec.ofInt 64 s.rMin, BitVec.ofInt 64 s.spanLo, BitVec.ofInt 64 s.spanHi
      , BitVec.ofNat 64 s.tag ] m

/-- Writable uninitialized 128-byte `BrepVkFilletSurf` slot at `p`. -/
@[expose] public def VkFilletSurfSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 16 ∧ array64 p ws m

/-- Owned contiguous array of `BrepVkFilletSurf` (stride `128`). -/
@[expose] public def VkFilletSurfArrayAt (p : BitVec 64) :
    List VkFilletSurfModel → Mem 64 → Prop
  | [] => emp
  | s :: rest => VkFilletSurfAt p s ⋆ VkFilletSurfArrayAt (p + 128#64) rest

/-- Owned contiguous writable array of `n` `BrepVkFilletSurf` slots (stride `128`). -/
@[expose] public def VkFilletSurfSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkFilletSurfSlot p ⋆ VkFilletSurfSlots (p + 128#64) n

/-- Exact read-only layout of one 32-byte `BrepVkFilletFace` at `p`. -/
@[expose] public def VkFilletFaceRoAt (p : BitVec 64) (fc : VkFilletFaceModel)
    (m : Mem 64) : Prop :=
  fc.surfId < 2 ^ 64 ∧ fc.firstHe < 2 ^ 64 ∧ fc.nHes < 2 ^ 64 ∧ fc.tag < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 fc.surfId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 fc.firstHe) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 fc.nHes) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 fc.tag)

/-- Contiguous read-only array of `BrepVkFilletFace` records (stride `32`). -/
@[expose] public def VkFilletFaceRoArrayAt (base : BitVec 64) (faces : List VkFilletFaceModel)
    (m : Mem 64) : Prop :=
  faces.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < faces.length),
    VkFilletFaceRoAt (base + BitVec.ofNat 64 (32 * i)) (faces[i]'hi) m

/-- Owned 32-byte `BrepVkFilletFace` at `p`. -/
@[expose] public def VkFilletFaceAt (p : BitVec 64) (fc : VkFilletFaceModel) : Mem 64 → Prop :=
  fun m =>
    fc.surfId < 2 ^ 64 ∧ fc.firstHe < 2 ^ 64 ∧ fc.nHes < 2 ^ 64 ∧ fc.tag < 2 ^ 64 ∧
    array64 p [BitVec.ofNat 64 fc.surfId, BitVec.ofNat 64 fc.firstHe,
      BitVec.ofNat 64 fc.nHes, BitVec.ofNat 64 fc.tag] m

/-- Writable uninitialized 32-byte `BrepVkFilletFace` slot at `p`. -/
@[expose] public def VkFilletFaceSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 p ws m

/-- Owned contiguous array of `BrepVkFilletFace` (stride `32`). -/
@[expose] public def VkFilletFaceArrayAt (p : BitVec 64) :
    List VkFilletFaceModel → Mem 64 → Prop
  | [] => emp
  | fc :: rest => VkFilletFaceAt p fc ⋆ VkFilletFaceArrayAt (p + 32#64) rest

/-- Owned contiguous writable array of `n` `BrepVkFilletFace` slots (stride `32`). -/
@[expose] public def VkFilletFaceSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkFilletFaceSlot p ⋆ VkFilletFaceSlots (p + 32#64) n

/-- Exact read-only layout of one 64-byte `BrepVkFilletHe` at `p`. -/
@[expose] public def VkFilletHeRoAt (p : BitVec 64) (h : VkFilletHeModel)
    (m : Mem 64) : Prop :=
  h.v0 < 2 ^ 64 ∧ h.v1 < 2 ^ 64 ∧ h.twin < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
  h.prev < 2 ^ 64 ∧ h.face < 2 ^ 64 ∧ h.flags < 2 ^ 64 ∧ h.edgeId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 h.v0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 h.v1) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 h.twin) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 h.next) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 h.prev) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 h.face) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 h.flags) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 h.edgeId)

/-- Contiguous read-only array of `BrepVkFilletHe` records (stride `64`). -/
@[expose] public def VkFilletHeRoArrayAt (base : BitVec 64) (hes : List VkFilletHeModel)
    (m : Mem 64) : Prop :=
  hes.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < hes.length),
    VkFilletHeRoAt (base + BitVec.ofNat 64 (64 * i)) (hes[i]'hi) m

/-- Owned 64-byte `BrepVkFilletHe` at `p`. -/
@[expose] public def VkFilletHeAt (p : BitVec 64) (h : VkFilletHeModel) : Mem 64 → Prop :=
  fun m =>
    h.v0 < 2 ^ 64 ∧ h.v1 < 2 ^ 64 ∧ h.twin < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
    h.prev < 2 ^ 64 ∧ h.face < 2 ^ 64 ∧ h.flags < 2 ^ 64 ∧ h.edgeId < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 h.v0, BitVec.ofNat 64 h.v1, BitVec.ofNat 64 h.twin
      , BitVec.ofNat 64 h.next, BitVec.ofNat 64 h.prev, BitVec.ofNat 64 h.face
      , BitVec.ofNat 64 h.flags, BitVec.ofNat 64 h.edgeId ] m

/-- Writable uninitialized 64-byte `BrepVkFilletHe` slot at `p`. -/
@[expose] public def VkFilletHeSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Owned contiguous array of `BrepVkFilletHe` (stride `64`). -/
@[expose] public def VkFilletHeArrayAt (p : BitVec 64) :
    List VkFilletHeModel → Mem 64 → Prop
  | [] => emp
  | h :: rest => VkFilletHeAt p h ⋆ VkFilletHeArrayAt (p + 64#64) rest

/-- Owned contiguous writable array of `n` `BrepVkFilletHe` slots (stride `64`). -/
@[expose] public def VkFilletHeSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkFilletHeSlot p ⋆ VkFilletHeSlots (p + 64#64) n

/-- Exact read-only layout of 64-byte `BrepVkFilletShellBufs` header at `p`. -/
@[expose] public def VkFilletShellBufsRoAt (p vPtr sPtr fPtr hPtr : BitVec 64)
    (vCap sCap fCap hCap : Nat) (m : Mem 64) : Prop :=
  vCap < 2 ^ 64 ∧ sCap < 2 ^ 64 ∧ fCap < 2 ^ 64 ∧ hCap < 2 ^ 64 ∧
  loadVal m i64 p = some vPtr ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 vCap) ∧
  loadVal m i64 (p + 16#64) = some sPtr ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 sCap) ∧
  loadVal m i64 (p + 32#64) = some fPtr ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 fCap) ∧
  loadVal m i64 (p + 48#64) = some hPtr ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 hCap)

/-- Exact read-only layout of 64-byte `BrepVkFilletCounts` at `p`. -/
@[expose] public def VkFilletCountsRoAt (p : BitVec 64) (c : VkFilletCountsModel)
    (m : Mem 64) : Prop :=
  c.nVerts < 2 ^ 64 ∧ c.nSurfs < 2 ^ 64 ∧ c.nFaces < 2 ^ 64 ∧ c.nEdges < 2 ^ 64 ∧
  c.nHes < 2 ^ 64 ∧ vkFilletInI64Range c.euler ∧ c.nCyls < 2 ^ 64 ∧ c.nSpheres < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 c.nVerts) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 c.nSurfs) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 c.nFaces) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 c.nEdges) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 c.nHes) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 c.euler) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 c.nCyls) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 c.nSpheres)

/-- Owned 64-byte `BrepVkFilletCounts` at `p`. -/
@[expose] public def VkFilletCountsAt (p : BitVec 64) (c : VkFilletCountsModel) :
    Mem 64 → Prop :=
  fun m =>
    c.nVerts < 2 ^ 64 ∧ c.nSurfs < 2 ^ 64 ∧ c.nFaces < 2 ^ 64 ∧ c.nEdges < 2 ^ 64 ∧
    c.nHes < 2 ^ 64 ∧ vkFilletInI64Range c.euler ∧ c.nCyls < 2 ^ 64 ∧ c.nSpheres < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 c.nVerts, BitVec.ofNat 64 c.nSurfs, BitVec.ofNat 64 c.nFaces
      , BitVec.ofNat 64 c.nEdges, BitVec.ofNat 64 c.nHes, BitVec.ofInt 64 c.euler
      , BitVec.ofNat 64 c.nCyls, BitVec.ofNat 64 c.nSpheres ] m

/-- Writable uninitialized 64-byte `BrepVkFilletCounts` slot at `p`. -/
@[expose] public def VkFilletCountsSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-! ## 2. Stage V5b `Spec.XFree` Contracts (`24` Functions) -/

/-- 1. `brep_vkfillet_check_plane(pl) -> {1, 6}`. -/
@[expose] public def vkFilletCheckPlaneSpec : Spec [i64] [i64] :=
  fun (plPtr, ()) m Q _ =>
    ∃ (pl : VkFilletPlaneModel),
      VkFilletPlaneRoAt plPtr pl m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ pl.Valid) →
        Q (rc, ()) m

/-- 2. `brep_vkfillet_check_box(box) -> {1, 6}`. -/
@[expose] public def vkFilletCheckBoxSpec : Spec [i64] [i64] :=
  fun (boxPtr, ()) m Q _ =>
    ∃ (b : VkFilletBoxModel),
      VkFilletBoxRoAt boxPtr b m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ b.Valid) →
        Q (rc, ()) m

/-- 3. `brep_vkfillet_plane_plane_cyl(p1, p2, r, convex, out) -> {1, 6}`. -/
@[expose] public def vkFilletPlanePlaneCylSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (p1Ptr, p2Ptr, rBv, cvxBv, outPtr, ()) m Q _ =>
    ∃ (p1 p2 : VkFilletPlaneModel) (R : Mem 64 → Prop),
      (VkFilletCylOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkFilletPlaneRoAt p1Ptr p1 mR ∧ VkFilletPlaneRoAt p2Ptr p2 mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkFilletPlanePlaneCylValid p1 p2 rBv.toInt cvxBv.toInt) →
        (rc = 1#64 →
          (VkFilletCylOutAt outPtr
            (vkFilletComputePlanePlaneCyl p1 p2 rBv.toInt cvxBv.toInt) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 4. `brep_vkfillet_plane_cyl_torus(inp, out) -> {1, 6}`. -/
@[expose] public def vkFilletPlaneCylTorusSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, outPtr, ()) m Q _ =>
    ∃ (inp : VkFilletTorusInModel) (R : Mem 64 → Prop),
      (VkFilletTorusOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkFilletTorusInRoAt inPtr inp mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkFilletTorusInValid inp) →
        (rc = 1#64 → (VkFilletTorusOutAt outPtr (vkFilletComputePlaneCylTorus inp) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 5. `brep_vkfillet_3plane_sphere(p1, p2, p3, r, convex, out) -> {1, 6}`. -/
@[expose] public def vkFillet3PlaneSphereSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1Ptr, p2Ptr, p3Ptr, rBv, cvxBv, outPtr, ()) m Q _ =>
    ∃ (p1 p2 p3 : VkFilletPlaneModel) (R : Mem 64 → Prop),
      (VkFilletSphereOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR →
        VkFilletPlaneRoAt p1Ptr p1 mR ∧ VkFilletPlaneRoAt p2Ptr p2 mR ∧
        VkFilletPlaneRoAt p3Ptr p3 mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkFillet3PlaneSphereValid p1 p2 p3 rBv.toInt cvxBv.toInt) →
        (rc = 1#64 →
          (VkFilletSphereOutAt outPtr
            (vkFilletCompute3PlaneSphere p1 p2 p3 rBv.toInt cvxBv.toInt) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 6. `brep_vkfillet_check_cyl_g1_cert(p1, p2, cyl) -> {1, 6}`. -/
@[expose] public def vkFilletCheckCylG1CertSpec : Spec [i64, i64, i64] [i64] :=
  fun (p1Ptr, p2Ptr, cylPtr, ()) m Q _ =>
    ∃ (p1 p2 : VkFilletPlaneModel) (cyl : VkFilletCylOutModel),
      VkFilletPlaneRoAt p1Ptr p1 m ∧ VkFilletPlaneRoAt p2Ptr p2 m ∧
      VkFilletCylOutRoAt cylPtr cyl m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkFilletCylG1CertOk p1 p2 cyl) →
        Q (rc, ()) m

/-- 7. `brep_vkfillet_check_torus_g1_cert(inp, tor) -> {1, 6}`. -/
@[expose] public def vkFilletCheckTorusG1CertSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, torPtr, ()) m Q _ =>
    ∃ (inp : VkFilletTorusInModel) (tor : VkFilletTorusOutModel),
      VkFilletTorusInRoAt inPtr inp m ∧ VkFilletTorusOutRoAt torPtr tor m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkFilletTorusG1CertOk inp tor) →
        Q (rc, ()) m

/-- 8. `brep_vkfillet_check_sphere_g1_cert(p1, p2, p3, sph) -> {1, 6}`. -/
@[expose] public def vkFilletCheckSphereG1CertSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (p1Ptr, p2Ptr, p3Ptr, sphPtr, ()) m Q _ =>
    ∃ (p1 p2 p3 : VkFilletPlaneModel) (sph : VkFilletSphereOutModel),
      VkFilletPlaneRoAt p1Ptr p1 m ∧ VkFilletPlaneRoAt p2Ptr p2 m ∧
      VkFilletPlaneRoAt p3Ptr p3 m ∧ VkFilletSphereOutRoAt sphPtr sph m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkFilletSphereG1CertOk p1 p2 p3 sph) →
        Q (rc, ()) m

/-- 9. `brep_vkfillet_eval_rounded_box_sdf_sign(box, px, py, pz) -> {-1, 0, +1, 2}`. -/
@[expose] public def vkFilletEvalRoundedBoxSdfSignSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (boxPtr, pxBv, pyBv, pzBv, ()) m Q _ =>
    ∃ (b : VkFilletBoxModel),
      VkFilletBoxRoAt boxPtr b m ∧
      ∀ (rc : BitVec 64),
        let ok := b.Valid ∧ vkFilletInExtCoord pxBv.toInt ∧
          vkFilletInExtCoord pyBv.toInt ∧ vkFilletInExtCoord pzBv.toInt
        (ok →
          rc = BitVec.ofInt 64 (vkFilletEvalRoundedBoxSdfSign b pxBv.toInt pyBv.toInt pzBv.toInt)) →
        (¬ ok → rc = 2#64) →
        Q (rc, ()) m

/-- 10. `brep_vkfillet_check_shell_watertight(bufs, cnt) -> {1, 5, 6}`. -/
@[expose] public def vkFilletCheckShellWatertightSpec : Spec [i64, i64] [i64] :=
  fun (bufsPtr, cntPtr, ()) m Q _ =>
    ∃ (vPtr sPtr fPtr hPtr : BitVec 64) (vCap sCap fCap hCap : Nat)
      (faces : List VkFilletFaceModel) (hes : List VkFilletHeModel)
      (cnt : VkFilletCountsModel),
      VkFilletShellBufsRoAt bufsPtr vPtr sPtr fPtr hPtr vCap sCap fCap hCap m ∧
      VkFilletCountsRoAt cntPtr cnt m ∧
      faces.length = fCap ∧ hes.length = hCap ∧
      VkFilletFaceRoArrayAt fPtr faces m ∧
      VkFilletHeRoArrayAt hPtr hes m ∧
      ∀ (rc : BitVec 64),
        let hdrOk := 4 ≤ cnt.nVerts ∧ 4 ≤ cnt.nSurfs ∧ 4 ≤ cnt.nFaces ∧ 6 ≤ cnt.nEdges ∧
          cnt.nHes ≤ vkFilletMaxHes ∧ cnt.nHes = 2 * cnt.nEdges ∧
          cnt.nVerts ≤ vkFilletMaxHes ∧ cnt.nSurfs ≤ vkFilletMaxHes ∧
          cnt.nFaces ≤ vkFilletMaxHes ∧ cnt.euler = 2 ∧
          (cnt.nVerts : Int) - (cnt.nEdges : Int) + (cnt.nFaces : Int) = cnt.euler
        let capOk := cnt.nVerts ≤ vCap ∧ cnt.nSurfs ≤ sCap ∧
          cnt.nFaces ≤ fCap ∧ cnt.nHes ≤ hCap
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 5#64 ↔ hdrOk ∧ ¬ capOk) →
        (rc = 1#64 ↔ capOk ∧
          VkFilletShellWatertight (faces.take cnt.nFaces) (hes.take cnt.nHes) cnt) →
        Q (rc, ()) m

/-- 11. Internal helper: `brep_vkfillet_write_he(hes, idx, v0_v1, tw_nx, pv_fc, fl_ed) -> 1`. -/
@[expose] public def vkFilletWriteHeSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, idxBv, w0, w1, w2, w3, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (VkFilletHeSlot (hesPtr + BitVec.ofNat 64 (64 * idxBv.toNat)) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        let he : VkFilletHeModel :=
          ⟨ (w0 &&& 0xFFFFFFFF#64).toNat, (w0 >>> 32#64).toNat
          , (w1 &&& 0xFFFFFFFF#64).toNat, (w1 >>> 32#64).toNat
          , (w2 &&& 0xFFFFFFFF#64).toNat, (w2 >>> 32#64).toNat
          , (w3 &&& 0xFFFFFFFF#64).toNat, (w3 >>> 32#64).toNat ⟩
        (VkFilletHeAt (hesPtr + BitVec.ofNat 64 (64 * idxBv.toNat)) he ⋆ R) m' →
        Q (1#64, ()) m'

/-- Axis-aligned planar surface model for `brep_vkfillet_write_plane` (`dir ∈ 0..5`). -/
@[expose] public def vkFilletPlaneSurfOfDir (ox oy oz : Int) (dir : Nat) : VkFilletSurfModel :=
  match dir with
  | 0 => ⟨1, 1, ox, oy, oz,  0,  0, -1, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨1, 1, ox, oy, oz,  0,  0,  1, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨1, 1, ox, oy, oz,  0, -1,  0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨1, 1, ox, oy, oz,  0,  1,  0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨1, 1, ox, oy, oz, -1,  0,  0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  | _ => ⟨1, 1, ox, oy, oz,  1,  0,  0, 0, 1, 0, 0, 0, 0, 0, 0⟩

/-- 11b. Internal helper: `brep_vkfillet_write_plane(surfs, idx, ox, oy, oz, dir) -> 1`. -/
@[expose] public def vkFilletWritePlaneSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (surfsPtr, idxBv, oxBv, oyBv, ozBv, dirBv, ()) m Q _ =>
    ∃ (ox oy oz : Int) (R : Mem 64 → Prop),
      vkFilletInI64Range ox ∧ vkFilletInI64Range oy ∧ vkFilletInI64Range oz ∧
      oxBv = BitVec.ofInt 64 ox ∧ oyBv = BitVec.ofInt 64 oy ∧ ozBv = BitVec.ofInt 64 oz ∧
      dirBv.toNat < 6 ∧
      (VkFilletSurfSlot (surfsPtr + BitVec.ofNat 64 (128 * idxBv.toNat)) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (VkFilletSurfAt (surfsPtr + BitVec.ofNat 64 (128 * idxBv.toNat))
            (vkFilletPlaneSurfOfDir ox oy oz dirBv.toNat) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 12. Internal helper: `brep_vkfillet_emit_rbox_verts(box, verts) -> 1`. -/
@[expose] public def vkFilletEmitRboxVertsSpec : Spec [i64, i64] [i64] :=
  fun (boxPtr, vertsPtr, ()) m Q _ =>
    ∃ (b : VkFilletBoxModel) (R : Mem 64 → Prop),
      b.Valid ∧
      (VkFilletVertSlots vertsPtr 24 ⋆ R) m ∧
      (∀ mR, R mR → VkFilletBoxRoAt boxPtr b mR) ∧
      ∀ (m' : Mem 64),
        (VkFilletVertArrayAt vertsPtr (vkFilletRboxVerts b) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 13. Internal helper: `brep_vkfillet_emit_rbox_surfs(box, surfs) -> 1`. -/
@[expose] public def vkFilletEmitRboxSurfsSpec : Spec [i64, i64] [i64] :=
  fun (boxPtr, surfsPtr, ()) m Q _ =>
    ∃ (b : VkFilletBoxModel) (R : Mem 64 → Prop),
      b.Valid ∧
      (VkFilletSurfSlots surfsPtr 26 ⋆ R) m ∧
      (∀ mR, R mR → VkFilletBoxRoAt boxPtr b mR) ∧
      ∀ (m' : Mem 64),
        (VkFilletSurfArrayAt surfsPtr (vkFilletRboxSurfs b) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 14a. Internal helper: `brep_vkfillet_emit_rbox_planes_topo(faces, hes) -> 1`. -/
@[expose] public def vkFilletEmitRboxPlanesTopoSpec : Spec [i64, i64] [i64] :=
  fun (facesPtr, hesPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (VkFilletFaceSlots facesPtr 26 ⋆ VkFilletHeSlots hesPtr 24 ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (VkFilletFaceArrayAt facesPtr vkFilletRboxFaces ⋆
         VkFilletHeArrayAt hesPtr vkFilletRboxPlaneHes ⋆ R) m' →
        Q (1#64, ()) m'

/-- 14b. Internal helper: `brep_vkfillet_emit_rbox_blends_topo(hes) -> 1`. -/
@[expose] public def vkFilletEmitRboxBlendsTopoSpec : Spec [i64] [i64] :=
  fun (hesPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (VkFilletHeSlots (hesPtr + BitVec.ofNat 64 (64 * 24)) 72 ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (VkFilletHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * 24))
            (vkFilletRboxHes.drop 24) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 15. `brep_vkfillet_produce_rounded_box(box, bufs, cnt) -> {1, 5, 6}`. -/
@[expose] public def vkFilletProduceRoundedBoxSpec : Spec [i64, i64, i64] [i64] :=
  fun (boxPtr, bufsPtr, cntPtr, ()) m Q _ =>
    ∃ (b : VkFilletBoxModel) (vPtr sPtr fPtr hPtr : BitVec 64)
      (vCap sCap fCap hCap : Nat) (R : Mem 64 → Prop),
      vCap < 2 ^ 57 ∧ sCap < 2 ^ 55 ∧ fCap < 2 ^ 57 ∧ hCap < 2 ^ 56 ∧
      (VkFilletVertSlots vPtr vCap ⋆ VkFilletSurfSlots sPtr sCap ⋆
       VkFilletFaceSlots fPtr fCap ⋆ VkFilletHeSlots hPtr hCap ⋆
       VkFilletCountsSlot cntPtr ⋆ R) m ∧
      (∀ mR, R mR →
        VkFilletBoxRoAt boxPtr b mR ∧
        VkFilletShellBufsRoAt bufsPtr vPtr sPtr fPtr hPtr vCap sCap fCap hCap mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        let ok := b.Valid ∧ b.mode = vkFilletModeRoundedBox ∧
          24 ≤ vCap ∧ 26 ≤ sCap ∧ 26 ≤ fCap ∧ 96 ≤ hCap
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ ok) →
        (rc = 1#64 →
          (VkFilletVertArrayAt vPtr (vkFilletRboxVerts b) ⋆
           VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 24)) (vCap - 24) ⋆
           VkFilletSurfArrayAt sPtr (vkFilletRboxSurfs b) ⋆
           VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 26)) (sCap - 26) ⋆
           VkFilletFaceArrayAt fPtr vkFilletRboxFaces ⋆
           VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 26)) (fCap - 26) ⋆
           VkFilletHeArrayAt hPtr vkFilletRboxHes ⋆
           VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 96)) (hCap - 96) ⋆
           VkFilletCountsAt cntPtr vkFilletRboxCounts ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 16a. Internal helper: `brep_vkfillet_emit_fbox1_geom(box, verts, surfs) -> 1`. -/
@[expose] public def vkFilletEmitFbox1GeomSpec : Spec [i64, i64, i64] [i64] :=
  fun (boxPtr, vertsPtr, surfsPtr, ()) m Q _ =>
    ∃ (b : VkFilletBoxModel) (R : Mem 64 → Prop),
      b.Valid ∧
      (VkFilletVertSlots vertsPtr 10 ⋆ VkFilletSurfSlots surfsPtr 7 ⋆ R) m ∧
      (∀ mR, R mR → VkFilletBoxRoAt boxPtr b mR) ∧
      ∀ (m' : Mem 64),
        (VkFilletVertArrayAt vertsPtr (vkFilletFbox1Verts b) ⋆
         VkFilletSurfArrayAt surfsPtr (vkFilletFbox1Surfs b) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 16b. Internal helper: `brep_vkfillet_emit_fbox1_topo(faces, hes) -> 1`. -/
@[expose] public def vkFilletEmitFbox1TopoSpec : Spec [i64, i64] [i64] :=
  fun (facesPtr, hesPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (VkFilletFaceSlots facesPtr 7 ⋆ VkFilletHeSlots hesPtr 30 ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (VkFilletFaceArrayAt facesPtr vkFilletFbox1Faces ⋆
         VkFilletHeArrayAt hesPtr vkFilletFbox1Hes ⋆ R) m' →
        Q (1#64, ()) m'

/-- 17a. Internal helper: `brep_vkfillet_emit_fbox4_verts(box, verts) -> 1`. -/
@[expose] public def vkFilletEmitFbox4VertsSpec : Spec [i64, i64] [i64] :=
  fun (boxPtr, vertsPtr, ()) m Q _ =>
    ∃ (b : VkFilletBoxModel) (R : Mem 64 → Prop),
      b.Valid ∧
      (VkFilletVertSlots vertsPtr 20 ⋆ R) m ∧
      (∀ mR, R mR → VkFilletBoxRoAt boxPtr b mR) ∧
      ∀ (m' : Mem 64),
        (VkFilletVertArrayAt vertsPtr (vkFilletFbox4Verts b) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 17b. Internal helper: `brep_vkfillet_emit_fbox4_surfs(box, surfs) -> 1`. -/
@[expose] public def vkFilletEmitFbox4SurfsSpec : Spec [i64, i64] [i64] :=
  fun (boxPtr, surfsPtr, ()) m Q _ =>
    ∃ (b : VkFilletBoxModel) (R : Mem 64 → Prop),
      b.Valid ∧
      (VkFilletSurfSlots surfsPtr 18 ⋆ R) m ∧
      (∀ mR, R mR → VkFilletBoxRoAt boxPtr b mR) ∧
      ∀ (m' : Mem 64),
        (VkFilletSurfArrayAt surfsPtr (vkFilletFbox4Surfs b) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 18. Internal helper: `brep_vkfillet_emit_fbox4_planes_topo(faces, hes) -> 1`. -/
@[expose] public def vkFilletEmitFbox4PlanesTopoSpec : Spec [i64, i64] [i64] :=
  fun (facesPtr, hesPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (VkFilletFaceSlots facesPtr 18 ⋆ VkFilletHeSlots hesPtr 28 ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (VkFilletFaceArrayAt facesPtr vkFilletFbox4Faces ⋆
         VkFilletHeArrayAt hesPtr (vkFilletFbox4Hes.take 28) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 19. Internal helper: `brep_vkfillet_emit_fbox4_blends_topo(hes) -> 1`. -/
@[expose] public def vkFilletEmitFbox4BlendsTopoSpec : Spec [i64] [i64] :=
  fun (hesPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (VkFilletHeSlots (hesPtr + BitVec.ofNat 64 (64 * 28)) 44 ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (VkFilletHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * 28)) (vkFilletFbox4Hes.drop 28) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 20. `brep_vkfillet_produce_filleted_box(box, bufs, cnt) -> {1, 5, 6}`. -/
@[expose] public def vkFilletProduceFilletedBoxSpec : Spec [i64, i64, i64] [i64] :=
  fun (boxPtr, bufsPtr, cntPtr, ()) m Q _ =>
    ∃ (b : VkFilletBoxModel) (vPtr sPtr fPtr hPtr : BitVec 64)
      (vCap sCap fCap hCap : Nat) (R : Mem 64 → Prop),
      vCap < 2 ^ 57 ∧ sCap < 2 ^ 55 ∧ fCap < 2 ^ 57 ∧ hCap < 2 ^ 56 ∧
      (VkFilletVertSlots vPtr vCap ⋆ VkFilletSurfSlots sPtr sCap ⋆
       VkFilletFaceSlots fPtr fCap ⋆ VkFilletHeSlots hPtr hCap ⋆
       VkFilletCountsSlot cntPtr ⋆ R) m ∧
      (∀ mR, R mR →
        VkFilletBoxRoAt boxPtr b mR ∧
        VkFilletShellBufsRoAt bufsPtr vPtr sPtr fPtr hPtr vCap sCap fCap hCap mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        let ok1 := b.Valid ∧ b.mode = vkFilletModeFillet1 ∧
          10 ≤ vCap ∧ 7 ≤ sCap ∧ 7 ≤ fCap ∧ 30 ≤ hCap
        let ok4 := b.Valid ∧ b.mode = vkFilletModeFillet4Top ∧
          20 ≤ vCap ∧ 18 ≤ sCap ∧ 18 ≤ fCap ∧ 72 ≤ hCap
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ ok1 ∨ ok4) →
        (rc = 1#64 → b.mode = vkFilletModeFillet1 →
          (VkFilletVertArrayAt vPtr (vkFilletFbox1Verts b) ⋆
           VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 10)) (vCap - 10) ⋆
           VkFilletSurfArrayAt sPtr (vkFilletFbox1Surfs b) ⋆
           VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 7)) (sCap - 7) ⋆
           VkFilletFaceArrayAt fPtr vkFilletFbox1Faces ⋆
           VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 7)) (fCap - 7) ⋆
           VkFilletHeArrayAt hPtr vkFilletFbox1Hes ⋆
           VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 30)) (hCap - 30) ⋆
           VkFilletCountsAt cntPtr vkFilletFbox1Counts ⋆ R) m') →
        (rc = 1#64 → b.mode = vkFilletModeFillet4Top →
          (VkFilletVertArrayAt vPtr (vkFilletFbox4Verts b) ⋆
           VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 20)) (vCap - 20) ⋆
           VkFilletSurfArrayAt sPtr (vkFilletFbox4Surfs b) ⋆
           VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 18)) (sCap - 18) ⋆
           VkFilletFaceArrayAt fPtr vkFilletFbox4Faces ⋆
           VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 18)) (fCap - 18) ⋆
           VkFilletHeArrayAt hPtr vkFilletFbox4Hes ⋆
           VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 72)) (hCap - 72) ⋆
           VkFilletCountsAt cntPtr vkFilletFbox4Counts ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- Canonical `List SpecEntry` for all `24` functions in `BRep/Src/VKernelFillet.lean`. -/
@[expose] public def vkFilletSpecs : List SpecEntry :=
  [ ⟨"brep_vkfillet_check_plane",               [i64], [i64], vkFilletCheckPlaneSpec, false⟩
  , ⟨"brep_vkfillet_check_box",                 [i64], [i64], vkFilletCheckBoxSpec, false⟩
  , ⟨"brep_vkfillet_plane_plane_cyl",           [i64, i64, i64, i64, i64], [i64],
      vkFilletPlanePlaneCylSpec, false⟩
  , ⟨"brep_vkfillet_plane_cyl_torus",           [i64, i64], [i64],
      vkFilletPlaneCylTorusSpec, false⟩
  , ⟨"brep_vkfillet_3plane_sphere",             [i64, i64, i64, i64, i64, i64], [i64],
      vkFillet3PlaneSphereSpec, false⟩
  , ⟨"brep_vkfillet_check_cyl_g1_cert",         [i64, i64, i64], [i64],
      vkFilletCheckCylG1CertSpec, false⟩
  , ⟨"brep_vkfillet_check_torus_g1_cert",       [i64, i64], [i64],
      vkFilletCheckTorusG1CertSpec, false⟩
  , ⟨"brep_vkfillet_check_sphere_g1_cert",      [i64, i64, i64, i64], [i64],
      vkFilletCheckSphereG1CertSpec, false⟩
  , ⟨"brep_vkfillet_eval_rounded_box_sdf_sign", [i64, i64, i64, i64], [i64],
      vkFilletEvalRoundedBoxSdfSignSpec, false⟩
  , ⟨"brep_vkfillet_check_shell_watertight",    [i64, i64], [i64],
      vkFilletCheckShellWatertightSpec, false⟩
  , ⟨"brep_vkfillet_write_he",                  [i64, i64, i64, i64, i64, i64], [i64],
      vkFilletWriteHeSpec, false⟩
  , ⟨"brep_vkfillet_write_plane",               [i64, i64, i64, i64, i64, i64], [i64],
      vkFilletWritePlaneSpec, false⟩
  , ⟨"brep_vkfillet_emit_rbox_verts",           [i64, i64], [i64],
      vkFilletEmitRboxVertsSpec, false⟩
  , ⟨"brep_vkfillet_emit_rbox_surfs",           [i64, i64], [i64],
      vkFilletEmitRboxSurfsSpec, false⟩
  , ⟨"brep_vkfillet_emit_rbox_planes_topo",     [i64, i64], [i64],
      vkFilletEmitRboxPlanesTopoSpec, false⟩
  , ⟨"brep_vkfillet_emit_rbox_blends_topo",     [i64], [i64],
      vkFilletEmitRboxBlendsTopoSpec, false⟩
  , ⟨"brep_vkfillet_produce_rounded_box",       [i64, i64, i64], [i64],
      vkFilletProduceRoundedBoxSpec, false⟩
  , ⟨"brep_vkfillet_emit_fbox1_geom",           [i64, i64, i64], [i64],
      vkFilletEmitFbox1GeomSpec, false⟩
  , ⟨"brep_vkfillet_emit_fbox1_topo",           [i64, i64], [i64],
      vkFilletEmitFbox1TopoSpec, false⟩
  , ⟨"brep_vkfillet_emit_fbox4_verts",          [i64, i64], [i64],
      vkFilletEmitFbox4VertsSpec, false⟩
  , ⟨"brep_vkfillet_emit_fbox4_surfs",          [i64, i64], [i64],
      vkFilletEmitFbox4SurfsSpec, false⟩
  , ⟨"brep_vkfillet_emit_fbox4_planes_topo",    [i64, i64], [i64],
      vkFilletEmitFbox4PlanesTopoSpec, false⟩
  , ⟨"brep_vkfillet_emit_fbox4_blends_topo",    [i64], [i64],
      vkFilletEmitFbox4BlendsTopoSpec, false⟩
  , ⟨"brep_vkfillet_produce_filleted_box",      [i64, i64, i64], [i64],
      vkFilletProduceFilletedBoxSpec, false⟩
  ]

/-! ## 3. Track B V2 Heap Predicates & `Spec.XFree` Contracts (`7` Functions) -/

/-- Read-only layout of 80-byte `BrepVkFilletFrame` at `p`. -/
@[expose] public def VkFilletFrameRoAt (p : BitVec 64) (fr : VkFilletFrameModel)
    (m : Mem 64) : Prop :=
  fr.frameScale < 2 ^ 64 ∧
  vkFilletInI64Range fr.ux ∧ vkFilletInI64Range fr.uy ∧ vkFilletInI64Range fr.uz ∧
  vkFilletInI64Range fr.vx ∧ vkFilletInI64Range fr.vy ∧ vkFilletInI64Range fr.vz ∧
  vkFilletInI64Range fr.wx ∧ vkFilletInI64Range fr.wy ∧ vkFilletInI64Range fr.wz ∧
  loadVal m i64 p = some (BitVec.ofNat 64 fr.frameScale) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 fr.ux) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 fr.uy) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 fr.uz) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 fr.vx) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 fr.vy) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 fr.vz) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 fr.wx) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 fr.wy) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 fr.wz)

/-- Read-only layout of 128-byte `BrepVkFilletDihedralChamferIn` at `p`. -/
@[expose] public def VkFilletDihedralChamferInRoAt (p : BitVec 64)
    (inp : VkFilletDihedralChamferInModel) (m : Mem 64) : Prop :=
  vkFilletInI64Range inp.p0x ∧ vkFilletInI64Range inp.p0y ∧ vkFilletInI64Range inp.p0z ∧
  vkFilletInI64Range inp.n1x ∧ vkFilletInI64Range inp.n1y ∧ vkFilletInI64Range inp.n1z ∧
  vkFilletInI64Range inp.s1 ∧ vkFilletInI64Range inp.n2x ∧ vkFilletInI64Range inp.n2y ∧
  vkFilletInI64Range inp.n2z ∧ vkFilletInI64Range inp.s2 ∧ vkFilletInI64Range inp.normQ ∧
  vkFilletInI64Range inp.d1Num ∧ vkFilletInI64Range inp.d2Num ∧
  vkFilletInI64Range inp.den ∧ vkFilletInI64Range inp.convex ∧
  loadVal m i64 p = some (BitVec.ofInt 64 inp.p0x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 inp.p0y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 inp.p0z) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 inp.n1x) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 inp.n1y) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 inp.n1z) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 inp.s1) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 inp.n2x) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 inp.n2y) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 inp.n2z) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 inp.s2) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 inp.normQ) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 inp.d1Num) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 inp.d2Num) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 inp.den) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 inp.convex)

/-- Owned 192-byte `BrepVkFilletDihedralChamferOut` at `p`. -/
@[expose] public def VkFilletDihedralChamferOutAt (p : BitVec 64)
    (o : VkFilletDihedralChamferOutModel) : Mem 64 → Prop :=
  fun m =>
    o.surfKind < 2 ^ 64 ∧ vkFilletInI64Range o.orient ∧ vkFilletInI64Range o.ax ∧
    vkFilletInI64Range o.ay ∧ vkFilletInI64Range o.az ∧ vkFilletInI64Range o.crossSq ∧
    vkFilletInI64Range o.nbx ∧ vkFilletInI64Range o.nby ∧ vkFilletInI64Range o.nbz ∧
    vkFilletInI64Range o.dBevelNum ∧ vkFilletInI64Range o.dBevelDen ∧
    vkFilletInI64Range o.clearanceNum ∧ vkFilletInI64Range o.q1x ∧ vkFilletInI64Range o.q1y ∧
    vkFilletInI64Range o.q1z ∧ vkFilletInI64Range o.q2x ∧ vkFilletInI64Range o.q2y ∧
    vkFilletInI64Range o.q2z ∧ vkFilletInI64Range o.qDen ∧ vkFilletInI64Range o.cpx ∧
    vkFilletInI64Range o.cpy ∧ vkFilletInI64Range o.cpz ∧ vkFilletInI64Range o.cpDen ∧
    o.certOk < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 o.surfKind, BitVec.ofInt 64 o.orient, BitVec.ofInt 64 o.ax
      , BitVec.ofInt 64 o.ay, BitVec.ofInt 64 o.az, BitVec.ofInt 64 o.crossSq
      , BitVec.ofInt 64 o.nbx, BitVec.ofInt 64 o.nby, BitVec.ofInt 64 o.nbz
      , BitVec.ofInt 64 o.dBevelNum, BitVec.ofInt 64 o.dBevelDen, BitVec.ofInt 64 o.clearanceNum
      , BitVec.ofInt 64 o.q1x, BitVec.ofInt 64 o.q1y, BitVec.ofInt 64 o.q1z
      , BitVec.ofInt 64 o.q2x, BitVec.ofInt 64 o.q2y, BitVec.ofInt 64 o.q2z
      , BitVec.ofInt 64 o.qDen, BitVec.ofInt 64 o.cpx, BitVec.ofInt 64 o.cpy
      , BitVec.ofInt 64 o.cpz, BitVec.ofInt 64 o.cpDen, BitVec.ofNat 64 o.certOk ] m

/-- Writable uninitialized 192-byte `BrepVkFilletDihedralChamferOut` slot at `p`. -/
@[expose] public def VkFilletDihedralChamferOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 24 ∧ array64 p ws m

/-- Read-only layout of 112-byte `BrepVkFilletCountersinkIn` at `p`. -/
@[expose] public def VkFilletCountersinkInRoAt (p : BitVec 64)
    (inp : VkFilletCountersinkInModel) (m : Mem 64) : Prop :=
  vkFilletInI64Range inp.ccx ∧ vkFilletInI64Range inp.ccy ∧ vkFilletInI64Range inp.ccz ∧
  vkFilletInI64Range inp.rCyl ∧ vkFilletInI64Range inp.cylOut ∧
  vkFilletInI64Range inp.cpx ∧ vkFilletInI64Range inp.cpy ∧ vkFilletInI64Range inp.cpz ∧
  vkFilletInI64Range inp.wpx ∧ vkFilletInI64Range inp.wpy ∧ vkFilletInI64Range inp.wpz ∧
  vkFilletInI64Range inp.dAx ∧ vkFilletInI64Range inp.dRad ∧ inp.surfId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 inp.ccx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 inp.ccy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 inp.ccz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 inp.rCyl) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 inp.cylOut) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 inp.cpx) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 inp.cpy) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 inp.cpz) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 inp.wpx) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 inp.wpy) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 inp.wpz) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 inp.dAx) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 inp.dRad) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 inp.surfId)

/-- Owned 240-byte `BrepVkFilletCountersinkOut` at `p`. -/
@[expose] public def VkFilletCountersinkOutAt (p : BitVec 64)
    (o : VkFilletCountersinkOutModel) : Mem 64 → Prop :=
  fun m =>
    o.surfKind < 2 ^ 64 ∧ o.surfId < 2 ^ 64 ∧ o.frameScale < 2 ^ 64 ∧
    vkFilletInI64Range o.ux ∧ vkFilletInI64Range o.uy ∧ vkFilletInI64Range o.uz ∧
    vkFilletInI64Range o.vx ∧ vkFilletInI64Range o.vy ∧ vkFilletInI64Range o.vz ∧
    vkFilletInI64Range o.wx ∧ vkFilletInI64Range o.wy ∧ vkFilletInI64Range o.wz ∧
    vkFilletInI64Range o.r1 ∧ vkFilletInI64Range o.r2 ∧
    vkFilletInI64Range o.apexXNum ∧ vkFilletInI64Range o.apexYNum ∧
    vkFilletInI64Range o.apexZNum ∧ vkFilletInI64Range o.apexDen ∧
    vkFilletInI64Range o.o0XNum ∧ vkFilletInI64Range o.o0YNum ∧
    vkFilletInI64Range o.o0ZNum ∧ vkFilletInI64Range o.o0Den ∧
    vkFilletInI64Range o.rPlane ∧ vkFilletInI64Range o.rCyl ∧
    vkFilletInI64Range o.zLoNum ∧ vkFilletInI64Range o.zHiNum ∧
    vkFilletInI64Range o.zDen ∧ vkFilletInI64Range o.planeSgn ∧
    vkFilletInI64Range o.cylOut ∧ o.certOk < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 o.surfKind, BitVec.ofNat 64 o.surfId, BitVec.ofNat 64 o.frameScale
      , BitVec.ofInt 64 o.ux, BitVec.ofInt 64 o.uy, BitVec.ofInt 64 o.uz
      , BitVec.ofInt 64 o.vx, BitVec.ofInt 64 o.vy, BitVec.ofInt 64 o.vz
      , BitVec.ofInt 64 o.wx, BitVec.ofInt 64 o.wy, BitVec.ofInt 64 o.wz
      , BitVec.ofInt 64 o.r1, BitVec.ofInt 64 o.r2
      , BitVec.ofInt 64 o.apexXNum, BitVec.ofInt 64 o.apexYNum
      , BitVec.ofInt 64 o.apexZNum, BitVec.ofInt 64 o.apexDen
      , BitVec.ofInt 64 o.o0XNum, BitVec.ofInt 64 o.o0YNum
      , BitVec.ofInt 64 o.o0ZNum, BitVec.ofInt 64 o.o0Den
      , BitVec.ofInt 64 o.rPlane, BitVec.ofInt 64 o.rCyl
      , BitVec.ofInt 64 o.zLoNum, BitVec.ofInt 64 o.zHiNum
      , BitVec.ofInt 64 o.zDen, BitVec.ofInt 64 o.planeSgn
      , BitVec.ofInt 64 o.cylOut, BitVec.ofNat 64 o.certOk ] m

/-- Writable uninitialized 240-byte `BrepVkFilletCountersinkOut` slot at `p`. -/
@[expose] public def VkFilletCountersinkOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 30 ∧ array64 p ws m

/-- Read-only layout of 112-byte `BrepVkFilletDihedralCylIn` at `p`. -/
@[expose] public def VkFilletDihedralCylInRoAt (p : BitVec 64)
    (inp : VkFilletDihedralCylInModel) (m : Mem 64) : Prop :=
  vkFilletInI64Range inp.p0x ∧ vkFilletInI64Range inp.p0y ∧ vkFilletInI64Range inp.p0z ∧
  vkFilletInI64Range inp.n1x ∧ vkFilletInI64Range inp.n1y ∧ vkFilletInI64Range inp.n1z ∧
  vkFilletInI64Range inp.s1 ∧ vkFilletInI64Range inp.n2x ∧ vkFilletInI64Range inp.n2y ∧
  vkFilletInI64Range inp.n2z ∧ vkFilletInI64Range inp.s2 ∧ vkFilletInI64Range inp.normQ ∧
  vkFilletInI64Range inp.radius ∧ vkFilletInI64Range inp.convex ∧
  loadVal m i64 p = some (BitVec.ofInt 64 inp.p0x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 inp.p0y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 inp.p0z) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 inp.n1x) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 inp.n1y) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 inp.n1z) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 inp.s1) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 inp.n2x) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 inp.n2y) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 inp.n2z) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 inp.s2) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 inp.normQ) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 inp.radius) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 inp.convex)

/-- Owned 192-byte `BrepVkFilletDihedralCylOut` at `p`. -/
@[expose] public def VkFilletDihedralCylOutAt (p : BitVec 64)
    (o : VkFilletDihedralCylOutModel) : Mem 64 → Prop :=
  fun m =>
    o.surfKind < 2 ^ 64 ∧ vkFilletInI64Range o.orient ∧ vkFilletInI64Range o.radius ∧
    vkFilletInI64Range o.normQ ∧ vkFilletInI64Range o.rSq ∧ vkFilletInI64Range o.denom ∧
    vkFilletInI64Range o.c0x ∧ vkFilletInI64Range o.c0y ∧ vkFilletInI64Range o.c0z ∧
    vkFilletInI64Range o.ax ∧ vkFilletInI64Range o.ay ∧ vkFilletInI64Range o.az ∧
    vkFilletInI64Range o.l1x ∧ vkFilletInI64Range o.l1y ∧ vkFilletInI64Range o.l1z ∧
    vkFilletInI64Range o.l1Denom ∧ vkFilletInI64Range o.l2x ∧ vkFilletInI64Range o.l2y ∧
    vkFilletInI64Range o.l2z ∧ vkFilletInI64Range o.l2Denom ∧
    vkFilletInI64Range o.g1Dot1 ∧ vkFilletInI64Range o.g1Dot2 ∧
    o.certOk < 2 ^ 64 ∧ o.pad0 < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 o.surfKind, BitVec.ofInt 64 o.orient, BitVec.ofInt 64 o.radius
      , BitVec.ofInt 64 o.normQ, BitVec.ofInt 64 o.rSq, BitVec.ofInt 64 o.denom
      , BitVec.ofInt 64 o.c0x, BitVec.ofInt 64 o.c0y, BitVec.ofInt 64 o.c0z
      , BitVec.ofInt 64 o.ax, BitVec.ofInt 64 o.ay, BitVec.ofInt 64 o.az
      , BitVec.ofInt 64 o.l1x, BitVec.ofInt 64 o.l1y, BitVec.ofInt 64 o.l1z
      , BitVec.ofInt 64 o.l1Denom, BitVec.ofInt 64 o.l2x, BitVec.ofInt 64 o.l2y
      , BitVec.ofInt 64 o.l2z, BitVec.ofInt 64 o.l2Denom
      , BitVec.ofInt 64 o.g1Dot1, BitVec.ofInt 64 o.g1Dot2
      , BitVec.ofNat 64 o.certOk, BitVec.ofNat 64 o.pad0 ] m

/-- Writable uninitialized 192-byte `BrepVkFilletDihedralCylOut` slot at `p`. -/
@[expose] public def VkFilletDihedralCylOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 24 ∧ array64 p ws m

/-- Read-only layout of 112-byte `BrepVkFilletPlaneCylTorusIn` at `p`. -/
@[expose] public def VkFilletPlaneCylTorusInRoAt (p : BitVec 64)
    (inp : VkFilletPlaneCylTorusInModel) (m : Mem 64) : Prop :=
  vkFilletInI64Range inp.ccx ∧ vkFilletInI64Range inp.ccy ∧ vkFilletInI64Range inp.ccz ∧
  vkFilletInI64Range inp.rCyl ∧ vkFilletInI64Range inp.cylOut ∧
  vkFilletInI64Range inp.cpx ∧ vkFilletInI64Range inp.cpy ∧ vkFilletInI64Range inp.cpz ∧
  vkFilletInI64Range inp.wpx ∧ vkFilletInI64Range inp.wpy ∧ vkFilletInI64Range inp.wpz ∧
  vkFilletInI64Range inp.radius ∧ vkFilletInI64Range inp.convex ∧
  loadVal m i64 p = some (BitVec.ofInt 64 inp.ccx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 inp.ccy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 inp.ccz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 inp.rCyl) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 inp.cylOut) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 inp.cpx) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 inp.cpy) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 inp.cpz) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 inp.wpx) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 inp.wpy) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 inp.wpz) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 inp.radius) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 inp.convex)

/-- Owned 224-byte `BrepVkFilletPlaneCylTorusOut` at `p`. -/
@[expose] public def VkFilletPlaneCylTorusOutAt (p : BitVec 64)
    (o : VkFilletPlaneCylTorusOutModel) : Mem 64 → Prop :=
  fun m =>
    o.surfKind < 2 ^ 64 ∧ vkFilletInI64Range o.orient ∧ o.frameScale < 2 ^ 64 ∧
    vkFilletInI64Range o.ux ∧ vkFilletInI64Range o.uy ∧ vkFilletInI64Range o.uz ∧
    vkFilletInI64Range o.vx ∧ vkFilletInI64Range o.vy ∧ vkFilletInI64Range o.vz ∧
    vkFilletInI64Range o.wx ∧ vkFilletInI64Range o.wy ∧ vkFilletInI64Range o.wz ∧
    vkFilletInI64Range o.ctorXNum ∧ vkFilletInI64Range o.ctorYNum ∧
    vkFilletInI64Range o.ctorZNum ∧ vkFilletInI64Range o.ctorDen ∧
    vkFilletInI64Range o.o0XNum ∧ vkFilletInI64Range o.o0YNum ∧
    vkFilletInI64Range o.o0ZNum ∧ vkFilletInI64Range o.rMaj ∧
    vkFilletInI64Range o.rMin ∧ vkFilletInI64Range o.rCyl ∧
    vkFilletInI64Range o.axialOff ∧ vkFilletInI64Range o.planeSgn ∧
    vkFilletInI64Range o.cylOut ∧ o.nonSpindle < 2 ^ 64 ∧
    o.certOk < 2 ^ 64 ∧ o.pad0 < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 o.surfKind, BitVec.ofInt 64 o.orient, BitVec.ofNat 64 o.frameScale
      , BitVec.ofInt 64 o.ux, BitVec.ofInt 64 o.uy, BitVec.ofInt 64 o.uz
      , BitVec.ofInt 64 o.vx, BitVec.ofInt 64 o.vy, BitVec.ofInt 64 o.vz
      , BitVec.ofInt 64 o.wx, BitVec.ofInt 64 o.wy, BitVec.ofInt 64 o.wz
      , BitVec.ofInt 64 o.ctorXNum, BitVec.ofInt 64 o.ctorYNum
      , BitVec.ofInt 64 o.ctorZNum, BitVec.ofInt 64 o.ctorDen
      , BitVec.ofInt 64 o.o0XNum, BitVec.ofInt 64 o.o0YNum, BitVec.ofInt 64 o.o0ZNum
      , BitVec.ofInt 64 o.rMaj, BitVec.ofInt 64 o.rMin, BitVec.ofInt 64 o.rCyl
      , BitVec.ofInt 64 o.axialOff, BitVec.ofInt 64 o.planeSgn, BitVec.ofInt 64 o.cylOut
      , BitVec.ofNat 64 o.nonSpindle, BitVec.ofNat 64 o.certOk, BitVec.ofNat 64 o.pad0 ] m

/-- Writable uninitialized 224-byte `BrepVkFilletPlaneCylTorusOut` slot at `p`. -/
@[expose] public def VkFilletPlaneCylTorusOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 28 ∧ array64 p ws m

/-- Read-only layout of 144-byte `BrepVkFilletCornerSphereIn` at `p`. -/
@[expose] public def VkFilletCornerSphereInRoAt (p : BitVec 64)
    (inp : VkFilletCornerSphereInModel) (m : Mem 64) : Prop :=
  vkFilletInI64Range inp.p0x ∧ vkFilletInI64Range inp.p0y ∧ vkFilletInI64Range inp.p0z ∧
  vkFilletInI64Range inp.n1x ∧ vkFilletInI64Range inp.n1y ∧ vkFilletInI64Range inp.n1z ∧
  vkFilletInI64Range inp.s1 ∧ vkFilletInI64Range inp.n2x ∧ vkFilletInI64Range inp.n2y ∧
  vkFilletInI64Range inp.n2z ∧ vkFilletInI64Range inp.s2 ∧ vkFilletInI64Range inp.n3x ∧
  vkFilletInI64Range inp.n3y ∧ vkFilletInI64Range inp.n3z ∧ vkFilletInI64Range inp.s3 ∧
  vkFilletInI64Range inp.normQ ∧ vkFilletInI64Range inp.radius ∧
  vkFilletInI64Range inp.convex ∧
  loadVal m i64 p = some (BitVec.ofInt 64 inp.p0x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 inp.p0y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 inp.p0z) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 inp.n1x) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 inp.n1y) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 inp.n1z) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 inp.s1) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 inp.n2x) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 inp.n2y) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 inp.n2z) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 inp.s2) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 inp.n3x) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 inp.n3y) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 inp.n3z) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 inp.s3) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 inp.normQ) ∧
  loadVal m i64 (p + 128#64) = some (BitVec.ofInt 64 inp.radius) ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofInt 64 inp.convex)

/-- Owned 192-byte `BrepVkFilletCornerSphereOut` at `p`. -/
@[expose] public def VkFilletCornerSphereOutAt (p : BitVec 64)
    (o : VkFilletCornerSphereOutModel) : Mem 64 → Prop :=
  fun m =>
    o.surfKind < 2 ^ 64 ∧ vkFilletInI64Range o.orient ∧ vkFilletInI64Range o.radius ∧
    vkFilletInI64Range o.normQ ∧ vkFilletInI64Range o.rSq ∧ vkFilletInI64Range o.denom ∧
    vkFilletInI64Range o.cx ∧ vkFilletInI64Range o.cy ∧ vkFilletInI64Range o.cz ∧
    vkFilletInI64Range o.p1x ∧ vkFilletInI64Range o.p1y ∧ vkFilletInI64Range o.p1z ∧
    vkFilletInI64Range o.p1Denom ∧ vkFilletInI64Range o.p2x ∧ vkFilletInI64Range o.p2y ∧
    vkFilletInI64Range o.p2z ∧ vkFilletInI64Range o.p2Denom ∧ vkFilletInI64Range o.p3x ∧
    vkFilletInI64Range o.p3y ∧ vkFilletInI64Range o.p3z ∧ vkFilletInI64Range o.p3Denom ∧
    vkFilletInI64Range o.detRaw ∧ o.certOk < 2 ^ 64 ∧ o.pad0 < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 o.surfKind, BitVec.ofInt 64 o.orient, BitVec.ofInt 64 o.radius
      , BitVec.ofInt 64 o.normQ, BitVec.ofInt 64 o.rSq, BitVec.ofInt 64 o.denom
      , BitVec.ofInt 64 o.cx, BitVec.ofInt 64 o.cy, BitVec.ofInt 64 o.cz
      , BitVec.ofInt 64 o.p1x, BitVec.ofInt 64 o.p1y, BitVec.ofInt 64 o.p1z
      , BitVec.ofInt 64 o.p1Denom, BitVec.ofInt 64 o.p2x, BitVec.ofInt 64 o.p2y
      , BitVec.ofInt 64 o.p2z, BitVec.ofInt 64 o.p2Denom, BitVec.ofInt 64 o.p3x
      , BitVec.ofInt 64 o.p3y, BitVec.ofInt 64 o.p3z, BitVec.ofInt 64 o.p3Denom
      , BitVec.ofInt 64 o.detRaw, BitVec.ofNat 64 o.certOk, BitVec.ofNat 64 o.pad0 ] m

/-- Writable uninitialized 192-byte `BrepVkFilletCornerSphereOut` slot at `p`. -/
@[expose] public def VkFilletCornerSphereOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 24 ∧ array64 p ws m

/-- 21. V2 internal helper: `brep_vkfillet_check_qnorm(nx, ny, nz, s, q) -> {1, 6}`. -/
@[expose] public def vkFilletCheckQNormSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (nxBv, nyBv, nzBv, sBv, qBv, ()) m Q _ =>
    ∀ (rc : BitVec 64),
      (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ VkFilletQNormValid nxBv.toInt nyBv.toInt nzBv.toInt sBv.toInt qBv.toInt) →
      Q (rc, ()) m

/-- 22. V2 internal helper: `brep_vkfillet_check_frame(fr) -> {1, 6}`. -/
@[expose] public def vkFilletCheckFrameSpec : Spec [i64] [i64] :=
  fun (frPtr, ()) m Q _ =>
    ∃ (fr : VkFilletFrameModel),
      VkFilletFrameRoAt frPtr fr m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ fr.Valid) →
        Q (rc, ()) m

/-- 23. [V2 EXPORT 13] `brep_vkfillet_chamfer_dihedral_plane(inp, out) -> {1, 3}`. -/
@[expose] public def vkFilletChamferDihedralPlaneSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, outPtr, ()) m Q _ =>
    ∃ (inp : VkFilletDihedralChamferInModel) (R : Mem 64 → Prop),
      (VkFilletDihedralChamferOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkFilletDihedralChamferInRoAt inPtr inp mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        (rc = 1#64 ↔ VkFilletDihedralChamferInValid inp) →
        (rc = 1#64 →
          (VkFilletDihedralChamferOutAt outPtr (vkFilletComputeDihedralChamfer inp) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 24. [V2 EXPORT 14] `brep_vkfillet_chamfer_cyl_countersink(fr, inp, out) -> {1, 3}`. -/
@[expose] public def vkFilletChamferCylCountersinkSpec : Spec [i64, i64, i64] [i64] :=
  fun (frPtr, inPtr, outPtr, ()) m Q _ =>
    ∃ (fr : VkFilletFrameModel) (inp : VkFilletCountersinkInModel) (R : Mem 64 → Prop),
      (VkFilletCountersinkOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR →
        VkFilletFrameRoAt frPtr fr mR ∧ VkFilletCountersinkInRoAt inPtr inp mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        (rc = 1#64 ↔ VkFilletCountersinkValid fr inp) →
        (rc = 1#64 →
          (VkFilletCountersinkOutAt outPtr (vkFilletComputeCountersink fr inp) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 25. [V2 EXPORT 15] `brep_vkfillet_blend_dihedral_cyl(inp, out) -> {1, 3}`. -/
@[expose] public def vkFilletBlendDihedralCylSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, outPtr, ()) m Q _ =>
    ∃ (inp : VkFilletDihedralCylInModel) (R : Mem 64 → Prop),
      (VkFilletDihedralCylOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkFilletDihedralCylInRoAt inPtr inp mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        (rc = 1#64 ↔ VkFilletDihedralCylInValid inp) →
        (rc = 1#64 →
          (VkFilletDihedralCylOutAt outPtr (vkFilletComputeDihedralCyl inp) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 26. [V2 EXPORT 16] `brep_vkfillet_blend_plane_cyl_torus(fr, inp, out) -> {1, 3}`. -/
@[expose] public def vkFilletBlendPlaneCylTorusSpec : Spec [i64, i64, i64] [i64] :=
  fun (frPtr, inPtr, outPtr, ()) m Q _ =>
    ∃ (fr : VkFilletFrameModel) (inp : VkFilletPlaneCylTorusInModel) (R : Mem 64 → Prop),
      (VkFilletPlaneCylTorusOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR →
        VkFilletFrameRoAt frPtr fr mR ∧ VkFilletPlaneCylTorusInRoAt inPtr inp mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        (rc = 1#64 ↔ VkFilletPlaneCylTorusValid fr inp) →
        (rc = 1#64 →
          (VkFilletPlaneCylTorusOutAt outPtr (vkFilletComputePlaneCylTorusV2 fr inp) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 27. [V2 EXPORT 17] `brep_vkfillet_blend_corner_sphere_general(inp, out) -> {1, 3}`. -/
@[expose] public def vkFilletBlendCornerSphereGeneralSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, outPtr, ()) m Q _ =>
    ∃ (inp : VkFilletCornerSphereInModel) (R : Mem 64 → Prop),
      (VkFilletCornerSphereOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkFilletCornerSphereInRoAt inPtr inp mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) →
        (rc = 1#64 ↔ VkFilletCornerSphereInValid inp) →
        (rc = 1#64 →
          (VkFilletCornerSphereOutAt outPtr (vkFilletComputeCornerSphereGeneral inp) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- Canonical `List SpecEntry` for all `31` functions in `BRep/Src/VKernelFillet.lean`. -/
@[expose] public def vkFilletAllSpecs : List SpecEntry :=
  vkFilletSpecs ++
  [ ⟨"brep_vkfillet_check_qnorm",                [i64, i64, i64, i64, i64], [i64],
      vkFilletCheckQNormSpec, false⟩
  , ⟨"brep_vkfillet_check_frame",                [i64], [i64],
      vkFilletCheckFrameSpec, false⟩
  , ⟨"brep_vkfillet_chamfer_dihedral_plane",     [i64, i64], [i64],
      vkFilletChamferDihedralPlaneSpec, false⟩
  , ⟨"brep_vkfillet_chamfer_cyl_countersink",    [i64, i64, i64], [i64],
      vkFilletChamferCylCountersinkSpec, false⟩
  , ⟨"brep_vkfillet_blend_dihedral_cyl",         [i64, i64], [i64],
      vkFilletBlendDihedralCylSpec, false⟩
  , ⟨"brep_vkfillet_blend_plane_cyl_torus",      [i64, i64, i64], [i64],
      vkFilletBlendPlaneCylTorusSpec, false⟩
  , ⟨"brep_vkfillet_blend_corner_sphere_general", [i64, i64], [i64],
      vkFilletBlendCornerSphereGeneralSpec, false⟩
  ]

end LeanQbe.T.Examples.BRep.Spec
