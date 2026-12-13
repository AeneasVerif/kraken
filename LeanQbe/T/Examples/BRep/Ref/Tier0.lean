/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3

/-!
# Pure Mathematical Models for Tier -1 / Tier 0 Non-Bignum Filters (`BRep/Ref/Tier0.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems, `0` C0/Spec/Proof imports) for:
* IEEE-754 `binary64` finite bit decoding (`f64BitsIsFinite`, `f64BitsToRat`) and monotonic `u64`
  order-key bijection (`f64BitsToKey`, `keyToF64Bits`, `keyIsFinite`) — pure GPR on Amd64 & Arm64!
* Fixed-width pure-GPR 60-bit shared-exponent balls (`Fb64Word`, `Fb64Denotes`) — zero `BiPool`,
  100% dual-arch Amd64 + Arm64!
* Certified 3D outer AABB (`IvBox3Words`), 7-axis 14-DOP (`Dop14Words`), centered-form plane &
  quadric implicit proxies (`SurfProxyRef`), and exact 2D/3D integer orientation determinants
  (`orient2dInt`, `orient3dInt`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. IEEE-754 `binary64` Bit Decoding & Monotonic `u64` Order-Key Bijection -/

def f64SignBit (u : BitVec 64) : Bool :=
  (u >>> 63) != 0#64

def f64ExpBits (u : BitVec 64) : Nat :=
  ((u >>> 52) &&& 0x7FF#64).toNat

def f64FracBits (u : BitVec 64) : Nat :=
  (u &&& 0xFFFFFFFFFFFFF#64).toNat

def f64BitsIsFinite (u : BitVec 64) : Bool :=
  decide (f64ExpBits u < 2047)

/-- Exact rational value of any finite IEEE-754 `binary64` bit pattern. -/
def f64BitsToRat (u : BitVec 64) : Rat :=
  let bexp := f64ExpBits u
  let frac := f64FracBits u
  let mag : Rat :=
    if bexp == 0 then
      dyadicVal (Int.ofNat frac) (-1074)
    else
      dyadicVal (Int.ofNat ((1 <<< 52) + frac)) (Int.ofNat bexp - 1075)
  if f64SignBit u then -mag else mag

/-- Monotonic `u64` order-key mapping finite `binary64` values (canonicalizing `-0.0` to `+0.0`). -/
def f64BitsToKey (u : BitVec 64) : BitVec 64 :=
  if (u &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64 then
    0x8000000000000000#64
  else if (u &&& 0x8000000000000000#64) != 0#64 then
    ~~~u
  else
    u ^^^ 0x8000000000000000#64

/-- Inverse of `f64BitsToKey` on canonical order-keys. -/
def keyToF64Bits (k : BitVec 64) : BitVec 64 :=
  if k == 0x8000000000000000#64 then
    0#64
  else if (k &&& 0x8000000000000000#64) != 0#64 then
    k ^^^ 0x8000000000000000#64
  else
    ~~~k

/-- A `u64` order-key represents a canonical finite `binary64` iff its bits decode to `exp < 2047`
and it is not the uncanonical `-0.0` key `0x7FFFFFFFFFFFFFFF`. -/
def keyIsFinite (k : BitVec 64) : Bool :=
  k != 0x7FFFFFFFFFFFFFFF#64 && f64BitsIsFinite (keyToF64Bits k)

def keyToRat (k : BitVec 64) : Rat :=
  f64BitsToRat (keyToF64Bits k)

/-! ## 2. Pure-GPR Fixed-Width Shared-Exponent Ball (`Fb64`) -/

def fb64IndetRad : BitVec 32 := 0xFFFFFFFF#32
def fb64MaxRad : Nat := 0x3FFFFFFF
def fb64MaxMid : Int := (1 <<< 60) - 1
def fb64MaxExp : Int := 1 <<< 29

/-- Pure 16-byte LP64 payload `{ mid_m : i64; rad_m : u32; exp : i32 }`. -/
structure Fb64Word where
  mid_m : BitVec 64
  rad_m : BitVec 32
  exp   : BitVec 32
  deriving DecidableEq, Repr

def Fb64Word.isIndet (w : Fb64Word) : Bool :=
  w.rad_m == fb64IndetRad

def Fb64Word.Wf (w : Fb64Word) : Prop :=
  w.rad_m = fb64IndetRad ∨
    (Int.ofNat w.mid_m.toInt.natAbs ≤ fb64MaxMid ∧
     w.rad_m.toNat ≤ fb64MaxRad ∧
     Int.ofNat w.exp.toInt.natAbs ≤ fb64MaxExp)

/-- Sound ball enclosure on `CReal`: indeterminate encloses all of `ℝ`; finite encloses
`[(mid_m - rad_m) * 2^exp, (mid_m + rad_m) * 2^exp]`. -/
def Fb64Word.Encloses (w : Fb64Word) (x : CReal) : Prop :=
  w.rad_m = fb64IndetRad ∨
    (CReal.ofRat (dyadicVal (w.mid_m.toInt - Int.ofNat w.rad_m.toNat) w.exp.toInt) ≤ x ∧
     x ≤ CReal.ofRat (dyadicVal (w.mid_m.toInt + Int.ofNat w.rad_m.toNat) w.exp.toInt))

def Fb64Word.midRat (w : Fb64Word) : Rat :=
  dyadicVal w.mid_m.toInt w.exp.toInt

def Fb64Word.radRat (w : Fb64Word) : Rat :=
  dyadicVal (Int.ofNat w.rad_m.toNat) w.exp.toInt

/-! ## 3. Certified 3D Order-Key AABB & 14-DOP Models -/

structure IvBox3Keys where
  xmin_k : BitVec 64
  xmax_k : BitVec 64
  ymin_k : BitVec 64
  ymax_k : BitVec 64
  zmin_k : BitVec 64
  zmax_k : BitVec 64
  deriving DecidableEq, Repr

def IvBox3Keys.Wf (b : IvBox3Keys) : Prop :=
  keyIsFinite b.xmin_k = true ∧ keyIsFinite b.xmax_k = true ∧
  keyIsFinite b.ymin_k = true ∧ keyIsFinite b.ymax_k = true ∧
  keyIsFinite b.zmin_k = true ∧ keyIsFinite b.zmax_k = true ∧
  b.xmin_k ≤ b.xmax_k ∧ b.ymin_k ≤ b.ymax_k ∧ b.zmin_k ≤ b.zmax_k

def IvBox3Keys.toBox3Rat (b : IvBox3Keys) : Box3Rat :=
  { xmin := keyToRat b.xmin_k
    xmax := keyToRat b.xmax_k
    ymin := keyToRat b.ymin_k
    ymax := keyToRat b.ymax_k
    zmin := keyToRat b.zmin_k
    zmax := keyToRat b.zmax_k }

def IvBox3Keys.overlaps (a b : IvBox3Keys) : Bool :=
  decide (a.xmin_k ≤ b.xmax_k ∧ b.xmin_k ≤ a.xmax_k ∧
          a.ymin_k ≤ b.ymax_k ∧ b.ymin_k ≤ a.ymax_k ∧
          a.zmin_k ≤ b.zmax_k ∧ b.zmin_k ≤ a.zmax_k)

def IvBox3Keys.union (a b : IvBox3Keys) : IvBox3Keys :=
  { xmin_k := if a.xmin_k ≤ b.xmin_k then a.xmin_k else b.xmin_k
    xmax_k := if b.xmax_k ≤ a.xmax_k then a.xmax_k else b.xmax_k
    ymin_k := if a.ymin_k ≤ b.ymin_k then a.ymin_k else b.ymin_k
    ymax_k := if b.ymax_k ≤ a.ymax_k then a.ymax_k else b.ymax_k
    zmin_k := if a.zmin_k ≤ b.zmin_k then a.zmin_k else b.zmin_k
    zmax_k := if b.zmax_k ≤ a.zmax_k then a.zmax_k else b.zmax_k }

/-- Fixed 7 integer directions of the 14-DOP (`{-1, 0, +1}` coefficients only). -/
def dop14Dir (i : Nat) : Int × Int × Int :=
  match i with
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)
  | 3 => (1, 1, 1)
  | 4 => (1, 1, -1)
  | 5 => (1, -1, 1)
  | _ => (-1, 1, 1)

def dop14Dot (i : Nat) (p : Pt3) : CReal :=
  let (dx, dy, dz) := dop14Dir i
  CReal.ofRat dx * p.1 + CReal.ofRat dy * p.2.1 + CReal.ofRat dz * p.2.2

def InDop14 (p : Pt3) (lo hi : List (BitVec 64)) : Prop :=
  lo.length = 7 ∧ hi.length = 7 ∧
  ∀ i : Nat, i < 7 →
    CReal.ofRat (keyToRat (lo.getD i 0#64)) ≤ dop14Dot i p ∧
    dop14Dot i p ≤ CReal.ofRat (keyToRat (hi.getD i 0#64))

/-! ## 4. Centered-Form Implicit Surface Filter Model (`Plane` / `Quadric`) -/

/-- Exact real evaluation of a centered plane `a*(x-cx) + b*(y-cy) + c*(z-cz) + d`. -/
def evalCenteredPlane (cx cy cz a b c d : CReal) (p : Pt3) : CReal :=
  a * (p.1 - cx) + b * (p.2.1 - cy) + c * (p.2.2 - cz) + d

/-- Exact real evaluation of a centered quadric
`A*dx^2 + B*dy^2 + C*dz^2 + D*dx*dy + E*dx*dz + F*dy*dz + G*dx + H*dy + I*dz + J`. -/
def evalCenteredQuadric (cx cy cz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : CReal) (p : Pt3) : CReal :=
  let dx := p.1 - cx
  let dy := p.2.1 - cy
  let dz := p.2.2 - cz
  c0 * (dx * dx) + c1 * (dy * dy) + c2 * (dz * dz) +
  c3 * (dx * dy) + c4 * (dx * dz) + c5 * (dy * dz) +
  c6 * dx + c7 * dy + c8 * dz + c9

/-! ## 5. Exact 2D & 3D Integer Orientation Predicates (`orient2dInt`, `orient3dInt`) -/

/-- Exact 2D determinant `(bx - ax)*(cy - ay) - (by - ay)*(cx - ax)`. -/
def orient2dDetInt (ax ay bx by_ cx cy : Int) : Int :=
  (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)

/-- Exact sign in `{-1, 0, +1}`. -/
def intSign (z : Int) : Int :=
  if z > 0 then 1 else if z < 0 then -1 else 0

/-- Exact 3D determinant `det [b - a; c - a; d - a]`. -/
def orient3dDetInt (ax ay az bx by_ bz cx cy cz dx dy dz : Int) : Int :=
  let x1 := bx - ax; let y1 := by_ - ay; let z1 := bz - az
  let x2 := cx - ax; let y2 := cy - ay; let z2 := cz - az
  let x3 := dx - ax; let y3 := dy - ay; let z3 := dz - az
  x1 * (y2 * z3 - z2 * y3) - y1 * (x2 * z3 - z2 * x3) + z1 * (x2 * y3 - y2 * x3)

end

end LeanQbe.T.Examples.BRep.Ref
