/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatInterp
public import LeanQbe.T.Trie
public import LeanQbe.T.Det.FlatInterpDet

/-!
# Theorem B Core Definitions: Relocatable Regions, `GoodPair`, `ValRel`, `MemRel`, and `V_mid`

Foundational semantic layer for Buffer-Address Independence / Relocation Determinism (Theorem B):
- `RegionId`, `CellKind`, `FieldRange` (Ext-2), `StructDesc`, `RegionSpec`, `RelocCfg`:
  configuration of pure-scalar and typed-struct memory regions with 8-byte aligned pointer slots
  (`Trie CellKind`), per-region alignment `2^alignLog2`, and optional scalar field range invariants.
- `ScalInfo`, `PtrBnd`, `RKind`, `RelocSig`: abstract relocation kinds supporting linear pointer
  arithmetic, exact/strided struct intervals (Ext-2 homogeneous pointer arrays), nullable pointers
  and Ext-1 shifted nullable pointers (`optPtr` / `optPtrOff`), Ext-4 slack-bounded pointers and
  `2^k ∣ δ` alignment masking, and canonical wrap guards (`wrapLimit`).
- `Placement`, `ValidPlacement` (tightened `fits` with `2^40` slack and `< 2^61` total size),
  `GoodPair` (`shift_coh₁`, `shift_coh₂`, `null_disj`, and `align_dvd_delta`).
- `GoodPair.exists_mid`: constructive pigeonhole existence of a completely disjoint intermediate
  placement `V_mid` connecting ANY two valid placements via two `GoodPair` hops.
- `ValRel`, `TupValRel`, `MemRel`, `FnRelocOK`, `relocVal`, `relocMem`: symmetric and transitive
  relocation relations over `Kraken.Mem 64` + explicit state relocation into `V_mid`.
-/

set_option autoImplicit false

namespace LeanQbe.T

@[expose] public section

/-! ## 1. Region Configuration, Struct Layouts, and Relocation Kinds -/

@[inline] def decEqOfBeq {α : Type} (beq : α → α → Bool)
    (hself : ∀ a, beq a a = true) (heq : ∀ a b, beq a b = true → a = b)
    (a b : α) : Decidable (a = b) :=
  if h : beq a b then isTrue (heq a b h) else isFalse (fun e => h (e ▸ hself a))

/-- Upper slack budget (`2^40` bytes) for wrap-free bounded pointer arithmetic (Ext-4). -/
def relocSlack : Nat := 2 ^ 40

/-- Maximum total size across all regions (`2^61` bytes) in `ValidPlacement`. -/
def relocMaxTotalSize : Nat := 2 ^ 61

/-- Region identifier (`0 .. cfg.numRegions - 1`). -/
abbrev RegionId := Nat

/-- Optional sound refinement on a scalar value (`v₁ = v₂`). -/
inductive ScalInfo where
  | any
  /-- Unsigned value `v.toNat ∈ [lo, hi]` with `step ∣ (v.toNat - lo)` (`step = 0` ⇒ `v = lo`). -/
  | range (lo hi step : Nat)
  /-- Unsigned `i64` value in `[lo, ρ.size r]`. -/
  | regCap (r : RegionId) (lo : Nat := 0)
  /-- Unsigned `i64` capacity in `[lo, totalRegionSize cfg ρ]` fitting safely in both placements
  (for multi-region entry wrap guards such as `work_cap > ~0 - work_ptr`). -/
  | totalCap (lo : Nat := 0)
  /-- Unsigned `i64` complement `~0 - x` of a `totalCap` value (for `work_base > ~0 - avail`). -/
  | invTotalCap
  /-- Unsigned `i64` capacity in `[lo, totalRegionSize cfg ρ]` fitting safely against region `r`
  in both placements (for wrap guards such as `work_cap > ~0 - work_ptr` without constraining
  other regions' upper address space). -/
  | baseCap (r : RegionId) (lo : Nat := 0)
  /-- Unsigned `i64` complement `~0 - x` of a `baseCap r` value. -/
  | invBaseCap (r : RegionId)
  deriving Inhabited

def ScalInfo.beq (a b : ScalInfo) : Bool :=
  match a with
  | .any => b.ctorIdx == 0
  | .range l1 h1 s1 =>
    if h : b.ctorIdx = 1 then
      ScalInfo.range.elim b h fun l2 h2 s2 => l1 == l2 && h1 == h2 && s1 == s2
    else false
  | .regCap r1 l1 =>
    if h : b.ctorIdx = 2 then
      ScalInfo.regCap.elim b h fun r2 l2 => r1 == r2 && l1 == l2
    else false
  | .totalCap l1 =>
    if h : b.ctorIdx = 3 then ScalInfo.totalCap.elim b h (l1 == ·) else false
  | .invTotalCap => b.ctorIdx == 4
  | .baseCap r1 l1 =>
    if h : b.ctorIdx = 5 then
      ScalInfo.baseCap.elim b h fun r2 l2 => r1 == r2 && l1 == l2
    else false
  | .invBaseCap r1 =>
    if h : b.ctorIdx = 6 then ScalInfo.invBaseCap.elim b h (r1 == ·) else false

theorem ScalInfo.beq_self : (a : ScalInfo) → a.beq a = true
  | .any | .invTotalCap => rfl
  | .range _ _ _ | .regCap _ _ | .totalCap _ | .baseCap _ _ | .invBaseCap _ => by
    dsimp only [ScalInfo.beq]
    simp only [ScalInfo.ctorIdx, ↓reduceDIte, beq_self_eq_true, Bool.and_self]

theorem ScalInfo.eq_of_beq (a b : ScalInfo) (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;>
    first
    | rfl
    | exact False.elim (Bool.false_ne_true h)
    | (dsimp only [ScalInfo.beq] at h
       simp only [ScalInfo.ctorIdx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
       first | rw [h] | rw [h.1, h.2] | rw [h.1.1, h.1.2, h.2])

@[instance_reducible] instance : DecidableEq ScalInfo :=
  decEqOfBeq ScalInfo.beq ScalInfo.beq_self ScalInfo.eq_of_beq

/-- Boundedness level for a pointer into region `r`. -/
inductive PtrBnd where
  /-- Arbitrary pointer arithmetic `v₂ = v₁ + δ r`. -/
  | unbnd
  /-- Bounded offset `lo ≤ off ≤ ρ.size r + slack` (`slack ≤ relocSlack`). -/
  | bnd (lo slack : Nat)
  /-- Strictly inside region: `0 ≤ off < ρ.size r`. -/
  | strictInReg
  deriving Inhabited

def PtrBnd.beq (a b : PtrBnd) : Bool :=
  match a with
  | .unbnd => b.ctorIdx == 0
  | .bnd lo1 sl1 =>
    if h : b.ctorIdx = 1 then
      PtrBnd.bnd.elim b h fun lo2 sl2 => lo1 == lo2 && sl1 == sl2
    else false
  | .strictInReg => b.ctorIdx == 2

theorem PtrBnd.beq_self : (a : PtrBnd) → a.beq a = true
  | .unbnd | .strictInReg => rfl
  | .bnd _ _ => by
    dsimp only [PtrBnd.beq]
    simp only [PtrBnd.ctorIdx, ↓reduceDIte, beq_self_eq_true, Bool.and_self]

theorem PtrBnd.eq_of_beq (a b : PtrBnd) (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;>
    first
    | rfl
    | exact False.elim (Bool.false_ne_true h)
    | (dsimp only [PtrBnd.beq] at h
       simp only [PtrBnd.ctorIdx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
       rw [h.1, h.2])

@[instance_reducible] instance : DecidableEq PtrBnd :=
  decEqOfBeq PtrBnd.beq PtrBnd.beq_self PtrBnd.eq_of_beq

/-- Abstract relocation kind of an SSA value. -/
inductive RKind where
  | scal (info : ScalInfo := .any)
  | ptr (r : RegionId) (bnd : PtrBnd := .unbnd)
  /-- Exact/strided pointer into region `r` with offset in `[lo, hi]`, stride `step`,
  and `off ≤ ρ.size r + relocSlack`. -/
  | hdr (r : RegionId) (lo hi step : Nat)
  /-- Nullable pointer into region `r`: `0` or bounded pointer (`inReg` if `bnd`, else `slack`). -/
  | optPtr (r : RegionId) (bnd : Bool := false)
  /-- Nullable exact-offset header pointer into region `r`: `0` or `base r + off`. -/
  | optHdr (r : RegionId) (off : Nat)
  /-- Ext-1 shifted nullable pointer (`P? r ± S`): `(v₁ = v₂) ∨ (v₂ = v₁ + δ r)`. -/
  | optPtrOff (r : RegionId)
  /-- Canonical wrap-guard limit `BitVec.allOnes 64 - base r`. -/
  | wrapLimit (r : RegionId)
  /-- Non-null 8-byte function pointer with IR signature `(as, bs)` and relocation kinds
  `(argKinds, retKinds)`. -/
  | codePtr (as bs : List Ty) (argKinds retKinds : List RKind)
  /-- Nullable 8-byte function pointer (`0` or valid `codePtr` with signature `(as, bs)`). -/
  | optCodePtr (as bs : List Ty) (argKinds retKinds : List RKind)
  deriving Inhabited

mutual
def RKind.beq (a b : RKind) : Bool :=
  match a with
  | .scal s1 =>
    if h : b.ctorIdx = 0 then RKind.scal.elim b h (s1 == ·) else false
  | .ptr r1 b1 =>
    if h : b.ctorIdx = 1 then
      RKind.ptr.elim b h fun r2 b2 => r1 == r2 && b1 == b2
    else false
  | .hdr r1 lo1 hi1 st1 =>
    if h : b.ctorIdx = 2 then
      RKind.hdr.elim b h fun r2 lo2 hi2 st2 =>
        r1 == r2 && lo1 == lo2 && hi1 == hi2 && st1 == st2
    else false
  | .optPtr r1 b1 =>
    if h : b.ctorIdx = 3 then
      RKind.optPtr.elim b h fun r2 b2 => r1 == r2 && b1 == b2
    else false
  | .optHdr r1 o1 =>
    if h : b.ctorIdx = 4 then
      RKind.optHdr.elim b h fun r2 o2 => r1 == r2 && o1 == o2
    else false
  | .optPtrOff r1 =>
    if h : b.ctorIdx = 5 then RKind.optPtrOff.elim b h (r1 == ·) else false
  | .wrapLimit r1 =>
    if h : b.ctorIdx = 6 then RKind.wrapLimit.elim b h (r1 == ·) else false
  | .codePtr as1 bs1 ak1 rk1 =>
    if h : b.ctorIdx = 7 then
      RKind.codePtr.elim b h fun as2 bs2 ak2 rk2 =>
        as1 == as2 && bs1 == bs2 && RKind.listBeq ak1 ak2 && RKind.listBeq rk1 rk2
    else false
  | .optCodePtr as1 bs1 ak1 rk1 =>
    if h : b.ctorIdx = 8 then
      RKind.optCodePtr.elim b h fun as2 bs2 ak2 rk2 =>
        as1 == as2 && bs1 == bs2 && RKind.listBeq ak1 ak2 && RKind.listBeq rk1 rk2
    else false

def RKind.listBeq : List RKind → List RKind → Bool
  | [], [] => true
  | k1 :: ks1, k2 :: ks2 => RKind.beq k1 k2 && RKind.listBeq ks1 ks2
  | _, _ => false
end

mutual
theorem RKind.beq_self : (a : RKind) → a.beq a = true
  | .scal _ | .ptr _ _ | .hdr _ _ _ _ | .optPtr _ _
  | .optHdr _ _ | .optPtrOff _ | .wrapLimit _ => by
    dsimp only [RKind.beq]
    simp only [RKind.ctorIdx, ↓reduceDIte, beq_self_eq_true, Bool.and_self]
  | .codePtr _ _ ak rk | .optCodePtr _ _ ak rk => by
    dsimp only [RKind.beq]
    simp only [RKind.ctorIdx, ↓reduceDIte, beq_self_eq_true,
      RKind.listBeq_self ak, RKind.listBeq_self rk, Bool.and_self]

theorem RKind.listBeq_self : (xs : List RKind) → RKind.listBeq xs xs = true
  | [] => rfl
  | k :: ks => by
    dsimp only [RKind.listBeq]
    rw [RKind.beq_self k, RKind.listBeq_self ks]; rfl
end

mutual
theorem RKind.eq_of_beq : (a b : RKind) → a.beq b = true → a = b
  | .scal s1, b, h => by
    cases b <;> first | exact False.elim (Bool.false_ne_true h) |
      (dsimp only [RKind.beq] at h
       simp only [RKind.ctorIdx, ↓reduceDIte, beq_iff_eq] at h; rw [h])
  | .ptr r1 b1, b, h => by
    cases b <;> first | exact False.elim (Bool.false_ne_true h) |
      (dsimp only [RKind.beq] at h
       simp only [RKind.ctorIdx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2])
  | .hdr r1 lo1 hi1 st1, b, h => by
    cases b <;> first | exact False.elim (Bool.false_ne_true h) |
      (dsimp only [RKind.beq] at h
       simp only [RKind.ctorIdx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
       rw [h.1.1.1, h.1.1.2, h.1.2, h.2])
  | .optPtr r1 b1, b, h => by
    cases b <;> first | exact False.elim (Bool.false_ne_true h) |
      (dsimp only [RKind.beq] at h
       simp only [RKind.ctorIdx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2])
  | .optHdr r1 o1, b, h => by
    cases b <;> first | exact False.elim (Bool.false_ne_true h) |
      (dsimp only [RKind.beq] at h
       simp only [RKind.ctorIdx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2])
  | .optPtrOff r1, b, h => by
    cases b <;> first | exact False.elim (Bool.false_ne_true h) |
      (dsimp only [RKind.beq] at h
       simp only [RKind.ctorIdx, ↓reduceDIte, beq_iff_eq] at h; rw [h])
  | .wrapLimit r1, b, h => by
    cases b <;> first | exact False.elim (Bool.false_ne_true h) |
      (dsimp only [RKind.beq] at h
       simp only [RKind.ctorIdx, ↓reduceDIte, beq_iff_eq] at h; rw [h])
  | .codePtr as1 bs1 ak1 rk1, b, h => by
    cases b with
    | codePtr as2 bs2 ak2 rk2 =>
      dsimp only [RKind.beq] at h
      simp only [RKind.ctorIdx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, RKind.listEq_of_beq ak1 ak2 h.1.2, RKind.listEq_of_beq rk1 rk2 h.2]
    | _ => exact False.elim (Bool.false_ne_true h)
  | .optCodePtr as1 bs1 ak1 rk1, b, h => by
    cases b with
    | optCodePtr as2 bs2 ak2 rk2 =>
      dsimp only [RKind.beq] at h
      simp only [RKind.ctorIdx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, RKind.listEq_of_beq ak1 ak2 h.1.2, RKind.listEq_of_beq rk1 rk2 h.2]
    | _ => exact False.elim (Bool.false_ne_true h)

theorem RKind.listEq_of_beq : (xs ys : List RKind) → RKind.listBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => False.elim (Bool.false_ne_true h)
  | k1 :: ks1, k2 :: ks2, h => by
    dsimp only [RKind.listBeq] at h
    simp only [Bool.and_eq_true] at h
    rw [RKind.eq_of_beq k1 k2 h.1, RKind.listEq_of_beq ks1 ks2 h.2]
end

@[instance_reducible] instance : DecidableEq RKind :=
  decEqOfBeq RKind.beq RKind.beq_self RKind.eq_of_beq

/-- Function-level relocation signature specifying argument and return `RKind`s. -/
structure RelocSig where
  argKinds : List RKind
  retKinds : List RKind
  deriving Inhabited

def RelocSig.beq (a b : RelocSig) : Bool :=
  a.argKinds == b.argKinds && a.retKinds == b.retKinds

theorem RelocSig.beq_self (a : RelocSig) : a.beq a = true := by
  dsimp only [RelocSig.beq]; simp only [beq_self_eq_true, Bool.and_self]

theorem RelocSig.eq_of_beq : (a b : RelocSig) → a.beq b = true → a = b
  | ⟨_, _⟩, ⟨_, _⟩, h => by
    dsimp only [RelocSig.beq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]

@[instance_reducible] instance : DecidableEq RelocSig :=
  decEqOfBeq RelocSig.beq RelocSig.beq_self RelocSig.eq_of_beq

/-- Convenience constructor for `RKind.codePtr` from a `RelocSig`. -/
def RKind.codePtrSig (as bs : List Ty) (sig : RelocSig) : RKind :=
  .codePtr as bs sig.argKinds sig.retKinds

/-- Convenience constructor for `RKind.optCodePtr` from a `RelocSig`. -/
def RKind.optCodePtrSig (as bs : List Ty) (sig : RelocSig) : RKind :=
  .optCodePtr as bs sig.argKinds sig.retKinds

/-- Semantic classification of an 8-byte aligned slot `[8*q, 8*q + 8)` in a typed struct block. -/
inductive CellKind where
  /-- Eight scalar bytes (byte-identical across placements). -/
  | scal
  /-- Non-null 8-byte pointer into region `r`; when `bnd = true`, offset is in `[0, size r]`. -/
  | ptr (r : RegionId) (bnd : Bool := false)
  /-- Non-null 8-byte bounded pointer into region `r` with explicit slack `sl ≤ relocSlack`. -/
  | ptrSlack (r : RegionId) (sl : Nat)
  /-- Nullable 8-byte pointer into region `r` (`0` or bounded pointer into `r`). -/
  | optPtr (r : RegionId) (bnd : Bool := false)
  /-- Non-null 8-byte function pointer slot with IR signature `(as, bs)` and `RelocSig`. -/
  | codePtr (as bs : List Ty) (sig : RelocSig)
  /-- Nullable 8-byte function pointer slot (`0` or valid `codePtr`). -/
  | optCodePtr (as bs : List Ty) (sig : RelocSig)
  deriving Inhabited

def CellKind.beq (a b : CellKind) : Bool :=
  match a with
  | .scal => b.ctorIdx == 0
  | .ptr r1 b1 =>
    if h : b.ctorIdx = 1 then
      CellKind.ptr.elim b h fun r2 b2 => r1 == r2 && b1 == b2
    else false
  | .ptrSlack r1 s1 =>
    if h : b.ctorIdx = 2 then
      CellKind.ptrSlack.elim b h fun r2 s2 => r1 == r2 && s1 == s2
    else false
  | .optPtr r1 b1 =>
    if h : b.ctorIdx = 3 then
      CellKind.optPtr.elim b h fun r2 b2 => r1 == r2 && b1 == b2
    else false
  | .codePtr as1 bs1 s1 =>
    if h : b.ctorIdx = 4 then
      CellKind.codePtr.elim b h fun as2 bs2 s2 => as1 == as2 && bs1 == bs2 && s1 == s2
    else false
  | .optCodePtr as1 bs1 s1 =>
    if h : b.ctorIdx = 5 then
      CellKind.optCodePtr.elim b h fun as2 bs2 s2 => as1 == as2 && bs1 == bs2 && s1 == s2
    else false

theorem CellKind.beq_self : (a : CellKind) → a.beq a = true
  | .scal => rfl
  | .ptr _ _ | .ptrSlack _ _ | .optPtr _ _ | .codePtr _ _ _ | .optCodePtr _ _ _ => by
    dsimp only [CellKind.beq]
    simp only [CellKind.ctorIdx, ↓reduceDIte, beq_self_eq_true, Bool.and_self]

theorem CellKind.eq_of_beq (a b : CellKind) (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;>
    first
    | rfl
    | exact False.elim (Bool.false_ne_true h)
    | (dsimp only [CellKind.beq] at h
       simp only [CellKind.ctorIdx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
       first | rw [h.1, h.2] | rw [h.1.1, h.1.2, h.2])

@[instance_reducible] instance : DecidableEq CellKind :=
  decEqOfBeq CellKind.beq CellKind.beq_self CellKind.eq_of_beq

/-- Ext-2 scalar field value-range invariant on bytes `[off, off + width)` of a struct block. -/
structure FieldRange where
  off : Nat
  width : Nat
  lo : Nat
  hi : Nat
  deriving Inhabited

def FieldRange.beq (a b : FieldRange) : Bool :=
  a.off == b.off && a.width == b.width && a.lo == b.lo && a.hi == b.hi

theorem FieldRange.beq_self (a : FieldRange) : a.beq a = true := by
  dsimp only [FieldRange.beq]; simp only [beq_self_eq_true, Bool.and_self]

theorem FieldRange.eq_of_beq : (a b : FieldRange) → a.beq b = true → a = b
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, h => by
    dsimp only [FieldRange.beq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1, h.1.1.2, h.1.2, h.2]

@[instance_reducible] instance : DecidableEq FieldRange :=
  decEqOfBeq FieldRange.beq FieldRange.beq_self FieldRange.eq_of_beq

/-- Layout of a typed struct region (`ptrCells` keyed by 8-byte slot index `q = off / 8`). -/
structure StructDesc where
  size : Nat
  ptrCells : Trie CellKind := .empty
  fieldRanges : List FieldRange := []
  deriving Inhabited

def StructDesc.beq (a b : StructDesc) : Bool :=
  a.size == b.size && a.ptrCells == b.ptrCells && a.fieldRanges == b.fieldRanges

theorem StructDesc.beq_self (a : StructDesc) : a.beq a = true := by
  dsimp only [StructDesc.beq]; simp only [beq_self_eq_true, Bool.and_self]

theorem StructDesc.eq_of_beq : (a b : StructDesc) → a.beq b = true → a = b
  | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by
    dsimp only [StructDesc.beq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, h.2]

@[instance_reducible] instance : DecidableEq StructDesc :=
  decEqOfBeq StructDesc.beq StructDesc.beq_self StructDesc.eq_of_beq

/-- Kind of 8-byte slot `q` in `sd`; out-of-range slots are always `.scal`. -/
def StructDesc.slotKind (sd : StructDesc) (q : Nat) : CellKind :=
  if 8 * q + 8 ≤ sd.size then (sd.ptrCells.find? q).getD .scal else .scal

/-- True iff 8-byte slot `q` holds pure scalar bytes. -/
def StructDesc.isScalarSlot (sd : StructDesc) (q : Nat) : Bool :=
  sd.slotKind q == .scal

/-- True iff byte offset `off` inside a region with struct prefix `sd` is a scalar byte. -/
def StructDesc.isScalarByte (sd : StructDesc) (off : Nat) : Bool :=
  if off < sd.size then sd.isScalarSlot (off / 8) else true

/-- Specification of a single memory region. -/
structure RegionSpec where
  /-- Alignment exponent: `2^alignLog2 ∣ base.toNat` (implies `2^alignLog2 ∣ δ.toNat`). -/
  alignLog2 : Nat := 0
  /-- Optional typed struct prefix (`none` = pure scalar buffer). -/
  struct? : Option StructDesc := none
  deriving Inhabited

def RegionSpec.beq (a b : RegionSpec) : Bool :=
  a.alignLog2 == b.alignLog2 && a.struct? == b.struct?

theorem RegionSpec.beq_self (a : RegionSpec) : a.beq a = true := by
  dsimp only [RegionSpec.beq]; simp only [beq_self_eq_true, Bool.and_self]

theorem RegionSpec.eq_of_beq : (a b : RegionSpec) → a.beq b = true → a = b
  | ⟨_, _⟩, ⟨_, _⟩, h => by
    dsimp only [RegionSpec.beq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]

@[instance_reducible] instance : DecidableEq RegionSpec :=
  decEqOfBeq RegionSpec.beq RegionSpec.beq_self RegionSpec.eq_of_beq

/-- Static region structure configuration shared by checker and lock-step semantics. -/
structure RelocCfg where
  regions : List RegionSpec
  deriving Inhabited

def RelocCfg.beq (a b : RelocCfg) : Bool :=
  a.regions == b.regions

theorem RelocCfg.beq_self (a : RelocCfg) : a.beq a = true :=
  beq_self_eq_true _

theorem RelocCfg.eq_of_beq : (a b : RelocCfg) → a.beq b = true → a = b
  | ⟨_⟩, ⟨_⟩, h => congrArg RelocCfg.mk (beq_iff_eq.mp h)

@[instance_reducible] instance : DecidableEq RelocCfg :=
  decEqOfBeq RelocCfg.beq RelocCfg.beq_self RelocCfg.eq_of_beq

/-- Extended relocation configuration for `.roAddr` / read-only `.data.rel.ro` regions
(keeps `RelocCfg` 1-field and `RegionSpec` 2-field for 0-diff compatibility). -/
structure RoRelocCfg where
  cfg : RelocCfg
  roSyms : List (Sym × RegionId × Nat) := []
  readOnlyRegions : List RegionId := []
  deriving Inhabited

def RoRelocCfg.lookupRoSym (rc : RoRelocCfg) (sym : Sym) : Option (RegionId × Nat) :=
  (rc.roSyms.find? (·.1 == sym)).map Prod.snd

def RoRelocCfg.isReadOnly (rc : RoRelocCfg) (r : RegionId) : Bool :=
  rc.readOnlyRegions.contains r

def RelocCfg.numRegions (cfg : RelocCfg) : Nat := cfg.regions.length

def RelocCfg.regionSpec (cfg : RelocCfg) (r : RegionId) : RegionSpec :=
  (listGet? cfg.regions r).getD default

def RelocCfg.alignLog2 (cfg : RelocCfg) (r : RegionId) : Nat :=
  (cfg.regionSpec r).alignLog2

def RelocCfg.struct? (cfg : RelocCfg) (r : RegionId) : Option StructDesc :=
  (cfg.regionSpec r).struct?

def RelocCfg.isScalarRegion (cfg : RelocCfg) (r : RegionId) : Bool :=
  (cfg.struct? r).isNone

def RelocCfg.isScalarByte (cfg : RelocCfg) (r : RegionId) (off : Nat) : Bool :=
  match cfg.struct? r with
  | none => true
  | some sd => sd.isScalarByte off

/-- Convert a struct `CellKind` into the corresponding SSA `RKind`. -/
def RKind.ofCellKind : CellKind → RKind
  | .scal => .scal .any
  | .ptr r false => .ptr r .unbnd
  | .ptr r true => .ptr r (.bnd 0 0)
  | .ptrSlack r sl => .ptr r (.bnd 0 sl)
  | .optPtr r bnd => .optPtr r bnd
  | .codePtr as bs sig => .codePtr as bs sig.argKinds sig.retKinds
  | .optCodePtr as bs sig => .optCodePtr as bs sig.argKinds sig.retKinds

mutual
/-- True iff `k` syntactically mentions region `r` (or total-region-size caps, which depend on
region count; used to verify `.stackalloc` non-escape). -/
def RKind.mentionsRegion (r : RegionId) : RKind → Bool
  | .scal (.regCap r' _) => r == r'
  | .scal (.totalCap _) | .scal .invTotalCap
  | .scal (.baseCap _ _) | .scal (.invBaseCap _) => true
  | .scal _ => false
  | .ptr r' _ | .hdr r' _ _ _ | .optPtr r' _ | .optHdr r' _ | .optPtrOff r' | .wrapLimit r' =>
      r == r'
  | .codePtr _ _ aks rks | .optCodePtr _ _ aks rks =>
      RKind.listMentionsRegion r aks || RKind.listMentionsRegion r rks

/-- True iff any `RKind` in `ks` syntactically mentions region `r`. -/
def RKind.listMentionsRegion (r : RegionId) : List RKind → Bool
  | [] => false
  | k :: ks => k.mentionsRegion r || RKind.listMentionsRegion r ks
end

/-- Decidable subtyping on `ScalInfo`. -/
def ScalInfo.le : ScalInfo → ScalInfo → Bool
  | _, .any => true
  | .range lo₁ hi₁ s₁, .range lo₂ hi₂ s₂ =>
      lo₂ ≤ lo₁ && hi₁ ≤ hi₂ &&
      (s₂ == 1 || (s₂ == 0 && lo₁ == lo₂ && (s₁ == 0 || lo₁ == hi₁)) ||
        (s₂ > 0 && s₁ % s₂ == 0 && (lo₁ - lo₂) % s₂ == 0))
  | .regCap r₁ lo₁, .regCap r₂ lo₂ => r₁ == r₂ && lo₂ ≤ lo₁
  | .totalCap lo₁, .totalCap lo₂ => lo₂ ≤ lo₁
  | .invTotalCap, .invTotalCap => true
  | .baseCap r₁ lo₁, .baseCap r₂ lo₂ => r₁ == r₂ && lo₂ ≤ lo₁
  | .invBaseCap r₁, .invBaseCap r₂ => r₁ == r₂
  | _, _ => false

/-- Decidable subtyping on `PtrBnd`. -/
def PtrBnd.le : PtrBnd → PtrBnd → Bool
  | _, .unbnd => true
  | .strictInReg, .strictInReg => true
  | .strictInReg, .bnd lo sl => lo == 0 && sl ≤ relocSlack
  | .bnd lo₁ sl₁, .bnd lo₂ sl₂ => lo₂ ≤ lo₁ && sl₁ ≤ sl₂ && sl₂ ≤ relocSlack
  | _, _ => false

/-- Decidable subtyping on `RKind` at IR type `t` under configuration `cfg`. -/
def RKind.le (cfg : RelocCfg) (t : Ty) : RKind → RKind → Bool
  | .scal s₁, .scal s₂ => s₁.le s₂
  | .ptr r₁ b₁, .ptr r₂ b₂ => r₁ == r₂ && b₁.le b₂
  | .hdr r₁ lo₁ hi₁ s₁, .hdr r₂ lo₂ hi₂ s₂ =>
      r₁ == r₂ && lo₂ ≤ lo₁ && hi₁ ≤ hi₂ &&
      (s₂ == 1 || (s₂ == 0 && lo₁ == lo₂ && (s₁ == 0 || lo₁ == hi₁)) ||
        (s₂ > 0 && s₁ % s₂ == 0 && (lo₁ - lo₂) % s₂ == 0))
  | .hdr r₁ _ _ _, .ptr r₂ .unbnd => r₁ == r₂
  | .hdr r₁ lo₁ hi₁ _, .ptr r₂ (.bnd lo₂ sl₂) =>
      r₁ == r₂ && lo₂ ≤ lo₁ && hi₁ ≤ sl₂ && sl₂ ≤ relocSlack
  | .hdr r₁ _ _ _, .optPtr r₂ false => r₁ == r₂
  | .hdr r₁ _ hi₁ _, .optPtr r₂ true => r₁ == r₂ && hi₁ == 0
  | .hdr r₁ lo₁ hi₁ _, .optHdr r₂ off => r₁ == r₂ && lo₁ == off && hi₁ == off
  | .hdr r₁ _ _ _, .optPtrOff r₂ => r₁ == r₂
  | .ptr r₁ (.bnd _ sl₁), .optPtr r₂ false => r₁ == r₂ && sl₁ ≤ relocSlack
  | .ptr r₁ (.bnd _ sl₁), .optPtr r₂ true => r₁ == r₂ && sl₁ == 0
  | .ptr r₁ .strictInReg, .optPtr r₂ _ => r₁ == r₂
  | .ptr r₁ _, .optPtrOff r₂ => r₁ == r₂
  | .optPtr r₁ b₁, .optPtr r₂ b₂ => r₁ == r₂ && (b₁ || !b₂)
  | .optPtr r₁ _, .optPtrOff r₂ => r₁ == r₂
  | .optHdr r₁ o₁, .optHdr r₂ o₂ => r₁ == r₂ && o₁ == o₂
  | .optHdr r₁ _, .optPtr r₂ false => r₁ == r₂
  | .optHdr r₁ o₁, .optPtr r₂ true => r₁ == r₂ && o₁ == 0
  | .optHdr r₁ _, .optPtrOff r₂ => r₁ == r₂
  | .optPtrOff r₁, .optPtrOff r₂ => r₁ == r₂
  | .scal (.range 0 0 _), .optPtr r₂ _ => t == i64 && r₂ < cfg.numRegions
  | .scal (.range 0 0 _), .optHdr r₂ _ => t == i64 && r₂ < cfg.numRegions
  | .scal _, .optPtrOff r₂ => t == i64 && r₂ < cfg.numRegions
  | .wrapLimit r₁, .wrapLimit r₂ => r₁ == r₂
  | .codePtr as₁ bs₁ ak₁ rk₁, .codePtr as₂ bs₂ ak₂ rk₂ =>
      as₁ == as₂ && bs₁ == bs₂ && RKind.listBeq ak₁ ak₂ && RKind.listBeq rk₁ rk₂
  | .codePtr as₁ bs₁ ak₁ rk₁, .optCodePtr as₂ bs₂ ak₂ rk₂ =>
      as₁ == as₂ && bs₁ == bs₂ && RKind.listBeq ak₁ ak₂ && RKind.listBeq rk₁ rk₂
  | .optCodePtr as₁ bs₁ ak₁ rk₁, .optCodePtr as₂ bs₂ ak₂ rk₂ =>
      as₁ == as₂ && bs₁ == bs₂ && RKind.listBeq ak₁ ak₂ && RKind.listBeq rk₁ rk₂
  | .scal (.range 0 0 _), .optCodePtr _ _ _ _ => t == i64
  | _, _ => false

/-- Sound upper bound (join) on `ScalInfo` (used for `select`). -/
def ScalInfo.join : ScalInfo → ScalInfo → ScalInfo
  | .range lo₁ hi₁ s₁, .range lo₂ hi₂ s₂ =>
      let lo := min lo₁ lo₂
      let hi := max hi₁ hi₂
      let diff := if lo₁ ≤ lo₂ then lo₂ - lo₁ else lo₁ - lo₂
      let s := Nat.gcd (Nat.gcd s₁ s₂) diff
      .range lo hi s
  | .regCap r₁ lo₁, .regCap r₂ lo₂ => if r₁ == r₂ then .regCap r₁ (min lo₁ lo₂) else .any
  | .totalCap lo₁, .totalCap lo₂ => .totalCap (min lo₁ lo₂)
  | .invTotalCap, .invTotalCap => .invTotalCap
  | .baseCap r₁ lo₁, .baseCap r₂ lo₂ => if r₁ == r₂ then .baseCap r₁ (min lo₁ lo₂) else .any
  | .invBaseCap r₁, .invBaseCap r₂ => if r₁ == r₂ then .invBaseCap r₁ else .any
  | _, _ => .any

/-- Sound upper bound (join) on `PtrBnd`. -/
def PtrBnd.join : PtrBnd → PtrBnd → PtrBnd
  | .strictInReg, .strictInReg => .strictInReg
  | .strictInReg, .bnd _ sl => if sl ≤ relocSlack then .bnd 0 sl else .unbnd
  | .bnd _ sl, .strictInReg => if sl ≤ relocSlack then .bnd 0 sl else .unbnd
  | .bnd lo₁ sl₁, .bnd lo₂ sl₂ =>
      let sl := max sl₁ sl₂
      if sl ≤ relocSlack then .bnd (min lo₁ lo₂) sl else .unbnd
  | _, _ => .unbnd

/-- Sound upper bound (join) on `RKind` (returns `none` if incompatible). -/
def RKind.join : RKind → RKind → Option RKind
  | .scal s₁, .scal s₂ => some (.scal (s₁.join s₂))
  | .ptr r₁ b₁, .ptr r₂ b₂ => if r₁ == r₂ then some (.ptr r₁ (b₁.join b₂)) else none
  | .hdr r₁ lo₁ hi₁ s₁, .hdr r₂ lo₂ hi₂ s₂ =>
      if r₁ == r₂ then
        let lo := min lo₁ lo₂
        let hi := max hi₁ hi₂
        let diff := if lo₁ ≤ lo₂ then lo₂ - lo₁ else lo₁ - lo₂
        some (.hdr r₁ lo hi (Nat.gcd (Nat.gcd s₁ s₂) diff))
      else none
  | .hdr r₁ lo₁ hi₁ _, .ptr r₂ b₂ =>
      if r₁ == r₂ then
        let b₁ : PtrBnd := if hi₁ ≤ relocSlack then .bnd lo₁ hi₁ else .unbnd
        some (.ptr r₁ (b₁.join b₂))
      else none
  | .ptr r₁ b₁, .hdr r₂ lo₂ hi₂ _ =>
      if r₁ == r₂ then
        let b₂ : PtrBnd := if hi₂ ≤ relocSlack then .bnd lo₂ hi₂ else .unbnd
        some (.ptr r₁ (b₁.join b₂))
      else none
  | .optPtr r₁ b₁, .optPtr r₂ b₂ => if r₁ == r₂ then some (.optPtr r₁ (b₁ && b₂)) else none
  | .optPtr r₁ b₁, .scal (.range 0 0 _) => some (.optPtr r₁ b₁)
  | .scal (.range 0 0 _), .optPtr r₂ b₂ => some (.optPtr r₂ b₂)
  | .optPtr r₁ b₁, .ptr r₂ .strictInReg => if r₁ == r₂ then some (.optPtr r₁ b₁) else none
  | .ptr r₁ .strictInReg, .optPtr r₂ b₂ => if r₁ == r₂ then some (.optPtr r₁ b₂) else none
  | .optPtr r₁ b₁, .ptr r₂ (.bnd _ sl₂) =>
      if r₁ == r₂ && sl₂ ≤ relocSlack then some (.optPtr r₁ (b₁ && (sl₂ == 0))) else none
  | .ptr r₁ (.bnd _ sl₁), .optPtr r₂ b₂ =>
      if r₁ == r₂ && sl₁ ≤ relocSlack then some (.optPtr r₁ (b₂ && (sl₁ == 0))) else none
  | .optPtr r₁ b₁, .hdr r₂ _ hi₂ _ =>
      if r₁ == r₂ then some (.optPtr r₁ (b₁ && (hi₂ == 0))) else none
  | .hdr r₁ _ hi₁ _, .optPtr r₂ b₂ =>
      if r₁ == r₂ then some (.optPtr r₁ (b₂ && (hi₁ == 0))) else none
  | .optHdr r₁ o₁, .optHdr r₂ o₂ =>
      if r₁ == r₂ && o₁ == o₂ then some (.optHdr r₁ o₁) else none
  | .optHdr r₁ o₁, .scal (.range 0 0 _) => some (.optHdr r₁ o₁)
  | .scal (.range 0 0 _), .optHdr r₂ o₂ => some (.optHdr r₂ o₂)
  | .optHdr r₁ o₁, .hdr r₂ lo₂ hi₂ _ =>
      if r₁ == r₂ && lo₂ == o₁ && hi₂ == o₁ then some (.optHdr r₁ o₁) else none
  | .hdr r₁ lo₁ hi₁ _, .optHdr r₂ o₂ =>
      if r₁ == r₂ && lo₁ == o₂ && hi₁ == o₂ then some (.optHdr r₂ o₂) else none
  | .optPtrOff r₁, .optPtrOff r₂ => if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optPtrOff r₁, .optPtr r₂ _ => if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optPtr r₁ _, .optPtrOff r₂ => if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optPtrOff r₁, .optHdr r₂ _ => if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optHdr r₁ _, .optPtrOff r₂ => if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optPtrOff r₁, .ptr r₂ _ => if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .ptr r₁ _, .optPtrOff r₂ => if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optPtrOff r₁, .hdr r₂ _ _ _ => if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .hdr r₁ _ _ _, .optPtrOff r₂ => if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optPtrOff r₁, .scal _ => some (.optPtrOff r₁)
  | .scal _, .optPtrOff r₂ => some (.optPtrOff r₂)
  | .wrapLimit r₁, .wrapLimit r₂ => if r₁ == r₂ then some (.wrapLimit r₁) else none
  | .codePtr as₁ bs₁ ak₁ rk₁, .codePtr as₂ bs₂ ak₂ rk₂ =>
      if as₁ == as₂ && bs₁ == bs₂ && RKind.listBeq ak₁ ak₂ && RKind.listBeq rk₁ rk₂ then
        some (.codePtr as₁ bs₁ ak₁ rk₁)
      else none
  | .optCodePtr as₁ bs₁ ak₁ rk₁, .optCodePtr as₂ bs₂ ak₂ rk₂ =>
      if as₁ == as₂ && bs₁ == bs₂ && RKind.listBeq ak₁ ak₂ && RKind.listBeq rk₁ rk₂ then
        some (.optCodePtr as₁ bs₁ ak₁ rk₁)
      else none
  | .codePtr as₁ bs₁ ak₁ rk₁, .optCodePtr as₂ bs₂ ak₂ rk₂ =>
      if as₁ == as₂ && bs₁ == bs₂ && RKind.listBeq ak₁ ak₂ && RKind.listBeq rk₁ rk₂ then
        some (.optCodePtr as₁ bs₁ ak₁ rk₁)
      else none
  | .optCodePtr as₁ bs₁ ak₁ rk₁, .codePtr as₂ bs₂ ak₂ rk₂ =>
      if as₁ == as₂ && bs₁ == bs₂ && RKind.listBeq ak₁ ak₂ && RKind.listBeq rk₁ rk₂ then
        some (.optCodePtr as₁ bs₁ ak₁ rk₁)
      else none
  | .optCodePtr as₁ bs₁ ak₁ rk₁, .scal (.range 0 0 _) =>
      some (.optCodePtr as₁ bs₁ ak₁ rk₁)
  | .scal (.range 0 0 _), .optCodePtr as₂ bs₂ ak₂ rk₂ =>
      some (.optCodePtr as₂ bs₂ ak₂ rk₂)
  | .codePtr as₁ bs₁ ak₁ rk₁, .scal (.range 0 0 _) =>
      some (.optCodePtr as₁ bs₁ ak₁ rk₁)
  | .scal (.range 0 0 _), .codePtr as₂ bs₂ ak₂ rk₂ =>
      some (.optCodePtr as₂ bs₂ ak₂ rk₂)
  | _, _ => none

/-! ## 2. Placements, `ValidPlacement`, and `GoodPair` -/

/-- Validated bijective code-address map attached to a `Placement` (empty by default). -/
structure CodePlacement where
  fnAddr : Sym → Option (BitVec 64)
  fnOfAddr : BitVec 64 → Option Sym
  fnSig : Sym → Option (List Ty × List Ty × RelocSig)
  fnNonNull : ∀ f p, fnAddr f = some p → p ≠ 0#64
  fnInj : ∀ f g p, fnAddr f = some p → fnAddr g = some p → f = g
  fnOfAddr_of_fnAddr : ∀ f p, fnAddr f = some p → fnOfAddr p = some f
  fnAddr_of_fnOfAddr : ∀ p f, fnOfAddr p = some f → fnAddr f = some p

/-- Empty code-address placement with no mapped code symbols. -/
def CodePlacement.empty : CodePlacement where
  fnAddr _ := none
  fnOfAddr _ := none
  fnSig _ := none
  fnNonNull _ _ h := nomatch h
  fnInj _ _ _ h := nomatch h
  fnOfAddr_of_fnAddr _ _ h := nomatch h
  fnAddr_of_fnOfAddr _ _ h := nomatch h

instance : Inhabited CodePlacement := ⟨CodePlacement.empty⟩

/-- Concrete memory placement assigning a base address and byte size to each region, plus an
optional validated bijective code-address map (`code`). -/
structure Placement where
  base : RegionId → BitVec 64
  size : RegionId → Nat
  code : CodePlacement := CodePlacement.empty

/-- Code-address lookup for symbol `f` under placement `ρ`. -/
abbrev Placement.fnAddr (ρ : Placement) : Sym → Option (BitVec 64) := ρ.code.fnAddr

/-- Inverse code-address lookup under placement `ρ`. -/
abbrev Placement.fnOfAddr (ρ : Placement) : BitVec 64 → Option Sym := ρ.code.fnOfAddr

/-- Relative displacement of region `r` from placement `ρ₁` to `ρ₂` in `BitVec 64`. -/
def Placement.delta (ρ₁ ρ₂ : Placement) (r : RegionId) : BitVec 64 :=
  ρ₂.base r - ρ₁.base r

/-- Address `p` lies inside region `r` of placement `ρ` (`[base r, base r + size r)`). -/
def inRegion (ρ : Placement) (r : RegionId) (p : BitVec 64) : Prop :=
  ∃ off < ρ.size r, p = ρ.base r + BitVec.ofNat 64 off

/-- Address `p` lies inside some region `r < cfg.numRegions` of placement `ρ`. -/
def inDom (cfg : RelocCfg) (ρ : Placement) (p : BitVec 64) : Prop :=
  ∃ r < cfg.numRegions, inRegion ρ r p

/-- Code-pointer disjointness from all data regions of `cfg` under placement `ρ`. -/
def CodePlacement.disjDom (cfg : RelocCfg) (ρ : Placement) : Prop :=
  ∀ f p, ρ.fnAddr f = some p → ¬ inDom cfg ρ p

/-- Sum of region sizes across `0 .. cfg.numRegions - 1`. -/
def totalRegionSize (cfg : RelocCfg) (ρ : Placement) : Nat :=
  ((List.range cfg.numRegions).map ρ.size).sum

/-- Maximum alignment exponent across all regions of `cfg`. -/
def RelocCfg.maxAlignLog2 (cfg : RelocCfg) : Nat :=
  cfg.regions.foldl (fun acc rs => max acc rs.alignLog2) 0

/-- Valid placement of all regions in `cfg` with non-nullness, alignment, tightened `fits` +
`relocSlack` (`2^40`), total size `< 2^61`, and pairwise disjointness. -/
structure ValidPlacement (cfg : RelocCfg) (ρ : Placement) : Prop where
  nonnull : ∀ r < cfg.numRegions, ρ.base r ≠ 0
  alignBound : ∀ r < cfg.numRegions, cfg.alignLog2 r ≤ 30
  aligned : ∀ r < cfg.numRegions, 2 ^ cfg.alignLog2 r ∣ (ρ.base r).toNat
  structSize : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd → sd.size ≤ ρ.size r
  fits : ∀ r < cfg.numRegions, (ρ.base r).toNat + ρ.size r + relocSlack < 2 ^ 64
  totalSize : totalRegionSize cfg ρ < relocMaxTotalSize
  disjoint : ∀ r₁ < cfg.numRegions, ∀ r₂ < cfg.numRegions, r₁ ≠ r₂ →
    ∀ p, inRegion ρ r₁ p → ¬ inRegion ρ r₂ p

/-- Strong wrap-guard headroom: every region base plus `totalRegionSize + relocSlack` fits in
`u64` (used for multi-region entry buffers such as `work_cap = ρ.size 1 + ρ.size 2`). -/
def TotalFit (cfg : RelocCfg) (ρ : Placement) : Prop :=
  ∀ r < cfg.numRegions, (ρ.base r).toNat + totalRegionSize cfg ρ + relocSlack < 2 ^ 64

/-- Two valid placements of equal region sizes (no `GoodPair` disjointness / shift-coherence). -/
structure ValidPair (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) : Prop where
  valid₁ : ValidPlacement cfg ρ₁
  valid₂ : ValidPlacement cfg ρ₂
  sameSize : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r

/-- Good pair of valid placements supporting two-sided lock-step relocation:
`shift_coh₁`/`shift_coh₂` disambiguate mapped accesses across regions, and `null_disj` makes
Ext-1 (`optPtr ± S`) dereferencing unconditionally sound. -/
structure GoodPair (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) : Prop where
  valid₁ : ValidPlacement cfg ρ₁
  valid₂ : ValidPlacement cfg ρ₂
  sameSize : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r
  shift_coh₁ : ∀ r < cfg.numRegions, ∀ r₁ < cfg.numRegions, ∀ r₂ < cfg.numRegions,
    ∀ p : BitVec 64,
      inRegion ρ₁ r₁ p → inRegion ρ₂ r₂ (p + ρ₁.delta ρ₂ r) → r₁ = r ∧ r₂ = r
  shift_coh₂ : ∀ r < cfg.numRegions, ∀ r₁ < cfg.numRegions, ∀ r₂ < cfg.numRegions,
    ∀ p : BitVec 64,
      inRegion ρ₂ r₂ p → inRegion ρ₁ r₁ (p - ρ₁.delta ρ₂ r) → r₁ = r ∧ r₂ = r
  null_disj : ∀ r < cfg.numRegions, ρ₁.delta ρ₂ r ≠ 0 →
    ∀ p : BitVec 64, inDom cfg ρ₁ p → ¬ inDom cfg ρ₂ p

end

public theorem GoodPair.toValidPair {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) : ValidPair cfg ρ₁ ρ₂ :=
  ⟨hg.valid₁, hg.valid₂, hg.sameSize⟩

-- Retained solely for `VarInfo` (`deriving Repr`) in `RelocCheck.lean`; kept outside `@[expose]`.
public section
deriving instance Repr for ScalInfo, PtrBnd

def rkindReprAux : RKind → Std.Format
  | .scal s => f!"RKind.scal ({repr s})"
  | .ptr r b => f!"RKind.ptr {r} ({repr b})"
  | .hdr r lo hi st => f!"RKind.hdr {r} {lo} {hi} {st}"
  | .optPtr r b => f!"RKind.optPtr {r} {b}"
  | .optHdr r o => f!"RKind.optHdr {r} {o}"
  | .optPtrOff r => f!"RKind.optPtrOff {r}"
  | .wrapLimit r => f!"RKind.wrapLimit {r}"
  | .codePtr as bs _ _ => f!"RKind.codePtr (arity {as.length} -> {bs.length})"
  | .optCodePtr as bs _ _ => f!"RKind.optCodePtr (arity {as.length} -> {bs.length})"

instance : Repr RKind where
  reprPrec k _ := rkindReprAux k
end

@[expose] public section

/-! ## 3. Value, Tuple, and Memory Relocation Relations -/

/-- Refinement invariant for scalar values (`v₁ = v₂`). -/
def ScalRel (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) : ScalInfo → (t : Ty) → Val t → Prop
  | .any, _, _ => True
  | .range lo hi step, .bits _, v => lo ≤ v.toNat ∧ v.toNat ≤ hi ∧ step ∣ (v.toNat - lo)
  | .range _ _ _, _, _ => True
  | .regCap r lo, .bits 64, v => r < cfg.numRegions ∧ lo ≤ v.toNat ∧ v.toNat ≤ ρ₁.size r
  | .regCap _ _, _, _ => True
  | .totalCap lo, .bits 64, v =>
      lo ≤ v.toNat ∧ v.toNat ≤ totalRegionSize cfg ρ₁ ∧
      (∀ r < cfg.numRegions, (ρ₁.base r).toNat + v.toNat + 1 < 2 ^ 64) ∧
      (∀ r < cfg.numRegions, (ρ₂.base r).toNat + v.toNat + 1 < 2 ^ 64)
  | .totalCap _, _, _ => True
  | .invTotalCap, .bits 64, v =>
      ∃ x : Nat, x ≤ totalRegionSize cfg ρ₁ ∧ v.toNat = 2 ^ 64 - 1 - x ∧
        (∀ r < cfg.numRegions, (ρ₁.base r).toNat + x + 1 < 2 ^ 64) ∧
        (∀ r < cfg.numRegions, (ρ₂.base r).toNat + x + 1 < 2 ^ 64)
  | .invTotalCap, _, _ => True
  | .baseCap r lo, .bits 64, v =>
      r < cfg.numRegions ∧ lo ≤ v.toNat ∧ v.toNat ≤ totalRegionSize cfg ρ₁ ∧
      (ρ₁.base r).toNat + v.toNat + 1 < 2 ^ 64 ∧
      (ρ₂.base r).toNat + v.toNat + 1 < 2 ^ 64
  | .baseCap _ _, _, _ => True
  | .invBaseCap r, .bits 64, v =>
      r < cfg.numRegions ∧
      ∃ x : Nat, x ≤ totalRegionSize cfg ρ₁ ∧ v.toNat = 2 ^ 64 - 1 - x ∧
        (ρ₁.base r).toNat + x + 1 < 2 ^ 64 ∧
        (ρ₂.base r).toNat + x + 1 < 2 ^ 64
  | .invBaseCap _, _, _ => True

/-- Boundedness invariant for a pointer into region `r`. -/
def PtrBndRel (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (r : RegionId) :
    PtrBnd → BitVec 64 → BitVec 64 → Prop
  | .unbnd, v₁, v₂ => r < cfg.numRegions ∧ v₂ = v₁ + ρ₁.delta ρ₂ r
  | .bnd lo sl, v₁, v₂ =>
      r < cfg.numRegions ∧ sl ≤ relocSlack ∧
      ∃ off : Nat, lo ≤ off ∧ off ≤ ρ₁.size r + sl ∧
        v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off
  | .strictInReg, v₁, v₂ =>
      r < cfg.numRegions ∧
      ∃ off : Nat, off < ρ₁.size r ∧
        v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off

/-- Semantic relocation relation between two SSA values of type `t` at kind `k`. -/
def ValRel (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) : RKind → (t : Ty) → Val t → Val t → Prop
  | .scal info, t, v₁, v₂ => v₁ = v₂ ∧ ScalRel cfg ρ₁ ρ₂ info t v₁
  | .ptr r bnd, .bits 64, v₁, v₂ => PtrBndRel cfg ρ₁ ρ₂ r bnd v₁ v₂
  | .ptr _ _, _, _, _ => False
  | .hdr r lo hi step, .bits 64, v₁, v₂ =>
      r < cfg.numRegions ∧
      ∃ off : Nat, lo ≤ off ∧ off ≤ hi ∧ step ∣ (off - lo) ∧ off ≤ ρ₁.size r + relocSlack ∧
        v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off
  | .hdr _ _ _ _, _, _, _ => False
  | .optPtr r bnd, .bits 64, v₁, v₂ =>
      r < cfg.numRegions ∧
      ((v₁ = 0 ∧ v₂ = 0) ∨
        ∃ off : Nat, off ≤ ρ₁.size r + (if bnd then 0 else relocSlack) ∧
          v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off)
  | .optPtr _ _, _, _, _ => False
  | .optHdr r off, .bits 64, v₁, v₂ =>
      r < cfg.numRegions ∧
      ((v₁ = 0 ∧ v₂ = 0) ∨
        (off ≤ ρ₁.size r + relocSlack ∧
          v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off))
  | .optHdr _ _, _, _, _ => False
  | .optPtrOff r, .bits 64, v₁, v₂ =>
      r < cfg.numRegions ∧ (v₁ = v₂ ∨ v₂ = v₁ + ρ₁.delta ρ₂ r)
  | .optPtrOff _, _, _, _ => False
  | .wrapLimit r, .bits 64, v₁, v₂ =>
      r < cfg.numRegions ∧
      v₁ = BitVec.allOnes 64 - ρ₁.base r ∧ v₂ = BitVec.allOnes 64 - ρ₂.base r
  | .wrapLimit _, _, _, _ => False
  | .codePtr as bs aks rks, .bits 64, v₁, v₂ =>
      ∃ f : Sym, ρ₁.fnAddr f = some v₁ ∧ ρ₂.fnAddr f = some v₂ ∧
        ρ₁.code.fnSig f = some (as, bs, ⟨aks, rks⟩) ∧
        ρ₂.code.fnSig f = some (as, bs, ⟨aks, rks⟩)
  | .codePtr _ _ _ _, _, _, _ => False
  | .optCodePtr as bs aks rks, .bits 64, v₁, v₂ =>
      (v₁ = 0 ∧ v₂ = 0) ∨
      ∃ f : Sym, ρ₁.fnAddr f = some v₁ ∧ ρ₂.fnAddr f = some v₂ ∧
        ρ₁.code.fnSig f = some (as, bs, ⟨aks, rks⟩) ∧
        ρ₂.code.fnSig f = some (as, bs, ⟨aks, rks⟩)
  | .optCodePtr _ _ _ _, _, _, _ => False

/-- Pointwise relocation relation on value tuples. -/
def TupValRel (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) :
    List RKind → (ts : List Ty) → Tup Val ts → Tup Val ts → Prop
  | [], [], (), () => True
  | k :: ks, t :: ts, (v₁, xs₁), (v₂, xs₂) =>
      ValRel cfg ρ₁ ρ₂ k t v₁ v₂ ∧ TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂
  | _, _, _, _ => False

/-- Ext-2 field-range invariant on all declared in-bounds `fieldRanges` of struct `sd` at `r`. -/
def FieldRangeOk (ρ : Placement) (r : RegionId) (sd : StructDesc) (m : Mem 64) : Prop :=
  ∀ fr ∈ sd.fieldRanges, fr.off + fr.width ≤ sd.size → ∀ bs : List UInt8,
    m.loadBytes (ρ.base r + BitVec.ofNat 64 fr.off) fr.width = some bs →
    fr.lo ≤ Nat.ofBytes bs ∧ Nat.ofBytes bs ≤ fr.hi

/-- Memory relocation relation over partial `Kraken.Mem 64` memories. -/
structure MemRel (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (m₁ m₂ : Mem 64) : Prop where
  dom₁ : ∀ p : BitVec 64, (m₁.get? p).isSome → inDom cfg ρ₁ p
  dom₂ : ∀ p : BitVec 64, (m₂.get? p).isSome → inDom cfg ρ₂ p
  mappedEq : ∀ r < cfg.numRegions, ∀ off < ρ₁.size r,
    (m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)).isSome ↔
      (m₂.get? (ρ₂.base r + BitVec.ofNat 64 off)).isSome
  scalarBytes : ∀ r < cfg.numRegions, ∀ off < ρ₁.size r,
    cfg.isScalarByte r off = true →
    m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) = m₂.get? (ρ₂.base r + BitVec.ofNat 64 off)
  ptrSlots : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
    ∀ q : Nat, sd.slotKind q ≠ .scal →
      ∀ v₁ v₂ : BitVec 64,
        loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) = some v₁ →
        loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) = some v₂ →
        ValRel cfg ρ₁ ρ₂ (RKind.ofCellKind (sd.slotKind q)) i64 v₁ v₂
  fieldRanges₁ : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd → FieldRangeOk ρ₁ r sd m₁
  fieldRanges₂ : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd → FieldRangeOk ρ₂ r sd m₂

/-- Semantic relocation soundness (`RelocOK`) of a function `fn` in module `M` over all `GoodPair`s
and arbitrary (possibly distinct) fuel witnesses. -/
def FnRelocOK (cfg : RelocCfg) (M : Module) (fn : Fn) (sig : RelocSig) : Prop :=
  ∀ (ρ₁ ρ₂ : Placement), GoodPair cfg ρ₁ ρ₂ →
    ∀ (fuel₁ fuel₂ : Nat) (args₁ args₂ : Tup Val fn.as) (m₁ m₂ : Mem 64)
      (r₁ r₂ : Tup Val fn.rs) (m₁' m₂' : Mem 64),
      TupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂ →
      MemRel cfg ρ₁ ρ₂ m₁ m₂ →
      interpFn M fuel₁ fn args₁ m₁ = .ok r₁ m₁' →
      interpFn M fuel₂ fn args₂ m₂ = .ok r₂ m₂' →
      TupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧ MemRel cfg ρ₁ ρ₂ m₁' m₂'

/-- Headroom condition ensuring existence of a completely disjoint intermediate placement `V_mid`
between any two valid placements of the same sizes. -/
def RelocMidFit (cfg : RelocCfg) (ρ : Placement) : Prop :=
  let N := cfg.numRegions
  let A := 2 ^ cfg.maxAlignLog2
  let T := totalRegionSize cfg ρ
  let K := (2 ^ 64 - T - relocSlack - 1) / A
  T + relocSlack + 1 < 2 ^ 64 ∧
  (4 * N * N + 3 * N) * (2 * (T / A + 2)) < K

/-! ## 4. Explicit State Relocation (`relocVal`, `relocTup`, `relocMem`) -/

/-- Relocate a single value from `ρ₁` to `ρ₂` according to `RKind`. -/
def relocVal (ρ₁ ρ₂ : Placement) : RKind → (t : Ty) → Val t → Val t
  | .scal _, _, v => v
  | .ptr r _, .bits 64, v => v + ρ₁.delta ρ₂ r
  | .hdr r _ _ _, .bits 64, v => v + ρ₁.delta ρ₂ r
  | .optPtr r _, .bits 64, v => if v == 0#64 then 0#64 else v + ρ₁.delta ρ₂ r
  | .optHdr r _, .bits 64, v => if v == 0#64 then 0#64 else v + ρ₁.delta ρ₂ r
  | .optPtrOff r, .bits 64, v => v + ρ₁.delta ρ₂ r
  | .wrapLimit r, .bits 64, _ => BitVec.allOnes 64 - ρ₂.base r
  | .codePtr _ _ _ _, .bits 64, v =>
      match ρ₁.fnOfAddr v with
      | some f => (ρ₂.fnAddr f).getD v
      | none => v
  | .optCodePtr _ _ _ _, .bits 64, v =>
      if v == 0#64 then 0#64
      else match ρ₁.fnOfAddr v with
      | some f => (ρ₂.fnAddr f).getD v
      | none => v
  | _, _, v => v

/-- Relocate a tuple of values from `ρ₁` to `ρ₂`. -/
def relocTup (ρ₁ ρ₂ : Placement) : List RKind → (ts : List Ty) → Tup Val ts → Tup Val ts
  | k :: ks, t :: ts, (v, xs) => (relocVal ρ₁ ρ₂ k t v, relocTup ρ₁ ρ₂ ks ts xs)
  | _, _, xs => xs

/-- Byte value at `(r, off)` of `m₁` relocated from `ρ₁` to `ρ₂`. -/
def relocByteAt (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (m₁ : Mem 64)
    (r : RegionId) (off : Nat) : Option UInt8 :=
  match cfg.struct? r with
  | some sd =>
      let q := off / 8
      match sd.slotKind q with
      | .scal => m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)
      | ck =>
          match loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) with
          | some v₁ =>
              let v₂ := relocVal ρ₁ ρ₂ (RKind.ofCellKind ck) i64 v₁
              (Int.toBytes 8 v₂.toInt)[off % 8]?
          | none => m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)
  | none => m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)

/-- Relocate one region's bytes into a list of `(addr, byte)` entries for `ρ₂`. -/
def relocRegionEntries (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (m₁ : Mem 64)
    (r : RegionId) : List (BitVec 64 × UInt8) :=
  (List.range (ρ₁.size r)).filterMap fun off =>
    (relocByteAt cfg ρ₁ ρ₂ m₁ r off).map fun b => (ρ₂.base r + BitVec.ofNat 64 off, b)

/-- Explicit relocated memory `m₂` at placement `ρ₂` constructed from `m₁` at `ρ₁`. -/
def relocMem (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (m₁ : Mem 64) : Mem 64 :=
  Std.ExtHashMap.ofList <|
    (List.range cfg.numRegions).flatMap (relocRegionEntries cfg ρ₁ ρ₂ m₁)

end

end LeanQbe.T
