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

/-- Upper slack budget (`2^40` bytes) for wrap-free bounded pointer arithmetic (Ext-4). -/
def relocSlack : Nat := 2 ^ 40

/-- Maximum total size across all regions (`2^61` bytes) in `ValidPlacement`. -/
def relocMaxTotalSize : Nat := 2 ^ 61

/-- Region identifier (`0 .. cfg.numRegions - 1`). -/
abbrev RegionId := Nat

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
  deriving DecidableEq, Repr, Inhabited

/-- Ext-2 scalar field value-range invariant on bytes `[off, off + width)` of a struct block. -/
structure FieldRange where
  off : Nat
  width : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Layout of a typed struct region (`ptrCells` keyed by 8-byte slot index `q = off / 8`). -/
structure StructDesc where
  size : Nat
  ptrCells : Trie CellKind := .empty
  fieldRanges : List FieldRange := []
  deriving DecidableEq, Repr, Inhabited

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
  deriving DecidableEq, Repr, Inhabited

/-- Static region structure configuration shared by checker and lock-step semantics. -/
structure RelocCfg where
  regions : List RegionSpec
  deriving DecidableEq, Repr, Inhabited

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
  deriving DecidableEq, Repr, Inhabited

/-- Boundedness level for a pointer into region `r`. -/
inductive PtrBnd where
  /-- Arbitrary pointer arithmetic `v₂ = v₁ + δ r`. -/
  | unbnd
  /-- Bounded offset `lo ≤ off ≤ ρ.size r + slack` (`slack ≤ relocSlack`). -/
  | bnd (lo slack : Nat)
  /-- Strictly inside region: `0 ≤ off < ρ.size r`. -/
  | strictInReg
  deriving DecidableEq, Repr, Inhabited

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
  deriving DecidableEq, Repr, Inhabited

/-- Convert a struct `CellKind` into the corresponding SSA `RKind`. -/
def RKind.ofCellKind : CellKind → RKind
  | .scal => .scal .any
  | .ptr r false => .ptr r .unbnd
  | .ptr r true => .ptr r (.bnd 0 0)
  | .ptrSlack r sl => .ptr r (.bnd 0 sl)
  | .optPtr r bnd => .optPtr r bnd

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
  | _, _ => none

/-- Function-level relocation signature specifying argument and return `RKind`s. -/
structure RelocSig where
  argKinds : List RKind
  retKinds : List RKind
  deriving DecidableEq, Repr, Inhabited

/-! ## 2. Placements, `ValidPlacement`, and `GoodPair` -/

/-- Concrete memory placement assigning a base address and byte size to each region. -/
structure Placement where
  base : RegionId → BitVec 64
  size : RegionId → Nat

/-- Relative displacement of region `r` from placement `ρ₁` to `ρ₂` in `BitVec 64`. -/
def Placement.delta (ρ₁ ρ₂ : Placement) (r : RegionId) : BitVec 64 :=
  ρ₂.base r - ρ₁.base r

/-- Address `p` lies inside region `r` of placement `ρ` (`[base r, base r + size r)`). -/
def inRegion (ρ : Placement) (r : RegionId) (p : BitVec 64) : Prop :=
  ∃ off < ρ.size r, p = ρ.base r + BitVec.ofNat 64 off

/-- Address `p` lies inside some region `r < cfg.numRegions` of placement `ρ`. -/
def inDom (cfg : RelocCfg) (ρ : Placement) (p : BitVec 64) : Prop :=
  ∃ r < cfg.numRegions, inRegion ρ r p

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

theorem GoodPair.toValidPair {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) : ValidPair cfg ρ₁ ρ₂ :=
  ⟨hg.valid₁, hg.valid₂, hg.sameSize⟩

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

public section

/-! ## 5. Basic Lemmas on `Placement`, `ValidPlacement`, and `GoodPair` -/

theorem Placement.delta_self (ρ : Placement) (r : RegionId) : ρ.delta ρ r = 0 := by
  simp [Placement.delta]

theorem Placement.delta_symm (ρ₁ ρ₂ : Placement) (r : RegionId) :
    ρ₂.delta ρ₁ r = -(ρ₁.delta ρ₂ r) := by
  simp only [Placement.delta]
  bv_omega

theorem Placement.delta_add (ρ₁ ρ₂ ρ₃ : Placement) (r : RegionId) :
    ρ₁.delta ρ₂ r + ρ₂.delta ρ₃ r = ρ₁.delta ρ₃ r := by
  simp only [Placement.delta]
  bv_omega

theorem Placement.base_add_delta (ρ₁ ρ₂ : Placement) (r : RegionId) :
    ρ₁.base r + ρ₁.delta ρ₂ r = ρ₂.base r := by
  simp only [Placement.delta]
  bv_omega

theorem Placement.base_sub_delta (ρ₁ ρ₂ : Placement) (r : RegionId) :
    ρ₂.base r - ρ₁.delta ρ₂ r = ρ₁.base r := by
  simp only [Placement.delta]
  bv_omega

theorem StructDesc.slotKind_ne_scal_bounds {sd : StructDesc} {q : Nat}
    (h : sd.slotKind q ≠ .scal) : 8 * q + 8 ≤ sd.size := by
  unfold StructDesc.slotKind at h
  split at h
  · assumption
  · exact absurd rfl h

theorem ValidPlacement.base_pos {cfg : RelocCfg} {ρ : Placement}
    (hV : ValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions) :
    1 ≤ (ρ.base r).toNat := by
  have hne := hV.nonnull r hr
  have hpos : (ρ.base r).toNat ≠ 0 := by
    intro h0
    apply hne
    exact BitVec.eq_of_toNat_eq (by simpa using h0)
  omega

theorem ValidPlacement.add_ofNat_toNat {cfg : RelocCfg} {ρ : Placement}
    (hV : ValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions)
    {off : Nat} (hoff : off ≤ ρ.size r + relocSlack) :
    (ρ.base r + BitVec.ofNat 64 off).toNat = (ρ.base r).toNat + off := by
  have hfit := hV.fits r hr
  have hlt : off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact Nat.mod_eq_of_lt (by omega)

theorem ValidPlacement.add_ofNat_ne_zero {cfg : RelocCfg} {ρ : Placement}
    (hV : ValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions)
    {off : Nat} (hoff : off ≤ ρ.size r + relocSlack) :
    ρ.base r + BitVec.ofNat 64 off ≠ 0#64 := by
  intro h0
  have hto := congrArg BitVec.toNat h0
  rw [hV.add_ofNat_toNat hr hoff] at hto
  have hpos := hV.base_pos hr
  simp at hto
  omega

theorem ValidPlacement.add_ofNat_inj {cfg : RelocCfg} {ρ : Placement}
    (hV : ValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions)
    {o₁ o₂ : Nat} (h₁ : o₁ ≤ ρ.size r + relocSlack) (h₂ : o₂ ≤ ρ.size r + relocSlack)
    (heq : ρ.base r + BitVec.ofNat 64 o₁ = ρ.base r + BitVec.ofNat 64 o₂) : o₁ = o₂ := by
  have hto := congrArg BitVec.toNat heq
  rw [hV.add_ofNat_toNat hr h₁, hV.add_ofNat_toNat hr h₂] at hto
  omega

private theorem list_le_sum_of_mem : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum
  | _ :: _, _, .head _ => Nat.le_add_right _ _
  | y :: _, _, .tail _ h => Nat.le_trans (list_le_sum_of_mem h) (Nat.le_add_left _ y)

theorem ValidPlacement.size_le_total {cfg : RelocCfg} {ρ : Placement}
    {r : RegionId} (hr : r < cfg.numRegions) :
    ρ.size r ≤ totalRegionSize cfg ρ := by
  unfold totalRegionSize
  have hmem : ρ.size r ∈ (List.range cfg.numRegions).map ρ.size :=
    List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩
  exact list_le_sum_of_mem hmem

theorem RelocCfg.alignLog2_le_max (cfg : RelocCfg) {r : RegionId} (hr : r < cfg.numRegions) :
    cfg.alignLog2 r ≤ cfg.maxAlignLog2 := by
  have hmem : cfg.regionSpec r ∈ cfg.regions := by
    unfold RelocCfg.regionSpec
    have : ∀ (xs : List RegionSpec) (i : Nat), i < xs.length →
        ∃ x, listGet? xs i = some x ∧ x ∈ xs := by
      intro xs
      induction xs with
      | nil => intro _ hi; cases hi
      | cons a as ih =>
        intro i hi
        cases i with
        | zero => exact ⟨a, rfl, List.mem_cons_self⟩
        | succ j =>
          obtain ⟨x, hx, hm⟩ := ih j (Nat.lt_of_succ_lt_succ hi)
          exact ⟨x, hx, List.mem_cons_of_mem _ hm⟩
    obtain ⟨x, hx, hm⟩ := this cfg.regions r hr
    rw [hx]; exact hm
  have hfold : ∀ (xs : List RegionSpec) (init : Nat) (x : RegionSpec),
      x ∈ xs → x.alignLog2 ≤ xs.foldl (fun acc rs => max acc rs.alignLog2) init := by
    intro xs
    induction xs with
    | nil => intro _ _ hm; cases hm
    | cons a as ih =>
      intro init x hm
      have hmono : ∀ (ys : List RegionSpec) (u : Nat),
          u ≤ ys.foldl (fun acc rs => max acc rs.alignLog2) u := by
        intro ys
        induction ys with
        | nil => intro u; exact Nat.le_refl u
        | cons b bs ihb =>
          intro u
          exact Nat.le_trans (Nat.le_max_left u b.alignLog2) (ihb (max u b.alignLog2))
      rcases List.mem_cons.mp hm with rfl | htail
      · exact Nat.le_trans (Nat.le_max_right init x.alignLog2) (hmono as (max init x.alignLog2))
      · exact ih (max init a.alignLog2) x htail
  exact hfold cfg.regions 0 (cfg.regionSpec r) hmem

theorem ValidPlacement.align_dvd_base {cfg : RelocCfg} {ρ : Placement}
    (hV : ValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions)
    {k : Nat} (hk : k ≤ cfg.alignLog2 r) :
    2 ^ k ∣ (ρ.base r).toNat :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (hV.aligned r hr)

theorem dvd_sub_bitvec64 {a b : BitVec 64} {k : Nat} (hk : k ≤ 64)
    (ha : 2 ^ k ∣ a.toNat) (hb : 2 ^ k ∣ b.toNat) :
    2 ^ k ∣ (b - a).toNat := by
  have h64 : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  have hsub : (b - a).toNat = (2 ^ 64 - a.toNat + b.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]
  rw [hsub]
  have hdvd : 2 ^ k ∣ (2 ^ 64 - a.toNat + b.toNat) := by
    refine Nat.dvd_add ?_ hb
    exact Nat.dvd_sub h64 ha
  exact (Nat.dvd_mod_iff h64).mpr hdvd

theorem totalRegionSize_eq_of_sameSize {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r) :
    totalRegionSize cfg ρ₁ = totalRegionSize cfg ρ₂ := by
  unfold totalRegionSize
  congr 1
  apply List.map_congr_left
  intro r hr
  exact hsz r (List.mem_range.mp hr)

theorem ValidPair.align_dvd_delta {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {k : Nat} (hk : k ≤ cfg.alignLog2 r) :
    2 ^ k ∣ (ρ₁.delta ρ₂ r).toNat := by
  have hk64 : k ≤ 64 := Nat.le_trans hk (Nat.le_trans (hvp.valid₁.alignBound r hr) (by decide))
  exact dvd_sub_bitvec64 hk64 (hvp.valid₁.align_dvd_base hr hk) (hvp.valid₂.align_dvd_base hr hk)

theorem GoodPair.align_dvd_delta {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {k : Nat} (hk : k ≤ cfg.alignLog2 r) :
    2 ^ k ∣ (ρ₁.delta ρ₂ r).toNat :=
  hg.toValidPair.align_dvd_delta hr hk

/-- Smart constructor for `GoodPair` deriving `shift_coh₂` from `shift_coh₁`. -/
theorem GoodPair.mk' {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) (hV₂ : ValidPlacement cfg ρ₂)
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hcoh : ∀ r < cfg.numRegions, ∀ r₁ < cfg.numRegions, ∀ r₂ < cfg.numRegions,
      ∀ p : BitVec 64,
        inRegion ρ₁ r₁ p → inRegion ρ₂ r₂ (p + ρ₁.delta ρ₂ r) → r₁ = r ∧ r₂ = r)
    (hnull : ∀ r < cfg.numRegions, ρ₁.delta ρ₂ r ≠ 0 →
      ∀ p : BitVec 64, inDom cfg ρ₁ p → ¬ inDom cfg ρ₂ p) :
    GoodPair cfg ρ₁ ρ₂ where
  valid₁ := hV₁
  valid₂ := hV₂
  sameSize := hsz
  shift_coh₁ := hcoh
  shift_coh₂ := fun r hr r₁ hr₁ r₂ hr₂ p hp₂ hp₁ => by
    have heq : (p - ρ₁.delta ρ₂ r) + ρ₁.delta ρ₂ r = p := by bv_omega
    exact hcoh r hr r₁ hr₁ r₂ hr₂ (p - ρ₁.delta ρ₂ r) hp₁ (by rw [heq]; exact hp₂)
  null_disj := hnull

theorem GoodPair.symm {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) : GoodPair cfg ρ₂ ρ₁ := by
  refine GoodPair.mk' hg.valid₂ hg.valid₁ (fun r hr => (hg.sameSize r hr).symm) ?_ ?_
  · intro r hr r₂ hr₂ r₁ hr₁ p hp₂ hp₁
    have heq : p + ρ₂.delta ρ₁ r = p - ρ₁.delta ρ₂ r := by
      rw [Placement.delta_symm]; bv_omega
    have ⟨h1, h2⟩ := hg.shift_coh₂ r hr r₁ hr₁ r₂ hr₂ p hp₂ (heq ▸ hp₁)
    exact ⟨h2, h1⟩
  · intro r hr hne p hp₂ hp₁
    have hne' : ρ₁.delta ρ₂ r ≠ 0 := by
      intro h0
      apply hne
      rw [Placement.delta_symm, h0]; rfl
    exact hg.null_disj r hr hne' p hp₁ hp₂

/-! ## 6. Constructive Pigeonhole and `V_mid` Chaining Lemma -/

private theorem filter_range_interval_le (K lo hi : Nat) :
    ((List.range K).filter fun i => decide (lo ≤ i ∧ i < hi)).length ≤ hi - lo := by
  have hgen : ∀ (n : Nat),
      ((List.range n).filter fun i => decide (lo ≤ i ∧ i < hi)).length ≤
        min n hi - lo := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil]
      by_cases h : lo ≤ m ∧ m < hi
      · simp only [h, and_self, decide_true, ↓reduceIte, List.length_singleton]
        omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
        omega
  exact Nat.le_trans (hgen K) (by omega)

private theorem div_diff_le (a b A : Nat) (hA : 0 < A) (hle : a ≤ b) :
    (b + A - 1) / A - (a + A - 1) / A ≤ (b - a) / A + 1 := by
  have h1 := Nat.div_add_mod (b + A - 1) A
  have h2 := Nat.mod_lt (b + A - 1) hA
  have h3 := Nat.div_add_mod (a + A - 1) A
  have h4 := Nat.mod_lt (a + A - 1) hA
  have h5 := Nat.div_add_mod (b - a) A
  have h6 := Nat.mod_lt (b - a) hA
  generalize hk : (b + A - 1) / A = k at h1 ⊢
  generalize hj : (a + A - 1) / A = j at h3 ⊢
  generalize hi : (b - a) / A = i at h5 ⊢
  by_cases hok : k - j ≤ i + 1
  · exact hok
  · exfalso
    have hge : j + i + 2 ≤ k := by omega
    have hmul := Nat.mul_le_mul_left A hge
    rw [Nat.mul_add, Nat.mul_add] at hmul
    omega

private theorem div_add_le_add_div (x y A : Nat) (hA : 0 < A) :
    x / A + y / A ≤ (x + y) / A := by
  have h1 := Nat.div_add_mod x A
  have h2 := Nat.div_add_mod y A
  have h3 := Nat.div_add_mod (x + y) A
  have h4 := Nat.mod_lt (x + y) hA
  generalize hq1 : x / A = q1 at h1 ⊢
  generalize hq2 : y / A = q2 at h2 ⊢
  generalize hq3 : (x + y) / A = q3 at h3 ⊢
  by_cases hok : q1 + q2 ≤ q3
  · exact hok
  · exfalso
    have hge : q3 + 1 ≤ q1 + q2 := by omega
    have hmul := Nat.mul_le_mul_left A hge
    rw [Nat.mul_add, Nat.mul_add] at hmul
    omega

private theorem filter_mod_interval_count (A K : Nat) (hA : 0 < A) (hKA : K * A < 2 ^ 64)
    (c : BitVec 64) (w : Nat) :
    (((List.range K).map (· + 1)).filter fun k =>
      decide ((BitVec.ofNat 64 (k * A) - c).toNat < w)).length ≤ w / A + 2 := by
  rw [List.filter_map, List.length_map]
  let c0 := c.toNat
  let hi1 := (min (c0 + w) (2 ^ 64) + A - 1) / A
  let lo1 := (c0 + A - 1) / A
  let hi2 := if 2 ^ 64 < c0 + w then (c0 + w - 2 ^ 64 + A - 1) / A else 0
  have hsub : ∀ i ∈ List.range K,
      ((BitVec.ofNat 64 ((i + 1) * A) - c).toNat < w) →
      (lo1 ≤ i + 1 ∧ i + 1 < hi1) ∨ (0 ≤ i + 1 ∧ i + 1 < hi2) := by
    intro i hi hlt
    have hiK : i + 1 ≤ K := List.mem_range.mp hi
    have hprod_lt : (i + 1) * A < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right A hiK) hKA
    have hval : (BitVec.ofNat 64 ((i + 1) * A) - c).toNat =
        if c0 ≤ (i + 1) * A then (i + 1) * A - c0
        else 2 ^ 64 + (i + 1) * A - c0 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprod_lt]
      have hc0 : c0 < 2 ^ 64 := c.isLt
      split
      · next hle =>
        have : 2 ^ 64 - c0 + (i + 1) * A = 2 ^ 64 + ((i + 1) * A - c0) := by omega
        rw [this, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      · next hlt' =>
        have : 2 ^ 64 - c0 + (i + 1) * A = 2 ^ 64 + (i + 1) * A - c0 := by omega
        rw [this]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hval] at hlt
    split at hlt
    · next hle =>
      left
      constructor
      · have h1 := Nat.div_add_mod (c0 + A - 1) A
        have h2 := Nat.mod_lt (c0 + A - 1) hA
        by_cases hok : lo1 ≤ i + 1
        · exact hok
        · exfalso
          have hge : i + 2 ≤ lo1 := by omega
          have hmul := Nat.mul_le_mul_left A hge
          dsimp only [lo1] at hmul
          have hmul' : A * (i + 2) = (i + 1) * A + A := by
            rw [Nat.mul_comm, show i + 2 = (i + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          omega
      · have hlt_m : (i + 1) * A < min (c0 + w) (2 ^ 64) := by omega
        rcases Nat.lt_or_ge (i + 1) hi1 with hok | hge'
        · exact hok
        · exfalso
          have hmul := Nat.mul_le_mul_right A hge'
          have hdiv : min (c0 + w) (2 ^ 64) ≤ hi1 * A := by
            dsimp only [hi1]
            have h1 := Nat.div_add_mod (min (c0 + w) (2 ^ 64) + A - 1) A
            have h2 := Nat.mod_lt (min (c0 + w) (2 ^ 64) + A - 1) hA
            rw [Nat.mul_comm] at h1
            omega
          omega
    · next hgt =>
      right
      have hgt64 : 2 ^ 64 < c0 + w := by omega
      simp only [hi2, hgt64, ↓reduceIte, Nat.zero_le, true_and]
      have hlt_m : (i + 1) * A < c0 + w - 2 ^ 64 := by omega
      rcases Nat.lt_or_ge (i + 1) ((c0 + w - 2 ^ 64 + A - 1) / A) with hok | hge'
      · exact hok
      · exfalso
        have hmul := Nat.mul_le_mul_right A hge'
        have hdiv : c0 + w - 2 ^ 64 ≤ ((c0 + w - 2 ^ 64 + A - 1) / A) * A := by
          have h1 := Nat.div_add_mod (c0 + w - 2 ^ 64 + A - 1) A
          have h2 := Nat.mod_lt (c0 + w - 2 ^ 64 + A - 1) hA
          rw [Nat.mul_comm] at h1
          omega
        omega
  have hfilt_le : ∀ (xs : List Nat) (p q₁ q₂ : Nat → Bool),
      (∀ x ∈ xs, p x = true → q₁ x = true ∨ q₂ x = true) →
      (xs.filter p).length ≤ (xs.filter q₁).length + (xs.filter q₂).length := by
    intro xs
    induction xs with
    | nil => intros; simp
    | cons x xs ih =>
      intro p q₁ q₂ h
      simp only [List.filter_cons]
      have htail := ih p q₁ q₂ (fun y hy => h y (List.mem_cons_of_mem _ hy))
      cases hp : p x
      · cases q₁ x <;> cases q₂ x <;> simp <;> omega
      · have hq := h x List.mem_cons_self hp
        rcases hq with h1 | h2
        · rw [h1]; cases q₂ x <;> simp <;> omega
        · rw [h2]; cases q₁ x <;> simp <;> omega
  have h1 := hfilt_le (List.range K)
    (fun i => decide ((BitVec.ofNat 64 ((i + 1) * A) - c).toNat < w))
    (fun i => decide (lo1 ≤ i + 1 ∧ i + 1 < hi1))
    (fun i => decide (0 ≤ i + 1 ∧ i + 1 < hi2))
    (fun i hi hp => by
      rcases hsub i hi (of_decide_eq_true hp) with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h))
  have hb1 : ((List.range K).filter fun i => decide (lo1 ≤ i + 1 ∧ i + 1 < hi1)).length ≤
      hi1 - lo1 := by
    have heq : ((List.range K).filter fun i => decide (lo1 ≤ i + 1 ∧ i + 1 < hi1)) =
        ((List.range K).filter fun i => decide (lo1 - 1 ≤ i ∧ i < hi1 - 1)) := by
      apply List.filter_congr
      intro i _
      simp only [decide_eq_decide]
      omega
    rw [heq]
    have hle := filter_range_interval_le K (lo1 - 1) (hi1 - 1)
    have hlo : lo1 ≤ hi1 → (hi1 - 1) - (lo1 - 1) ≤ hi1 - lo1 := by omega
    by_cases hcmp : lo1 ≤ hi1
    · exact Nat.le_trans hle (hlo hcmp)
    · have : (hi1 - 1) - (lo1 - 1) = 0 := by omega
      omega
  have hb2 : ((List.range K).filter fun i => decide (0 ≤ i + 1 ∧ i + 1 < hi2)).length ≤
      hi2 := by
    have heq : ((List.range K).filter fun i => decide (0 ≤ i + 1 ∧ i + 1 < hi2)) =
        ((List.range K).filter fun i => decide (0 ≤ i ∧ i < hi2 - 1)) := by
      apply List.filter_congr
      intro i _
      simp only [decide_eq_decide]
      omega
    rw [heq]
    exact Nat.le_trans (filter_range_interval_le K 0 (hi2 - 1)) (by omega)
  have harith : (hi1 - lo1) + hi2 ≤ w / A + 2 := by
    dsimp only [hi1, lo1, hi2]
    have hc0 : c0 < 2 ^ 64 := c.isLt
    split
    · next hgt64 =>
      have hmin : min (c0 + w) (2 ^ 64) = 2 ^ 64 := Nat.min_eq_right (Nat.le_of_lt hgt64)
      rw [hmin]
      have hd1 := div_diff_le c0 (2 ^ 64) A hA (Nat.le_of_lt hc0)
      have hd2 : (c0 + w - 2 ^ 64 + A - 1) / A ≤ (c0 + w - 2 ^ 64) / A + 1 := by
        have h := div_diff_le 0 (c0 + w - 2 ^ 64) A hA (Nat.zero_le _)
        have h0 : (0 + A - 1) / A = 0 := Nat.div_eq_of_lt (by omega)
        rw [h0, Nat.sub_zero, Nat.sub_zero] at h
        exact h
      have hsum := div_add_le_add_div (2 ^ 64 - c0) (c0 + w - 2 ^ 64) A hA
      have hweq : (2 ^ 64 - c0) + (c0 + w - 2 ^ 64) = w := by omega
      rw [hweq] at hsum
      omega
    · next hle64 =>
      have hmin : min (c0 + w) (2 ^ 64) = c0 + w := Nat.min_eq_left (Nat.le_of_not_lt hle64)
      rw [hmin]
      have hd1 := div_diff_le c0 (c0 + w) A hA (Nat.le_add_right c0 w)
      have hweq : c0 + w - c0 = w := by omega
      rw [hweq] at hd1
      omega
  exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add hb1 hb2) harith)

/-- Constructive pigeonhole: given any finite list of forbidden modular intervals `(c, w)` in
`BitVec 64` whose covered `A`-grid points sum to `< K`, there exists `k ∈ [1, K]` such that
`BitVec.ofNat 64 (k * A)` avoids every forbidden interval. -/
theorem exists_grid_avoiding (A K : Nat) (hA : 0 < A) (hKA : K * A < 2 ^ 64)
    (forb : List (BitVec 64 × Nat))
    (hcnt : (forb.map (fun p => p.2 / A + 2)).sum < K) :
    ∃ k, 1 ≤ k ∧ k ≤ K ∧
      ∀ p ∈ forb, ¬ ((BitVec.ofNat 64 (k * A) - p.1).toNat < p.2) := by
  let cands := (List.range K).map (· + 1)
  let bad (k : Nat) : Bool :=
    forb.any fun p => decide ((BitVec.ofNat 64 (k * A) - p.1).toNat < p.2)
  have hbad_le : ∀ (fs : List (BitVec 64 × Nat)),
      (cands.filter fun k =>
        fs.any fun p => decide ((BitVec.ofNat 64 (k * A) - p.1).toNat < p.2)).length ≤
      (fs.map fun p => p.2 / A + 2).sum := by
    intro fs
    induction fs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsplit : ∀ (xs : List Nat) (f g : Nat → Bool),
          (xs.filter fun x => f x || g x).length ≤
            (xs.filter f).length + (xs.filter g).length := by
        intro xs f g
        induction xs with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.filter_cons]
          cases f x <;> cases g x <;> simp <;> omega
      have hs := hsplit cands
        (fun k => decide ((BitVec.ofNat 64 (k * A) - p.1).toNat < p.2))
        (fun k => ps.any fun q => decide ((BitVec.ofNat 64 (k * A) - q.1).toNat < q.2))
      have hp := filter_mod_interval_count A K hA hKA p.1 p.2
      exact Nat.le_trans hs (Nat.add_le_add hp ih)
  have hgood_pos : 0 < (cands.filter fun k => !bad k).length := by
    have hpart : (cands.filter bad).length + (cands.filter fun k => !bad k).length =
        cands.length := by
      have haux : ∀ (xs : List Nat) (f : Nat → Bool),
          (xs.filter f).length + (xs.filter fun x => !f x).length = xs.length := by
        intro xs f
        induction xs with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.filter_cons]
          cases f x <;> simp <;> omega
      exact haux cands bad
    have hclen : cands.length = K := by simp [cands]
    have hble := hbad_le forb
    dsimp only [bad] at hpart ⊢
    omega
  cases hfilt : cands.filter (fun k => !bad k) with
  | nil => rw [hfilt] at hgood_pos; cases hgood_pos
  | cons k ks =>
    have hmem : k ∈ cands.filter (fun k => !bad k) := by rw [hfilt]; exact List.mem_cons_self
    rw [List.mem_filter] at hmem
    obtain ⟨hcand, hnbad⟩ := hmem
    rw [List.mem_map] at hcand
    obtain ⟨i, hi, rfl⟩ := hcand
    have hiK := List.mem_range.mp hi
    refine ⟨i + 1, by omega, by omega, fun p hp hlt => ?_⟩
    have hany : bad (i + 1) = true := List.any_eq_true.mpr ⟨p, hp, decide_eq_true hlt⟩
    rw [hany] at hnbad
    cases hnbad

private theorem bv64_add_neg (x : BitVec 64) : x + -x = 0#64 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv64_neg_add (x : BitVec 64) : -x + x = 0#64 := by
  rw [BitVec.add_comm, bv64_add_neg]

private theorem bv64_neg_sub (x y : BitVec 64) : -(x - y) = -x + y := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.neg_neg]

private theorem bv64_add_sub_cancel (x y : BitVec 64) : (x + y) - y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv64_add_neg, BitVec.add_zero]

private theorem bv64_base_shift (b1 b2 o : BitVec 64) :
    b1 + o + (b2 - b1) = b2 + o := by
  rw [BitVec.sub_eq_add_neg]
  calc b1 + o + (b2 + -b1) = (b1 + -b1) + (b2 + o) := by ac_rfl
    _ = 0#64 + (b2 + o) := by rw [bv64_add_neg]
    _ = b2 + o := BitVec.zero_add _

private theorem bv64_base_unshift (b1 b2 o : BitVec 64) :
    b2 + o - (b2 - b1) = b1 + o := by
  rw [BitVec.sub_eq_add_neg, bv64_neg_sub]
  calc b2 + o + (-b2 + b1) = (b2 + -b2) + (b1 + o) := by ac_rfl
    _ = 0#64 + (b1 + o) := by rw [bv64_add_neg]
    _ = b1 + o := BitVec.zero_add _

private theorem bv64_mod_rearr1 (bm b2 a1 a2 o1 o2 : BitVec 64)
    (h : a1 + o1 + (bm - a2) = b2 + o2) :
    bm + o1 = (b2 + (a2 - a1)) + o2 := by
  have h1 := congrArg (· + (a2 + -a1)) h
  rw [BitVec.sub_eq_add_neg] at h1 ⊢
  have hl : a1 + o1 + (bm + -a2) + (a2 + -a1) = bm + o1 := by
    calc a1 + o1 + (bm + -a2) + (a2 + -a1)
        = (a1 + -a1) + ((-a2 + a2) + (bm + o1)) := by ac_rfl
      _ = 0#64 + (0#64 + (bm + o1)) := by rw [bv64_add_neg, bv64_neg_add]
      _ = bm + o1 := by simp
  have hr : b2 + o2 + (a2 + -a1) = b2 + (a2 + -a1) + o2 := by ac_rfl
  rw [hl, hr] at h1
  exact h1

private theorem bv64_mod_rearr2 (bm a1 b1 a2 o1 o2 : BitVec 64)
    (h : a1 + o1 + (b1 - a2) = bm + o2) :
    bm + o2 = (a1 + (b1 - a2)) + o1 := by
  rw [← h]; ac_rfl

private theorem bv64_mod_rearr3 (bm b1 a1 a2 o1 o2 : BitVec 64)
    (h : b1 + o1 + (a2 - bm) = a1 + o2) :
    bm + o2 = (b1 + (a2 - a1)) + o1 := by
  have h1 := congrArg (· + (bm + -a1)) h
  rw [BitVec.sub_eq_add_neg] at h1 ⊢
  have hl : b1 + o1 + (a2 + -bm) + (bm + -a1) = b1 + (a2 + -a1) + o1 := by
    calc b1 + o1 + (a2 + -bm) + (bm + -a1)
        = (-bm + bm) + (b1 + (a2 + -a1) + o1) := by ac_rfl
      _ = 0#64 + (b1 + (a2 + -a1) + o1) := by rw [bv64_neg_add]
      _ = b1 + (a2 + -a1) + o1 := BitVec.zero_add _
  have hr : a1 + o2 + (bm + -a1) = bm + o2 := by
    calc a1 + o2 + (bm + -a1) = (a1 + -a1) + (bm + o2) := by ac_rfl
      _ = 0#64 + (bm + o2) := by rw [bv64_add_neg]
      _ = bm + o2 := BitVec.zero_add _
  rw [hl, hr] at h1
  exact h1.symm

private theorem bv64_mod_rearr4 (bm a1 a2 b1 o1 o2 : BitVec 64)
    (h : bm + o1 + (a2 - b1) = a1 + o2) :
    bm + o1 = (a1 - (a2 - b1)) + o2 := by
  have h1 := congrArg (· - (a2 - b1)) h
  rw [bv64_add_sub_cancel] at h1
  rw [h1]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

private theorem mod_interval_of_offsets (b c : BitVec 64) (s₁ s₂ o₁ o₂ : Nat)
    (h1 : o₁ < s₁) (h2 : o₂ < s₂) (hsum : s₁ + s₂ < 2 ^ 64)
    (heq : b + BitVec.ofNat 64 o₁ = c + BitVec.ofNat 64 o₂) :
    (b - (c - BitVec.ofNat 64 s₁)).toNat < s₁ + s₂ := by
  have hdiff : b - (c - BitVec.ofNat 64 s₁) = BitVec.ofNat 64 (s₁ + o₂ - o₁) := by
    have h_o : BitVec.ofNat 64 (s₁ + o₂ - o₁) + BitVec.ofNat 64 o₁ =
        BitVec.ofNat 64 s₁ + BitVec.ofNat 64 o₂ := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1; omega
    have hadd : (b - (c - BitVec.ofNat 64 s₁)) + BitVec.ofNat 64 o₁ =
        BitVec.ofNat 64 (s₁ + o₂ - o₁) + BitVec.ofNat 64 o₁ := by
      rw [h_o, BitVec.sub_eq_add_neg, bv64_neg_sub]
      calc b + (-c + BitVec.ofNat 64 s₁) + BitVec.ofNat 64 o₁
          = (b + BitVec.ofNat 64 o₁) + (-c + BitVec.ofNat 64 s₁) := by ac_rfl
        _ = (c + BitVec.ofNat 64 o₂) + (-c + BitVec.ofNat 64 s₁) := by rw [heq]
        _ = (c + -c) + (BitVec.ofNat 64 s₁ + BitVec.ofNat 64 o₂) := by ac_rfl
        _ = 0#64 + (BitVec.ofNat 64 s₁ + BitVec.ofNat 64 o₂) := by rw [bv64_add_neg]
        _ = BitVec.ofNat 64 s₁ + BitVec.ofNat 64 o₂ := BitVec.zero_add _
    have hsub := congrArg (· - BitVec.ofNat 64 o₁) hadd
    simpa [bv64_add_sub_cancel] using hsub
  rw [hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Constructive existence of a completely disjoint intermediate placement `V_mid` between ANY two
valid placements `ρ₁` and `ρ₂` of the same sizes, additionally satisfying `TotalFit cfg ρ_mid`. -/
theorem GoodPair.exists_mid_totalFit {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) (hV₂ : ValidPlacement cfg ρ₂)
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit cfg ρ₁) :
    ∃ ρ_mid : Placement,
      ValidPlacement cfg ρ_mid ∧
      TotalFit cfg ρ_mid ∧
      (∀ r < cfg.numRegions, ρ_mid.size r = ρ₁.size r) ∧
      (∀ p, inDom cfg ρ₁ p → ¬ inDom cfg ρ_mid p) ∧
      (∀ p, inDom cfg ρ_mid p → ¬ inDom cfg ρ₂ p) ∧
      GoodPair cfg ρ₁ ρ_mid ∧ GoodPair cfg ρ_mid ρ₂ := by
  let N := cfg.numRegions
  let A := 2 ^ cfg.maxAlignLog2
  let T := totalRegionSize cfg ρ₁
  let K := (2 ^ 64 - T - relocSlack - 1) / A
  have hA : 0 < A := Nat.pow_pos (by decide)
  have hKA : K * A < 2 ^ 64 := by
    have h1 := Nat.div_add_mod (2 ^ 64 - T - relocSlack - 1) A
    rw [Nat.mul_comm] at h1
    have hT := hfit.1
    dsimp only [K, A, T] at h1 hT ⊢
    omega
  -- Build bases incrementally for `m = 0 .. N`.
  have hbuild : ∀ (m : Nat), m ≤ N →
      ∃ b : RegionId → BitVec 64,
        (∀ r < m, b r ≠ 0 ∧ A ∣ (b r).toNat ∧ (b r).toNat + T + relocSlack < 2 ^ 64) ∧
        (∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → ∀ o₁ < ρ₁.size r₁, ∀ o₂ < ρ₁.size r₂,
          b r₁ + BitVec.ofNat 64 o₁ ≠ b r₂ + BitVec.ofNat 64 o₂) ∧
        (∀ r < m, ∀ j < N, ∀ o₁ < ρ₁.size r, ∀ o₂ < ρ₁.size j,
          b r + BitVec.ofNat 64 o₁ ≠ ρ₁.base j + BitVec.ofNat 64 o₂ ∧
          b r + BitVec.ofNat 64 o₁ ≠ ρ₂.base j + BitVec.ofNat 64 o₂) ∧
        (∀ a < m, ∀ r₁ < N, ∀ r₂ < m, a ≠ r₁ → a ≠ r₂ →
          ∀ o₁ < ρ₁.size r₁, ∀ o₂ < ρ₁.size r₂,
            ρ₁.base r₁ + BitVec.ofNat 64 o₁ + (b a - ρ₁.base a) ≠
              b r₂ + BitVec.ofNat 64 o₂) ∧
        (∀ a < m, ∀ r₁ < m, ∀ r₂ < N, a ≠ r₁ → a ≠ r₂ →
          ∀ o₁ < ρ₁.size r₁, ∀ o₂ < ρ₁.size r₂,
            b r₁ + BitVec.ofNat 64 o₁ + (ρ₂.base a - b a) ≠
              ρ₂.base r₂ + BitVec.ofNat 64 o₂) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩ <;> intro r hr <;> omega
    | succ m ih =>
      obtain ⟨b, hb_v, hb_disj, hb_ext, hb_c1, hb_c2⟩ := ih (Nat.le_of_succ_le hm)
      have hmN : m < N := hm
      have hSm_le : ρ₁.size m ≤ T := ValidPlacement.size_le_total hmN
      -- Forbidden intervals for `b m`:
      let fDisjMid : List (BitVec 64 × Nat) :=
        (List.range m).map fun j => (b j - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size j)
      let fDisj1 : List (BitVec 64 × Nat) :=
        (List.range N).map fun j =>
          (ρ₁.base j - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size j)
      let fDisj2 : List (BitVec 64 × Nat) :=
        (List.range N).map fun j =>
          (ρ₂.base j - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size j)
      -- shift_coh1: a = m, r₂ < m, r₁ < N
      let fC1a : List (BitVec 64 × Nat) :=
        (List.range m).flatMap fun r₂ =>
          (List.range N).map fun r₁ =>
            (b r₂ + (ρ₁.base m - ρ₁.base r₁) - BitVec.ofNat 64 (ρ₁.size r₁),
              ρ₁.size r₁ + ρ₁.size r₂)
      -- shift_coh1: r₂ = m, a < m, r₁ < N
      let fC1b : List (BitVec 64 × Nat) :=
        (List.range m).flatMap fun a =>
          (List.range N).map fun r₁ =>
            (ρ₁.base r₁ + (b a - ρ₁.base a) - BitVec.ofNat 64 (ρ₁.size m),
              ρ₁.size m + ρ₁.size r₁)
      -- shift_coh2: a = m, r₁ < m, r₂ < N
      let fC2a : List (BitVec 64 × Nat) :=
        (List.range m).flatMap fun r₁ =>
          (List.range N).map fun r₂ =>
            (b r₁ + (ρ₂.base m - ρ₂.base r₂) - BitVec.ofNat 64 (ρ₁.size r₂),
              ρ₁.size r₂ + ρ₁.size r₁)
      -- shift_coh2: r₁ = m, a < m, r₂ < N
      let fC2b : List (BitVec 64 × Nat) :=
        (List.range m).flatMap fun a =>
          (List.range N).map fun r₂ =>
            (ρ₂.base r₂ - (ρ₂.base a - b a) - BitVec.ofNat 64 (ρ₁.size m),
              ρ₁.size m + ρ₁.size r₂)
      let forb := fDisjMid ++ fDisj1 ++ fDisj2 ++ fC1a ++ fC1b ++ fC2a ++ fC2b
      -- Bound every forbidden interval's width by `2 * T`, hence cost `≤ 2 * (T / A + 2) + 2`.
      have hterm_le : ∀ w, w ≤ 2 * T → w / A + 2 ≤ 2 * (T / A + 2) := by
        intro w hw
        have h1 : w / A ≤ (2 * T) / A := Nat.div_le_div_right hw
        have h2 : (2 * T) / A ≤ 2 * (T / A) + 1 := by
          have := Nat.div_add_mod T A
          have := Nat.mod_lt T hA
          have := Nat.div_add_mod (2 * T) A
          by_cases hok : (2 * T) / A ≤ 2 * (T / A) + 1
          · exact hok
          · exfalso
            have hge : 2 * (T / A) + 2 ≤ (2 * T) / A := by omega
            have hmul := Nat.mul_le_mul_left A hge
            rw [Nat.mul_add] at hmul
            have hmul2 : A * (2 * (T / A)) = 2 * (A * (T / A)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm A 2, Nat.mul_assoc]
            omega
        omega
      have hmap_le : ∀ (xs : List (BitVec 64 × Nat)),
          (∀ p ∈ xs, p.2 ≤ 2 * T) →
          (xs.map fun p => p.2 / A + 2).sum ≤ xs.length * (2 * (T / A + 2)) := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons x xs ihx =>
          intro h
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 := hterm_le x.2 (h x List.mem_cons_self)
          have h2 := ihx (fun y hy => h y (List.mem_cons_of_mem _ hy))
          omega
      have hall_w : ∀ p ∈ forb, p.2 ≤ 2 * T := by
        intro p hp
        have hsz_le : ∀ j < N, ρ₁.size j ≤ T := fun j hj => ValidPlacement.size_le_total hj
        simp only [forb, List.mem_append] at hp
        rcases hp with (((((h | h) | h) | h) | h) | h) | h
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
          have := hsz_le j (Nat.lt_trans (List.mem_range.mp hj) hmN); omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
          have := hsz_le j (List.mem_range.mp hj); omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
          have := hsz_le j (List.mem_range.mp hj); omega
        · obtain ⟨r₂, hr₂, hr₁m⟩ := List.mem_flatMap.mp h
          obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁m
          have := hsz_le r₂ (Nat.lt_trans (List.mem_range.mp hr₂) hmN)
          have := hsz_le r₁ (List.mem_range.mp hr₁); omega
        · obtain ⟨a, ha, hr₁m⟩ := List.mem_flatMap.mp h
          obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁m
          have := hsz_le r₁ (List.mem_range.mp hr₁); omega
        · obtain ⟨r₁, hr₁, hr₂m⟩ := List.mem_flatMap.mp h
          obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂m
          have := hsz_le r₁ (Nat.lt_trans (List.mem_range.mp hr₁) hmN)
          have := hsz_le r₂ (List.mem_range.mp hr₂); omega
        · obtain ⟨a, ha, hr₂m⟩ := List.mem_flatMap.mp h
          obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂m
          have := hsz_le r₂ (List.mem_range.mp hr₂); omega
      have hlen_forb : forb.length ≤ 4 * N * N + 3 * N := by
        have hflat : ∀ (k : Nat) (f : Nat → List (BitVec 64 × Nat)),
            (∀ i, (f i).length = N) → ((List.range k).flatMap f).length = k * N := by
          intro k f hf
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [List.range_succ, List.flatMap_append, List.length_append, ihk]
            simp [hf, Nat.add_mul]
        have h1 : fDisjMid.length = m := by simp [fDisjMid]
        have h2 : fDisj1.length = N := by simp [fDisj1]
        have h3 : fDisj2.length = N := by simp [fDisj2]
        have h4 : fC1a.length = m * N := hflat m _ (fun _ => by simp)
        have h5 : fC1b.length = m * N := hflat m _ (fun _ => by simp)
        have h6 : fC2a.length = m * N := hflat m _ (fun _ => by simp)
        have h7 : fC2b.length = m * N := hflat m _ (fun _ => by simp)
        have hmN_le : m * N ≤ N * N := Nat.mul_le_mul_right N (Nat.le_of_lt hmN)
        have h4n : 4 * (N * N) = 4 * N * N := (Nat.mul_assoc 4 N N).symm
        simp only [forb, List.length_append, h1, h2, h3, h4, h5, h6, h7]
        omega
      have hcnt : (forb.map fun p => p.2 / A + 2).sum < K := by
        have h1 := hmap_le forb hall_w
        have h2 : forb.length * (2 * (T / A + 2)) ≤ (4 * N * N + 3 * N) * (2 * (T / A + 2)) :=
          Nat.mul_le_mul_right _ hlen_forb
        exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hfit.2
      obtain ⟨k, hk1, hkK, havoid⟩ := exists_grid_avoiding A K hA hKA forb hcnt
      let bm : BitVec 64 := BitVec.ofNat 64 (k * A)
      let b' : RegionId → BitVec 64 := fun r => if r = m then bm else b r
      have hbm_toNat : bm.toNat = k * A := by
        have hlt : k * A < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right A hkK) hKA
        exact Nat.mod_eq_of_lt hlt
      have hbm_fit : bm.toNat + T + relocSlack < 2 ^ 64 := by
        rw [hbm_toNat]
        have h1 : K * A ≤ 2 ^ 64 - T - relocSlack - 1 := by
          have hdiv := Nat.div_add_mod (2 ^ 64 - T - relocSlack - 1) A
          rw [Nat.mul_comm] at hdiv
          dsimp only [K, A, T] at hdiv ⊢
          omega
        have h2 : k * A ≤ K * A := Nat.mul_le_mul_right A hkK
        have hT := hfit.1
        dsimp only [T] at h1 hT
        omega
      have hbm_ne0 : bm ≠ 0 := by
        intro h0
        have h0' := congrArg BitVec.toNat h0
        have hzero : (0 : BitVec 64).toNat = 0 := rfl
        rw [hbm_toNat, hzero] at h0'
        have hpos : 0 < k * A := Nat.mul_pos (by omega) hA
        omega
      have hbm_dvd : A ∣ bm.toNat := by rw [hbm_toNat]; exact ⟨k, Nat.mul_comm k A⟩
      have hsum_lt64 : ∀ j₁ < N, ∀ j₂ < N, ρ₁.size j₁ + ρ₁.size j₂ < 2 ^ 64 := by
        intro j₁ hj₁ j₂ hj₂
        have h1 := ValidPlacement.size_le_total (ρ := ρ₁) hj₁
        have h2 := ValidPlacement.size_le_total (ρ := ρ₁) hj₂
        have hT := hV₁.totalSize
        unfold relocMaxTotalSize at hT
        omega
      refine ⟨b', ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        dsimp only [b']
        by_cases hrm : r = m
        · subst r; simp only [↓reduceIte]; exact ⟨hbm_ne0, hbm_dvd, hbm_fit⟩
        · simp only [hrm, ↓reduceIte]; exact hb_v r (by omega)
      · intro r₁ hr₁ r₂ hr₂ hne o₁ ho₁ o₂ ho₂ heq
        dsimp only [b'] at heq
        by_cases h1 : r₁ = m
        · subst r₁
          have h2 : r₂ ≠ m := Ne.symm hne
          simp only [↓reduceIte, h2] at heq
          have hmem : (b r₂ - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size r₂) ∈ forb := by
            simp only [forb, fDisjMid, List.mem_append, List.mem_map, List.mem_range]
            left; left; left; left; left; left
            exact ⟨r₂, by omega, rfl⟩
          exact havoid _ hmem (mod_interval_of_offsets bm (b r₂) (ρ₁.size m) (ρ₁.size r₂)
            o₁ o₂ ho₁ ho₂ (hsum_lt64 m hmN r₂ (by omega)) heq)
        · by_cases h2 : r₂ = m
          · subst r₂
            simp only [h1, ↓reduceIte] at heq
            have hmem : (b r₁ - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size r₁) ∈ forb := by
              simp only [forb, fDisjMid, List.mem_append, List.mem_map, List.mem_range]
              left; left; left; left; left; left
              exact ⟨r₁, by omega, rfl⟩
            exact havoid _ hmem (mod_interval_of_offsets bm (b r₁) (ρ₁.size m) (ρ₁.size r₁)
              o₂ o₁ ho₂ ho₁ (hsum_lt64 m hmN r₁ (by omega)) heq.symm)
          · simp only [h1, h2, ↓reduceIte] at heq
            exact hb_disj r₁ (by omega) r₂ (by omega) hne o₁ ho₁ o₂ ho₂ heq
      · intro r hr j hj o₁ ho₁ o₂ ho₂
        dsimp only [b']
        by_cases hrm : r = m
        · subst r; simp only [↓reduceIte]
          constructor
          · intro h
            have hmem :
                (ρ₁.base j - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size j) ∈ forb := by
              simp only [forb, fDisj1, List.mem_append, List.mem_map, List.mem_range]
              left; left; left; left; left; right
              exact ⟨j, hj, rfl⟩
            exact havoid _ hmem (mod_interval_of_offsets bm (ρ₁.base j) (ρ₁.size m) (ρ₁.size j)
              o₁ o₂ ho₁ ho₂ (hsum_lt64 m hmN j hj) h)
          · intro h
            have hmem :
                (ρ₂.base j - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size j) ∈ forb := by
              simp only [forb, fDisj2, List.mem_append, List.mem_map, List.mem_range]
              left; left; left; left; right
              exact ⟨j, hj, rfl⟩
            exact havoid _ hmem (mod_interval_of_offsets bm (ρ₂.base j) (ρ₁.size m) (ρ₁.size j)
              o₁ o₂ ho₁ ho₂ (hsum_lt64 m hmN j hj) h)
        · simp only [hrm, ↓reduceIte]; exact hb_ext r (by omega) j hj o₁ ho₁ o₂ ho₂
      · intro a ha r₁ hr₁ r₂ hr₂ hne1 hne2 o₁ ho₁ o₂ ho₂ heq
        dsimp only [b'] at heq
        by_cases ham : a = m
        · subst a
          have hr2m : r₂ ≠ m := Ne.symm hne2
          simp only [↓reduceIte, hr2m] at heq
          have hmem : (b r₂ + (ρ₁.base m - ρ₁.base r₁) - BitVec.ofNat 64 (ρ₁.size r₁),
              ρ₁.size r₁ + ρ₁.size r₂) ∈ forb := by
            simp only [forb, fC1a, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
            left; left; left; right
            exact ⟨r₂, by omega, r₁, hr₁, rfl⟩
          have heq' := bv64_mod_rearr1 bm (b r₂) (ρ₁.base r₁) (ρ₁.base m)
            (BitVec.ofNat 64 o₁) (BitVec.ofNat 64 o₂) heq
          exact havoid _ hmem (mod_interval_of_offsets bm (b r₂ + (ρ₁.base m - ρ₁.base r₁))
            (ρ₁.size r₁) (ρ₁.size r₂) o₁ o₂ ho₁ ho₂ (hsum_lt64 r₁ hr₁ r₂ (by omega)) heq')
        · by_cases hr2m : r₂ = m
          · subst r₂
            simp only [ham, ↓reduceIte] at heq
            have hmem : (ρ₁.base r₁ + (b a - ρ₁.base a) - BitVec.ofNat 64 (ρ₁.size m),
                ρ₁.size m + ρ₁.size r₁) ∈ forb := by
              simp only [forb, fC1b, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              left; left; right
              exact ⟨a, by omega, r₁, hr₁, rfl⟩
            have heq' := bv64_mod_rearr2 bm (ρ₁.base r₁) (b a) (ρ₁.base a)
              (BitVec.ofNat 64 o₁) (BitVec.ofNat 64 o₂) heq
            exact havoid _ hmem (mod_interval_of_offsets bm (ρ₁.base r₁ + (b a - ρ₁.base a))
              (ρ₁.size m) (ρ₁.size r₁) o₂ o₁ ho₂ ho₁ (hsum_lt64 m hmN r₁ hr₁) heq')
          · simp only [ham, hr2m, ↓reduceIte] at heq
            exact hb_c1 a (by omega) r₁ hr₁ r₂ (by omega) hne1 hne2 o₁ ho₁ o₂ ho₂ heq
      · intro a ha r₁ hr₁ r₂ hr₂ hne1 hne2 o₁ ho₁ o₂ ho₂ heq
        dsimp only [b'] at heq
        by_cases ham : a = m
        · subst a
          have hr1m : r₁ ≠ m := Ne.symm hne1
          simp only [↓reduceIte, hr1m] at heq
          have hmem : (b r₁ + (ρ₂.base m - ρ₂.base r₂) - BitVec.ofNat 64 (ρ₁.size r₂),
              ρ₁.size r₂ + ρ₁.size r₁) ∈ forb := by
            simp only [forb, fC2a, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
            left; right
            exact ⟨r₁, by omega, r₂, hr₂, rfl⟩
          have heq' := bv64_mod_rearr3 bm (b r₁) (ρ₂.base r₂) (ρ₂.base m)
            (BitVec.ofNat 64 o₁) (BitVec.ofNat 64 o₂) heq
          exact havoid _ hmem (mod_interval_of_offsets bm (b r₁ + (ρ₂.base m - ρ₂.base r₂))
            (ρ₁.size r₂) (ρ₁.size r₁) o₂ o₁ ho₂ ho₁ (hsum_lt64 r₂ hr₂ r₁ (by omega)) heq')
        · by_cases hr1m : r₁ = m
          · subst r₁
            simp only [ham, ↓reduceIte] at heq
            have hmem : (ρ₂.base r₂ - (ρ₂.base a - b a) - BitVec.ofNat 64 (ρ₁.size m),
                ρ₁.size m + ρ₁.size r₂) ∈ forb := by
              simp only [forb, fC2b, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              right
              exact ⟨a, by omega, r₂, hr₂, rfl⟩
            have heq' := bv64_mod_rearr4 bm (ρ₂.base r₂) (ρ₂.base a) (b a)
              (BitVec.ofNat 64 o₁) (BitVec.ofNat 64 o₂) heq
            exact havoid _ hmem (mod_interval_of_offsets bm (ρ₂.base r₂ - (ρ₂.base a - b a))
              (ρ₁.size m) (ρ₁.size r₂) o₁ o₂ ho₁ ho₂ (hsum_lt64 m hmN r₂ hr₂) heq')
          · simp only [ham, hr1m, ↓reduceIte] at heq
            exact hb_c2 a (by omega) r₁ (by omega) r₂ hr₂ hne1 hne2 o₁ ho₁ o₂ ho₂ heq
  obtain ⟨b, hb_v, hb_disj, hb_ext, hb_c1, hb_c2⟩ := hbuild N (Nat.le_refl N)
  let ρ_mid : Placement := ⟨b, ρ₁.size⟩
  have hV_mid : ValidPlacement cfg ρ_mid := {
    nonnull := fun r hr => (hb_v r hr).1
    alignBound := hV₁.alignBound
    aligned := fun r hr =>
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (cfg.alignLog2_le_max hr)) (hb_v r hr).2.1
    structSize := hV₁.structSize
    fits := fun r hr => by
      have htot := (hb_v r hr).2.2
      have hle := ValidPlacement.size_le_total (ρ := ρ₁) hr
      dsimp only [ρ_mid, T] at htot ⊢; omega
    totalSize := hV₁.totalSize
    disjoint := fun r₁ hr₁ r₂ hr₂ hne p ⟨o₁, ho₁, h1⟩ ⟨o₂, ho₂, h2⟩ =>
      hb_disj r₁ hr₁ r₂ hr₂ hne o₁ ho₁ o₂ ho₂ (h1.symm.trans h2)
  }
  have hTot_mid : TotalFit cfg ρ_mid := fun r hr => (hb_v r hr).2.2
  have hdisj1 : ∀ p, inDom cfg ρ₁ p → ¬ inDom cfg ρ_mid p := by
    intro p ⟨j, hj, o₂, ho₂, hp1⟩ ⟨r, hr, o₁, ho₁, hp2⟩
    exact (hb_ext r hr j hj o₁ ho₁ o₂ ho₂).1 (hp2.symm.trans hp1)
  have hdisj2 : ∀ p, inDom cfg ρ_mid p → ¬ inDom cfg ρ₂ p := by
    intro p ⟨r, hr, o₁, ho₁, hp1⟩ ⟨j, hj, o₂, ho₂, hp2⟩
    rw [← hsz j hj] at ho₂
    exact (hb_ext r hr j hj o₁ ho₁ o₂ ho₂).2 (hp1.symm.trans hp2)
  have hG1 : GoodPair cfg ρ₁ ρ_mid := by
    refine GoodPair.mk' hV₁ hV_mid (fun _ _ => rfl) ?_ (fun _ _ _ p h1 h2 => hdisj1 p h1 h2)
    intro r hr r₁ hr₁ r₂ hr₂ p ⟨o₁, ho₁, hp1⟩ ⟨o₂, ho₂, hp2⟩
    by_cases h1 : r₁ = r
    · subst r₁
      have hsame : inRegion ρ_mid r (p + ρ₁.delta ρ_mid r) := by
        refine ⟨o₁, ho₁, ?_⟩
        rw [hp1]; exact bv64_base_shift (ρ₁.base r) (b r) (BitVec.ofNat 64 o₁)
      by_cases h2 : r₂ = r
      · exact ⟨rfl, h2⟩
      · exact absurd ⟨o₂, ho₂, hp2⟩ (hV_mid.disjoint r hr r₂ hr₂ (Ne.symm h2) _ hsame)
    · by_cases h2 : r₂ = r
      · subst r₂
        have hsame : inRegion ρ₁ r p := by
          refine ⟨o₂, ho₂, ?_⟩
          rw [← bv64_add_sub_cancel p (ρ₁.delta ρ_mid r), hp2]
          exact bv64_base_unshift (ρ₁.base r) (b r) (BitVec.ofNat 64 o₂)
        exact absurd ⟨o₁, ho₁, hp1⟩ (hV₁.disjoint r hr r₁ hr₁ (Ne.symm h1) _ hsame)
      · exfalso
        apply hb_c1 r hr r₁ hr₁ r₂ hr₂ (Ne.symm h1) (Ne.symm h2) o₁ ho₁ o₂ ho₂
        rw [← hp1]; exact hp2
  have hG2 : GoodPair cfg ρ_mid ρ₂ := by
    refine GoodPair.mk' hV_mid hV₂ hsz ?_ (fun _ _ _ p h1 h2 => hdisj2 p h1 h2)
    intro r hr r₁ hr₁ r₂ hr₂ p ⟨o₁, ho₁, hp1⟩ ⟨o₂, ho₂, hp2⟩
    rw [← hsz r₂ hr₂] at ho₂
    by_cases h1 : r₁ = r
    · subst r₁
      have hsame : inRegion ρ₂ r (p + ρ_mid.delta ρ₂ r) := by
        refine ⟨o₁, (hsz r hr) ▸ ho₁, ?_⟩
        rw [hp1]; exact bv64_base_shift (b r) (ρ₂.base r) (BitVec.ofNat 64 o₁)
      by_cases h2 : r₂ = r
      · exact ⟨rfl, h2⟩
      · exact absurd ⟨o₂, (hsz r₂ hr₂) ▸ ho₂, hp2⟩
          (hV₂.disjoint r hr r₂ hr₂ (Ne.symm h2) _ hsame)
    · by_cases h2 : r₂ = r
      · subst r₂
        have hsame : inRegion ρ_mid r p := by
          refine ⟨o₂, ho₂, ?_⟩
          rw [← bv64_add_sub_cancel p (ρ_mid.delta ρ₂ r), hp2]
          exact bv64_base_unshift (b r) (ρ₂.base r) (BitVec.ofNat 64 o₂)
        exact absurd ⟨o₁, ho₁, hp1⟩ (hV_mid.disjoint r hr r₁ hr₁ (Ne.symm h1) _ hsame)
      · exfalso
        apply hb_c2 r hr r₁ hr₁ r₂ hr₂ (Ne.symm h1) (Ne.symm h2) o₁ ho₁ o₂ ho₂
        rw [← hp1]; exact hp2
  exact ⟨ρ_mid, hV_mid, hTot_mid, fun _ _ => rfl, hdisj1, hdisj2, hG1, hG2⟩

/-- Constructive existence of a completely disjoint intermediate placement `V_mid` between ANY two
valid placements `ρ₁` and `ρ₂` of the same sizes, giving two `GoodPair` hops `(ρ₁, ρ_mid)` and
`(ρ_mid, ρ₂)` with `dom(ρ_mid) ∩ dom(ρ₁) = ∅` and `dom(ρ_mid) ∩ dom(ρ₂) = ∅`. -/
theorem GoodPair.exists_mid {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) (hV₂ : ValidPlacement cfg ρ₂)
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit cfg ρ₁) :
    ∃ ρ_mid : Placement,
      ValidPlacement cfg ρ_mid ∧
      (∀ r < cfg.numRegions, ρ_mid.size r = ρ₁.size r) ∧
      (∀ p, inDom cfg ρ₁ p → ¬ inDom cfg ρ_mid p) ∧
      (∀ p, inDom cfg ρ_mid p → ¬ inDom cfg ρ₂ p) ∧
      GoodPair cfg ρ₁ ρ_mid ∧ GoodPair cfg ρ_mid ρ₂ :=
  let ⟨ρ_mid, hV, _, hszm, hd1, hd2, hG1, hG2⟩ := GoodPair.exists_mid_totalFit hV₁ hV₂ hsz hfit
  ⟨ρ_mid, hV, hszm, hd1, hd2, hG1, hG2⟩

end

end LeanQbe.T
