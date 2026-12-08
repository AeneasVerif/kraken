/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.WP
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.FrameCalc.Std.RecordSupport
public import LeanQbe.T.Logic.Rep.Tup
import LeanQbe.T.TyLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Representation-Polymorphic Core Bundle (`Logic.Rep.Core`)

Core zero-meta representation-polymorphic scaffolding over `BitVec 64` pointers and `Mem 64`:
* `pureSep` and `aligned`: pure separation assertion (`φ ∧ emp m`) and side-condition alignment.
* `AbiClass`: C++0's 3-class storage/passing ABI (`.regHandle`, `.sroa`, `.memOnly`) with
  `valTys`, `retTys`, `outParamTys`, and two-tier `refTys`.
* `Rep α`: spatial in-memory (`atPtr`) and ABI register/pointer (`argPred`) representation with
  cast-free `retPred`, `retPost`, `refPred`, `Fits`, `stackAllocOk`, `IsPureVal`, `prod`, and
  variadic `RepPack`.
* `BytesRep α`: exact-footprint byte-bijective refinement with `atPtr_to_region`, `of_region`,
  and canonical constructors (`scalar`, `u8`..`u64`, `f32`, `f64`, `ptr`, `bool`, `unit`,
  `mkRegHandle`, `mkSroa`, `mkMemOnly`, `c0Arr`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Rep

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## 1. Core Structures & Exposed Definitions -/

@[expose] public section

/-- Pure separation-logic assertion holding on the empty heap when `φ` holds. -/
def pureSep (φ : Prop) : Mem 64 → Prop :=
  fun m => φ ∧ emp m

/-- Side-condition pointer alignment (`p.toNat % align = 0`), never baked into `Rep.atPtr`. -/
def aligned (p : BitVec 64) (align : Nat) : Prop :=
  p.toNat % align = 0

/-- Round `x` up to the next multiple of `a` (for `0 < a`). -/
def alignUp (x a : Nat) : Nat :=
  ((x + a - 1) / a) * a

/-- Exact mirror of C++0's 3-class ABI (`ClassKind` in `Mangle.lean` and `LowerBase.lean`). -/
inductive AbiClass where
  | regHandle (t : Ty)
  | sroa (ts : List Ty)
  | memOnly
  deriving DecidableEq, Repr, Inhabited

/-- Register signature of a by-value / SROA / by-pointer parameter for `abi`. -/
@[reducible] def AbiClass.valTys : AbiClass → List Ty
  | .regHandle t => [t]
  | .sroa ts     => ts
  | .memOnly     => [i64]

/-- Register signature of a direct return value (empty for `.memOnly`, which uses `outPtr`). -/
@[reducible] def AbiClass.retTys : AbiClass → List Ty
  | .regHandle t => [t]
  | .sroa ts     => ts
  | .memOnly     => []

/-- Extra out-parameter signature for `.memOnly` return values (sret). -/
@[reducible] def AbiClass.outParamTys : AbiClass → List Ty
  | .regHandle _ => []
  | .sroa _      => []
  | .memOnly     => [i64]

/-- Two-tier reference ABI matching `ConstRef.fnParamRefAbiForSig`. -/
@[reducible] def AbiClass.refTys (abi : AbiClass) (isConst aliased : Bool) : List Ty :=
  match abi with
  | .regHandle t => if isConst && !aliased then [t] else [i64]
  | .sroa _      => [i64]
  | .memOnly     => [i64]

/-- Core representation of logical type `α : Type` in `LeanQbe.T` memory and ABI registers. -/
structure Rep (α : Type) where
  /-- SysV LP64 `sizeof(T)` (stride in `T[N]`; `≥ 1` even for empty C++0 classes). -/
  size  : Nat
  /-- SysV LP64 `alignof(T)` (dividing `size`). -/
  align : Nat
  /-- C++0 storage/passing ABI class (`.regHandle`, `.sroa`, or `.memOnly`). -/
  abi   : AbiClass
  /-- In-memory representation of `a : α` at address `p` (purely spatial; may own external heap). -/
  atPtr : BitVec 64 → α → Mem 64 → Prop
  /-- Unified argument representation absorbing `.regHandle`, `.sroa`, and `.memOnly`. -/
  argPred : Tup Val abi.valTys → α → Mem 64 → Prop
  size_pos       : 0 < size
  align_pos      : 0 < align
  align_dvd_size : align ∣ size
  memOnly_argPred : ∀ (h : abi = .memOnly) (vs : Tup Val abi.valTys) (a : α),
    argPred vs a = atPtr (h ▸ vs).1 a

/-- Pointer alignment side condition for `R`. -/
def Rep.alignedPtr {α : Type} (R : Rep α) (p : BitVec 64) : Prop :=
  aligned p R.align

/-- Non-wrapping address-space fit condition for an `n`-element buffer of `R` at `base`. -/
def Rep.Fits {α : Type} (R : Rep α) (base : BitVec 64) (n : Nat) : Prop :=
  R.size * n < 2 ^ 64 ∧ base.toNat + R.size * n ≤ 2 ^ 64

/-- Stack-allocation layout side condition matching `StackAllocOk` (`Expr.stackalloc`). -/
def Rep.stackAllocOk {α : Type} (R : Rep α) : Prop :=
  0 < R.align ∧ R.align ∣ 16 ∧ R.size < 2 ^ 31

/-- True when `R.argPred` asserts zero spatial heap ownership (`emp m`). -/
def Rep.IsPureVal {α : Type} (R : Rep α) : Prop :=
  ∀ vs a m, R.argPred vs a m → emp m

/-- Direct return predicate for `.regHandle` and `.sroa` classes (cast-free structure match). -/
def Rep.retPred {α : Type} (R : Rep α)
    (h : R.abi ≠ .memOnly) : Tup Val R.abi.retTys → α → Mem 64 → Prop :=
  match R with
  | { abi := .regHandle _, argPred := ap, .. } => ap
  | { abi := .sroa _,      argPred := ap, .. } => ap
  | { abi := .memOnly, .. }                    => absurd rfl h

/-- Unified CPS return postcondition handling direct registers and `.memOnly` `outPtr` uniformly. -/
def Rep.retPost {α : Type} (R : Rep α)
    (outPtr : BitVec 64) (P : α → Mem 64 → Prop) : Post R.abi.retTys :=
  match R with
  | { abi := .regHandle _, argPred := ap, .. } => fun r m => ∃ a, (ap r a ⋆ P a) m
  | { abi := .sroa _,      argPred := ap, .. } => fun r m => ∃ a, (ap r a ⋆ P a) m
  | { abi := .memOnly,     atPtr := atP, .. }  => fun _ m => ∃ a, (atP outPtr a ⋆ P a) m

/-- Two-tier `const T&` / `T&` parameter predicate matching `ConstRef.fnParamRefAbiForSig`. -/
def Rep.refPred {α : Type} (R : Rep α) (isConst aliased : Bool) :
    Tup Val (R.abi.refTys isConst aliased) → α → Mem 64 → Prop :=
  match R, isConst, aliased with
  | { abi := .regHandle _, argPred := ap, .. }, true,  false => ap
  | { abi := .regHandle _, atPtr := atP, .. },  true,  true  => fun vs a => atP vs.1 a
  | { abi := .regHandle _, atPtr := atP, .. },  false, _     => fun vs a => atP vs.1 a
  | { abi := .sroa _,      atPtr := atP, .. },  _,     _     => fun vs a => atP vs.1 a
  | { abi := .memOnly,     atPtr := atP, .. },  _,     _     => fun vs a => atP vs.1 a

/-- Right-nested representation pack for variadic argument lists `Ts... args`. -/
inductive RepPack : Type → Type 1
  | nil  : RepPack Unit
  | cons : {α β : Type} → Rep α → RepPack β → RepPack (α × β)

/-- Flattened register signature of a variadic `RepPack`. -/
def RepPack.valTys : {τ : Type} → RepPack τ → List Ty
  | _, .nil       => []
  | _, .cons R ps => R.abi.valTys ++ ps.valTys

/-- Spatial argument predicate of a variadic `RepPack`, splitting tuples via `Tup.split`. -/
def RepPack.argPred :
    {τ : Type} → (P : RepPack τ) → Tup Val P.valTys → τ → Mem 64 → Prop
  | _, .nil,       _,  _  => emp
  | _, .cons R ps, vs, ab =>
    let p := Tup.split vs
    R.argPred p.1 ab.1 ⋆ ps.argPred p.2 ab.2

/-- Exact-footprint byte-bijective representation (scalars, `c0_record_bytes!` structs, `C0Arr`). -/
structure BytesRep (α : Type) extends Rep α where
  toBytes           : α → List UInt8
  fromBytes         : List UInt8 → α
  toBytes_length    : ∀ a, (toBytes a).length = size
  fromBytes_toBytes : ∀ a, fromBytes (toBytes a) = a
  atPtr_eq_bytes    : ∀ p a, atPtr p a = bytes p (toBytes a)
  /-- True when every `size`-byte slice is a canonical encoding (`toBytes (fromBytes bs) = bs`). -/
  surjective        : Bool := false
  toBytes_fromBytes : surjective = true →
    ∀ bs, bs.length = size → toBytes (fromBytes bs) = bs := by intro h; cases h

/-- Little-endian byte encoding of a `LeanQbe.T` value matching `cell (t := t)`. -/
def scalarToBytes (t : Ty) (v : Val t) : List UInt8 :=
  Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt

/-- Little-endian byte decoding of a `LeanQbe.T` value of bit width `t.size`. -/
def scalarFromBytes (t : Ty) (bs : List UInt8) : Val t :=
  ofBits t (BitVec.ofInt t.size (Int.ofBytes bs))

/-- Decode a 1-byte C0 boolean (`0 ↦ false`, nonzero `↦ true`). -/
def boolFromBytes (bs : List UInt8) : Bool :=
  match bs with
  | b :: _ => b != 0
  | []     => false

end

/-! ## 2. Pure Kernel Theorems & Constructor Proof Obligations -/

public section

theorem pureSep_iff {φ : Prop} {m : Mem 64} :
    pureSep φ m ↔ φ ∧ m = ∅ := by
  rw [pureSep, emp_iff]

@[simp] theorem pureSep_sep_l {φ : Prop} {R : Mem 64 → Prop} {m : Mem 64} :
    (pureSep φ ⋆ R) m ↔ φ ∧ R m := by
  rw [show pureSep φ = (fun m => φ ∧ emp m) from rfl, sep_pure_l, emp_sep]

@[simp] theorem pureSep_sep_r {φ : Prop} {P : Mem 64 → Prop} {m : Mem 64} :
    (P ⋆ pureSep φ) m ↔ φ ∧ P m := by
  rw [sep_comm, pureSep_sep_l]

@[simp] theorem pureSep_true : pureSep True = emp := by
  funext m
  exact propext ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

@[simp] theorem pureSep_false : pureSep False = fun _ => False := by
  funext m
  exact propext ⟨fun h => h.1, False.elim⟩

theorem pureSep_and {φ ψ : Prop} :
    pureSep (φ ∧ ψ) = (pureSep φ ⋆ pureSep ψ) := by
  funext m
  apply propext
  rw [pureSep_sep_l]
  dsimp only [pureSep]
  exact ⟨fun ⟨⟨h1, h2⟩, he⟩ => ⟨h1, h2, he⟩, fun ⟨h1, h2, he⟩ => ⟨⟨h1, h2⟩, he⟩⟩

theorem aligned_iff_dvd {p : BitVec 64} {align : Nat} :
    aligned p align ↔ align ∣ p.toNat :=
  Nat.dvd_iff_mod_eq_zero.symm

@[simp] theorem aligned_one (p : BitVec 64) : aligned p 1 :=
  Nat.mod_one _

@[simp] theorem aligned_zero_ptr (align : Nat) : aligned 0#64 align :=
  Nat.zero_mod _

theorem aligned_of_dvd {p : BitVec 64} {a b : Nat} (hdvd : a ∣ b) (hb : aligned p b) :
    aligned p a :=
  aligned_iff_dvd.mpr (Nat.dvd_trans hdvd (aligned_iff_dvd.mp hb))

theorem alignUp_dvd (x a : Nat) : a ∣ alignUp x a :=
  ⟨(x + a - 1) / a, Nat.mul_comm _ _⟩

theorem le_alignUp (x : Nat) {a : Nat} (ha : 0 < a) : x ≤ alignUp x a := by
  dsimp only [alignUp]
  have hdm := Nat.div_add_mod (x + a - 1) a
  have hlt := Nat.mod_lt (x + a - 1) ha
  rw [Nat.mul_comm]
  omega

theorem alignUp_pos {x a : Nat} (hx : 0 < x) (ha : 0 < a) : 0 < alignUp x a :=
  Nat.lt_of_lt_of_le hx (le_alignUp x ha)

theorem lcm_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < Nat.lcm a b := by
  cases h : Nat.lcm a b with
  | zero => rcases Nat.lcm_eq_zero_iff.mp h with rfl | rfl <;> omega
  | succ n => exact Nat.succ_pos n

theorem BytesRep.toBytes_inj {α : Type} (R : BytesRep α) {a₁ a₂ : α}
    (h : R.toBytes a₁ = R.toBytes a₂) : a₁ = a₂ := by
  have h' := congrArg R.fromBytes h
  rwa [R.fromBytes_toBytes, R.fromBytes_toBytes] at h'

theorem BytesRep.atPtr_to_region {α : Type} (R : BytesRep α) {p : BitVec 64} {a : α}
    {m : Mem 64} (hm : R.atPtr p a m) : region p R.size m := by
  rw [R.atPtr_eq_bytes] at hm
  exact ⟨R.toBytes a, R.toBytes_length a, hm.symm⟩

theorem BytesRep.atPtr_to_region_frame {α : Type} (R : BytesRep α) {p : BitVec 64} {a : α}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (R.atPtr p a ⋆ F) m) :
    (region p R.size ⋆ F) m :=
  sep_mono (fun _ => R.atPtr_to_region) hm

theorem BytesRep.of_region_of_surj {α : Type} (R : BytesRep α)
    (hSurj : ∀ bs, bs.length = R.size → R.toBytes (R.fromBytes bs) = bs)
    {p : BitVec 64} {m : Mem 64} (hm : region p R.size m) :
    ∃ a, R.atPtr p a m := by
  obtain ⟨bs, hlen, rfl⟩ := hm
  refine ⟨R.fromBytes bs, ?_⟩
  rw [R.atPtr_eq_bytes, hSurj bs hlen]
  rfl

theorem BytesRep.of_region {α : Type} (R : BytesRep α)
    {p : BitVec 64} {m : Mem 64} (hm : region p R.size m)
    (hSurj : R.surjective = true := by decide) :
    ∃ a, R.atPtr p a m :=
  R.of_region_of_surj (R.toBytes_fromBytes hSurj) hm

theorem BytesRep.of_region_frame {α : Type} (R : BytesRep α)
    {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} (hm : (region p R.size ⋆ F) m)
    (hSurj : R.surjective = true := by decide) :
    ∃ a, (R.atPtr p a ⋆ F) m := by
  obtain ⟨m₁, m₂, hu, hd, hr, hf⟩ := sep_iff.mp hm
  obtain ⟨a, ha⟩ := R.of_region hr hSurj
  exact ⟨a, sep_iff.mpr ⟨m₁, m₂, hu, hd, ha, hf⟩⟩

theorem BytesRep.atPtr_to_bytes_len {α : Type} (R : BytesRep α) (p : BitVec 64) (a : α)
    {m : Mem 64} (hm : R.atPtr p a m) :
    ∃ bs, bs.length = R.size ∧ bytes p bs m ∧ R.fromBytes bs = a := by
  rw [R.atPtr_eq_bytes] at hm
  exact ⟨R.toBytes a, R.toBytes_length a, hm, R.fromBytes_toBytes a⟩

private theorem bv_ofInt_toBytes_setWidth {n b : Nat} (hn : n = 8 * b) (x : BitVec n) :
    BitVec.ofInt n (Int.ofBytes (Int.toBytes b (x.setWidth (8 * b)).toInt)) = x := by
  subst hn
  rw [BitVec.setWidth_eq]
  exact BitVec.ofInt_ofBytes_toBytes (8 * b) b rfl x

private theorem toBytes_ofInt_bv (b : Nat) (x : Int) :
    Int.toBytes b (BitVec.ofInt (8 * b) x).toInt = Int.toBytes b x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ (8 * b) := Int.pow_pos (by decide)
  have hnonneg : (0 : Int) ≤ x % (2 ^ (8 * b) : Int) :=
    Int.emod_nonneg x (Int.ne_of_gt hpos)
  have hx : ((BitVec.ofInt (8 * b) x).toNat : Int) = x % (2 ^ (8 * b) : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg hnonneg
  rw [hx]
  by_cases hmsb : (BitVec.ofInt (8 * b) x).msb = true
  · simp only [hmsb, ↓reduceIte]
    have hpow : (↑(2 ^ (8 * b) : Nat) : Int) = (2 : Int) ^ (8 * b) := Int.natCast_pow 2 (8 * b)
    rw [hpow, Int.sub_emod, Int.emod_self, Int.sub_zero]
    simp only [Int.emod_emod]
  · simp only [hmsb, Bool.false_eq_true, ↓reduceIte, Int.emod_emod]

private theorem toBytes_setWidth_ofInt {n b : Nat} (hn : n = 8 * b) (bs : List UInt8)
    (hbs : bs.length = b) :
    Int.toBytes b ((BitVec.ofInt n (Int.ofBytes bs)).setWidth (8 * b)).toInt = bs := by
  subst hn; subst hbs
  rw [BitVec.setWidth_eq, toBytes_ofInt_bv, Int.toBytes_ofBytes_all]

theorem scalarToBytes_length (t : Ty) (v : Val t) :
    (scalarToBytes t v).length = t.bytes :=
  Int.toBytes_length _ _

theorem scalarFromBytes_toBytes (t : Ty) (h : t.size = 8 * t.bytes) (v : Val t) :
    scalarFromBytes t (scalarToBytes t v) = v := by
  dsimp only [scalarFromBytes, scalarToBytes]
  rw [bv_ofInt_toBytes_setWidth h (toBits t v), ofBits_toBits]

theorem scalarToBytes_fromBytes (t : Ty) (h : t.size = 8 * t.bytes)
    (bs : List UInt8) (hbs : bs.length = t.bytes) :
    scalarToBytes t (scalarFromBytes t bs) = bs := by
  dsimp only [scalarToBytes, scalarFromBytes]
  rw [toBits_ofBits]
  exact toBytes_setWidth_ofInt h bs hbs

theorem boolFromBytes_toBytes (b : Bool) :
    boolFromBytes (scalarToBytes .bool b) = b := by
  cases b <;> decide

theorem nomatch_regHandle_memOnly {t : Ty} {P : Prop} (h : AbiClass.regHandle t = .memOnly) : P :=
  nomatch h

theorem nomatch_sroa_memOnly {ts : List Ty} {P : Prop} (h : AbiClass.sroa ts = .memOnly) : P :=
  nomatch h

theorem memOnly_argPred_refl {α : Type} (atP : BitVec 64 → α → Mem 64 → Prop)
    (h : AbiClass.memOnly = .memOnly) (vs : Tup Val AbiClass.memOnly.valTys) (a : α) :
    atP vs.1 a = atP (h ▸ vs).1 a :=
  rfl

theorem c0Arr_size_pos {s n : Nat} (hs : 0 < s) (hn : 0 < n) : 0 < s * n :=
  Nat.mul_pos hs hn

theorem c0Arr_align_dvd {a s : Nat} (hdvd : a ∣ s) (n : Nat) : a ∣ s * n :=
  Nat.dvd_trans hdvd (Nat.dvd_mul_right s n)

theorem c0Arr_toBytes_fromBytes {α : Type} (R : BytesRep α) (n : Nat)
    (hSurj : R.surjective = true) (bs : List UInt8) (hbs : bs.length = R.size * n) :
    c0ArrToBytes R.toBytes (c0ArrFromBytes R.fromBytes R.size n bs) = bs :=
  c0ArrToBytes_fromBytes R.size n R.toBytes R.fromBytes R.toBytes_length
    (R.toBytes_fromBytes hSurj) bs hbs

theorem prod_size_pos {s₁ a₁ s₂ a₂ : Nat} (ha₁ : 0 < a₁) (hs₂ : 0 < s₂) (ha₂ : 0 < a₂) :
    0 < alignUp (alignUp s₁ a₂ + s₂) (Nat.lcm a₁ a₂) :=
  alignUp_pos (by omega) (lcm_pos ha₁ ha₂)

end

/-! ## 3. Canonical `BytesRep` & `Rep` Constructors -/

@[expose] public section

/-- Build a `.regHandle t` `BytesRep` with `atPtr p a` definitionally `Eq ((toBytes a).At p)`. -/
def BytesRep.mkRegHandle {α : Type} (size align : Nat) (t : Ty) (toReg : α → Val t)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (size_pos : 0 < size) (align_pos : 0 < align) (align_dvd_size : align ∣ size)
    (toBytes_length : ∀ a, (toBytes a).length = size)
    (fromBytes_toBytes : ∀ a, fromBytes (toBytes a) = a)
    (surjective : Bool := false)
    (toBytes_fromBytes : surjective = true →
      ∀ bs, bs.length = size → toBytes (fromBytes bs) = bs := by intro h; cases h) :
    BytesRep α where
  size := size
  align := align
  abi := .regHandle t
  atPtr := fun p a => Eq ((toBytes a).At p)
  argPred := fun vs a => pureSep (vs.1 = toReg a)
  size_pos := size_pos
  align_pos := align_pos
  align_dvd_size := align_dvd_size
  memOnly_argPred := fun h _ _ => nomatch_regHandle_memOnly h
  toBytes := toBytes
  fromBytes := fromBytes
  toBytes_length := toBytes_length
  fromBytes_toBytes := fromBytes_toBytes
  atPtr_eq_bytes := fun _ _ => rfl
  surjective := surjective
  toBytes_fromBytes := toBytes_fromBytes

/-- Build an `.sroa ts` `BytesRep` whose `atPtr p a` is definitionally `Eq ((toBytes a).At p)`. -/
def BytesRep.mkSroa {α : Type} (size align : Nat) (ts : List Ty) (toRegs : α → Tup Val ts)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (size_pos : 0 < size) (align_pos : 0 < align) (align_dvd_size : align ∣ size)
    (toBytes_length : ∀ a, (toBytes a).length = size)
    (fromBytes_toBytes : ∀ a, fromBytes (toBytes a) = a)
    (surjective : Bool := false)
    (toBytes_fromBytes : surjective = true →
      ∀ bs, bs.length = size → toBytes (fromBytes bs) = bs := by intro h; cases h) :
    BytesRep α where
  size := size
  align := align
  abi := .sroa ts
  atPtr := fun p a => Eq ((toBytes a).At p)
  argPred := fun vs a => pureSep (vs = toRegs a)
  size_pos := size_pos
  align_pos := align_pos
  align_dvd_size := align_dvd_size
  memOnly_argPred := fun h _ _ => nomatch_sroa_memOnly h
  toBytes := toBytes
  fromBytes := fromBytes
  toBytes_length := toBytes_length
  fromBytes_toBytes := fromBytes_toBytes
  atPtr_eq_bytes := fun _ _ => rfl
  surjective := surjective
  toBytes_fromBytes := toBytes_fromBytes

/-- Build a `.memOnly` `BytesRep` whose `atPtr p a` is definitionally `Eq ((toBytes a).At p)`. -/
def BytesRep.mkMemOnly {α : Type} (size align : Nat)
    (toBytes : α → List UInt8) (fromBytes : List UInt8 → α)
    (size_pos : 0 < size) (align_pos : 0 < align) (align_dvd_size : align ∣ size)
    (toBytes_length : ∀ a, (toBytes a).length = size)
    (fromBytes_toBytes : ∀ a, fromBytes (toBytes a) = a)
    (surjective : Bool := false)
    (toBytes_fromBytes : surjective = true →
      ∀ bs, bs.length = size → toBytes (fromBytes bs) = bs := by intro h; cases h) :
    BytesRep α where
  size := size
  align := align
  abi := .memOnly
  atPtr := fun p a => Eq ((toBytes a).At p)
  argPred := fun vs a => Eq ((toBytes a).At vs.1)
  size_pos := size_pos
  align_pos := align_pos
  align_dvd_size := align_dvd_size
  memOnly_argPred := memOnly_argPred_refl (fun p a => Eq ((toBytes a).At p))
  toBytes := toBytes
  fromBytes := fromBytes
  toBytes_length := toBytes_length
  fromBytes_toBytes := fromBytes_toBytes
  atPtr_eq_bytes := fun _ _ => rfl
  surjective := surjective
  toBytes_fromBytes := toBytes_fromBytes

/-- Canonical byte-width scalar `BytesRep (Val t)` with `atPtr := cell (t := t)` definitionally. -/
def BytesRep.scalar (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes) :
    BytesRep (Val t) where
  size := t.bytes
  align := t.bytes
  abi := .regHandle t
  atPtr := cell (t := t)
  argPred := fun vs a => pureSep (vs.1 = a)
  size_pos := hpos
  align_pos := hpos
  align_dvd_size := Nat.dvd_refl t.bytes
  memOnly_argPred := fun hm _ _ => nomatch_regHandle_memOnly hm
  toBytes := scalarToBytes t
  fromBytes := scalarFromBytes t
  toBytes_length := scalarToBytes_length t
  fromBytes_toBytes := scalarFromBytes_toBytes t h
  atPtr_eq_bytes := fun _ _ => rfl
  surjective := true
  toBytes_fromBytes := fun _ => scalarToBytes_fromBytes t h

def BytesRep.u8  : BytesRep (BitVec 8)  := BytesRep.scalar i8  rfl (by decide)
def BytesRep.u16 : BytesRep (BitVec 16) := BytesRep.scalar i16 rfl (by decide)
def BytesRep.u32 : BytesRep (BitVec 32) := BytesRep.scalar i32 rfl (by decide)
def BytesRep.u64 : BytesRep (BitVec 64) := BytesRep.scalar i64 rfl (by decide)
def BytesRep.f32 : BytesRep (BitVec 32) := BytesRep.scalar LeanQbe.T.f32 rfl (by decide)
def BytesRep.f64 : BytesRep (BitVec 64) := BytesRep.scalar LeanQbe.T.f64 rfl (by decide)
def BytesRep.ptr : BytesRep (BitVec 64) := BytesRep.u64

/-- C0 1-byte zero-extended boolean `BytesRep Bool` (`atPtr := cell (t := .bool)`). -/
def BytesRep.bool : BytesRep Bool where
  size := 1
  align := 1
  abi := .regHandle .bool
  atPtr := cell (t := .bool)
  argPred := fun vs a => pureSep (vs.1 = a)
  size_pos := Nat.zero_lt_one
  align_pos := Nat.zero_lt_one
  align_dvd_size := Nat.dvd_refl 1
  memOnly_argPred := fun hm _ _ => nomatch_regHandle_memOnly hm
  toBytes := scalarToBytes .bool
  fromBytes := boolFromBytes
  toBytes_length := scalarToBytes_length .bool
  fromBytes_toBytes := boolFromBytes_toBytes
  atPtr_eq_bytes := fun _ _ => rfl

/-- Empty stateless C++0 struct `BytesRep Unit` (`size = 1`, `align = 1`, dummy `i8` regHandle). -/
def BytesRep.unit : BytesRep Unit where
  size := 1
  align := 1
  abi := .regHandle i8
  atPtr := fun p _ => bytes p [0]
  argPred := fun _ _ => pureSep True
  size_pos := Nat.zero_lt_one
  align_pos := Nat.zero_lt_one
  align_dvd_size := Nat.dvd_refl 1
  memOnly_argPred := fun hm _ _ => nomatch_regHandle_memOnly hm
  toBytes := fun _ => [0]
  fromBytes := fun _ => ()
  toBytes_length := fun _ => rfl
  fromBytes_toBytes := fun _ => rfl
  atPtr_eq_bytes := fun _ _ => rfl

/-- Lift an element `BytesRep α` to fixed-size array `BytesRep (C0Arr α n)` (`0 < n`). -/
def BytesRep.c0Arr {α : Type} (R : BytesRep α) (n : Nat) (hn : 0 < n) :
    BytesRep (C0Arr α n) :=
  BytesRep.mkMemOnly
    (R.size * n) R.align
    (c0ArrToBytes R.toBytes)
    (c0ArrFromBytes R.fromBytes R.size n)
    (c0Arr_size_pos R.size_pos hn)
    R.align_pos
    (c0Arr_align_dvd R.align_dvd_size n)
    (c0ArrToBytes_length R.size n R.toBytes R.toBytes_length)
    (c0ArrFromBytes_toBytes R.size n R.toBytes R.fromBytes R.toBytes_length R.fromBytes_toBytes)
    R.surjective
    (c0Arr_toBytes_fromBytes R n)

abbrev Rep.u8   : Rep (BitVec 8)  := BytesRep.u8.toRep
abbrev Rep.u16  : Rep (BitVec 16) := BytesRep.u16.toRep
abbrev Rep.u32  : Rep (BitVec 32) := BytesRep.u32.toRep
abbrev Rep.u64  : Rep (BitVec 64) := BytesRep.u64.toRep
abbrev Rep.f32  : Rep (BitVec 32) := BytesRep.f32.toRep
abbrev Rep.f64  : Rep (BitVec 64) := BytesRep.f64.toRep
abbrev Rep.ptr  : Rep (BitVec 64) := BytesRep.ptr.toRep
abbrev Rep.bool : Rep Bool        := BytesRep.bool.toRep
abbrev Rep.unit : Rep Unit        := BytesRep.unit.toRep

/-- Product representation pairing `R₁ : Rep α` and `R₂ : Rep β` with LP64 padding & SROA args. -/
def Rep.prod {α β : Type} (R₁ : Rep α) (R₂ : Rep β) : Rep (α × β) :=
  let al := Nat.lcm R₁.align R₂.align
  let off₂ := alignUp R₁.size R₂.align
  let sz := alignUp (off₂ + R₂.size) al
  { size := sz
    align := al
    abi := .sroa (R₁.abi.valTys ++ R₂.abi.valTys)
    atPtr := fun p ab =>
      R₁.atPtr p ab.1 ⋆
      region (p + BitVec.ofNat 64 R₁.size) (off₂ - R₁.size) ⋆
      R₂.atPtr (p + BitVec.ofNat 64 off₂) ab.2 ⋆
      region (p + BitVec.ofNat 64 (off₂ + R₂.size)) (sz - (off₂ + R₂.size))
    argPred := fun vs ab =>
      let sp := Tup.split vs
      R₁.argPred sp.1 ab.1 ⋆ R₂.argPred sp.2 ab.2
    size_pos := prod_size_pos R₁.align_pos R₂.size_pos R₂.align_pos
    align_pos := lcm_pos R₁.align_pos R₂.align_pos
    align_dvd_size := alignUp_dvd (off₂ + R₂.size) al
    memOnly_argPred := fun hm _ _ => nomatch_sroa_memOnly hm }

end

/-! ## 4. Derived Laws on Canonical Representations -/

public section

theorem BytesRep.scalar_isPureVal (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes) :
    (BytesRep.scalar t h hpos).toRep.IsPureVal :=
  fun _ _ _ hm => hm.2

theorem BytesRep.bool_isPureVal : Rep.bool.IsPureVal :=
  fun _ _ _ hm => hm.2

theorem BytesRep.unit_isPureVal : Rep.unit.IsPureVal :=
  fun _ _ _ hm => hm.2

theorem Rep.prod_isPureVal {α β : Type} {R₁ : Rep α} {R₂ : Rep β}
    (h₁ : R₁.IsPureVal) (h₂ : R₂.IsPureVal) : (R₁.prod R₂).IsPureVal := by
  intro vs ab m hm
  obtain ⟨m₁, m₂, rfl, _, hm₁, hm₂⟩ := sep_iff.mp hm
  rw [emp_iff.mp (h₁ _ _ _ hm₁), emp_iff.mp (h₂ _ _ _ hm₂)]
  rw [emp_iff]
  exact Std.ExtHashMap.ext_getElem? fun k => by
    simp [Std.ExtHashMap.union_eq]

@[simp] theorem Rep.prod_argPred_append {α β : Type} (R₁ : Rep α) (R₂ : Rep β)
    (vs₁ : Tup Val R₁.abi.valTys) (vs₂ : Tup Val R₂.abi.valTys) (a : α) (b : β) :
    (R₁.prod R₂).argPred (vs₁.append vs₂) (a, b) = (R₁.argPred vs₁ a ⋆ R₂.argPred vs₂ b) := by
  dsimp only [Rep.prod]
  rw [Tup.split_append]

@[simp] theorem RepPack.argPred_cons_append {α β : Type} (R : Rep α) (ps : RepPack β)
    (vs₁ : Tup Val R.abi.valTys) (vs₂ : Tup Val ps.valTys) (a : α) (b : β) :
    (RepPack.cons R ps).argPred (vs₁.append vs₂) (a, b) =
      (R.argPred vs₁ a ⋆ ps.argPred vs₂ b) := by
  dsimp only [RepPack.argPred]
  rw [Tup.split_append]

end

end LeanQbe.T.Rep
