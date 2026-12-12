/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Logic.Rep.Owned
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Reference-Counted RAII Ownership & Lean Object Headers (`Logic.Rep.RcOwned`)

Zero-meta reference-counted ownership abstraction extending `OwnedRep α ρ` for C++0 `obj_ref<T>`
and Lean 4 `lean_object*` runtime values:
* `RcKind`: tagged scalar, persistent (`m_rc = 0`), exclusive (`m_rc = 1`, FBIP), or shared.
* `LeanObjHdr`: 8-byte SysV LP64 Lean runtime header (`rc : BitVec 32`, `csSz : BitVec 16`,
  `other : BitVec 8`, `tag : BitVec 8`) matching `RtState.lean`, with exact 64-bit word packing,
  surjective `BytesRep LeanObjHdr`, and `isPersistent`/`isExcl`/`isShared`/`incRc`/`decRc` laws.
* `RcOwnedRep α ρ`: extends `OwnedRep α ρ` with `isScalar`, `isPersistent`, `isExcl`, `shareRel`,
  and the fundamental RC conservation law `share_drop_cancel`.
* Generic RC contracts (`incValSpec`, `decValSpec`, `copyValSpec`, `exclMutSpec`) and 0-leak
  `RaiiStack` restoration (`inc_dec_zero_leak`).
* Concrete `RcObjHeap β` / `RcObjCellAt` / `rcObjRefOwnedRep` model for `.regHandle i64`
  `obj_ref<T>` with full alloc/inc/dec/FBIP/0-leak lifecycle theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rep

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## 1. Core Exposed Header, Classification & Heap Model Definitions -/

@[expose] public section

/-- Reference-counting ownership kind of a Lean runtime value or `obj_ref<T>` handle. -/
inductive RcKind where
  | scalar
  | persistent
  | excl
  | shared (rc : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- 8-byte SysV LP64 Lean runtime object header matching `LcnfObj.header` in `RtState.lean`
(`m_rc : i32 @0`, `m_cs_sz : u16 @4`, `m_other : u8 @6`, `m_tag : u8 @7`). -/
structure LeanObjHdr where
  rc    : BitVec 32
  csSz  : BitVec 16
  other : BitVec 8
  tag   : BitVec 8
  deriving DecidableEq, Repr, Inhabited

/-- Pack `LeanObjHdr` into its 64-bit little-endian header word. -/
def LeanObjHdr.toWord (h : LeanObjHdr) : BitVec 64 :=
  h.rc.setWidth 64 |||
  (h.csSz.setWidth 64 <<< 32) |||
  (h.other.setWidth 64 <<< 48) |||
  (h.tag.setWidth 64 <<< 56)

/-- Unpack a 64-bit little-endian header word into `LeanObjHdr`. -/
def LeanObjHdr.fromWord (w : BitVec 64) : LeanObjHdr where
  rc    := w.setWidth 32
  csSz  := (w >>> 32).setWidth 16
  other := (w >>> 48).setWidth 8
  tag   := (w >>> 56).setWidth 8

/-- Little-endian 8-byte encoding of `LeanObjHdr`. -/
def LeanObjHdr.toBytes (h : LeanObjHdr) : List UInt8 :=
  scalarToBytes i64 h.toWord

/-- Decode an 8-byte little-endian slice into `LeanObjHdr`. -/
def LeanObjHdr.fromBytes (bs : List UInt8) : LeanObjHdr :=
  LeanObjHdr.fromWord (scalarFromBytes i64 bs)

/-- True when `h.rc = 0` (persistent / statically immortal Lean object). -/
def LeanObjHdr.isPersistent (h : LeanObjHdr) : Bool :=
  h.rc == 0#32

/-- True when `h.rc = 1` (uniquely owned / eligible for FBIP in-place reuse). -/
def LeanObjHdr.isExcl (h : LeanObjHdr) : Bool :=
  h.rc == 1#32

/-- True when `1 < h.rc.toNat && h.rc.toNat < 2 ^ 31` (shared positive `i32` heap object). -/
def LeanObjHdr.isShared (h : LeanObjHdr) : Bool :=
  1 < h.rc.toNat && h.rc.toNat < 2 ^ 31

/-- Classify a heap header into `.persistent` (`rc = 0` or negative `i32` `rc ≥ 2 ^ 31`),
`.excl` (`rc = 1`), or `.shared rc` (`1 < rc < 2 ^ 31`). -/
def LeanObjHdr.kind (h : LeanObjHdr) : RcKind :=
  if h.isPersistent then .persistent
  else if h.isExcl then .excl
  else if h.isShared then .shared h.rc.toNat
  else .persistent

/-- Reference-count increment on `LeanObjHdr` (no-op on persistent `rc = 0` or saturated `i32`
`rc + 1 ≥ 2 ^ 31`). -/
def LeanObjHdr.incRc (h : LeanObjHdr) : LeanObjHdr :=
  if h.rc == 0#32 || !(h.rc.toNat + 1 < 2 ^ 31) then h else { h with rc := h.rc + 1#32 }

/-- Reference-count decrement on `LeanObjHdr` (no-op on persistent `rc = 0` or negative `i32`
`rc ≥ 2 ^ 31`). -/
def LeanObjHdr.decRc (h : LeanObjHdr) : LeanObjHdr :=
  if h.rc == 0#32 || !(h.rc.toNat < 2 ^ 31) then h else { h with rc := h.rc - 1#32 }

/-- True iff `p` is an immediate tagged Lean scalar (`(p &&& 1#64) ≠ 0`). -/
def isTaggedScalar (p : BitVec 64) : Bool :=
  (p &&& 1#64) != 0#64

/-- Encode a 63-bit immediate value as a tagged Lean scalar pointer `(n <<< 1) ||| 1`. -/
def mkTaggedScalar (n : BitVec 63) : BitVec 64 :=
  (n.setWidth 64 <<< 1) ||| 1#64

/-- Reference-counted RAII ownership representation extending `OwnedRep α ρ`. -/
structure RcOwnedRep (α ρ : Type) extends OwnedRep α ρ where
  isScalar              : α → Prop
  isPersistent          : ρ → α → Prop
  isExcl                : ρ → α → Prop
  shareRel              : ρ → α → ρ → Prop
  share_moved_noop      : ∀ r a, movedVal a → shareRel r a r
  share_scalar_noop     : ∀ r a, isScalar a → shareRel r a r
  drop_scalar_noop      : ∀ r a, isScalar a → dropRel r a r
  share_persistent_noop : ∀ r a, isPersistent r a → shareRel r a r
  drop_persistent_noop  : ∀ r a, isPersistent r a → dropRel r a r
  share_drop_cancel     : ∀ r a r', wf r a → shareRel r a r' → dropRel r' a r

/-- One heap-allocated RC object entry pairing `LeanObjHdr` with logical payload `val : β`. -/
structure RcObjEntry (β : Type) where
  hdr : LeanObjHdr
  val : β
  deriving DecidableEq, Repr

/-- Abstract reference-counted object heap (`p ↦ Option (RcObjEntry β)`). -/
abbrev RcObjHeap (β : Type) : Type := BitVec 64 → Option (RcObjEntry β)

def RcObjHeap.empty {β : Type} : RcObjHeap β :=
  fun _ => none

def RcObjHeap.insert {β : Type} (H : RcObjHeap β) (p : BitVec 64) (e : RcObjEntry β) :
    RcObjHeap β :=
  fun q => if q = p then some e else H q

def RcObjHeap.erase {β : Type} (H : RcObjHeap β) (p : BitVec 64) : RcObjHeap β :=
  fun q => if q = p then none else H q

/-- Increment the reference count of heap object `p` (no-op if unmapped or persistent). -/
def RcObjHeap.incAt {β : Type} (H : RcObjHeap β) (p : BitVec 64) : RcObjHeap β :=
  match H p with
  | none => H
  | some e => H.insert p { e with hdr := e.hdr.incRc }

/-- Decrement the reference count of heap object `p` (persistent: no-op; excl: erase; shared:
decrement `rc` by 1 when `rc < 2 ^ 31`). -/
def RcObjHeap.decAt {β : Type} (H : RcObjHeap β) (p : BitVec 64) : RcObjHeap β :=
  match H p with
  | none => H
  | some e =>
    if e.hdr.isPersistent then H
    else if e.hdr.isExcl then H.erase p
    else if e.hdr.rc.toNat < 2 ^ 31 then H.insert p { e with hdr := e.hdr.decRc }
    else H

/-- FBIP in-place payload update on heap object `p` preserving its `LeanObjHdr` unchanged. -/
def RcObjHeap.setVal {β : Type} (H : RcObjHeap β) (p : BitVec 64) (v' : β) : RcObjHeap β :=
  match H p with
  | none => H
  | some e => H.insert p { e with val := v' }

/-- Well-formedness of an `obj_ref<β>` handle `p` against `H : RcObjHeap β` (signed `i32`
`m_rc` overflow-safe bound `rc + 1 < 2 ^ 31`). -/
def RcObjRefWf {β : Type} (H : RcObjHeap β) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨
    ∃ e, H p = some e ∧ e.hdr.rc.toNat + 1 < 2 ^ 31

/-- Classify a handle `p` against `H : RcObjHeap β` (`none` if null or dangling). -/
def RcObjHeap.kindAt {β : Type} (H : RcObjHeap β) (p : BitVec 64) : Option RcKind :=
  if p = 0#64 then none
  else if isTaggedScalar p then some .scalar
  else (H p).map (fun e => e.hdr.kind)

end

/-! ## 2. `LeanObjHdr` Bijection & `RcObjHeap` Proof Obligations -/

public section

theorem LeanObjHdr.fromWord_toWord (h : LeanObjHdr) :
    LeanObjHdr.fromWord h.toWord = h := by
  cases h with
  | mk rc csSz other tag =>
    dsimp only [LeanObjHdr.fromWord]
    congr 1
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [LeanObjHdr.toWord, hi]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h64 : 32 + i < 64 := by omega
      have hge32 : ¬ (32 + i < 32) := by omega
      have h48 : 32 + i < 48 := by omega
      have h56 : 32 + i < 56 := by omega
      have hsub : 32 + i - 32 = i := by omega
      have hsub64 : i < 64 := by omega
      simp [LeanObjHdr.toWord, hi, h64, hge32, h48, h56, hsub, hsub64]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h64 : 48 + i < 64 := by omega
      have hge32 : ¬ (48 + i < 32) := by omega
      have hge48 : ¬ (48 + i < 48) := by omega
      have h56 : 48 + i < 56 := by omega
      have hrc : rc.getLsbD (48 + i) = false := BitVec.getLsbD_of_ge rc _ (by omega)
      have hcs : csSz.getLsbD (48 + i - 32) = false := BitVec.getLsbD_of_ge csSz _ (by omega)
      have hsub48 : 48 + i - 48 = i := by omega
      have hsub64 : i < 64 := by omega
      simp [LeanObjHdr.toWord, hi, h64, hge32, hge48, h56, hrc, hcs, hsub48, hsub64]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h64 : 56 + i < 64 := by omega
      have hge32 : ¬ (56 + i < 32) := by omega
      have hge48 : ¬ (56 + i < 48) := by omega
      have hge56 : ¬ (56 + i < 56) := by omega
      have hrc : rc.getLsbD (56 + i) = false := BitVec.getLsbD_of_ge rc _ (by omega)
      have hcs : csSz.getLsbD (56 + i - 32) = false := BitVec.getLsbD_of_ge csSz _ (by omega)
      have hoth : other.getLsbD (56 + i - 48) = false := BitVec.getLsbD_of_ge other _ (by omega)
      have hsub56 : 56 + i - 56 = i := by omega
      have hsub64 : i < 64 := by omega
      simp [LeanObjHdr.toWord, hi, h64, hge32, hge48, hge56, hrc, hcs, hoth, hsub56, hsub64]

theorem LeanObjHdr.toWord_fromWord (w : BitVec 64) :
    (LeanObjHdr.fromWord w).toWord = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [LeanObjHdr.toWord, LeanObjHdr.fromWord, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hi, decide_true, Bool.true_and]
  by_cases h1 : i < 32
  · have h48 : i < 48 := by omega
    have h56 : i < 56 := by omega
    simp [h1, h48, h56]
  · by_cases h2 : i < 48
    · have h56 : i < 56 := by omega
      have h16 : i - 32 < 16 := by omega
      have h64 : i - 32 < 64 := by omega
      have heq : 32 + (i - 32) = i := by omega
      simp [h1, h2, h56, h16, h64, heq]
    · by_cases h3 : i < 56
      · have h16 : ¬ (i - 32 < 16) := by omega
        have h8 : i - 48 < 8 := by omega
        have h64 : i - 48 < 64 := by omega
        have heq : 48 + (i - 48) = i := by omega
        simp [h1, h2, h3, h16, h8, h64, heq]
      · have h16 : ¬ (i - 32 < 16) := by omega
        have h8a : ¬ (i - 48 < 8) := by omega
        have h8b : i - 56 < 8 := by omega
        have h64 : i - 56 < 64 := by omega
        have heq : 56 + (i - 56) = i := by omega
        simp [h1, h2, h3, h16, h8a, h8b, h64, heq]

theorem LeanObjHdr.toBytes_length (h : LeanObjHdr) :
    h.toBytes.length = 8 :=
  scalarToBytes_length i64 h.toWord

theorem LeanObjHdr.fromBytes_toBytes (h : LeanObjHdr) :
    LeanObjHdr.fromBytes h.toBytes = h := by
  dsimp only [LeanObjHdr.fromBytes, LeanObjHdr.toBytes]
  rw [scalarFromBytes_toBytes i64 rfl h.toWord, LeanObjHdr.fromWord_toWord]

theorem LeanObjHdr.toBytes_fromBytes (bs : List UInt8) (hbs : bs.length = 8) :
    (LeanObjHdr.fromBytes bs).toBytes = bs := by
  dsimp only [LeanObjHdr.toBytes, LeanObjHdr.fromBytes]
  rw [LeanObjHdr.toWord_fromWord, scalarToBytes_fromBytes i64 rfl bs hbs]

private theorem scalarToBytes_bits_eq {n b : Nat} (hb : (Ty.bits n).bytes = b)
    (hn : n = 8 * b) (v : BitVec n) :
    scalarToBytes (.bits n) v = Int.toBytes b v.toInt := by
  subst hn
  dsimp only [scalarToBytes, toBits]
  rw [hb, BitVec.setWidth_eq]

private theorem list_split_8 {α : Type} {bs : List α} (hlen : bs.length = 8) :
    bs = (bs.drop 0).take 4 ++ (bs.drop 4).take 2 ++
      (bs.drop 6).take 1 ++ (bs.drop 7).take 1 := by
  rcases bs with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  rfl

theorem LeanObjHdr.toBytes_eq_fields (h : LeanObjHdr) :
    h.toBytes =
      scalarToBytes i32 h.rc ++ scalarToBytes i16 h.csSz ++
      scalarToBytes i8 h.other ++ scalarToBytes i8 h.tag := by
  have hfw := LeanObjHdr.fromWord_toWord h
  have hrc : c0OverlayGetBv 8 0 4 h.toWord = h.rc := by
    change (h.toWord >>> 0).setWidth 32 = h.rc
    rw [BitVec.ushiftRight_zero]
    exact congrArg LeanObjHdr.rc hfw
  have hcs : c0OverlayGetBv 8 4 2 h.toWord = h.csSz :=
    congrArg LeanObjHdr.csSz hfw
  have hoth : c0OverlayGetBv 8 6 1 h.toWord = h.other :=
    congrArg LeanObjHdr.other hfw
  have htag : c0OverlayGetBv 8 7 1 h.toWord = h.tag :=
    congrArg LeanObjHdr.tag hfw
  have h8 : h.toBytes = Int.toBytes 8 h.toWord.toInt :=
    scalarToBytes_bits_eq (n := 64) (b := 8) rfl rfl h.toWord
  rw [h8, scalarToBytes_bits_eq (n := 32) (b := 4) rfl rfl h.rc,
    scalarToBytes_bits_eq (n := 16) (b := 2) rfl rfl h.csSz,
    scalarToBytes_bits_eq (n := 8) (b := 1) rfl rfl h.other,
    scalarToBytes_bits_eq (n := 8) (b := 1) rfl rfl h.tag]
  rw [list_split_8 (Int.toBytes_length 8 h.toWord.toInt),
    c0Overlay_slice 8 0 4 (by decide) h.toWord,
    c0Overlay_slice 8 4 2 (by decide) h.toWord,
    c0Overlay_slice 8 6 1 (by decide) h.toWord,
    c0Overlay_slice 8 7 1 (by decide) h.toWord,
    hrc, hcs, hoth, htag]

@[simp] theorem LeanObjHdr.incRc_of_persistent {h : LeanObjHdr} (hp : h.isPersistent = true) :
    h.incRc = h := by
  dsimp only [LeanObjHdr.incRc, LeanObjHdr.isPersistent] at hp ⊢
  simp [hp]

@[simp] theorem LeanObjHdr.decRc_of_persistent {h : LeanObjHdr} (hp : h.isPersistent = true) :
    h.decRc = h := by
  dsimp only [LeanObjHdr.decRc, LeanObjHdr.isPersistent] at hp ⊢
  simp [hp]

theorem LeanObjHdr.decRc_incRc (h : LeanObjHdr) (hno : h.rc.toNat + 1 < 2 ^ 31) :
    h.incRc.decRc = h := by
  by_cases h0 : h.rc = 0#32
  · have hp : h.isPersistent = true := by simp [LeanObjHdr.isPersistent, h0]
    rw [LeanObjHdr.incRc_of_persistent hp, LeanObjHdr.decRc_of_persistent hp]
  · have hno32 : h.rc.toNat + 1 < 2 ^ 32 := by omega
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    have haddToNat : (h.rc + 1#32).toNat = h.rc.toNat + 1 := by
      rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt hno32]
    have haddNe0 : h.rc + 1#32 ≠ 0#32 := by
      intro hz
      have htn := congrArg BitVec.toNat hz
      rw [haddToNat] at htn
      change h.rc.toNat + 1 = 0 at htn
      omega
    have hbeq0 : (h.rc == 0#32) = false := beq_false_of_ne h0
    have hbeqAdd : ((h.rc + 1#32) == 0#32) = false := beq_false_of_ne haddNe0
    have haddLt : (h.rc + 1#32).toNat < 2 ^ 31 := by omega
    have hdecNo : decide (h.rc.toNat + 1 < 2 ^ 31) = true := decide_eq_true hno
    have hdecAdd : decide ((h.rc + 1#32).toNat < 2 ^ 31) = true := decide_eq_true haddLt
    dsimp only [LeanObjHdr.incRc, LeanObjHdr.decRc]
    simp only [hbeq0, hbeqAdd, hdecNo, hdecAdd, Bool.false_eq_true, Bool.false_or,
      Bool.not_true, ↓reduceIte, BitVec.add_sub_cancel]

@[simp] theorem isTaggedScalar_zero : isTaggedScalar 0#64 = false := by
  decide

theorem isTaggedScalar_mkTaggedScalar (n : BitVec 63) :
    isTaggedScalar (mkTaggedScalar n) = true := by
  apply bne_iff_ne.mpr
  intro h
  have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h
  have h1 : (1#64 : BitVec 64).getLsbD 0 = true := by decide
  have hz : (0#64 : BitVec 64).getLsbD 0 = false := by decide
  simp only [mkTaggedScalar, BitVec.getLsbD_and, BitVec.getLsbD_or, h1, hz,
    Bool.or_true, Bool.and_true] at h0
  exact Bool.noConfusion h0

theorem isTaggedScalar_of_aligned8 {p : BitVec 64} (h : aligned p 8) :
    isTaggedScalar p = false := by
  have hmod : p.toNat % 2 = 0 := by
    dsimp only [aligned] at h
    omega
  have hand : p &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_and, h1, Nat.and_one_is_mod, hmod]
    rfl
  dsimp only [isTaggedScalar]
  rw [hand]
  rfl

@[simp] theorem RcObjHeap.insert_self {β : Type} (H : RcObjHeap β) (p : BitVec 64)
    (e : RcObjEntry β) : (H.insert p e) p = some e := by
  simp [RcObjHeap.insert]

@[simp] theorem RcObjHeap.insert_ne {β : Type} (H : RcObjHeap β) {p q : BitVec 64} (h : q ≠ p)
    (e : RcObjEntry β) : (H.insert p e) q = H q := by
  simp [RcObjHeap.insert, h]

@[simp] theorem RcObjHeap.erase_self {β : Type} (H : RcObjHeap β) (p : BitVec 64) :
    (H.erase p) p = none := by
  simp [RcObjHeap.erase]

@[simp] theorem RcObjHeap.erase_ne {β : Type} (H : RcObjHeap β) {p q : BitVec 64} (h : q ≠ p) :
    (H.erase p) q = H q := by
  simp [RcObjHeap.erase, h]

theorem RcObjHeap.insert_self_eq {β : Type} {H : RcObjHeap β} {p : BitVec 64} {e : RcObjEntry β}
    (hp : H p = some e) : H.insert p e = H := by
  funext q
  by_cases hq : q = p
  · subst hq; simp [RcObjHeap.insert, hp]
  · simp [RcObjHeap.insert, hq]

theorem RcObjHeap.insert_insert_same {β : Type} (H : RcObjHeap β) (p : BitVec 64)
    (e₁ e₂ : RcObjEntry β) : (H.insert p e₁).insert p e₂ = H.insert p e₂ := by
  funext q
  by_cases hq : q = p <;> simp [RcObjHeap.insert, hq]

theorem RcObjHeap.erase_insert_of_none {β : Type} {H : RcObjHeap β} {p : BitVec 64}
    {e : RcObjEntry β} (hp : H p = none) : (H.insert p e).erase p = H := by
  funext q
  by_cases hq : q = p <;> simp [RcObjHeap.erase, RcObjHeap.insert, hq, hp]

theorem RcObjHeap.incAt_of_persistent {β : Type} {H : RcObjHeap β} {p : BitVec 64}
    {e : RcObjEntry β} (hp : H p = some e) (hpers : e.hdr.isPersistent = true) :
    H.incAt p = H := by
  dsimp only [RcObjHeap.incAt]
  rw [hp]
  dsimp only
  rw [LeanObjHdr.incRc_of_persistent hpers]
  exact RcObjHeap.insert_self_eq hp

theorem RcObjHeap.decAt_of_persistent {β : Type} {H : RcObjHeap β} {p : BitVec 64}
    {e : RcObjEntry β} (hp : H p = some e) (hpers : e.hdr.isPersistent = true) :
    H.decAt p = H := by
  dsimp only [RcObjHeap.decAt]
  rw [hp]
  simp [hpers]

theorem RcObjHeap.decAt_incAt {β : Type} {H : RcObjHeap β} {p : BitVec 64} {e : RcObjEntry β}
    (hp : H p = some e) (hno : e.hdr.rc.toNat + 1 < 2 ^ 31) :
    (H.incAt p).decAt p = H := by
  by_cases h0 : e.hdr.rc = 0#32
  · have hpers : e.hdr.isPersistent = true := by simp [LeanObjHdr.isPersistent, h0]
    rw [RcObjHeap.incAt_of_persistent hp hpers, RcObjHeap.decAt_of_persistent hp hpers]
  · have hno32 : e.hdr.rc.toNat + 1 < 2 ^ 32 := by omega
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    have haddToNat : (e.hdr.rc + 1#32).toNat = e.hdr.rc.toNat + 1 := by
      rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt hno32]
    have hbeq0 : (e.hdr.rc == 0#32) = false := beq_false_of_ne h0
    have hdecNo : decide (e.hdr.rc.toNat + 1 < 2 ^ 31) = true := decide_eq_true hno
    have hincEq : e.hdr.incRc = { e.hdr with rc := e.hdr.rc + 1#32 } := by
      dsimp only [LeanObjHdr.incRc]
      simp [hbeq0, hdecNo]
    have haddNe0 : e.hdr.rc + 1#32 ≠ 0#32 := by
      intro hz
      have htn := congrArg BitVec.toNat hz
      rw [haddToNat] at htn
      change e.hdr.rc.toNat + 1 = 0 at htn
      omega
    have hrcPos : e.hdr.rc.toNat ≠ 0 := by
      intro hz
      exact h0 (BitVec.eq_of_toNat_eq hz)
    have haddNe1 : e.hdr.rc + 1#32 ≠ 1#32 := by
      intro hz
      have htn := congrArg BitVec.toNat hz
      rw [haddToNat] at htn
      change e.hdr.rc.toNat + 1 = 1 at htn
      omega
    have hnotPers : e.hdr.incRc.isPersistent = false := by
      rw [hincEq]
      exact beq_false_of_ne haddNe0
    have hnotExcl : e.hdr.incRc.isExcl = false := by
      rw [hincEq]
      exact beq_false_of_ne haddNe1
    have hincLt : e.hdr.incRc.rc.toNat < 2 ^ 31 := by
      rw [hincEq]
      change (e.hdr.rc + 1#32).toNat < 2 ^ 31
      omega
    dsimp only [RcObjHeap.incAt, RcObjHeap.decAt]
    rw [hp]
    dsimp only
    rw [RcObjHeap.insert_self]
    dsimp only
    simp only [hnotPers, hnotExcl, hincLt, Bool.false_eq_true, ↓reduceIte,
      LeanObjHdr.decRc_incRc e.hdr hno, RcObjHeap.insert_insert_same]
    exact RcObjHeap.insert_self_eq hp

theorem wf_moved_rcObjRef {β : Type} (H : RcObjHeap β) (p : BitVec 64) (hm : p = 0#64) :
    RcObjRefWf H p :=
  Or.inl hm

theorem drop_moved_rcObjRef {β : Type} (H : RcObjHeap β) (p : BitVec 64) (hm : p = 0#64) :
    H = (if p = 0#64 ∨ isTaggedScalar p = true then H else H.decAt p) := by
  simp [hm]

theorem share_moved_rcObjRef {β : Type} (H : RcObjHeap β) (p : BitVec 64) (hm : p = 0#64) :
    H = (if p = 0#64 ∨ isTaggedScalar p = true then H else H.incAt p) := by
  simp [hm]

theorem share_scalar_rcObjRef {β : Type} (H : RcObjHeap β) (p : BitVec 64)
    (hs : isTaggedScalar p = true) :
    H = (if p = 0#64 ∨ isTaggedScalar p = true then H else H.incAt p) := by
  simp [hs]

theorem drop_scalar_rcObjRef {β : Type} (H : RcObjHeap β) (p : BitVec 64)
    (hs : isTaggedScalar p = true) :
    H = (if p = 0#64 ∨ isTaggedScalar p = true then H else H.decAt p) := by
  simp [hs]

theorem share_persistent_rcObjRef {β : Type} (H : RcObjHeap β) (p : BitVec 64)
    (hp : p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ e, H p = some e ∧ e.hdr.isPersistent = true) :
    H = (if p = 0#64 ∨ isTaggedScalar p = true then H else H.incAt p) := by
  rcases hp with ⟨hne, hsc, e, hmem, hpers⟩
  simp only [hne, hsc, Bool.false_eq_true, or_self, ↓reduceIte]
  exact (RcObjHeap.incAt_of_persistent hmem hpers).symm

theorem drop_persistent_rcObjRef {β : Type} (H : RcObjHeap β) (p : BitVec 64)
    (hp : p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ e, H p = some e ∧ e.hdr.isPersistent = true) :
    H = (if p = 0#64 ∨ isTaggedScalar p = true then H else H.decAt p) := by
  rcases hp with ⟨hne, hsc, e, hmem, hpers⟩
  simp only [hne, hsc, Bool.false_eq_true, or_self, ↓reduceIte]
  exact (RcObjHeap.decAt_of_persistent hmem hpers).symm

theorem share_drop_cancel_rcObjRef {β : Type} (H : RcObjHeap β) (p : BitVec 64) (H' : RcObjHeap β)
    (hwf : RcObjRefWf H p)
    (hShare : H' = (if p = 0#64 ∨ isTaggedScalar p = true then H else H.incAt p)) :
    H = (if p = 0#64 ∨ isTaggedScalar p = true then H' else H'.decAt p) := by
  subst hShare
  by_cases h0 : p = 0#64
  · simp [h0]
  · by_cases hs : isTaggedScalar p = true
    · simp [hs]
    · have hsFalse : isTaggedScalar p = false := Bool.eq_false_iff.mpr hs
      rcases hwf with rfl | hsc | ⟨e, hmem, hno⟩
      · exact absurd rfl h0
      · exact absurd hsc hs
      · simp only [h0, hsFalse, Bool.false_eq_true, or_self, ↓reduceIte]
        exact (RcObjHeap.decAt_incAt hmem hno).symm

end

/-! ## 3. Exposed `BytesRep LeanObjHdr`, Generic RC Contracts & Concrete `rcObjRefOwnedRep` -/

public section

/-- Linear (non-exposed) register-handle predicate for an owned `obj_ref<T>` handle. Kept
unexposed so `(rcObjRefOwnedRep heapInv).rep.IsPureVal` cannot be proven to duplicate an owned
handle without calling `incValSpec`/`copyValSpec`. -/
def rcObjRefArgPred (vs : Tup Val [i64]) (p : BitVec 64) : Mem 64 → Prop :=
  pureSep (vs.1 = p)

/-- Read-only handle value projection from `rcObjRefArgPred` (without exposing `pureSep` or
allowing duplication via `IsPureVal`). -/
theorem rcObjRefArgPred_eq {vs : Tup Val [i64]} {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (rcObjRefArgPred vs p ⋆ F) m) : vs.1 = p :=
  (sep_pure_l.mp h).1

private theorem rcObjRefArgPred_intro_priv {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : F m) : (rcObjRefArgPred (p, ()) p ⋆ F) m := by
  dsimp only [rcObjRefArgPred, pureSep]
  exact sep_pure_l.mpr ⟨rfl, by rwa [Std.ExtHashMap.emp_sep]⟩

private theorem rcObjRefArgPred_elim_priv {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (rcObjRefArgPred (p, ()) p ⋆ F) m) : F m := by
  dsimp only [rcObjRefArgPred, pureSep] at hm
  have h2 := (sep_pure_l.mp hm).2
  rwa [Std.ExtHashMap.emp_sep] at h2

/-- Ownership-gated intro for a null (moved-from) `obj_ref<T>` handle (`0#64`). -/
theorem rcObjRefArgPred_null {F : Mem 64 → Prop} {m : Mem 64} (hm : F m) :
    (rcObjRefArgPred (0#64, ()) 0#64 ⋆ F) m :=
  rcObjRefArgPred_intro_priv hm

/-- Ownership-gated intro for a tagged immediate Lean scalar handle. -/
theorem rcObjRefArgPred_scalar {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (_hSc : isTaggedScalar p = true) (hm : F m) :
    (rcObjRefArgPred (p, ()) p ⋆ F) m :=
  rcObjRefArgPred_intro_priv hm

/-- Consume a null or tagged-scalar handle without touching any heap resource. -/
theorem rcObjRefArgPred_null_or_scalar_elim {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (_hns : p = 0#64 ∨ isTaggedScalar p = true)
    (hm : (rcObjRefArgPred (p, ()) p ⋆ F) m) :
    F m :=
  rcObjRefArgPred_elim_priv hm

end

@[expose] public section

/-- Surjective 8-byte `.regHandle i64` `BytesRep` for `LeanObjHdr` (`atPtr = cell64 p h.toWord`).
-/
def LeanObjHdr.bytesRep : BytesRep LeanObjHdr :=
  BytesRep.mkRegHandle
    8 8 i64
    LeanObjHdr.toWord
    LeanObjHdr.toBytes
    LeanObjHdr.fromBytes
    (by decide)
    (by decide)
    (Nat.dvd_refl 8)
    LeanObjHdr.toBytes_length
    LeanObjHdr.fromBytes_toBytes
    true
    (fun _ => LeanObjHdr.toBytes_fromBytes)

/-- Contract for `lean_inc` / copy-bump: preserves `O.rep.argPred`, preserves `O.wf r' a`, and
advances `O.res` via `O.shareRel`. -/
def RcOwnedRep.incValSpec {α ρ : Type} (O : RcOwnedRep α ρ) :
    Spec O.rep.abi.valTys [] :=
  fun vs m Q _ =>
    ∃ (r : ρ) (a : α) (R_fr : Mem 64 → Prop),
      O.wf r a ∧
      (∀ r', O.shareRel r a r' → O.wf r' a) ∧
      (O.res r ⋆ O.rep.argPred vs a ⋆ R_fr) m ∧
      ∀ r' m', O.shareRel r a r' → O.wf r' a →
        (O.res r' ⋆ O.rep.argPred vs a ⋆ R_fr) m' → Q () m'

/-- Contract for `lean_dec` / RAII `~obj_ref()`: consumes `O.rep.argPred` and advances `O.res`
via `O.dropRel`. -/
def RcOwnedRep.decValSpec {α ρ : Type} (O : RcOwnedRep α ρ) :
    Spec O.rep.abi.valTys [] :=
  O.toOwnedRep.dtorValSpec

/-- Contract for copy-constructing an RC handle: produces two `O.rep.argPred` handles to `a`,
preserving `O.wf r' a` while advancing `O.res r ↦ O.res r'` via `O.shareRel`. -/
def RcOwnedRep.copyValSpec {α ρ : Type} (O : RcOwnedRep α ρ) :
    Spec O.rep.abi.valTys O.rep.abi.valTys :=
  fun vs m Q _ =>
    ∃ (r : ρ) (a : α) (R_fr : Mem 64 → Prop),
      O.wf r a ∧
      (∀ r', O.shareRel r a r' → O.wf r' a) ∧
      (O.res r ⋆ O.rep.argPred vs a ⋆ R_fr) m ∧
      ∀ vs' r' m', O.shareRel r a r' → O.wf r' a →
        (O.res r' ⋆ O.rep.argPred vs a ⋆ O.rep.argPred vs' a ⋆ R_fr) m' → Q vs' m'

/-- FBIP exclusive in-place mutation contract: when `O.isExcl r a`, mutates `a ↦ a'` and updates
`r ↦ r'` via `mutRel` without allocating a fresh object. -/
def RcOwnedRep.exclMutSpec {α ρ : Type} (O : RcOwnedRep α ρ)
    (mutRel : ρ → α → ρ → α → Prop) :
    Spec O.rep.abi.valTys O.rep.abi.valTys :=
  fun vs m Q _ =>
    ∃ (r : ρ) (a : α) (R_fr : Mem 64 → Prop),
      O.wf r a ∧
      O.isExcl r a ∧
      (O.res r ⋆ O.rep.argPred vs a ⋆ R_fr) m ∧
      ∀ vs' r' a' m',
        mutRel r a r' a' →
        O.wf r' a' →
        O.isExcl r' a' →
        (O.res r' ⋆ O.rep.argPred vs' a' ⋆ R_fr) m' →
        Q vs' m'

/-- Aligned byte offset of the payload inside `RcObjCellAt R` (`8` when `R.align ∣ 8`, or
`alignUp 8 R.align` when `R.align > 8`). -/
def rcObjPayOff {β : Type} (R : BytesRep β) : Nat :=
  alignUp 8 R.align

/-- Spatial footprint of one concrete heap-allocated RC object (`LeanObjHdr` at `p`, optional
alignment padding `[p + 8, p + rcObjPayOff R)`, and payload at `p + rcObjPayOff R`). -/
def RcObjCellAt {β : Type} (R : BytesRep β) (p : BitVec 64) (e : RcObjEntry β) :
    Mem 64 → Prop :=
  let payOff := rcObjPayOff R
  LeanObjHdr.bytesRep.atPtr p e.hdr ⋆
    region (p + 8#64) (payOff - 8) ⋆
    R.atPtr (p + BitVec.ofNat 64 payOff) e.val

end

public section

/-- Linearly tracked RC object cell recording the exact count `issued` of extracted
`rcObjRefArgPred` handles (invariant `e.hdr.isPersistent = true ∨ issued ≤ e.hdr.rc.toNat`).
Kept unexposed so callers cannot duplicate linear handles or reset `issued` without matching
physical refcount transitions. -/
def RcTrackedCellAt {β : Type} (R : BytesRep β) (p : BitVec 64) (e : RcObjEntry β)
    (issued : Nat) : Mem 64 → Prop :=
  RcObjCellAt R p e ⋆ pureSep (e.hdr.isPersistent = true ∨ issued ≤ e.hdr.rc.toNat)

end

@[expose] public section

/-- Minimal concrete spatial `RcObjHeap` invariant owning at most one live tracked cell
`RcTrackedCellAt R p0 e e.hdr.rc.toNat` (used to witness non-vacuity of `rcObjRefOwnedRep`
contracts without quantifying over arbitrary `heapInv` or permitting handle forgery). -/
def singleRcObjHeapInv {β : Type} (R : BytesRep β) (p0 : BitVec 64)
    (H : RcObjHeap β) : Mem 64 → Prop :=
  match H p0 with
  | some e => RcTrackedCellAt R p0 e e.hdr.rc.toNat ⋆ pureSep (∀ q, q ≠ p0 → H q = none)
  | none => pureSep (∀ q, H q = none)

/-- Concrete linear `.regHandle i64` `RcOwnedRep` for `obj_ref<β>` over `RcObjHeap β` and heap
invariant `heapInv : RcObjHeap β → Mem 64 → Prop`. -/
def rcObjRefOwnedRep {β : Type} (heapInv : RcObjHeap β → Mem 64 → Prop) :
    RcOwnedRep (BitVec 64) (RcObjHeap β) where
  rep := {
    size := 8
    align := 8
    abi := .regHandle i64
    atPtr := cell64
    argPred := rcObjRefArgPred
    size_pos := by decide
    align_pos := by decide
    align_dvd_size := Nat.dvd_refl 8
    memOnly_argPred := fun h _ _ => nomatch_regHandle_memOnly h
  }
  res := heapInv
  wf := RcObjRefWf
  movedVal := fun p => p = 0#64
  dropRel := fun H p H' =>
    H' = (if p = 0#64 ∨ isTaggedScalar p = true then H else H.decAt p)
  wf_moved := wf_moved_rcObjRef
  drop_moved_noop := drop_moved_rcObjRef
  copyRel? := some (fun H p H' p' =>
    p' = p ∧ H' = (if p = 0#64 ∨ isTaggedScalar p = true then H else H.incAt p))
  isScalar := fun p => isTaggedScalar p = true
  isPersistent := fun H p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ ∃ e, H p = some e ∧ e.hdr.isPersistent = true
  isExcl := fun H p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ ∃ e, H p = some e ∧ e.hdr.isExcl = true
  shareRel := fun H p H' =>
    H' = (if p = 0#64 ∨ isTaggedScalar p = true then H else H.incAt p)
  share_moved_noop := share_moved_rcObjRef
  share_scalar_noop := share_scalar_rcObjRef
  drop_scalar_noop := drop_scalar_rcObjRef
  share_persistent_noop := share_persistent_rcObjRef
  drop_persistent_noop := drop_persistent_rcObjRef
  share_drop_cancel := share_drop_cancel_rcObjRef

end

/-! ## 4. Conservation & Concrete Lifecycle Theorems -/

public section

theorem LeanObjHdr.bytesRep_atPtr_eq_cell64 (p : BitVec 64) (h : LeanObjHdr) :
    LeanObjHdr.bytesRep.atPtr p h = cell64 p h.toWord :=
  rfl

theorem LeanObjHdr.bytesRep_isPureVal : LeanObjHdr.bytesRep.toRep.IsPureVal :=
  fun _ _ _ hm => hm.2

/-- Fundamental 0-leak RC scope conservation theorem: incrementing `a` (`shareRel r a r₁`) and
then unwinding `a` via RAII restores the exact original resource `r`. -/
theorem RcOwnedRep.inc_dec_zero_leak {α ρ : Type} (O : RcOwnedRep α ρ)
    {r r₁ : ρ} {a : α} (P : Mem 64 → Prop)
    (hwf : O.wf r a) (hShare : O.shareRel r a r₁) :
    (RaiiStack.cons O.toOwnedRep a P .nil).unwindRel r₁ r :=
  ⟨r, O.share_drop_cancel r a r₁ hwf hShare, rfl⟩

/-- Compositional 0-leak RC scope conservation on an arbitrary `RaiiStack`. -/
theorem RcOwnedRep.inc_dec_stack_zero_leak {α ρ : Type} (O : RcOwnedRep α ρ)
    {r r₁ rEnd : ρ} {a : α} (P : Mem 64 → Prop) (rest : RaiiStack ρ)
    (hwf : O.wf r a) (hShare : O.shareRel r a r₁) (hRest : rest.unwindRel r rEnd) :
    (RaiiStack.cons O.toOwnedRep a P rest).unwindRel r₁ rEnd :=
  ⟨r, O.share_drop_cancel r a r₁ hwf hShare, hRest⟩

theorem RcOwnedRep.inc_dec_scalar_noop {α ρ : Type} (O : RcOwnedRep α ρ)
    {r : ρ} {a : α} (hs : O.isScalar a) :
    O.shareRel r a r ∧ O.dropRel r a r :=
  ⟨O.share_scalar_noop r a hs, O.drop_scalar_noop r a hs⟩

theorem RcOwnedRep.inc_dec_persistent_noop {α ρ : Type} (O : RcOwnedRep α ρ)
    {r : ρ} {a : α} (hp : O.isPersistent r a) :
    O.shareRel r a r ∧ O.dropRel r a r :=
  ⟨O.share_persistent_noop r a hp, O.drop_persistent_noop r a hp⟩

theorem RcObjCellAt.to_header_cell64 {β : Type} (R : BytesRep β)
    (p : BitVec 64) (e : RcObjEntry β) :
    RcObjCellAt R p e =
      (cell64 p e.hdr.toWord ⋆
        region (p + 8#64) (rcObjPayOff R - 8) ⋆
        R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) e.val) :=
  rfl

theorem RcObjCellAt.to_region {β : Type} (R : BytesRep β) {p : BitVec 64} {e : RcObjEntry β}
    {m : Mem 64} (hfit : rcObjPayOff R + R.size ≤ 2 ^ 64) (hm : RcObjCellAt R p e m) :
    region p (rcObjPayOff R + R.size) m := by
  have hle : 8 ≤ rcObjPayOff R := le_alignUp 8 R.align_pos
  dsimp only [RcObjCellAt] at hm
  have hm1 : (region p 8 ⋆ region (p + 8#64) (rcObjPayOff R - 8) ⋆
      region (p + BitVec.ofNat 64 (rcObjPayOff R)) R.size) m := by
    refine sep_mono2 (sep_mono2 ?_ (fun _ h => h)) ?_ m hm
    · exact fun _ h => LeanObjHdr.bytesRep.atPtr_to_region h
    · exact fun _ h => R.atPtr_to_region h
  have hm2 : ((region p 8 ⋆ region (p + 8#64) (rcObjPayOff R - 8)) ⋆
      region (p + BitVec.ofNat 64 (rcObjPayOff R)) R.size) m :=
    sep_cast hm1 (by ac_rfl)
  have hPad : (region p 8 ⋆ region (p + 8#64) (rcObjPayOff R - 8)) =
      region p (rcObjPayOff R) := by
    have hsplit := region_split_add p 8 (rcObjPayOff R - 8) (by omega)
    rw [Nat.add_sub_of_le hle] at hsplit
    exact hsplit.symm
  rw [hPad] at hm2
  have hFull := region_split_add p (rcObjPayOff R) R.size hfit
  exact (congrFun hFull m).mpr hm2

theorem RcObjHeap.setVal_preserves_wf {β : Type} {H : RcObjHeap β} {p : BitVec 64}
    {e : RcObjEntry β} (hp : H p = some e) (hno : e.hdr.rc.toNat + 1 < 2 ^ 31) (v' : β) :
    RcObjRefWf (H.setVal p v') p := by
  right; right
  refine ⟨{ e with val := v' }, ?_, hno⟩
  dsimp only [RcObjHeap.setVal]
  rw [hp]
  dsimp only
  rw [RcObjHeap.insert_self]

theorem RcObjHeap.setVal_preserves_excl {β : Type} {H : RcObjHeap β} {p : BitVec 64}
    {e : RcObjEntry β} (hp : H p = some e) (hexcl : e.hdr.isExcl = true) (v' : β) :
    ∃ e', (H.setVal p v') p = some e' ∧ e'.hdr.isExcl = true ∧ e'.val = v' := by
  refine ⟨{ e with val := v' }, ?_, hexcl, rfl⟩
  dsimp only [RcObjHeap.setVal]
  rw [hp]
  dsimp only
  rw [RcObjHeap.insert_self]

/-- Full concrete lifecycle 0-leak theorem: allocating an exclusive object (`rc = 1`) at fresh `p`,
bumping its refcount (`incAt`), dropping the copy (`decAt`), and dropping the owner (`decAt`)
restores the exact original `RcObjHeap`. -/
theorem RcObjHeap.alloc_inc_dec_drop_zero_leak {β : Type} {H : RcObjHeap β} {p : BitVec 64}
    {csSz : BitVec 16} {other tag : BitVec 8} {v : β}
    (hfresh : H p = none) :
    let e : RcObjEntry β := { hdr := { rc := 1#32, csSz, other, tag }, val := v }
    (((H.insert p e).incAt p).decAt p).decAt p = H := by
  intro e
  have hmem : (H.insert p e) p = some e := RcObjHeap.insert_self H p e
  have hno : e.hdr.rc.toNat + 1 < 2 ^ 31 := by
    change (1#32 : BitVec 32).toNat + 1 < 2 ^ 31
    decide
  rw [RcObjHeap.decAt_incAt hmem hno]
  dsimp only [RcObjHeap.decAt]
  rw [hmem]
  dsimp only
  have hnp : e.hdr.isPersistent = false := by
    change (1#32 == 0#32) = false
    decide
  have hex : e.hdr.isExcl = true := by
    change (1#32 == 1#32) = true
    decide
  simp only [hnp, hex, Bool.false_eq_true, ↓reduceIte]
  exact RcObjHeap.erase_insert_of_none hfresh

/-- Spatial ownership-gated intro for a persistent (`m_rc = 0`) heap object backed by
`RcObjCellAt R p e` (cannot forge handles from `emp` or prove `IsPureVal`). -/
theorem rcObjRefArgPred_persistent {β : Type} (R : BytesRep β)
    {p : BitVec 64} {e : RcObjEntry β} {F : Mem 64 → Prop} {m : Mem 64}
    (_hp0 : p ≠ 0#64) (_hSc : isTaggedScalar p = false) (_hPers : e.hdr.isPersistent = true)
    (hm : (RcObjCellAt R p e ⋆ F) m) :
    (RcObjCellAt R p e ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m :=
  sep_cast (rcObjRefArgPred_intro_priv (p := p) hm) (by ac_rfl)

/-- Linear spatial ownership-gated intro for a freshly allocated exclusive (`m_rc = 1`) heap
object backed by `RcObjCellAt R p e`. Consumes the untracked `RcObjCellAt` and produces
`RcTrackedCellAt R p e 1` alongside the single initial handle, preventing re-application without
incrementing `m_rc`. -/
theorem rcObjRefArgPred_alloc {β : Type} (R : BytesRep β)
    {p : BitVec 64} {e : RcObjEntry β} {F : Mem 64 → Prop} {m : Mem 64}
    (_hp0 : p ≠ 0#64) (_hSc : isTaggedScalar p = false) (hExcl : e.hdr.isExcl = true)
    (hm : (RcObjCellAt R p e ⋆ F) m) :
    (RcTrackedCellAt R p e 1 ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m := by
  have hrc : e.hdr.rc = 1#32 := eq_of_beq hExcl
  have hBound : e.hdr.isPersistent = true ∨ 1 ≤ e.hdr.rc.toNat :=
    Or.inr (by rw [hrc]; decide)
  have hm1 : (rcObjRefArgPred (p, ()) p ⋆ (RcObjCellAt R p e ⋆ F)) m :=
    rcObjRefArgPred_intro_priv (p := p) hm
  have hm2 : (pureSep (e.hdr.isPersistent = true ∨ 1 ≤ e.hdr.rc.toNat) ⋆
      (rcObjRefArgPred (p, ()) p ⋆ (RcObjCellAt R p e ⋆ F))) m :=
    sep_pure_l.mpr ⟨hBound, by rwa [Std.ExtHashMap.emp_sep]⟩
  dsimp only [RcTrackedCellAt]
  exact sep_cast hm2 (by ac_rfl)

/-- Lift a physical refcount increment (`cell64 p e.hdr.toWord ↦ cell64 p e.hdr.incRc.toWord`)
into `RcTrackedCellAt`, preserving `issued` so exactly one additional handle may be minted via
`rcObjRefArgPred_share_dup`. -/
theorem RcTrackedCellAt.lift_inc {β : Type} (R : BytesRep β)
    {p : BitVec 64} {e : RcObjEntry β} {issued : Nat} {F : Mem 64 → Prop} {m m' : Mem 64}
    (hNonPers : e.hdr.rc ≠ 0#32) (hNoOv : e.hdr.rc.toNat + 1 < 2 ^ 31)
    (hm : (RcTrackedCellAt R p e issued ⋆ F) m)
    (hStep : ∀ (G : Mem 64 → Prop),
      (cell64 p e.hdr.toWord ⋆ G) m → (cell64 p e.hdr.incRc.toWord ⋆ G) m') :
    (RcTrackedCellAt R p { e with hdr := e.hdr.incRc } issued ⋆ F) m' := by
  dsimp only [RcTrackedCellAt] at hm ⊢
  have hmP : (pureSep (e.hdr.isPersistent = true ∨ issued ≤ e.hdr.rc.toNat) ⋆
      (RcObjCellAt R p e ⋆ F)) m := sep_cast hm (by ac_rfl)
  obtain ⟨hInv, hmRest⟩ := sep_pure_l.mp hmP
  rw [Std.ExtHashMap.emp_sep] at hmRest
  have hNotPers : e.hdr.isPersistent = false := beq_false_of_ne hNonPers
  have hLe : issued ≤ e.hdr.rc.toNat := by
    rcases hInv with hp | hle
    · exact absurd hp (by rw [hNotPers]; decide)
    · exact hle
  have hIncNat : e.hdr.incRc.rc.toNat = e.hdr.rc.toNat + 1 := by
    have hbeq0 : (e.hdr.rc == 0#32) = false := beq_false_of_ne hNonPers
    have hdecNo : decide (e.hdr.rc.toNat + 1 < 2 ^ 31) = true := decide_eq_true hNoOv
    have hno32 : e.hdr.rc.toNat + 1 < 2 ^ 32 := by omega
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    dsimp only [LeanObjHdr.incRc]
    simp only [hbeq0, hdecNo, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt hno32]
  have hCellStep : (RcObjCellAt R p { e with hdr := e.hdr.incRc } ⋆ F) m' := by
    dsimp only [RcObjCellAt, LeanObjHdr.bytesRep, BytesRep.mkRegHandle] at hmRest ⊢
    have hmSplit : (cell64 p e.hdr.toWord ⋆
        (region (p + 8#64) (rcObjPayOff R - 8) ⋆
          R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) e.val ⋆ F)) m :=
      sep_cast hmRest (by ac_rfl)
    exact sep_cast (hStep _ hmSplit) (by ac_rfl)
  have hBound' : e.hdr.incRc.isPersistent = true ∨ issued ≤ e.hdr.incRc.rc.toNat :=
    Or.inr (by rw [hIncNat]; omega)
  have hm' : (pureSep (e.hdr.incRc.isPersistent = true ∨ issued ≤ e.hdr.incRc.rc.toNat) ⋆
      (RcObjCellAt R p { e with hdr := e.hdr.incRc } ⋆ F)) m' :=
    sep_pure_l.mpr ⟨hBound', by rwa [Std.ExtHashMap.emp_sep]⟩
  exact sep_cast hm' (by ac_rfl)

/-- Linear spatial ownership-gated handle duplication backed by an incremented tracked cell
`RcTrackedCellAt R p e' issued` with `e'.hdr = e.hdr.incRc` (`rc ≥ 2`) and remaining budget
`issued ≤ e.hdr.rc.toNat`. Advances `issued ↦ issued + 1` so total handles can never exceed `rc`. -/
theorem rcObjRefArgPred_share_dup {β : Type} (R : BytesRep β)
    {p : BitVec 64} {e e' : RcObjEntry β} {issued : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hInc : e'.hdr = e.hdr.incRc) (hNonPers : e.hdr.rc ≠ 0#32)
    (hNoOv : e.hdr.rc.toNat + 1 < 2 ^ 31)
    (hBudget : issued ≤ e.hdr.rc.toNat)
    (hm : (RcTrackedCellAt R p e' issued ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m) :
    (RcTrackedCellAt R p e' (issued + 1) ⋆
      rcObjRefArgPred (p, ()) p ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m := by
  dsimp only [RcTrackedCellAt] at hm ⊢
  have hmP : (pureSep (e'.hdr.isPersistent = true ∨ issued ≤ e'.hdr.rc.toNat) ⋆
      (RcObjCellAt R p e' ⋆ rcObjRefArgPred (p, ()) p ⋆ F)) m := sep_cast hm (by ac_rfl)
  obtain ⟨_, hmRest⟩ := sep_pure_l.mp hmP
  rw [Std.ExtHashMap.emp_sep] at hmRest
  have hIncNat : e'.hdr.rc.toNat = e.hdr.rc.toNat + 1 := by
    rw [hInc]
    have hbeq0 : (e.hdr.rc == 0#32) = false := beq_false_of_ne hNonPers
    have hdecNo : decide (e.hdr.rc.toNat + 1 < 2 ^ 31) = true := decide_eq_true hNoOv
    have hno32 : e.hdr.rc.toNat + 1 < 2 ^ 32 := by omega
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    dsimp only [LeanObjHdr.incRc]
    simp only [hbeq0, hdecNo, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt hno32]
  have hBound' : e'.hdr.isPersistent = true ∨ issued + 1 ≤ e'.hdr.rc.toNat :=
    Or.inr (by rw [hIncNat]; omega)
  have hmDup : (rcObjRefArgPred (p, ()) p ⋆
      (RcObjCellAt R p e' ⋆ rcObjRefArgPred (p, ()) p ⋆ F)) m :=
    rcObjRefArgPred_intro_priv (p := p) hmRest
  have hmOut : (pureSep (e'.hdr.isPersistent = true ∨ issued + 1 ≤ e'.hdr.rc.toNat) ⋆
      (rcObjRefArgPred (p, ()) p ⋆
        (RcObjCellAt R p e' ⋆ rcObjRefArgPred (p, ()) p ⋆ F))) m :=
    sep_pure_l.mpr ⟨hBound', by rwa [Std.ExtHashMap.emp_sep]⟩
  exact sep_cast hmOut (by ac_rfl)

/-- Consume the final owned handle of an exclusive (`m_rc = 1`, `issued = 1`) tracked cell,
returning the raw `RcObjCellAt R p e` ready for deallocation. -/
theorem rcObjRefArgPred_drop_excl {β : Type} (R : BytesRep β)
    {p : BitVec 64} {e : RcObjEntry β} {F : Mem 64 → Prop} {m : Mem 64}
    (_hExcl : e.hdr.isExcl = true)
    (hm : (RcTrackedCellAt R p e 1 ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m) :
    (RcObjCellAt R p e ⋆ F) m := by
  dsimp only [RcTrackedCellAt] at hm
  have hmP : (pureSep (e.hdr.isPersistent = true ∨ 1 ≤ e.hdr.rc.toNat) ⋆
      (rcObjRefArgPred (p, ()) p ⋆ (RcObjCellAt R p e ⋆ F))) m := sep_cast hm (by ac_rfl)
  obtain ⟨_, hmRest⟩ := sep_pure_l.mp hmP
  rw [Std.ExtHashMap.emp_sep] at hmRest
  exact rcObjRefArgPred_elim_priv hmRest

/-- Consume one owned handle of a shared (`1 < m_rc < 2^31`) tracked cell alongside a physical
refcount decrement `cell64 p e.hdr.toWord ↦ cell64 p e.hdr.decRc.toWord`. -/
theorem rcObjRefArgPred_drop_shared {β : Type} (R : BytesRep β)
    {p : BitVec 64} {e : RcObjEntry β} {issued : Nat} {F : Mem 64 → Prop} {m m' : Mem 64}
    (hShared : e.hdr.isShared = true)
    (hm : (RcTrackedCellAt R p e (issued + 1) ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m)
    (hStep : ∀ (G : Mem 64 → Prop),
      (cell64 p e.hdr.toWord ⋆ G) m → (cell64 p e.hdr.decRc.toWord ⋆ G) m') :
    (RcTrackedCellAt R p { e with hdr := e.hdr.decRc } issued ⋆ F) m' := by
  dsimp only [RcTrackedCellAt] at hm ⊢
  have hmP : (pureSep (e.hdr.isPersistent = true ∨ issued + 1 ≤ e.hdr.rc.toNat) ⋆
      (rcObjRefArgPred (p, ()) p ⋆ (RcObjCellAt R p e ⋆ F))) m := sep_cast hm (by ac_rfl)
  obtain ⟨hInv, hmRest⟩ := sep_pure_l.mp hmP
  rw [Std.ExtHashMap.emp_sep] at hmRest
  have hmCell : (RcObjCellAt R p e ⋆ F) m := rcObjRefArgPred_elim_priv hmRest
  have hGt1 : 1 < e.hdr.rc.toNat := by
    dsimp only [LeanObjHdr.isShared] at hShared
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hShared).1
  have hLt31 : e.hdr.rc.toNat < 2 ^ 31 := by
    dsimp only [LeanObjHdr.isShared] at hShared
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hShared).2
  have hNe0 : e.hdr.rc ≠ 0#32 := by
    intro h0; rw [h0] at hGt1; simp at hGt1
  have hNotPers : e.hdr.isPersistent = false := beq_false_of_ne hNe0
  have hLe : issued + 1 ≤ e.hdr.rc.toNat := by
    rcases hInv with hp | hle
    · exact absurd hp (by rw [hNotPers]; decide)
    · exact hle
  have hDecNat : e.hdr.decRc.rc.toNat = e.hdr.rc.toNat - 1 := by
    have hbeq0 : (e.hdr.rc == 0#32) = false := beq_false_of_ne hNe0
    have hdecLt : decide (e.hdr.rc.toNat < 2 ^ 31) = true := decide_eq_true hLt31
    dsimp only [LeanObjHdr.decRc]
    simp only [hbeq0, hdecLt, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    rw [BitVec.toNat_sub_of_le (by change (1#32 : BitVec 32).toNat ≤ e.hdr.rc.toNat; omega), h1]
  have hCellStep : (RcObjCellAt R p { e with hdr := e.hdr.decRc } ⋆ F) m' := by
    dsimp only [RcObjCellAt, LeanObjHdr.bytesRep, BytesRep.mkRegHandle] at hmCell ⊢
    have hmSplit : (cell64 p e.hdr.toWord ⋆
        (region (p + 8#64) (rcObjPayOff R - 8) ⋆
          R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) e.val ⋆ F)) m :=
      sep_cast hmCell (by ac_rfl)
    exact sep_cast (hStep _ hmSplit) (by ac_rfl)
  have hBound' : e.hdr.decRc.isPersistent = true ∨ issued ≤ e.hdr.decRc.rc.toNat :=
    Or.inr (by rw [hDecNat]; omega)
  have hm' : (pureSep (e.hdr.decRc.isPersistent = true ∨ issued ≤ e.hdr.decRc.rc.toNat) ⋆
      (RcObjCellAt R p { e with hdr := e.hdr.decRc } ⋆ F)) m' :=
    sep_pure_l.mpr ⟨hBound', by rwa [Std.ExtHashMap.emp_sep]⟩
  exact sep_cast hm' (by ac_rfl)

/-- Clean constructor for `RcOwnedRep.decValSpec` without unfolding `OwnedRep.dtorValSpec`. -/
theorem RcOwnedRep.decValSpec_intro {α ρ : Type} (O : RcOwnedRep α ρ)
    {vs : Tup Val O.rep.abi.valTys} {m : Mem 64} {Q : Post []} {X : XPost}
    (r : ρ) (a : α) (R_fr : Mem 64 → Prop)
    (hwf : O.wf r a)
    (hm : (O.res r ⋆ O.rep.argPred vs a ⋆ R_fr) m)
    (hQ : ∀ r' m', O.dropRel r a r' → (O.res r' ⋆ R_fr) m' → Q () m') :
    O.decValSpec vs m Q X :=
  ⟨r, a, R_fr, hwf, hm, hQ⟩

/-- `shareRel` preserves `RcObjRefWf` whenever any mapped entry at `p` has headroom
`rc + 2 < 2 ^ 31`. -/
theorem rcObjRefWf_share_preserves {β : Type} (heapInv : RcObjHeap β → Mem 64 → Prop)
    {H : RcObjHeap β} {p : BitVec 64}
    (hwf : RcObjRefWf H p)
    (hroom : ∀ e, H p = some e → e.hdr.rc.toNat + 2 < 2 ^ 31) :
    ∀ H', (rcObjRefOwnedRep heapInv).shareRel H p H' → RcObjRefWf H' p := by
  intro H' hShare
  dsimp only [rcObjRefOwnedRep] at hShare
  subst hShare
  by_cases h0 : p = 0#64
  · exact Or.inl h0
  · by_cases hs : isTaggedScalar p = true
    · exact Or.inr (Or.inl hs)
    · have hsF : isTaggedScalar p = false := Bool.eq_false_iff.mpr hs
      rcases hwf with rfl | hsc | ⟨e, hmem, hno⟩
      · exact absurd rfl h0
      · exact absurd hsc hs
      · have hroomE := hroom e hmem
        simp only [h0, hsF, Bool.false_eq_true, or_self, ↓reduceIte]
        right; right
        refine ⟨{ e with hdr := e.hdr.incRc }, ?_, ?_⟩
        · dsimp only [RcObjHeap.incAt]; rw [hmem]; exact RcObjHeap.insert_self H p _
        · by_cases hrc0 : e.hdr.rc = 0#32
          · have hp : e.hdr.isPersistent = true := by simp [LeanObjHdr.isPersistent, hrc0]
            rw [LeanObjHdr.incRc_of_persistent hp]
            exact hno
          · have hbeq0 : (e.hdr.rc == 0#32) = false := beq_false_of_ne hrc0
            have hdecNo : decide (e.hdr.rc.toNat + 1 < 2 ^ 31) = true := decide_eq_true hno
            have hno32 : e.hdr.rc.toNat + 1 < 2 ^ 32 := by omega
            have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
            dsimp only [LeanObjHdr.incRc]
            simp only [hbeq0, hdecNo, Bool.false_or, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte]
            change (e.hdr.rc + 1#32).toNat + 1 < 2 ^ 31
            rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt hno32]
            omega

/-- Non-vacuity witness: `(rcObjRefOwnedRep heapInv).incValSpec` is directly inhabitable for any
tagged scalar handle `mkTaggedScalar n` over any heap invariant state `heapInv H m`. -/
theorem rcObjRefOwnedRep_incValSpec_nonvacuous_scalar {β : Type}
    (heapInv : RcObjHeap β → Mem 64 → Prop) (H : RcObjHeap β) (n : BitVec 63)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (heapInv H ⋆ F) m) (X : XPost) :
    let p := mkTaggedScalar n
    (rcObjRefOwnedRep heapInv).incValSpec (p, ()) m
      (fun () m' => (heapInv H ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m') X := by
  intro p
  have hSc : isTaggedScalar p = true := isTaggedScalar_mkTaggedScalar n
  refine ⟨H, p, F, Or.inr (Or.inl hSc), ?_, ?_, ?_⟩
  · intro H' hShare
    dsimp only [rcObjRefOwnedRep] at hShare
    subst hShare
    exact Or.inr (Or.inl hSc)
  · exact sep_cast (rcObjRefArgPred_scalar hSc hm) (by ac_rfl)
  · intro H' m' hShare _ hm'
    dsimp only [rcObjRefOwnedRep] at hShare hm'
    simp only [hSc, or_true, ↓reduceIte] at hShare
    subst hShare
    exact hm'

/-- Non-vacuity witness: `(rcObjRefOwnedRep (singleRcObjHeapInv R p)).incValSpec` is directly
inhabitable for a concrete exclusive (`rc = 1`) heap object cell `RcObjCellAt R p e`, advancing
`H1 ↦ H1.incAt p`. -/
theorem rcObjRefOwnedRep_incValSpec_nonvacuous_alloc {β : Type} (R : BytesRep β)
    (p : BitVec 64) (csSz : BitVec 16) (other tag : BitVec 8) (v : β)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hp0 : p ≠ 0#64) (hSc : isTaggedScalar p = false)
    (hm : (RcObjCellAt R p { hdr := { rc := 1#32, csSz, other, tag }, val := v } ⋆ F) m)
    (X : XPost) :
    let e : RcObjEntry β := { hdr := { rc := 1#32, csSz, other, tag }, val := v }
    let H1 := RcObjHeap.empty.insert p e
    (rcObjRefOwnedRep (singleRcObjHeapInv R p)).incValSpec (p, ()) m
      (fun () m' =>
        (singleRcObjHeapInv R p (H1.incAt p) ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m') X := by
  intro e H1
  have hmem : H1 p = some e := RcObjHeap.insert_self RcObjHeap.empty p e
  have hExcl : e.hdr.isExcl = true := by change (1#32 == 1#32) = true; decide
  have hno : e.hdr.rc.toNat + 1 < 2 ^ 31 := by
    change (1#32 : BitVec 32).toNat + 1 < 2 ^ 31
    decide
  have hwf : RcObjRefWf H1 p := Or.inr (Or.inr ⟨e, hmem, hno⟩)
  have hroom : ∀ e', H1 p = some e' → e'.hdr.rc.toNat + 2 < 2 ^ 31 := by
    intro e' he'
    rw [hmem] at he'
    cases he'
    change (1#32 : BitVec 32).toNat + 2 < 2 ^ 31
    decide
  have hOthers : ∀ q, q ≠ p → H1 q = none := fun q hne =>
    RcObjHeap.insert_ne RcObjHeap.empty hne e
  have hmCell := rcObjRefArgPred_alloc R hp0 hSc hExcl hm
  have hmInv : (singleRcObjHeapInv R p H1 ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m := by
    dsimp only [singleRcObjHeapInv]
    rw [hmem]
    dsimp only
    have hPure : (pureSep (∀ q, q ≠ p → H1 q = none) ⋆
        (RcTrackedCellAt R p e 1 ⋆ rcObjRefArgPred (p, ()) p ⋆ F)) m :=
      sep_pure_l.mpr ⟨hOthers, by rwa [Std.ExtHashMap.emp_sep]⟩
    exact sep_cast hPure (by ac_rfl)
  refine ⟨H1, p, F, hwf, rcObjRefWf_share_preserves (singleRcObjHeapInv R p) hwf hroom,
    hmInv, ?_⟩
  intro H' m' hShare _ hm'
  dsimp only [rcObjRefOwnedRep] at hShare hm'
  simp only [hp0, hSc, Bool.false_eq_true, or_self, ↓reduceIte] at hShare
  subst hShare
  exact hm'

/-- Non-vacuity witness: `(rcObjRefOwnedRep (singleRcObjHeapInv R p)).decValSpec` is directly
inhabitable for a concrete exclusive (`rc = 1`) heap object cell `RcObjCellAt R p e`, restoring
the empty heap `RcObjHeap.empty`. -/
theorem rcObjRefOwnedRep_decValSpec_nonvacuous_alloc {β : Type} (R : BytesRep β)
    (p : BitVec 64) (csSz : BitVec 16) (other tag : BitVec 8) (v : β)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hp0 : p ≠ 0#64) (hSc : isTaggedScalar p = false)
    (hm : (RcObjCellAt R p { hdr := { rc := 1#32, csSz, other, tag }, val := v } ⋆ F) m)
    (X : XPost) :
    (rcObjRefOwnedRep (singleRcObjHeapInv R p)).decValSpec (p, ()) m
      (fun () m' => (singleRcObjHeapInv R p RcObjHeap.empty ⋆ F) m') X := by
  let e : RcObjEntry β := { hdr := { rc := 1#32, csSz, other, tag }, val := v }
  let H1 := RcObjHeap.empty.insert p e
  have hmem : H1 p = some e := RcObjHeap.insert_self RcObjHeap.empty p e
  have hExcl : e.hdr.isExcl = true := by change (1#32 == 1#32) = true; decide
  have hNotPers : e.hdr.isPersistent = false := by change (1#32 == 0#32) = false; decide
  have hno : e.hdr.rc.toNat + 1 < 2 ^ 31 := by
    change (1#32 : BitVec 32).toNat + 1 < 2 ^ 31
    decide
  have hwf : RcObjRefWf H1 p := Or.inr (Or.inr ⟨e, hmem, hno⟩)
  have hOthers : ∀ q, q ≠ p → H1 q = none := fun q hne =>
    RcObjHeap.insert_ne RcObjHeap.empty hne e
  have hmCell := rcObjRefArgPred_alloc R hp0 hSc hExcl hm
  have hmInv : (singleRcObjHeapInv R p H1 ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m := by
    dsimp only [singleRcObjHeapInv]
    rw [hmem]
    dsimp only
    have hPure : (pureSep (∀ q, q ≠ p → H1 q = none) ⋆
        (RcTrackedCellAt R p e 1 ⋆ rcObjRefArgPred (p, ()) p ⋆ F)) m :=
      sep_pure_l.mpr ⟨hOthers, by rwa [Std.ExtHashMap.emp_sep]⟩
    exact sep_cast hPure (by ac_rfl)
  refine RcOwnedRep.decValSpec_intro (rcObjRefOwnedRep (singleRcObjHeapInv R p)) H1 p F hwf
    hmInv ?_
  intro H' m' hDrop hm'
  dsimp only [rcObjRefOwnedRep] at hDrop hm'
  simp only [hp0, hSc, Bool.false_eq_true, or_self, ↓reduceIte] at hDrop
  have hDec : H1.decAt p = RcObjHeap.empty := by
    dsimp only [RcObjHeap.decAt]
    rw [hmem]
    simp only [hNotPers, hExcl, Bool.false_eq_true, ↓reduceIte]
    exact RcObjHeap.erase_insert_of_none rfl
  rw [hDec] at hDrop
  subst hDrop
  exact hm'

end

end LeanQbe.T.Rep
