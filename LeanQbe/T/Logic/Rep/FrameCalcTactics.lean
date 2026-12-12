/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.Array
public meta import LeanQbe.T.Logic.FrameCalc.Std.Array
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public meta import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.StateLens
public meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Logic.Rep.Tup
public import LeanQbe.T.Logic.Rep.Array
public import LeanQbe.T.Logic.Rep.Slice
public import LeanQbe.T.Logic.Rep.RepSimpAttr
public meta import LeanQbe.T.Logic.Rep.RepSimpAttr
public import LeanQbe.T.Logic.Rep.Owned
public import LeanQbe.T.Logic.Rep.Functor
public import LeanQbe.T.Logic.Rep.RcOwned
public import LeanQbe.T.Logic.Rep.Containers
public import LeanQbe.T.Logic.Rep.RoBridge

/-!
# Representation-Polymorphic `FrameCalc` Procedures & Tactics (`Logic.Rep.FrameCalcTactics`)

Meta/tactic layer for `LeanQbe.T.Rep` (isolated from zero-meta `Rep/{Tup,Core,Array,Slice}`;
named `*Tactics.lean` per M3/M4):
* `arrayBy_isArray` and `@[frameproc LeanQbe.T.Rep.arrayBy] arrayBySlice`: full `framecalc`
  element focusing, replacement, sub-array slicing, and arbitrary-stride inner-field byte carving
  (with graceful `none` fallback on symbolic strides for Layer B1).
* `repElem`, `pureSep`, `Rep.atPtr`, `Rep.argPred`, and `Rep.outSlot` `@[framecalc]` rules.
* Protected spatial heads (`FixedBufAt`, `arrayBySlack`, `pureSep`) and `CtxBox` / `FixedBufFits`
  structural pure-goal discharge in `fcall!`.
* `fcall_rep` and `fwhile_rep` tactics for representation-polymorphic call and loop proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rep

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 1. Named 2-Arg Byte-Encoded Element Predicate -/

@[expose] public section

/-- Named 2-arg byte-encoded element predicate `bytes p (toBytes a)` enabling `FC.Array.proc`
(`twoArgApp?`) and `@[framecalc]` `ruleFold` to round-trip inner-field reads and writes on
`arrayBy R` for any `BytesRep` aggregate. -/
def repElem {α : Type} (toBytes : α → List UInt8) (p : BitVec 64) (a : α) : Mem 64 → Prop :=
  bytes p (toBytes a)

end

/-! ## 2. `IsArray` Bridges, `@[framecalc]` Rules & `pureSep` Extraction Combinators -/

public section

theorem arrayBy_isArray {α : Type} (R : Rep α) :
    IsArray R.size R.atPtr (arrayBy R) :=
  ⟨arrayBy_nil R, arrayBy_cons R⟩

theorem arrayBy_isArray_of {α : Type} (R : Rep α) (n : Nat)
    (elem : BitVec 64 → α → Mem 64 → Prop)
    (hn : R.size = n) (helem : R.atPtr = elem) :
    IsArray n elem (arrayBy R) := by
  subst hn; subst helem
  exact arrayBy_isArray R

theorem bv64_base_eq_add_mul_zero (b : BitVec 64) (n : Nat) :
    b = b + BitVec.ofNat 64 (n * 0) := by
  simp

theorem bv64_mul_ofNat_uncond (idx : BitVec 64) (n : Nat) :
    idx * BitVec.ofNat 64 n = BitVec.ofNat 64 (n * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm, Nat.mul_mod]
  simp [Nat.mod_eq_of_lt idx.isLt]

theorem bv64_add_mul_ofNat_eq (b idx : BitVec 64) (n : Nat) :
    b + idx * BitVec.ofNat 64 n = b + BitVec.ofNat 64 (n * idx.toNat) := by
  rw [bv64_mul_ofNat_uncond]

theorem bv64_add_ofNat_mul_eq (b idx : BitVec 64) (n : Nat) :
    b + BitVec.ofNat 64 n * idx = b + BitVec.ofNat 64 (n * idx.toNat) := by
  rw [BitVec.mul_comm, bv64_mul_ofNat_uncond]

theorem bv64_add_stride1_eq (b idx : BitVec 64) :
    b + idx = b + BitVec.ofNat 64 (1 * idx.toNat) := by
  rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem bv64_add_shl_nat_eq (b idx : BitVec 64) (sh n : Nat) (hn : 2 ^ sh = n) :
    b + (idx <<< sh) = b + BitVec.ofNat 64 (n * idx.toNat) := by
  subst hn
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Nat.mul_comm (2 ^ sh), Nat.add_mod_mod]

theorem bv64_add_shl_bv_eq (b idx : BitVec 64) (sh : BitVec 64) (n : Nat)
    (hn : 2 ^ sh.toNat = n) :
    b + (idx <<< sh) = b + BitVec.ofNat 64 (n * idx.toNat) := by
  rw [BitVec.shiftLeft_eq']
  exact bv64_add_shl_nat_eq b idx sh.toNat n hn

@[framecalc] theorem repElem_eq_bytes {α : Type} (toBytes : α → List UInt8)
    (p : BitVec 64) (a : α) :
    repElem toBytes p a = bytes p (toBytes a) :=
  rfl

attribute [framecalc] LeanQbe.T.Rep.arrayBy_nil

/-- An `arrayBy` of provable length `0` is `emp` (drops empty leftover slices). -/
@[framecalc →] theorem arrayBy_len0 {α : Type} (R : Rep α) (a : BitVec 64) (xs : List α)
    (h : xs.length = 0) (m : Mem 64) (hm : arrayBy R a xs m) : emp m := by
  rw [List.eq_nil_of_length_eq_zero h] at hm
  exact hm

/-- An `arrayBy` target of provable length `0` is satisfied by `emp`. -/
@[framecalc ←] theorem arrayBy_len0_of_emp {α : Type} (R : Rep α) (a : BitVec 64) (xs : List α)
    (h : xs.length = 0) (m : Mem 64) (hm : emp m) : arrayBy R a xs m := by
  rw [List.eq_nil_of_length_eq_zero h]
  exact hm

/-- A `pureSep φ` source atom has empty footprint (`emp`). -/
@[framecalc →] theorem pureSep_to_emp (φ : Prop) (m : Mem 64) (hm : pureSep φ m) : emp m :=
  hm.2

/-- A `pureSep φ` target atom reduces to `emp` with coupled pure obligation `Later φ`. -/
@[framecalc ←] theorem pureSep_of_emp (φ : Prop) (hφ : FC.Later φ) (m : Mem 64) (hm : emp m) :
    pureSep φ m :=
  ⟨hφ, hm⟩

/-! ### Canonical `Rep.atPtr` Normalization Rules -/

@[framecalc] theorem scalar_atPtr_eq (t : Ty) (h : t.size = 8 * t.bytes)
    (hpos : 0 < t.bytes) (p : BitVec 64) (v : Val t) :
    (BytesRep.scalar t h hpos).toRep.atPtr p v = cell (t := t) p v := rfl

@[framecalc norm] theorem u8_atPtr_norm (p : BitVec 64) (v : BitVec 8) :
    Rep.u8.atPtr p v = cell (t := i8) p v := rfl

@[framecalc norm] theorem u16_atPtr_norm (p : BitVec 64) (v : BitVec 16) :
    Rep.u16.atPtr p v = cell (t := i16) p v := rfl

@[framecalc norm] theorem u32_atPtr_norm (p : BitVec 64) (v : BitVec 32) :
    Rep.u32.atPtr p v = cell (t := i32) p v := rfl

@[framecalc norm] theorem u64_atPtr_norm (p : BitVec 64) (v : BitVec 64) :
    Rep.u64.atPtr p v = cell64 p v := rfl

@[framecalc norm] theorem f32_atPtr_norm (p : BitVec 64) (v : BitVec 32) :
    Rep.f32.atPtr p v = cell (t := LeanQbe.T.f32) p v := rfl

@[framecalc norm] theorem f64_atPtr_norm (p : BitVec 64) (v : BitVec 64) :
    Rep.f64.atPtr p v = cell (t := LeanQbe.T.f64) p v := rfl

@[framecalc norm] theorem bool_atPtr_norm (p : BitVec 64) (v : Bool) :
    Rep.bool.atPtr p v = cell (t := .bool) p v := rfl

@[framecalc norm] theorem unit_atPtr_norm (p : BitVec 64) (u : Unit) :
    Rep.unit.atPtr p u = bytes p [0] := rfl

@[framecalc] theorem mkRegHandle_atPtr_eq {α : Type} (sz al : Nat) (t : Ty)
    (toReg : α → Val t) (toB : α → List UInt8) (fromB : List UInt8 → α)
    (hsz : 0 < sz) (hal : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toB a).length = sz) (hfb : ∀ a, fromB (toB a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toB (fromB bs) = bs)
    (p : BitVec 64) (a : α) :
    (BytesRep.mkRegHandle sz al t toReg toB fromB hsz hal hdvd hlen hfb surj htf).toRep.atPtr p a =
      bytes p (toB a) := rfl

@[framecalc] theorem mkSroa_atPtr_eq {α : Type} (sz al : Nat) (ts : List Ty)
    (toRegs : α → Tup Val ts) (toB : α → List UInt8) (fromB : List UInt8 → α)
    (hsz : 0 < sz) (hal : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toB a).length = sz) (hfb : ∀ a, fromB (toB a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toB (fromB bs) = bs)
    (p : BitVec 64) (a : α) :
    (BytesRep.mkSroa sz al ts toRegs toB fromB hsz hal hdvd hlen hfb surj htf).toRep.atPtr p a =
      bytes p (toB a) := rfl

@[framecalc] theorem mkMemOnly_atPtr_eq {α : Type} (sz al : Nat)
    (toB : α → List UInt8) (fromB : List UInt8 → α)
    (hsz : 0 < sz) (hal : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toB a).length = sz) (hfb : ∀ a, fromB (toB a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toB (fromB bs) = bs)
    (p : BitVec 64) (a : α) :
    (BytesRep.mkMemOnly sz al toB fromB hsz hal hdvd hlen hfb surj htf).toRep.atPtr p a =
      bytes p (toB a) := rfl

@[framecalc] theorem mkMemOnly_argPred_eq {α : Type} (sz al : Nat)
    (toB : α → List UInt8) (fromB : List UInt8 → α)
    (hsz : 0 < sz) (hal : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toB a).length = sz) (hfb : ∀ a, fromB (toB a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toB (fromB bs) = bs)
    (vs : Tup Val [i64]) (a : α) :
    (BytesRep.mkMemOnly sz al toB fromB hsz hal hdvd hlen hfb surj htf).toRep.argPred vs a =
      bytes vs.1 (toB a) := rfl

/-! ### Canonical `Rep.argPred` & `Rep.outSlot` Framing Rules -/

@[framecalc ←] theorem scalar_argPred_bwd (t : Ty) (h : t.size = 8 * t.bytes)
    (hpos : 0 < t.bytes) (vs : Tup Val [t]) (m : Mem 64) (hm : emp m) :
    (BytesRep.scalar t h hpos).toRep.argPred vs vs.1 m := ⟨rfl, hm⟩

@[framecalc ←] theorem scalar_argPred_of_eq (t : Ty) (h : t.size = 8 * t.bytes)
    (hpos : 0 < t.bytes) (vs : Tup Val [t]) (a : Val t) (heq : FC.Later (vs.1 = a))
    (m : Mem 64) (hm : emp m) :
    (BytesRep.scalar t h hpos).toRep.argPred vs a m := ⟨heq, hm⟩

@[framecalc →] theorem scalar_argPred_to_emp (t : Ty) (h : t.size = 8 * t.bytes)
    (hpos : 0 < t.bytes) (vs : Tup Val [t]) (a : Val t) (m : Mem 64)
    (hm : (BytesRep.scalar t h hpos).toRep.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem u8_argPred_bwd (vs : Tup Val [i8]) (m : Mem 64) (hm : emp m) :
    Rep.u8.argPred vs vs.1 m := ⟨rfl, hm⟩

@[framecalc ←] theorem u8_argPred_of_eq (vs : Tup Val [i8]) (a : BitVec 8)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) :
    Rep.u8.argPred vs a m := ⟨heq, hm⟩

@[framecalc →] theorem u8_argPred_to_emp (vs : Tup Val [i8]) (a : BitVec 8)
    (m : Mem 64) (hm : Rep.u8.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem u16_argPred_bwd (vs : Tup Val [i16]) (m : Mem 64) (hm : emp m) :
    Rep.u16.argPred vs vs.1 m := ⟨rfl, hm⟩

@[framecalc ←] theorem u16_argPred_of_eq (vs : Tup Val [i16]) (a : BitVec 16)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) :
    Rep.u16.argPred vs a m := ⟨heq, hm⟩

@[framecalc →] theorem u16_argPred_to_emp (vs : Tup Val [i16]) (a : BitVec 16)
    (m : Mem 64) (hm : Rep.u16.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem u32_argPred_bwd (vs : Tup Val [i32]) (m : Mem 64) (hm : emp m) :
    Rep.u32.argPred vs vs.1 m := ⟨rfl, hm⟩

@[framecalc ←] theorem u32_argPred_of_eq (vs : Tup Val [i32]) (a : BitVec 32)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) :
    Rep.u32.argPred vs a m := ⟨heq, hm⟩

@[framecalc →] theorem u32_argPred_to_emp (vs : Tup Val [i32]) (a : BitVec 32)
    (m : Mem 64) (hm : Rep.u32.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem u64_argPred_bwd (vs : Tup Val [i64]) (m : Mem 64) (hm : emp m) :
    Rep.u64.argPred vs vs.1 m := ⟨rfl, hm⟩

@[framecalc ←] theorem u64_argPred_of_eq (vs : Tup Val [i64]) (a : BitVec 64)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) :
    Rep.u64.argPred vs a m := ⟨heq, hm⟩

@[framecalc →] theorem u64_argPred_to_emp (vs : Tup Val [i64]) (a : BitVec 64)
    (m : Mem 64) (hm : Rep.u64.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem bool_argPred_bwd (vs : Tup Val [.bool]) (m : Mem 64) (hm : emp m) :
    Rep.bool.argPred vs vs.1 m := ⟨rfl, hm⟩

@[framecalc ←] theorem bool_argPred_of_eq (vs : Tup Val [.bool]) (a : Bool)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) :
    Rep.bool.argPred vs a m := ⟨heq, hm⟩

@[framecalc →] theorem bool_argPred_to_emp (vs : Tup Val [.bool]) (a : Bool)
    (m : Mem 64) (hm : Rep.bool.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem unit_argPred_bwd (vs : Tup Val [i8]) (u : Unit) (m : Mem 64)
    (hm : emp m) : Rep.unit.argPred vs u m := ⟨trivial, hm⟩

@[framecalc →] theorem unit_argPred_to_emp (vs : Tup Val [i8]) (u : Unit)
    (m : Mem 64) (hm : Rep.unit.argPred vs u m) : emp m := hm.2

@[framecalc ←] theorem f32_argPred_bwd (vs : Tup Val [LeanQbe.T.f32]) (m : Mem 64) (hm : emp m) :
    Rep.f32.argPred vs vs.1 m := ⟨rfl, hm⟩

@[framecalc ←] theorem f32_argPred_of_eq (vs : Tup Val [LeanQbe.T.f32]) (a : BitVec 32)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) :
    Rep.f32.argPred vs a m := ⟨heq, hm⟩

@[framecalc →] theorem f32_argPred_fwd (vs : Tup Val [LeanQbe.T.f32]) (a : BitVec 32)
    (m : Mem 64) (hm : Rep.f32.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem f64_argPred_bwd (vs : Tup Val [LeanQbe.T.f64]) (m : Mem 64) (hm : emp m) :
    Rep.f64.argPred vs vs.1 m := ⟨rfl, hm⟩

@[framecalc ←] theorem f64_argPred_of_eq (vs : Tup Val [LeanQbe.T.f64]) (a : BitVec 64)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) :
    Rep.f64.argPred vs a m := ⟨heq, hm⟩

@[framecalc →] theorem f64_argPred_fwd (vs : Tup Val [LeanQbe.T.f64]) (a : BitVec 64)
    (m : Mem 64) (hm : Rep.f64.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem fixedPtrFunRep_argPred_bwd (pTarget : BitVec 64)
    (vs : Tup Val [i64]) (u : Unit) (heq : FC.Later (vs.1 = pTarget))
    (m : Mem 64) (hm : emp m) : (fixedPtrFunRep pTarget).argPred vs u m :=
  ⟨heq, hm⟩

@[framecalc →] theorem fixedPtrFunRep_argPred_fwd (pTarget : BitVec 64)
    (vs : Tup Val [i64]) (u : Unit) (m : Mem 64)
    (hm : (fixedPtrFunRep pTarget).argPred vs u m) : emp m :=
  hm.2

theorem SpanArgPred_unfold {α : Type} (R : Rep α) (vs : Tup Val [i64, i64])
    (s : SpanState α) :
    SpanArgPred R vs s =
      (pureSep (vs.1 = s.data ∧ vs.2.1.toNat = s.xs.length) ⋆ arrayBy R s.data s.xs) :=
  rfl

theorem ArenaBufArgPred_unfold {α : Type} (R : BytesRep α) (vs : Tup Val [i64, i64, i64])
    (st : ArenaBufState α) :
    ArenaBufArgPred R vs st =
      (pureSep (vs.1 = st.data ∧ vs.2.1 = BitVec.ofNat 64 st.xs.length ∧
          vs.2.2.1 = BitVec.ofNat 64 st.cap) ⋆
        ArenaBufPayload R st) :=
  rfl

@[framecalc norm] theorem u8_outSlot_norm (outs : Tup Val []) :
    Rep.u8.outSlot outs = emp := rfl

@[framecalc norm] theorem u16_outSlot_norm (outs : Tup Val []) :
    Rep.u16.outSlot outs = emp := rfl

@[framecalc norm] theorem u32_outSlot_norm (outs : Tup Val []) :
    Rep.u32.outSlot outs = emp := rfl

@[framecalc norm] theorem u64_outSlot_norm (outs : Tup Val []) :
    Rep.u64.outSlot outs = emp := rfl

@[framecalc norm] theorem f32_outSlot_norm (outs : Tup Val []) :
    Rep.f32.outSlot outs = emp := rfl

@[framecalc norm] theorem f64_outSlot_norm (outs : Tup Val []) :
    Rep.f64.outSlot outs = emp := rfl

@[framecalc norm] theorem bool_outSlot_norm (outs : Tup Val []) :
    Rep.bool.outSlot outs = emp := rfl

@[framecalc norm] theorem unit_outSlot_norm (outs : Tup Val []) :
    Rep.unit.outSlot outs = emp := rfl

@[simp] theorem bytesRep_u8_size   : BytesRep.u8.size   = 1 := rfl
@[simp] theorem bytesRep_u16_size  : BytesRep.u16.size  = 2 := rfl
@[simp] theorem bytesRep_u32_size  : BytesRep.u32.size  = 4 := rfl
@[simp] theorem bytesRep_u64_size  : BytesRep.u64.size  = 8 := rfl
@[simp] theorem bytesRep_ptr_size  : BytesRep.ptr.size  = 8 := rfl
@[simp] theorem bytesRep_f32_size  : BytesRep.f32.size  = 4 := rfl
@[simp] theorem bytesRep_f64_size  : BytesRep.f64.size  = 8 := rfl
@[simp] theorem bytesRep_bool_size : BytesRep.bool.size = 1 := rfl
@[simp] theorem bytesRep_unit_size : BytesRep.unit.size = 1 := rfl

@[simp] theorem bytesRep_u8_align   : BytesRep.u8.align   = 1 := rfl
@[simp] theorem bytesRep_u16_align  : BytesRep.u16.align  = 2 := rfl
@[simp] theorem bytesRep_u32_align  : BytesRep.u32.align  = 4 := rfl
@[simp] theorem bytesRep_u64_align  : BytesRep.u64.align  = 8 := rfl
@[simp] theorem bytesRep_ptr_align  : BytesRep.ptr.align  = 8 := rfl
@[simp] theorem bytesRep_f32_align  : BytesRep.f32.align  = 4 := rfl
@[simp] theorem bytesRep_f64_align  : BytesRep.f64.align  = 8 := rfl
@[simp] theorem bytesRep_bool_align : BytesRep.bool.align = 1 := rfl
@[simp] theorem bytesRep_unit_align : BytesRep.unit.align = 1 := rfl

attribute [rep_simp]
  bytesRep_u8_size bytesRep_u16_size bytesRep_u32_size bytesRep_u64_size bytesRep_ptr_size
  bytesRep_f32_size bytesRep_f64_size bytesRep_bool_size bytesRep_unit_size
  pureSep_sep_l pureSep_sep_r pureSep_true pureSep_false
  Rep.prod_argPred_append RepPack.argPred_cons_append
  arrayBy_nil arrayBy_cons
  arrayBy_u8_eq arrayBy_u16_eq arrayBy_u32_eq arrayBy_u64_eq_array64 arrayBy_ptr_eq_array64
  arrayBy_f32_eq arrayBy_f64_eq arrayBy_bool_eq
  OptArgPred_none OptArgPred_some ExpArgPred_ok ExpArgPred_error
  regionsList_nil regionsList_cons LiveAllocMap.insert_self LiveAllocMap.erase_self

macro "rep_simp" : tactic => `(tactic| simp only [rep_simp])
macro "rep_simp_all" : tactic => `(tactic| simp only [rep_simp] at *)

/-! ### `pureSep` Post-Call Extraction Combinators (`fcall_rep`) -/

theorem strip_pureSep_atom (φ : Prop) (m : Mem 64) (hm : pureSep φ m) : φ ∧ emp m :=
  hm

theorem strip_pureSep_left {P P' Q : Mem 64 → Prop} {φ : Prop}
    (h : ∀ m, P m → φ ∧ P' m) (m : Mem 64) (hm : (P ⋆ Q) m) :
    φ ∧ (P' ⋆ Q) m := by
  obtain ⟨m₁, m₂, hu, hd, hp, hq⟩ := sep_iff.mp hm
  obtain ⟨hφ, hp'⟩ := h m₁ hp
  exact ⟨hφ, sep_iff.mpr ⟨m₁, m₂, hu, hd, hp', hq⟩⟩

theorem strip_pureSep_left_emp {P Q : Mem 64 → Prop} {φ : Prop}
    (h : ∀ m, P m → φ ∧ emp m) (m : Mem 64) (hm : (P ⋆ Q) m) :
    φ ∧ Q m := by
  have ⟨hφ, hq⟩ := strip_pureSep_left h m hm
  exact ⟨hφ, by rwa [emp_sep] at hq⟩

theorem strip_pureSep_right {P Q Q' : Mem 64 → Prop} {φ : Prop}
    (h : ∀ m, Q m → φ ∧ Q' m) (m : Mem 64) (hm : (P ⋆ Q) m) :
    φ ∧ (P ⋆ Q') m := by
  obtain ⟨m₁, m₂, hu, hd, hp, hq⟩ := sep_iff.mp hm
  obtain ⟨hφ, hq'⟩ := h m₂ hq
  exact ⟨hφ, sep_iff.mpr ⟨m₁, m₂, hu, hd, hp, hq'⟩⟩

theorem strip_pureSep_right_emp {P Q : Mem 64 → Prop} {φ : Prop}
    (h : ∀ m, Q m → φ ∧ emp m) (m : Mem 64) (hm : (P ⋆ Q) m) :
    φ ∧ P m := by
  have ⟨hφ, hp⟩ := strip_pureSep_right h m hm
  exact ⟨hφ, by rwa [sep_emp] at hp⟩

/-! ### Tactic Syntax (`fcall_rep`, `fwhile_rep`) -/

syntax (name := grindFcallRep) "fcall_rep" (ppSpace colGt term)? (" using " term)? : grind
syntax (name := tacFcallRep) "fcall_rep" (ppSpace colGt term)? (" using " term)? : tactic

syntax (name := grindFwhileRep) "fwhile_rep"
  (ppSpace "(" &"proj" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : grind

syntax (name := tacFwhileRep) "fwhile_rep"
  (ppSpace "(" &"proj" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : tactic

end

/-! ## 3. `arrayByKind` & `@[frameproc LeanQbe.T.Rep.arrayBy] arrayBySlice` -/

public meta section

namespace FC.Rep

open Lean Meta
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep

initialize repSizeMemoRef : IO.Ref (Std.HashMap Lean.Expr (Option Nat)) ← IO.mkRef {}

initialize FC.registerAddrCacheClearer (repSizeMemoRef.set {})

private def evalRepSizeMemo (α R : Lean.Expr) : MetaM (Option Nat) := do
  let cacheable := !R.hasFVar && !R.hasMVar && !R.hasLooseBVars &&
    !α.hasFVar && !α.hasMVar && !α.hasLooseBVars
  if cacheable then
    if let some res := (← repSizeMemoRef.get)[R]? then
      return res
  let sizeWhnf ← whnf (mkApp2 (mkConst ``LeanQbe.T.Rep.Rep.size) α R)
  let n? := match FC.natLit? sizeWhnf with
    | some n => if n > 0 then some n else none
    | none => none
  if cacheable then
    repSizeMemoRef.modify fun m =>
      let m := if m.size > 1024 then {} else m
      m.insert R n?
  return n?

/-- Resolve `R.atPtr` to a named 2-arg spatial predicate (`cell t`, `cell64`, `repElem toBytes`,
or `Rep.atPtr R`) so `FC.Array.proc` (`twoArgApp?`) and `ruleFold` round-trip reads and writes. -/
private def resolveRepElem (α R : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let atPtrRaw := mkApp2 (mkConst ``LeanQbe.T.Rep.Rep.atPtr) α R
  let atPtrW ← whnf atPtrRaw
  if !atPtrW.isLambda then
    let pf ← mkExpectedTypeHint (← mkEqRefl atPtrW) (← mkEq atPtrRaw atPtrW)
    return (atPtrW, pf)
  let repElem? ← lambdaTelescope atPtrW fun xs body => do
    if xs.size != 2 then return none
    let pFv := xs[0]!
    let aFv := xs[1]!
    let b := body.consumeMData
    let bs? : Option Lean.Expr :=
      if b.isAppOfArity ``LeanQbe.T.bytes 2 && b.getArg! 0 == pFv then
        some (b.getArg! 1)
      else if b.isAppOfArity ``Eq 3 && (b.getArg! 1).isAppOfArity ``List.At 2 &&
          (b.getArg! 1).getArg! 1 == pFv then
        some ((b.getArg! 1).getArg! 0)
      else none
    let some bs := bs? | return none
    if bs.containsFVar pFv.fvarId! then return none
    let toBytesFn ←
      if bs.isApp && bs.appArg! == aFv && !bs.appFn!.containsFVar aFv.fvarId! then
        pure bs.appFn!
      else
        mkLambdaFVars #[aFv] bs
    let cand := mkApp2 (mkConst ``LeanQbe.T.Rep.repElem) α toBytesFn
    if ← withNewMCtxDepth (isDefEq atPtrRaw cand) then
      let pf ← mkExpectedTypeHint (← mkEqRefl cand) (← mkEq atPtrRaw cand)
      return some (cand, pf)
    return none
  if let some res := repElem? then
    return res
  return (atPtrRaw, ← mkEqRefl atPtrRaw)

/-- Recognises `arrayBy R addr xs` whenever `R.size` evaluates to a positive numeral `n`;
gracefully returns `none` when `R.size` is symbolic (Layer B1 fallback). -/
def arrayByKind : FC.Array.Kind := fun e => do
  unless e.isAppOfArity ``LeanQbe.T.Rep.arrayBy 4 do return none
  let α := e.getArg! 0
  let R := e.getArg! 1
  let some n ← evalRepSizeMemo α R | return none
  let nE := mkNatLit n
  let sizeRaw := mkApp2 (mkConst ``LeanQbe.T.Rep.Rep.size) α R
  let hn ← mkExpectedTypeHint (← mkEqRefl nE) (← mkEq sizeRaw nE)
  let (elem, helem) ← resolveRepElem α R
  let arr := mkApp2 (mkConst ``LeanQbe.T.Rep.arrayBy) α R
  let isArr := mkAppN (mkConst ``LeanQbe.T.Rep.arrayBy_isArray_of) #[α, R, nE, elem, hn, helem]
  return some {
    addr := e.getArg! 2
    list := e.getArg! 3
    elemBytes := n
    elem := elem
    arr := arr
    isArray := isArr
  }

private def twoArgAppRep? (fn e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  unless e.isApp && e.appFn!.isApp do return none
  let f := e.appFn!.appFn!
  if f == fn || (← withNewMCtxDepth (withReducible (isDefEq f fn))) then
    return some (e.appFn!.appArg!, e.appArg!)
  return none

private def matchRestRep (view : FC.Array.View) (k delta xs pre suf : Lean.Expr) : MetaM Bool := do
  let some (_, preXs) ← twoArgAppRep? view.arr pre | return false
  let some (_, sufXs) ← twoArgAppRep? view.arr suf | return false
  let tk ← mkAppM ``List.take #[k, xs]
  let ok1 ← if preXs == tk then pure true else withReducible (isDefEq preXs tk)
  unless ok1 do return false
  let dp ← mkAppM ``List.drop #[← mkAppM ``HAdd.hAdd #[k, delta], xs]
  if sufXs == dp then pure true else withReducible (isDefEq sufXs dp)

private def isBv64TyExpr (ty : Lean.Expr) : Bool :=
  let ty := ty.consumeMData
  ty.isAppOfArity ``BitVec 1 && FC.natLit? ty.appArg! == some 64

private partial def evalBv64ConstLit? (e0 : Lean.Expr) : Option Nat :=
  let e := e0.consumeMData
  if let some n := FC.natLit? e then
    some (n % (2 ^ 64))
  else if e.isAppOfArity ``HAdd.hAdd 6 && isBv64TyExpr (e.getArg! 0) then do
    let a ← evalBv64ConstLit? (e.getArg! 4)
    let b ← evalBv64ConstLit? (e.getArg! 5)
    some ((a + b) % (2 ^ 64))
  else if e.isAppOfArity ``HMul.hMul 6 && isBv64TyExpr (e.getArg! 0) then do
    let a ← evalBv64ConstLit? (e.getArg! 4)
    let b ← evalBv64ConstLit? (e.getArg! 5)
    some ((a * b) % (2 ^ 64))
  else none

private def mkToNat64Expr (x : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) x

private def mkScaledAddrRhs (b : Lean.Expr) (n : Nat) (k : Lean.Expr) : MetaM Lean.Expr := do
  let nk ← mkAppM ``HMul.hMul #[mkNatLit n, k]
  let off := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) nk
  mkAppM ``HAdd.hAdd #[b, off]

/-- Match `eAddr` against `b + scaledIndex` at stride `n`, returning `(k : Nat, haddr)` where
`haddr : eAddr = b + BitVec.ofNat 64 (n * k)` (with E-graph base alignment when `b' != b`). -/
private def matchScaledElemAddr? (b eAddr : Lean.Expr) (n : Nat) :
    FC.GrindContextM (Option (Lean.Expr × Lean.Expr)) := do
  let e := eAddr.consumeMData
  let alignBase? (bCand : Lean.Expr) : FC.GrindContextM (Option (Option Lean.Expr)) := do
    if bCand == b then return some none
    if let some h ← FC.egraphEq? bCand b then return some (some h)
    if let some h? ← FC.proveArgEq? bCand b (useSolver := false) then return some h?
    return none
  if let some hBase? ← alignBase? e then
    let k := mkNatLit 0
    let rhs ← FC.withCtx (mkScaledAddrRhs b n k)
    let h0 := mkApp2 (mkConst ``LeanQbe.T.Rep.bv64_base_eq_add_mul_zero) b (mkNatLit n)
    let pf ← FC.withCtx do
      let p ← match hBase? with | none => pure h0 | some hb => mkEqTrans hb h0
      mkExpectedTypeHint p (← mkEq eAddr rhs)
    return some (k, pf)
  unless e.isAppOfArity ``HAdd.hAdd 6 && isBv64TyExpr (e.getArg! 0) do return none
  let lhs := e.getArg! 4
  let off := (e.getArg! 5).consumeMData
  let some hBase? ← alignBase? lhs | return none
  let transportBase (rawPfOnB : Lean.Expr) (k : Lean.Expr) : MetaM Lean.Expr := do
    let rhs ← mkScaledAddrRhs b n k
    let pf ← match hBase? with
      | none => pure rawPfOnB
      | some hb =>
        let addOff ← mkCongrFun (← mkCongrArg e.appFn!.appFn! hb) (e.getArg! 5)
        mkEqTrans addOff rawPfOnB
    mkExpectedTypeHint pf (← mkEq eAddr rhs)
  -- 1. Constant multiple `b + c` with `c % n == 0`
  if let some c := evalBv64ConstLit? off then
    if c % n == 0 then
      let k := mkNatLit (c / n)
      let pf ← FC.withCtx do
        let bPlusRhs ← mkScaledAddrRhs b n k
        transportBase (← mkEqRefl bPlusRhs) k
      return some (k, pf)
  -- 2. `b + idx * n` or `b + n * idx`
  if off.isAppOfArity ``HMul.hMul 6 && isBv64TyExpr (off.getArg! 0) then
    let m1 := off.getArg! 4
    let m2 := off.getArg! 5
    if FC.natLit? m2 == some n then
      let k := mkToNat64Expr m1
      let raw := mkApp3 (mkConst ``LeanQbe.T.Rep.bv64_add_mul_ofNat_eq) b m1 (mkNatLit n)
      return some (k, ← FC.withCtx (transportBase raw k))
    if FC.natLit? m1 == some n then
      let k := mkToNat64Expr m2
      let raw := mkApp3 (mkConst ``LeanQbe.T.Rep.bv64_add_ofNat_mul_eq) b m2 (mkNatLit n)
      return some (k, ← FC.withCtx (transportBase raw k))
  -- 3. `b + (idx <<< sh)` with `2 ^ sh == n`
  if off.isAppOfArity ``HShiftLeft.hShiftLeft 6 && isBv64TyExpr (off.getArg! 0) &&
      isBv64TyExpr (off.getArg! 2) then
    let idx := off.getArg! 4
    let shE := off.getArg! 5
    if let some sh := FC.natLit? shE then
      if sh < 64 && (2 ^ sh == n) then
        let k := mkToNat64Expr idx
        let pf ← FC.withCtx do
          let shTy := off.getArg! 1
          let hPow ← mkEqRefl (mkNatLit n)
          let raw :=
            if shTy.isConstOf ``Nat then
              mkAppN (mkConst ``LeanQbe.T.Rep.bv64_add_shl_nat_eq)
                #[b, idx, shE, mkNatLit n, hPow]
            else
              mkAppN (mkConst ``LeanQbe.T.Rep.bv64_add_shl_bv_eq)
                #[b, idx, shE, mkNatLit n, hPow]
          transportBase raw k
        return some (k, pf)
  -- 4. `n == 1`: `b + idx`
  if n == 1 then
    let k := mkToNat64Expr off
    let raw := mkApp2 (mkConst ``LeanQbe.T.Rep.bv64_add_stride1_eq) b off
    return some (k, ← FC.withCtx (transportBase raw k))
  return none

/-- Direct element & inner-field focusing for arbitrary-stride `arrayBy R b xs` (`0 ≤ rem < n`):
applies `IsArray.split_mul_at` at exact syntactic prefix `elemAddr` (`a` when `rem = 0`, or `a₀`
when `a = a₀ + rem`) so `bytesSlice` sees literal intra-element offset `rem` and `xs[k]` has zero
`/ n` or `% n` division noise. -/
private def tryFocusArrayByDirect? (view : FC.Array.View) (tgt : Lean.Expr) :
    FC.GrindContextM (Option FC.ProcResult) := do
  let n := view.elemBytes
  let b := view.addr
  let xs := view.list
  let elemTgt? : Option (Lean.Expr × Option Lean.Expr) ← FC.withCtx do
    if let some (a, _) ← twoArgAppRep? view.elem tgt then return some (a, none)
    if let some (a, bs) := FC.Bytes.bytesView? tgt then return some (a, some bs)
    return none
  let some (a, bs?) := elemTgt? | return none
  let matchRes? : Option (Lean.Expr × Lean.Expr × Lean.Expr) ← do
    if let some (k, haddr) ← matchScaledElemAddr? b a n then
      pure (some (a, k, haddr))
    else if let some bs := bs? then
      let aC := a.consumeMData
      if aC.isAppOfArity ``HAdd.hAdd 6 && isBv64TyExpr (aC.getArg! 0) then
        if let some rem := evalBv64ConstLit? (aC.getArg! 5) then
          if rem < n then
            if let some lenE ← FC.Bytes.targetLen? bs then
              if let some len := FC.natLit? lenE then
                if rem + len ≤ n then
                  let a0 := aC.getArg! 4
                  if let some (k, haddr) ← matchScaledElemAddr? b a0 n then
                    pure (some (a0, k, haddr))
                  else pure none
                else pure none
              else pure none
            else pure none
          else pure none
        else pure none
      else pure none
    else pure none
  let some (elemAddr, k, haddr) := matchRes? | return none
  if xs.isAppOf ``List.cons then
    if (FC.natLit? k).isSome then return none
    if (← FC.discharge? (← FC.withCtx (mkEq k (mkNatLit 0)))).isSome then return none
    if (← FC.discharge? (← FC.withCtx (mkAppM ``LE.le #[mkNatLit 1, k]))).isSome then return none
  let cLt ← FC.withCtx do mkAppM ``LT.lt #[k, ← mkAppM ``List.length #[xs]]
  let some pLt ← FC.discharge? cLt | return some (.blocked #[m!"{cLt} (index {k} bounds)"])
  let eq ← FC.withCtx (mkAppM ``LeanQbe.T.FC.IsArray.split_mul_at
    #[view.isArray, b, elemAddr, xs, k, haddr, pLt])
  let some (_, _, rhs) := (← FC.withCtx (inferType eq)).eq? | return none
  let sc ← FC.getSC
  let fold : FC.Fold := fun outs => do
    let #[mid, pre, suf] := outs | return none
    let some (_, v') ← twoArgAppRep? view.elem mid | return none
    unless ← matchRestRep view k (mkNatLit 1) xs pre suf do return none
    let eqR ← mkAppM ``LeanQbe.T.FC.IsArray.split_replace_mul_at
      #[view.isArray, b, elemAddr, xs, v', k, haddr, pLt]
    let some (_, lhsR, rhsR) := (← inferType eqR).eq? | return none
    return some (lhsR, ← FC.eqImp sc.memTy rhsR eqR, #[])
  return some (.rewrite rhs eq m!"arrayBy element [{k}]" fold)

/-- Registered `framecalc` procedure for `LeanQbe.T.Rep.arrayBy`. -/
@[frameproc LeanQbe.T.Rep.arrayBy] def arrayBySlice : FC.FrameProc := fun inp => do
  if let some view ← FC.withCtx (arrayByKind inp.src) then
    if view.elemBytes > 0 then
      let tgt ← instantiateMVars inp.tgt
      if let some res ← tryFocusArrayByDirect? view tgt then
        return res
  FC.Array.proc arrayByKind inp

end FC.Rep

end

/-! ## 4. Protected Spatial Heads, `CtxBox`/`FixedBufFits` Pure Closer & `fcall_rep`/`fwhile_rep` -/

meta section

open Lean Elab Meta Tactic
open Lean.Elab.Tactic.Grind (GrindTactic GrindTacticM)

private def isRepProtectedSpatialHead (n : Name) : Bool :=
  n == ``FixedBufAt || n == ``arrayBySlack || n == ``pureSep ||
    n == ``Rep.outSlot || n == ``Rep.argPred || n == ``Rep.atPtr || n == ``Rep.retPost ||
    n == ``SpanAt || n == ``ArenaBufAt || n == ``DynBufPayload ||
    n == ``OptArgPred || n == ``ExpArgPred

initialize FC.registerProtectedSpatialHead isRepProtectedSpatialHead

private def normGroundNatArg? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if e.isRawNatLit || e.hasFVar || e.hasExprMVar then return none
  if (← getNatValue? e).isSome then return none
  let some k := (← withDefault (whnf e)).rawNatLit? | return none
  return some (mkNatLit k)

private partial def solveRepPureGoal? (prop0 : Lean.Expr) (depth : Nat := 6) :
    FC.GrindContextM (Option Lean.Expr) := do
  if depth == 0 then return none
  let prop ← FC.withCtx do instantiateMVars prop0
  if let some pf ← FC.discharge? prop then
    return some pf
  let propW := prop.cleanupAnnotations.headBeta
  -- 0. Ground `Nat` evaluation on `=`, `≤`, `<` (e.g. `fixedBufBytes R.size N`, `[x, y].length`)
  if let some (ty, l, r) := propW.eq? then
    if ty.isConstOf ``Nat then
      let l? ← FC.withCtx (normGroundNatArg? l)
      let r? ← FC.withCtx (normGroundNatArg? r)
      if l?.isSome || r?.isSome then
        let l' := l?.getD l
        let r' := r?.getD r
        let prop' := mkApp2 propW.appFn!.appFn! l' r'
        if let some pf ← solveRepPureGoal? prop' (depth - 1) then
          return some (← FC.withCtx (mkExpectedTypeHint pf prop))
  if (propW.isAppOfArity ``LE.le 4 || propW.isAppOfArity ``LT.lt 4) &&
      (propW.getArg! 0).isConstOf ``Nat then
    let l := propW.getArg! 2
    let r := propW.getArg! 3
    let l? ← FC.withCtx (normGroundNatArg? l)
    let r? ← FC.withCtx (normGroundNatArg? r)
    if l?.isSome || r?.isSome then
      let prop' := mkApp2 propW.appFn!.appFn! (l?.getD l) (r?.getD r)
      if let some pf ← solveRepPureGoal? prop' (depth - 1) then
        return some (← FC.withCtx (mkExpectedTypeHint pf prop))
  -- 1. Peel `CtxBox P`
  if propW.isAppOfArity ``CtxBox 1 then
    let inner := propW.appArg!
    if let some pf ← solveRepPureGoal? inner (depth - 1) then
      return some (mkApp2 (mkConst ``CtxBox.intro) inner pf)
  -- 2. Structural `And`
  if propW.isAppOfArity ``And 2 then
    let a := propW.getArg! 0
    let b := propW.getArg! 1
    if let some pa ← solveRepPureGoal? a (depth - 1) then
      if let some pb ← solveRepPureGoal? b (depth - 1) then
        return some (mkApp4 (mkConst ``And.intro) a b pa pb)
  -- 3. `FixedBufFits R N pBuf` or `Rep.Fits R pBuf N` from context projections / components
  if propW.isAppOfArity ``FixedBufFits 4 then
    let α := propW.getArg! 0
    let R := propW.getArg! 1
    let N := propW.getArg! 2
    let p := propW.getArg! 3
    let rRep ← FC.withCtx (mkAppM ``BytesRep.toRep #[R])
    let rSize ← FC.withCtx (mkAppM ``Rep.size #[rRep])
    let rAlign ← FC.withCtx (mkAppM ``Rep.align #[rRep])
    let fbBytes := mkApp3 (mkConst ``fixedBufBytes) rSize N rAlign
    let c1 := mkAppN (mkConst ``Rep.Fits) #[α, rRep, p, N]
    let c2 ← FC.withCtx do
      mkAppM ``LT.lt #[fbBytes, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]]
    let c3 ← FC.withCtx do
      let pNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) p
      mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[pNat, fbBytes],
        ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]]
    if let some p1 ← solveRepPureGoal? c1 (depth - 1) then
      if let some p2 ← solveRepPureGoal? c2 (depth - 1) then
        if let some p3 ← solveRepPureGoal? c3 (depth - 1) then
          return some (mkAppN (mkConst ``FixedBufFits.mk) #[α, R, N, p, p1, p2, p3])
  if propW.isAppOfArity ``Rep.Fits 4 then
    let α := propW.getArg! 0
    let R := propW.getArg! 1
    let p := propW.getArg! 2
    let n := propW.getArg! 3
    let rSize := mkApp2 (mkConst ``Rep.size) α R
    let prodE ← FC.withCtx (mkAppM ``HMul.hMul #[rSize, n])
    let two64 ← FC.withCtx (mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])
    let pNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) p
    let c1 ← FC.withCtx (mkAppM ``LT.lt #[prodE, two64])
    let c2 ← FC.withCtx (mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[pNat, prodE], two64])
    if let some p1 ← solveRepPureGoal? c1 (depth - 1) then
      if let some p2 ← solveRepPureGoal? c2 (depth - 1) then
        return some (mkApp4 (mkConst ``And.intro) c1 c2 p1 p2)
  -- 4. Search unboxed `CtxBox` / `FixedBufFits` / `Rep.Fits` projections in local context
  let lctx ← FC.withCtx getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let dTy ← FC.withCtx do instantiateMVars d.type
    if dTy.isAppOfArity ``CtxBox 1 then
      let inner := dTy.appArg!
      let innerPf := mkApp2 (mkConst ``CtxBox.elim) inner d.toExpr
      if ← FC.withCtx (withNewMCtxDepth (isDefEq inner propW)) then
        return some innerPf
      if inner.isAppOfArity ``And 2 then
        let l := inner.getArg! 0
        let r := inner.getArg! 1
        if ← FC.withCtx (withNewMCtxDepth (isDefEq l propW)) then
          return some (mkApp3 (mkConst ``And.left) l r innerPf)
        if ← FC.withCtx (withNewMCtxDepth (isDefEq r propW)) then
          return some (mkApp3 (mkConst ``And.right) l r innerPf)
    if dTy.isAppOfArity ``FixedBufFits 4 then
      let f1 := Lean.Expr.proj ``FixedBufFits 0 d.toExpr
      let f1Ty ← FC.withCtx (inferType f1)
      if ← FC.withCtx (withNewMCtxDepth (isDefEq f1Ty propW)) then
        return some f1
  return none

initialize FC.registerFcallPureCloser (fun prop => solveRepPureGoal? prop)

private def isArgPredStopHead (n : Name) : Bool :=
  n == ``pureSep || n == ``Std.ExtHashMap.sep || n == ``Std.ExtHashMap.emp ||
    n == ``Eq || n == ``ite || n == ``dite ||
    n == ``LeanQbe.T.bytes || n == ``LeanQbe.T.region ||
    n == ``LeanQbe.T.cell || n == ``LeanQbe.T.cell64 ||
    n == ``LeanQbe.T.array || n == ``LeanQbe.T.array64 ||
    n == ``arrayBy || n == ``FixedBufAt || n == ``arrayBySlack ||
    n == ``SpanAt || n == ``ArenaBufAt || n == ``DynBufPayload ||
    n == ``OptAtPtr || n == ``ExpAtPtr

private partial def reduceRepArgPred (e0 : Lean.Expr) (fuel : Nat := 16) : MetaM Lean.Expr := do
  if fuel == 0 then return e0
  let e ← whnfCore e0
  let fn := e.getAppFn
  if let .proj sName idx sExpr := fn then
    let sW ← reduceRepArgPred sExpr (fuel - 1)
    if sW != sExpr then
      return ← reduceRepArgPred (mkAppN (.proj sName idx sW) e.getAppArgs) (fuel - 1)
    return e
  let some fnName := fn.constName? | return e
  if isArgPredStopHead fnName then return e
  if let some projInfo ← getProjectionFnInfo? fnName then
    let idx := projInfo.numParams
    let args := e.getAppArgs
    if h : idx < args.size then
      let structW ← reduceRepArgPred args[idx] (fuel - 1)
      if structW != args[idx] then
        return ← reduceRepArgPred (mkAppN fn (args.set! idx structW)) (fuel - 1)
      return e
  if let some e' ← withDefault (unfoldDefinition? e) then
    return ← reduceRepArgPred e' (fuel - 1)
  return e

private partial def buildStripPureSep? (pred0 : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let pred := pred0.consumeMData.headBeta
  if pred.isAppOfArity ``pureSep 1 then
    let φ := pred.appArg!
    let pf ← mkAppM ``strip_pureSep_atom #[φ]
    let .forallE _ _ (.forallE _ _ concl _) _ ← inferType pf | return none
    let empPred := (concl.getArg! 1).appFn!
    return some (φ, empPred, pf)
  if pred.getAppFn.isConstOf ``Rep.argPred ||
      pred.getAppFn.isConstOf ``SpanArgPred ||
      pred.getAppFn.isConstOf ``ArenaBufArgPred ||
      pred.getAppFn.isConstOf ``dynBufArgPred then
    let predW ← reduceRepArgPred pred
    if predW.isAppOfArity ``pureSep 1 then
      let φ := predW.appArg!
      let pf0 ← mkAppM ``strip_pureSep_atom #[φ]
      let .forallE _ memTy (.forallE _ _ concl _) _ ← inferType pf0 | return none
      let empPred := (concl.getArg! 1).appFn!
      let expTy ← withLocalDeclD `m memTy fun m => do
        let conclTy ← mkAppM ``And #[φ, mkApp empPred m]
        mkForallFVars #[m] (← mkArrow (mkApp pred m) conclTy)
      if ← withNewMCtxDepth (withDefault (isDefEq (← inferType pf0) expTy)) then
        return some (φ, empPred, ← mkExpectedTypeHint pf0 expTy)
    if predW.getAppFn.isConstOf ``Std.ExtHashMap.sep && predW.getAppNumArgs ≥ 2 then
      if let some (φ, pred', pfW) ← buildStripPureSep? predW then
        let .forallE _ memTy _ _ ← inferType pfW | return none
        let expTy ← withLocalDeclD `m memTy fun m => do
          let conclTy ← mkAppM ``And #[φ, mkApp pred' m]
          mkForallFVars #[m] (← mkArrow (mkApp pred m) conclTy)
        if ← withNewMCtxDepth (withDefault (isDefEq (← inferType pfW) expTy)) then
          return some (φ, pred', ← mkExpectedTypeHint pfW expTy)
  if pred.getAppFn.isConstOf ``Std.ExtHashMap.sep && pred.getAppNumArgs ≥ 2 then
    let P := pred.appFn!.appArg!
    let Q := pred.appArg!
    if let some (φ, P', hL) ← buildStripPureSep? P then
      if P'.getAppFn.isConstOf ``Std.ExtHashMap.emp then
        let pf ← mkAppOptM ``strip_pureSep_left_emp #[some P, some Q, some φ, some hL]
        return some (φ, Q, pf)
      else
        let pf ← mkAppOptM ``strip_pureSep_left #[some P, some P', some Q, some φ, some hL]
        let sepFn := pred.appFn!.appFn!
        return some (φ, mkApp2 sepFn P' Q, pf)
    if let some (φ, Q', hR) ← buildStripPureSep? Q then
      if Q'.getAppFn.isConstOf ``Std.ExtHashMap.emp then
        let pf ← mkAppOptM ``strip_pureSep_right_emp #[some P, some Q, some φ, some hR]
        return some (φ, P, pf)
      else
        let pf ← mkAppOptM ``strip_pureSep_right #[some P, some Q, some Q', some φ, some hR]
        let sepFn := pred.appFn!.appFn!
        return some (φ, mkApp2 sepFn P Q', pf)
  return none

private def isTrivialProp (φ : Lean.Expr) : Bool :=
  let φ := φ.consumeMData
  if φ.isConstOf ``True then true
  else match φ.eq? with
    | some (_, l, r) => l == r
    | none => false

private def normExtractedPurePropAndPf (φ0 pLeft0 : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  if let some (_, l, r) := φ0.eq? then
    if l.isAppOf ``GetElem?.getElem? && r.isAppOfArity ``Option.some 2 then
      let l' ← withDefault (whnf l)
      if l'.isAppOfArity ``Option.some 2 then
        let someEqTy ← mkEq l' r
        if ← withNewMCtxDepth (withDefault (isDefEq φ0 someEqTy)) then
          let pSomeEq ← mkExpectedTypeHint pLeft0 someEqTy
          let pElemEq ← mkAppM ``Option.some.inj #[pSomeEq]
          let pSymm ← mkEqSymm pElemEq
          return (← inferType pSymm, pSymm)
    if r.isAppOf ``GetElem.getElem then
      let r' ← withDefault (whnf r)
      if r' != r then
        let φ' := mkApp2 φ0.appFn!.appFn! l r'
        if ← withNewMCtxDepth (withDefault (isDefEq φ0 φ')) then
          return (φ', ← mkExpectedTypeHint pLeft0 φ')
  return (φ0, pLeft0)

private partial def normConcreteList (α e0 : Lean.Expr) (fuel : Nat := 16) : MetaM Lean.Expr := do
  if fuel == 0 then return e0
  let e ← withDefault (whnf e0)
  if e.isAppOfArity ``List.nil 1 then
    return mkApp (mkConst ``List.nil e.getAppFn.constLevels!) α
  if e.isAppOfArity ``List.cons 3 then
    let hd := e.getArg! 1
    let tl ← normConcreteList α (e.getArg! 2) (fuel - 1)
    return mkApp3 (mkConst ``List.cons e.getAppFn.constLevels!) α hd tl
  return e0

private partial def normPostCallSpatialPred (pred0 : Lean.Expr) : MetaM Lean.Expr := do
  let pred := pred0.consumeMData.headBeta
  if pred.getAppFn.isConstOf ``Std.ExtHashMap.sep && pred.getAppNumArgs ≥ 2 then
    let P := pred.appFn!.appArg!
    let Q := pred.appArg!
    let P' ← normPostCallSpatialPred P
    let Q' ← normPostCallSpatialPred Q
    if P' == P && Q' == Q then return pred0
    return mkApp2 pred.appFn!.appFn! P' Q'
  if pred.isAppOfArity ``FixedBufAt 5 then
    let args := pred.getAppArgs
    let xs' ← normConcreteList args[0]! args[4]!
    if xs' != args[4]! then
      return mkAppN pred.getAppFn (args.set! 4 xs')
  if pred.isAppOfArity ``Rep.atPtr 4 then
    let args := pred.getAppArgs
    let ptr := args[2]!
    if ptr.getAppFn.isConstOf ``Rep.outPtrOf then
      let ptr' ← withDefault (whnf ptr)
      if ptr' != ptr then
        return mkAppN pred.getAppFn (args.set! 2 ptr')
  return pred0

private def cleanPostCallRepGoal (parent : LocalContext) (m0 : MVarId) : MetaM MVarId := do
  let mut m := m0
  for _ in [:10] do
    let exStep ← m.withContext do
      let mut exHit : Option (FVarId × Name × Lean.Expr) := none
      for d in (← getLCtx) do
        if d.isImplementationDetail || parent.contains d.fvarId || d.isLet then continue
        let ty ← instantiateMVars d.type
        if !ty.isAppOfArity ``Exists 2 then
          let tyW ← withDefault (whnf ty)
          if tyW.isAppOfArity ``Exists 2 then
            exHit := some (d.fvarId, d.userName, tyW)
            break
      let some (fv, uName, exTy) := exHit | return (false, m)
      let α := exTy.getArg! 0
      let predLam := exTy.getArg! 1
      let tgt ← m.getType
      let pfEx ← mkExpectedTypeHint (.fvar fv) exTy
      let hElim ← mkAppOptM ``Exists.elim #[some α, some predLam, some tgt, some pfEx]
      let [sub] ← m.apply hElim | return (false, m)
      let (_, sub1) ← sub.intro `aRet
      let sub2 ← sub1.tryClear fv
      let (_, sub3) ← sub2.intro uName
      return (true, sub3)
    if exStep.1 then
      m := exStep.2
      continue
    let changed ← m.withContext do
      let mut hit : Option (FVarId × Name × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := none
      for d in (← getLCtx) do
        if d.isImplementationDetail || parent.contains d.fvarId || d.isLet then continue
        let ty ← instantiateMVars d.type
        let some (pred, mem) ← FC.spatialView? ty | continue
        if let some (φ, pred', pf) ← buildStripPureSep? pred then
          hit := some (d.fvarId, d.userName, φ, mkApp pred' mem, mem, pf)
          break
      let some (fv, uName, φ0, newSpatialTy, mem, pf) := hit | return (false, m)
      let conjPf := mkApp2 pf mem (.fvar fv)
      let pLeft0 ← mkAppM ``And.left #[conjPf]
      let pRight ← mkAppM ``And.right #[conjPf]
      let (φ, pLeft) ← normExtractedPurePropAndPf φ0 pLeft0
      let mut cur := m
      if !isTrivialProp φ then
        cur ← cur.assert `hRepArg φ pLeft
        let (_, cur') ← cur.intro1P
        cur := cur'
      cur ← cur.assert uName newSpatialTy pRight
      cur ← cur.tryClear fv
      let (_, cur') ← cur.intro1P
      return (true, cur')
    if changed.1 then
      m := changed.2
      continue
    let normStep ← m.withContext do
      let mut nHit : Option (FVarId × Name × Lean.Expr) := none
      for d in (← getLCtx) do
        if d.isImplementationDetail || parent.contains d.fvarId || d.isLet then continue
        let ty ← instantiateMVars d.type
        let some (pred, mem) ← FC.spatialView? ty | continue
        let pred' ← normPostCallSpatialPred pred
        if pred' != pred then
          let newTy := mkApp pred' mem
          if ← withNewMCtxDepth (withDefault (isDefEq ty newTy)) then
            nHit := some (d.fvarId, d.userName, newTy)
            break
      let some (fv, uName, newTy) := nHit | return (false, m)
      let pf ← mkExpectedTypeHint (.fvar fv) newTy
      let mut cur ← m.assert uName newTy pf
      cur ← cur.tryClear fv
      let (_, cur') ← cur.intro1P
      return (true, cur')
    m := normStep.2
    unless normStep.1 do break
  return m

private partial def normTyExpr (t0 : Lean.Expr) : MetaM Lean.Expr := do
  let t ← whnf t0
  if t.isAppOfArity ``Ty.bits 1 then
    return mkApp (mkConst ``Ty.bits) (← whnf t.appArg!)
  if t.isAppOfArity ``Ty.float 1 then
    return mkApp (mkConst ``Ty.float) (← whnf t.appArg!)
  return t

private partial def normTyListExpr (e0 : Lean.Expr) (fuel : Nat := 16) : MetaM Lean.Expr := do
  if fuel == 0 then return e0
  let e ← whnf e0
  if e.isAppOfArity ``List.nil 1 then
    return mkApp (mkConst ``List.nil [.zero]) (mkConst ``Ty)
  if e.isAppOfArity ``List.cons 3 then
    let hd ← normTyExpr (e.getArg! 1)
    let tl ← normTyListExpr (e.getArg! 2) (fuel - 1)
    return mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Ty) hd tl
  return e0

private partial def rebuildNormSpecForall (xs : Array Lean.Expr) (i : Nat)
    (fvXs? fvQ? : Option FVarId) (tupAsNorm postBsNorm conclBase : Lean.Expr)
    (subst : FVarSubst) : MetaM Lean.Expr := do
  if h : i < xs.size then
    let fv := xs[i].fvarId!
    let decl ← fv.getDecl
    let ty :=
      if fvXs? == some fv then tupAsNorm
      else if fvQ? == some fv then postBsNorm
      else subst.apply decl.type
    withLocalDecl decl.userName decl.binderInfo ty fun x' => do
      let body ← rebuildNormSpecForall xs (i + 1) fvXs? fvQ? tupAsNorm postBsNorm conclBase
        (subst.insert fv x')
      mkForallFVars #[x'] body
  else
    return subst.apply conclBase

/-- Normalize any `R.abi.valTys` / `outParamTys` / `retTys` list expressions in the binders and
conclusion of `hSpec` to concrete `[Ty, ...]` lists so `gCall.apply` unifies in `O(1)` at reducible
transparency. Also resolves the callee hypothesis from `lctx` when `spec? = none`. -/
private def resolveAndNormRepSpecHyp (m : MVarId) (spec? : Option Lean.Expr) :
    MetaM Lean.Expr := m.withContext do
  let some (wpArgs, callExpr) ← FC.C0Stepper.wpHead? m
    | throwError "fcall_rep: goal is not a `wp … (.call …)` call site"
  unless callExpr.isAppOfArity ``LeanQbe.T.Expr.call 9 do
    throwError "fcall_rep: head expression is not a function call"
  let Γ := wpArgs[0]!
  let f := callExpr.getArg! 3
  let hRaw ← match spec? with
    | some h => pure h
    | none =>
      let mut found : Option Lean.Expr := none
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        let ok ← forallTelescopeReducing ty fun _ concl => do
          let concl := concl.consumeMData
          unless concl.getAppNumArgs == 7 do return false
          unless ← withNewMCtxDepth (withReducible (isDefEq concl.getAppFn Γ)) do return false
          withNewMCtxDepth (withDefault (isDefEq (concl.getArg! 0) f))
        if ok then
          if found.isSome then
            throwError "fcall_rep: multiple callee hypotheses for {f}; pass one explicitly"
          found := some d.toExpr
      match found with
      | some h => pure h
      | none => throwError "fcall_rep: no callee hypothesis for {f} in context"
  let hTy ← instantiateMVars (← inferType hRaw)
  forallTelescopeReducing hTy fun xs concl => do
    let concl := concl.consumeMData
    unless concl.getAppNumArgs == 7 do return hRaw
    let args := concl.getAppArgs
    let asNorm ← normTyListExpr args[1]!
    let bsNorm ← normTyListExpr args[2]!
    if asNorm == args[1]! && bsNorm == args[2]! then
      return hRaw
    let tupAsNorm ← mkAppM ``LeanQbe.T.Tup #[mkConst ``LeanQbe.T.Val, asNorm]
    let postBsNorm ← mkAppM ``LeanQbe.T.Post #[bsNorm]
    let conclBase := mkAppN concl.getAppFn ((args.set! 1 asNorm).set! 2 bsNorm)
    let normTy ← rebuildNormSpecForall xs 0 args[3]!.fvarId? args[5]!.fvarId?
      tupAsNorm postBsNorm conclBase {}
    if ← withNewMCtxDepth (withDefault (isDefEq hTy normTy)) then
      mkExpectedTypeHint hRaw normTy
    else
      return hRaw

private def runFcallRepGoal (g : Meta.Grind.Goal) (spec? using? : Option Lean.Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let parent := (← g.mvarId.getDecl).lctx
  let hNorm ← resolveAndNormRepSpecHyp g.mvarId spec?
  let gs ← FC.C0Stepper.runFcallGoal g (some hNorm) using?
    (pendingDecls? := pendingDecls?) (v2 := true)
  gs.mapM fun cg => do
    let m' ← cleanPostCallRepGoal parent cg.mvarId
    if m' == cg.mvarId then
      return cg
    else
      FC.C0Stepper.childGoal g parent m'

@[grind_tactic grindFcallRep] public def evalGrindFcallRep : GrindTactic := fun stx => do
  let `(grind| fcall_rep $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let spec? ← g.mvarId.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.mvarId.withContext do u.mapM (FC.elabUsing ·)
  Elab.Tactic.Grind.replaceMainGoal (← runFcallRepGoal g spec? using?)

@[tactic tacFcallRep] public def evalTacFcallRep : Tactic := fun stx => do
  let `(tactic| fcall_rep $[$h]? $[using $u]?) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  let decl ← g.getDecl
  let spec? ← g.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.withContext do u.mapM (FC.elabUsing ·)
  let residual ← FC.runIsolated g fun eg => do
    let gs ← runFcallRepGoal { eg with mvarId := g } spec? using?
      (pendingDecls? := some (decl.lctx, decl.localInstances, {}))
    return gs.map (·.mvarId)
  replaceMainGoal residual

private def unboxRepHypsInGoal (m0 : MVarId) : MetaM MVarId := do
  let extras ← m0.withContext do
    let mut acc : Array (Name × Lean.Expr × Lean.Expr) := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``CtxBox 1 then
        let p := ty.appArg!
        acc := acc.push (`hCtx, p, mkApp2 (mkConst ``CtxBox.elim) p d.toExpr)
      else if ty.isAppOfArity ``FixedBufFits 4 then
        let eFits := Lean.Expr.proj ``FixedBufFits 0 d.toExpr
        let lFit := Lean.Expr.proj ``FixedBufFits 1 d.toExpr
        let bFit := Lean.Expr.proj ``FixedBufFits 2 d.toExpr
        let eTy ← inferType eFits
        acc := acc.push (`hElemFits, eTy, eFits)
        acc := acc.push (`hLenOffFit, ← inferType lFit, lFit)
        acc := acc.push (`hBufFit, ← inferType bFit, bFit)
        if eTy.isAppOfArity ``Rep.Fits 4 then
          let p1 ← mkAppM ``And.left #[eFits]
          let p2 ← mkAppM ``And.right #[eFits]
          acc := acc.push (`hStrideFit, ← inferType p1, p1)
          acc := acc.push (`hAddrFit, ← inferType p2, p2)
      else if ty.isAppOfArity ``Rep.Fits 4 then
        let p1 ← mkAppM ``And.left #[d.toExpr]
        let p2 ← mkAppM ``And.right #[d.toExpr]
        acc := acc.push (`hStrideFit, ← inferType p1, p1)
        acc := acc.push (`hAddrFit, ← inferType p2, p2)
    return acc
  let mut m := m0
  for (nm, ty, pf) in extras do
    let already ← m.withContext do
      (← getLCtx).anyM fun d =>
        return !d.isImplementationDetail && (← instantiateMVars d.type) == ty
    unless already do
      m ← m.assert nm ty pf
      let (_, m') ← m.intro1P
      m := m'
  return m

@[grind_tactic grindFwhileRep] public def evalGrindFwhileRep : GrindTactic := fun stx => do
  let `(grind| fwhile_rep $[(proj := $proj)]? (μ := $mu) (inv := $inv)
        $[(mem := $mem)]? $[(R := $r)]?) := stx | throwUnsupportedSyntax
  let fwStx ← `(grind| fwhile $[(proj := $proj)]? (μ := $mu) (inv := $inv)
    $[(mem := $mem)]? $[(R := $r)]?)
  let g0 ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g0.mvarId.getDecl).lctx
  Elab.Tactic.Grind.evalGrindTactic fwStx
  let gs ← Elab.Tactic.Grind.getGoals
  match gs with
  | [gEntry, gBody] =>
    let mBody' ← unboxRepHypsInGoal gBody.mvarId
    let gBody' ← if mBody' == gBody.mvarId then pure gBody
      else FC.C0Stepper.childGoal g0 parent mBody'
    Elab.Tactic.Grind.setGoals [gEntry, gBody']
  | _ => pure ()

@[tactic tacFwhileRep] public def evalTacFwhileRep : Tactic := fun stx => do
  let `(tactic| fwhile_rep $[(proj := $proj)]? (μ := $mu) (inv := $inv)
        $[(mem := $mem)]? $[(R := $r)]?) := stx | throwUnsupportedSyntax
  let fwStx ← `(tactic| fwhile $[(proj := $proj)]? (μ := $mu) (inv := $inv)
    $[(mem := $mem)]? $[(R := $r)]?)
  evalTactic fwStx
  let gs ← getGoals
  match gs with
  | [gEntry, gBody] =>
    let gBody' ← unboxRepHypsInGoal gBody
    setGoals [gEntry, gBody']
  | _ => pure ()

end

end LeanQbe.T.Rep
