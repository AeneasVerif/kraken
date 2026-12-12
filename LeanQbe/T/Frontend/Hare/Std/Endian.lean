/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Kit
public import LeanQbe.T.Frontend.Hare.CompileSound
public import LeanQbe.T.Frontend.Hare.Notation
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `endian` Module & Shared Slice Separation-Logic Kit (`Hare.Std.Endian`)

Implements Hare's `endian` standard library package (`{be,le,he}{get,put}u{16,32,64}`) in
verified Hare Core PHOAS with checked bounds returning `(T | truncated)` (zero runtime aborts,
`A := fun _ _ => False`), compiled via `ClosedModule.toT_ok <= std3`.

Also exports the shared `sliceBytes` separation-logic predicate, byte load/store lemmas,
and `hare_sim` tactic reused across all `LeanQbe.T.Frontend.Hare.Std.*` modules.
-/

set_option autoImplicit false
set_option genSizeOf false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel loadVal storeOk storeMem bytes i8 ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation
open Std.ExtHashMap

@[expose] public section

/-! ## 1. Shared Slice Separation-Logic Predicate & Tactics -/

/-- Separation-logic assertion linking a Hare byte slice `s : []u8` to its concrete byte
contents `bs : List UInt8` in `Mem 64`, enforcing `s.Wf` and address-space non-wraparound. -/
def sliceBytes (s : SliceVal) (bs : List UInt8) (m : _root_.Mem 64) : Prop :=
  s.Wf ∧
  s.len.toNat = bs.length ∧
  match s.data with
  | none => bs = [] ∧ m = ∅
  | some p => p.addr.toNat + bs.length ≤ 2 ^ 64 ∧ bytes p.addr bs m

/-! ## 2. Pure Endian Mathematical Specification -/

/-- Nominal Hare error type for truncated/short input or destination buffers (`!void`). -/
def errTruncated : HareTy := .alias "truncated" (.err .void)

end

public section
noncomputable section

/-- Byte shift in bits for byte index `i` of an `nBytes`-byte integer. -/
def endianShift (isBig : Bool) (nBytes i : Nat) : Nat :=
  if isBig then 8 * (nBytes - 1 - i) else 8 * i

/-- Encode `n` bytes of `val` in little-endian order. -/
def encodeLEAux : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, val => UInt8.ofNat (val % 256) :: encodeLEAux n (val / 256)

/-- Decode a little-endian byte list into `Nat`. -/
def decodeLEAux : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decodeLEAux bs

/-- Encode `nBytes` least-significant bytes of `val` in big-endian (`isBig = true`) or
little-endian (`isBig = false`) byte order. -/
def endianBytesOfNat (isBig : Bool) (nBytes val : Nat) : List UInt8 :=
  if isBig then (encodeLEAux nBytes val).reverse else encodeLEAux nBytes val

/-- Decode `nBytes` bytes from prefix of `bs`, returning `none` if `bs.length < nBytes`. -/
def decodeEndianNat (isBig : Bool) (nBytes : Nat) (bs : List UInt8) : Option Nat :=
  if bs.length < nBytes then none
  else
    let pfx := bs.take nBytes
    some (decodeLEAux (if isBig then pfx.reverse else pfx))

/-- BitVec wrapper for big/little-endian encoding (`w = 8 * nBytes`). -/
def encodeEndianBV {nBytes : Nat} (isBig : Bool) (v : BitVec (8 * nBytes)) : List UInt8 :=
  endianBytesOfNat isBig nBytes v.toNat

/-- BitVec wrapper for big/little-endian decoding (`w = 8 * nBytes`). -/
def decodeEndianBV (nBytes : Nat) (isBig : Bool) (bs : List UInt8) :
    Option (BitVec (8 * nBytes)) :=
  (decodeEndianNat isBig nBytes bs).map (BitVec.ofNat (8 * nBytes))

/-- Overwrite the first `nBytes` bytes of `bs` with `encodeEndianBV isBig v`. -/
def endianWriteBytes {nBytes : Nat} (isBig : Bool) (v : BitVec (8 * nBytes))
    (bs : List UInt8) : List UInt8 :=
  encodeEndianBV isBig v ++ bs.drop nBytes

end
end

@[expose] public section

/-! ## 3. Hare Core `endian` Module AST (`endianMod`) -/

/-- Build Hare Core expression decoding `k` bytes of `s` into unsigned `IntTy` `it`. -/
def endianGetStep {V L F retTy} (isBig : Bool) (it : IntTy) (nBytes : Nat)
    (s : V (.slice .u8)) : Nat → Expr V L F retTy (.int it)
  | 0 => .const (t := .int it) 0#it.width
  | 1 =>
      let sh := endianShift isBig nBytes 0
      let byteExpr : Expr V L F retTy (.int it) :=
        .cast (.intCast .u8 it) (.sliceIndex (.var s) (size 0#64))
      if sh == 0 then byteExpr
      else byteExpr <<ₕ .const (t := .u32) (BitVec.ofNat 32 sh)
  | k + 2 =>
      let sh := endianShift isBig nBytes (k + 1)
      let byteExpr : Expr V L F retTy (.int it) :=
        .cast (.intCast .u8 it) (.sliceIndex (.var s) (size (BitVec.ofNat 64 (k + 1))))
      let termExpr : Expr V L F retTy (.int it) :=
        if sh == 0 then byteExpr
        else byteExpr <<ₕ .const (t := .u32) (BitVec.ofNat 32 sh)
      Builders.bitOr (endianGetStep isBig it nBytes s (k + 1)) termExpr

/-- Hare Core `endian` getter body returning `(.int it | errTruncated)`. -/
def endianGetBody {V L F} (isBig : Bool) (it : IntTy) (nBytes : Nat)
    (s : V (.slice .u8)) :
    Expr V L F (.tagged [.int it, errTruncated]) (.tagged [.int it, errTruncated]) :=
  ifₕ (.sliceLen (.var s) <ₕ size (BitVec.ofNat 64 nBytes)) thenₕ
    .mkTagged (.there .here) (.const (t := errTruncated) ())
  elseₕ
    .mkTagged .here (endianGetStep isBig it nBytes s nBytes)

/-- Build Hare Core expression writing `k` bytes of `v : .int it` into `s`. -/
def endianPutStep {V L F retTy} (isBig : Bool) (it : IntTy) (nBytes : Nat)
    (s : V (.slice .u8)) (v : V (.int it)) : Nat → Expr V L F retTy .void
  | 0 => Expr.voidLit
  | 1 =>
      let sh := endianShift isBig nBytes 0
      let shifted : Expr V L F retTy (.int it) :=
        if sh == 0 then .var v
        else .var v >>ₕ .const (t := .u32) (BitVec.ofNat 32 sh)
      .sliceStore (.var s) (size 0#64) (.cast (.intCast it .u8) shifted)
  | k + 2 =>
      let sh := endianShift isBig nBytes (k + 1)
      let shifted : Expr V L F retTy (.int it) :=
        if sh == 0 then .var v
        else .var v >>ₕ .const (t := .u32) (BitVec.ofNat 32 sh)
      let writeOne : Expr V L F retTy .void :=
        .sliceStore (.var s) (size (BitVec.ofNat 64 (k + 1))) (.cast (.intCast it .u8) shifted)
      (endianPutStep isBig it nBytes s v (k + 1)) ;ₕ writeOne

/-- Hare Core `endian` putter body returning `(.void | errTruncated)`. -/
def endianPutBody {V L F} (isBig : Bool) (it : IntTy) (nBytes : Nat)
    (s : V (.slice .u8)) (v : V (.int it)) :
    Expr V L F (.tagged [.void, errTruncated]) (.tagged [.void, errTruncated]) :=
  ifₕ (.sliceLen (.var s) <ₕ size (BitVec.ofNat 64 nBytes)) thenₕ
    .mkTagged (.there .here) (.const (t := errTruncated) ())
  elseₕ
    (endianPutStep isBig it nBytes s v nBytes ;ₕ .mkTagged .here Expr.voidLit)

/-- Export signature list for `endianMod`. -/
abbrev endianExports : List FnSig :=
  [ ([.slice .u8], .tagged [.u16, errTruncated])
  , ([.slice .u8], .tagged [.u16, errTruncated])
  , ([.slice .u8], .tagged [.u32, errTruncated])
  , ([.slice .u8], .tagged [.u32, errTruncated])
  , ([.slice .u8], .tagged [.u64, errTruncated])
  , ([.slice .u8], .tagged [.u64, errTruncated])
  , ([.slice .u8, .u16], .tagged [.void, errTruncated])
  , ([.slice .u8, .u16], .tagged [.void, errTruncated])
  , ([.slice .u8, .u32], .tagged [.void, errTruncated])
  , ([.slice .u8, .u32], .tagged [.void, errTruncated])
  , ([.slice .u8, .u64], .tagged [.void, errTruncated])
  , ([.slice .u8, .u64], .tagged [.void, errTruncated])
  , ([.slice .u8], .tagged [.u16, errTruncated])
  , ([.slice .u8], .tagged [.u32, errTruncated])
  , ([.slice .u8], .tagged [.u64, errTruncated])
  , ([.slice .u8, .u16], .tagged [.void, errTruncated])
  , ([.slice .u8, .u32], .tagged [.void, errTruncated])
  , ([.slice .u8, .u64], .tagged [.void, errTruncated])
  ]

/-- Verified Hare `endian` module (`{be,le,he}{get,put}u{16,32,64}`). -/
def endianMod : ClosedModule endianExports :=
  fun _ _ _ =>
    .letFn (as := [.slice .u8]) (r := .tagged [.u16, errTruncated]) "endian_begetu16"
      (fun (s, ()) => endianGetBody true .u16 2 s) fun fBeGet16 =>
    .letFn (as := [.slice .u8]) (r := .tagged [.u16, errTruncated]) "endian_legetu16"
      (fun (s, ()) => endianGetBody false .u16 2 s) fun fLeGet16 =>
    .letFn (as := [.slice .u8]) (r := .tagged [.u32, errTruncated]) "endian_begetu32"
      (fun (s, ()) => endianGetBody true .u32 4 s) fun fBeGet32 =>
    .letFn (as := [.slice .u8]) (r := .tagged [.u32, errTruncated]) "endian_legetu32"
      (fun (s, ()) => endianGetBody false .u32 4 s) fun fLeGet32 =>
    .letFn (as := [.slice .u8]) (r := .tagged [.u64, errTruncated]) "endian_begetu64"
      (fun (s, ()) => endianGetBody true .u64 8 s) fun fBeGet64 =>
    .letFn (as := [.slice .u8]) (r := .tagged [.u64, errTruncated]) "endian_legetu64"
      (fun (s, ()) => endianGetBody false .u64 8 s) fun fLeGet64 =>
    .letFn (as := [.slice .u8, .u16]) (r := .tagged [.void, errTruncated]) "endian_beputu16"
      (fun (s, v, ()) => endianPutBody true .u16 2 s v) fun fBePut16 =>
    .letFn (as := [.slice .u8, .u16]) (r := .tagged [.void, errTruncated]) "endian_leputu16"
      (fun (s, v, ()) => endianPutBody false .u16 2 s v) fun fLePut16 =>
    .letFn (as := [.slice .u8, .u32]) (r := .tagged [.void, errTruncated]) "endian_beputu32"
      (fun (s, v, ()) => endianPutBody true .u32 4 s v) fun fBePut32 =>
    .letFn (as := [.slice .u8, .u32]) (r := .tagged [.void, errTruncated]) "endian_leputu32"
      (fun (s, v, ()) => endianPutBody false .u32 4 s v) fun fLePut32 =>
    .letFn (as := [.slice .u8, .u64]) (r := .tagged [.void, errTruncated]) "endian_beputu64"
      (fun (s, v, ()) => endianPutBody true .u64 8 s v) fun fBePut64 =>
    .letFn (as := [.slice .u8, .u64]) (r := .tagged [.void, errTruncated]) "endian_leputu64"
      (fun (s, v, ()) => endianPutBody false .u64 8 s v) fun fLePut64 =>
    .letFn (as := [.slice .u8]) (r := .tagged [.u16, errTruncated]) "endian_hegetu16"
      (fun (s, ()) => call1 fLeGet16 (.var s)) fun fHeGet16 =>
    .letFn (as := [.slice .u8]) (r := .tagged [.u32, errTruncated]) "endian_hegetu32"
      (fun (s, ()) => call1 fLeGet32 (.var s)) fun fHeGet32 =>
    .letFn (as := [.slice .u8]) (r := .tagged [.u64, errTruncated]) "endian_hegetu64"
      (fun (s, ()) => call1 fLeGet64 (.var s)) fun fHeGet64 =>
    .letFn (as := [.slice .u8, .u16]) (r := .tagged [.void, errTruncated]) "endian_heputu16"
      (fun (s, v, ()) => call2 fLePut16 (.var s) (.var v)) fun fHePut16 =>
    .letFn (as := [.slice .u8, .u32]) (r := .tagged [.void, errTruncated]) "endian_heputu32"
      (fun (s, v, ()) => call2 fLePut32 (.var s) (.var v)) fun fHePut32 =>
    .letFn (as := [.slice .u8, .u64]) (r := .tagged [.void, errTruncated]) "endian_heputu64"
      (fun (s, v, ()) => call2 fLePut64 (.var s) (.var v)) fun fHePut64 =>
    .export_
      ( fBeGet16, fLeGet16, fBeGet32, fLeGet32, fBeGet64, fLeGet64
      , fBePut16, fLePut16, fBePut32, fLePut32, fBePut64, fLePut64
      , fHeGet16, fHeGet32, fHeGet64, fHePut16, fHePut32, fHePut64
      , () )

/-- Compiled `LeanQbe.T.Module` for `endianMod`. -/
def endianTMod : LeanQbe.T.Module := endianMod.toT

end

public section
noncomputable section

/-- Specification of `endian_*getu*` (`w = 8 * nBytes`, completely abort-free). -/
def endianGetSpec (isBig : Bool) (it : IntTy) (nBytes : Nat)
    (hw : it.width = 8 * nBytes) : FnSpec [.slice .u8] (.tagged [.int it, errTruncated]) :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : _root_.Mem 64 → Prop),
      (sliceBytes s bs ⋆ R) m ∧
      match decodeEndianBV nBytes isBig bs with
      | none => Q (ValTagged.inj (ts := [.int it, errTruncated]) (.there .here) ()) m
      | some v => Q (ValTagged.inj (ts := [.int it, errTruncated]) .here (v.cast hw.symm)) m

/-- Specification of `endian_*putu*` (`w = 8 * nBytes`, completely abort-free). -/
def endianPutSpec (isBig : Bool) (it : IntTy) (nBytes : Nat)
    (hw : it.width = 8 * nBytes) : FnSpec [.slice .u8, .int it] (.tagged [.void, errTruncated]) :=
  fun (s, v, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : _root_.Mem 64 → Prop),
      (sliceBytes s bs ⋆ R) m ∧
      if nBytes ≤ bs.length then
        ∀ m', (sliceBytes s (endianWriteBytes isBig (v.cast hw) bs) ⋆ R) m' →
          Q (ValTagged.inj (ts := [.void, errTruncated]) .here ()) m'
      else
        Q (ValTagged.inj (ts := [.void, errTruncated]) (.there .here) ()) m

/-- Tuple of exported `endianMod` specifications. -/
abbrev endianSpecs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) endianExports :=
  ( endianGetSpec true .u16 2 rfl
  , endianGetSpec false .u16 2 rfl
  , endianGetSpec true .u32 4 rfl
  , endianGetSpec false .u32 4 rfl
  , endianGetSpec true .u64 8 rfl
  , endianGetSpec false .u64 8 rfl
  , endianPutSpec true .u16 2 rfl
  , endianPutSpec false .u16 2 rfl
  , endianPutSpec true .u32 4 rfl
  , endianPutSpec false .u32 4 rfl
  , endianPutSpec true .u64 8 rfl
  , endianPutSpec false .u64 8 rfl
  , endianGetSpec false .u16 2 rfl
  , endianGetSpec false .u32 4 rfl
  , endianGetSpec false .u64 8 rfl
  , endianPutSpec false .u16 2 rfl
  , endianPutSpec false .u32 4 rfl
  , endianPutSpec false .u64 8 rfl
  , () )

end
end

/-! ## 4. `sliceBytes` Memory Lemmas (`<= std3`) -/

public section

theorem sliceBytes_wf {s : SliceVal} {bs : List UInt8} {m : _root_.Mem 64}
    (h : sliceBytes s bs m) : s.Wf :=
  h.1

theorem sliceBytes_len {s : SliceVal} {bs : List UInt8} {m : _root_.Mem 64}
    (h : sliceBytes s bs m) : s.len.toNat = bs.length :=
  h.2.1

theorem sliceBytes_len_lt64 {s : SliceVal} {bs : List UInt8} {m : _root_.Mem 64}
    (h : sliceBytes s bs m) : bs.length < 2 ^ 64 := by
  rw [← h.2.1]
  exact s.len.isLt

theorem sliceBytes_empty_of_nil {s : SliceVal} (hwf : s.Wf) (hlen : s.len = 0#64) :
    sliceBytes s [] ∅ := by
  refine ⟨hwf, by simp [hlen], ?_⟩
  cases hd : s.data with
  | none => exact ⟨rfl, rfl⟩
  | some p =>
      exact ⟨Nat.le_of_lt (by simpa using p.addr.isLt), LeanQbe.T.list_At_nil_eq_empty p.addr⟩

theorem sliceBytes_sep_elim {s : SliceVal} {bs : List UInt8} {R : _root_.Mem 64 → Prop}
    {m : _root_.Mem 64} (hm : (sliceBytes s bs ⋆ R) m) :
    s.Wf ∧ s.len.toNat = bs.length ∧
      match s.data with
      | none => bs = [] ∧ R m
      | some p => p.addr.toNat + bs.length ≤ 2 ^ 64 ∧ (bytes p.addr bs ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := LeanQbe.T.sep_iff.mp hm
  rcases h1 with ⟨hwf, hlen, hdata⟩
  refine ⟨hwf, hlen, ?_⟩
  cases hdOpt : s.data with
  | none =>
      rw [hdOpt] at hdata
      rcases hdata with ⟨rfl, rfl⟩
      have hemp : (emp ⋆ R) m :=
        LeanQbe.T.sep_iff.mpr ⟨∅, m2, hu, hd, (LeanQbe.T.emp_iff).mpr rfl, h2⟩
      rw [Std.ExtHashMap.emp_sep] at hemp
      exact ⟨rfl, hemp⟩
  | some p =>
      rw [hdOpt] at hdata
      exact ⟨hdata.1, LeanQbe.T.sep_iff.mpr ⟨m1, m2, hu, hd, hdata.2, h2⟩⟩

theorem sliceBytes_props_of_sep {s : SliceVal} {bs : List UInt8} {R : _root_.Mem 64 → Prop}
    {m : _root_.Mem 64} (hm : (sliceBytes s bs ⋆ R) m) :
    s.Wf ∧ s.len.toNat = bs.length ∧ bs.length < 2 ^ 64 := by
  have h := sliceBytes_sep_elim hm
  exact ⟨h.1, h.2.1, h.2.1 ▸ s.len.isLt⟩

theorem loadHare_sliceBytes {s : SliceVal} {bs : List UInt8} {i : Nat}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} (hi : i < bs.length)
    (hm : (sliceBytes s bs ⋆ R) m) :
    ∃ p : NonNullPtr,
      s.data = some p ∧
      loadHare m .u8 (p.addr + BitVec.ofNat 64 (i * HareTy.u8.stride)) =
        some bs[i].toBitVec := by
  have hsep := sliceBytes_sep_elim hm
  have hpos : 0 < s.len.toNat := by omega
  have hsome : s.data.isSome = true := hsep.1.2 hpos
  cases hdata : s.data with
  | none => rw [hdata] at hsome; cases hsome
  | some p =>
      rw [hdata] at hsep
      have hfit : bs.length ≤ 2 ^ 64 := Nat.le_of_lt (hsep.2.1 ▸ s.len.isLt)
      have hld := LeanQbe.T.load_bytes_at hi hfit hsep.2.2.2
      refine ⟨p, rfl, ?_⟩
      change loadVal m i8 (p.addr + BitVec.ofNat 64 (i * 1)) = some bs[i].toBitVec
      rw [Nat.mul_one]
      simpa [UInt8.toBitVec] using hld

private theorem store_bytes_at_aux {base : BitVec 64} {bs : List UInt8} {i : Nat}
    (v : BitVec 8) {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧
      (bytes base (bs.set i (UInt8.ofBitVec v)) ⋆ R)
        (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by
  let bNew : UInt8 := UInt8.ofBitVec v
  have hsplit : bs = bs.take i ++ ([bs[i]] ++ bs.drop (i + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hlenTake : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hre :
      bytes base bs =
        (Eq ((Int.toBytes (Ty.bits 8).bytes (bs[i].toNat : Int)).At
          (base + BitVec.ofNat 64 i)) ⋆
          (Eq ((bs.take i).At base) ⋆
            Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1)))) := by
    change Eq (bs.At base) = _
    conv => lhs; rw [hsplit]
    rw [LeanQbe.T.eq_append_At base (bs.take i) ([bs[i]] ++ bs.drop (i + 1)) (by simp; omega),
      hlenTake,
      LeanQbe.T.eq_append_At (base + BitVec.ofNat 64 i) [bs[i]] (bs.drop (i + 1))
        (by simp; omega),
      show (Ty.bits 8).bytes = 1 by rfl, LeanQbe.T.toBytes_u8]
    simp only [List.length_singleton]
    ac_rfl
  have hm' :
      (Eq ((Int.toBytes (Ty.bits 8).bytes (bs[i].toNat : Int)).At
        (base + BitVec.ofNat 64 i)) ⋆
        ((Eq ((bs.take i).At base) ⋆
          Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1))) ⋆ R)) m := by
    rw [hre] at hm
    exact LeanQbe.T.sep_cast hm (by ac_rfl)
  obtain ⟨hok, hm1⟩ := LeanQbe.T.store_toBytes_bits (n := 8) v rfl (by decide) hm'
  refine ⟨hok, ?_⟩
  have hset : bs.set i bNew = bs.take i ++ ([bNew] ++ bs.drop (i + 1)) := by
    have hi' : i < (bs.set i bNew).length := by simpa using hi
    have helem : (bs.set i bNew)[i] = bNew := List.getElem_set_self (by simpa using hi)
    conv => lhs; rw [← List.take_append_drop i (bs.set i bNew), List.drop_eq_getElem_cons hi',
      helem, List.take_set_of_le (Nat.le_refl i),
      List.drop_set_of_lt (Nat.lt_succ_self i)]
    rfl
  have hbNew : Int.toBytes (Ty.bits 8).bytes (v.toNat : Int) = [bNew] := by
    change Int.toBytes 1 (v.toNat : Int) = [bNew]
    have hvEq : (v.toNat : Int) = (bNew.toNat : Int) := rfl
    rw [hvEq, LeanQbe.T.toBytes_u8]
  have hreSet :
      bytes base (bs.set i bNew) =
        (Eq ((Int.toBytes (Ty.bits 8).bytes (v.toNat : Int)).At
          (base + BitVec.ofNat 64 i)) ⋆
          (Eq ((bs.take i).At base) ⋆
            Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1)))) := by
    change Eq ((bs.set i bNew).At base) = _
    conv => lhs; rw [hset]
    rw [LeanQbe.T.eq_append_At base (bs.take i) ([bNew] ++ bs.drop (i + 1)) (by simp; omega),
      hlenTake,
      LeanQbe.T.eq_append_At (base + BitVec.ofNat 64 i) [bNew] (bs.drop (i + 1)) (by simp; omega),
      hbNew]
    simp only [List.length_singleton]
    ac_rfl
  rw [hreSet]
  exact LeanQbe.T.sep_cast hm1 (by ac_rfl)

theorem store_sliceBytes {s : SliceVal} {bs : List UInt8} {i : Nat} (v : BitVec 8)
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} (hi : i < bs.length)
    (hm : (sliceBytes s bs ⋆ R) m) :
    ∃ p : NonNullPtr,
      s.data = some p ∧
      storeOkHare m .u8 (p.addr + BitVec.ofNat 64 (i * HareTy.u8.stride)) v ∧
      (sliceBytes s (bs.set i (UInt8.ofBitVec v)) ⋆ R)
        (storeMemHare m .u8 (p.addr + BitVec.ofNat 64 (i * HareTy.u8.stride)) v) := by
  have hsep := sliceBytes_sep_elim hm
  have hpos : 0 < s.len.toNat := by omega
  have hsome : s.data.isSome = true := hsep.1.2 hpos
  cases hdata : s.data with
  | none => rw [hdata] at hsome; cases hsome
  | some p =>
      rw [hdata] at hsep
      have hfit : bs.length ≤ 2 ^ 64 := Nat.le_of_lt (hsep.2.1 ▸ s.len.isLt)
      obtain ⟨hok, hm1⟩ := store_bytes_at_aux v hi hfit hsep.2.2.2
      refine ⟨p, rfl, ?_, ?_⟩
      · change storeOk m i8 (p.addr + BitVec.ofNat 64 (i * 1))
        simpa [Nat.mul_one] using hok
      · obtain ⟨m1, m2, hu, hd, hbytes, hR⟩ := LeanQbe.T.sep_iff.mp hm1
        have hu' : m1.union m2 = storeMemHare m .u8
            (p.addr + BitVec.ofNat 64 (i * HareTy.u8.stride)) v := by
          change m1.union m2 = storeMem m i8 (p.addr + BitVec.ofNat 64 (i * 1)) v
          simpa [Nat.mul_one] using hu
        refine LeanQbe.T.sep_iff.mpr ⟨m1, m2, hu', hd, ?_, hR⟩
        refine ⟨hsep.1, by simp [hsep.2.1], ?_⟩
        rw [hdata]
        exact ⟨by simpa using hsep.2.2.1, by simpa [Nat.mul_one] using hbytes⟩

/-! ### `sliceBytes` WP Combinators (`<= std3`) -/

theorem wp_sliceIndexByte {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (hi : i.toNat < bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (h : Q (bs[i.toNat]'hi).toBitVec m) :
    Expr.Wp ρ Q Qret A (Expr.sliceIndex (t := .u8) (.var (V := Val) s) (.var i)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : i.toNat < s.len.toNat := hProps.2.1 ▸ hi
  obtain ⟨p, hp, hld⟩ := loadHare_sliceBytes hi hm
  dsimp only [Expr.Wp]
  simp only [hsLen, ↓reduceIte]
  exact ⟨p, (bs[i.toNat]'hi).toBitVec, hp, hld, h⟩

theorem wp_sliceIndexByte_const {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (hi : i.toNat < bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (h : Q bs[i.toNat].toBitVec m) :
    Expr.Wp ρ Q Qret A (.sliceIndex (.var (V := Val) s) (.const (t := .size) i)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : i.toNat < s.len.toNat := hProps.2.1 ▸ hi
  obtain ⟨p, hp, hld⟩ := loadHare_sliceBytes hi hm
  dsimp only [Expr.Wp]
  simp only [hsLen, ↓reduceIte]
  exact ⟨p, bs[i.toNat].toBitVec, hp, hld, h⟩

theorem wp_sliceIndexByte_off {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (base off : BitVec 64) (hi : (base + off).toNat < bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (h : Q (bs[(base + off).toNat]'hi).toBitVec m) :
    Expr.Wp ρ Q Qret A
      (Expr.sliceIndex (t := .u8) (.var (V := Val) s) (.var (V := Val) base +ₕ size off)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : (base + off).toNat < s.len.toNat := hProps.2.1 ▸ hi
  obtain ⟨p, hp, hld⟩ := loadHare_sliceBytes hi hm
  dsimp only [Expr.Wp, BinOp.wp]
  simp only [hsLen, ↓reduceIte]
  exact ⟨p, (bs[(base + off).toNat]'hi).toBitVec, hp, hld, h⟩

theorem wp_sliceIndex_var {retTy : HareTy} {src : SliceVal} {sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (idx : BitVec 64) (hIdx : idx.toNat < sbs.length)
    (hm : (sliceBytes src sbs ⋆ R) m) (hQ : Q sbs[idx.toNat].toBitVec m) :
    Expr.Wp [] Q Qret A (.sliceIndex (.var (V := Val) src) (.var (V := Val) idx)) m :=
  wp_sliceIndexByte idx hIdx hm hQ

theorem wp_sliceIndex_off {retTy : HareTy} {src : SliceVal} {sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (base k : BitVec 64) (hIdx : base.toNat + k.toNat < sbs.length)
    (hm : (sliceBytes src sbs ⋆ R) m) (hQ : Q sbs[base.toNat + k.toNat].toBitVec m) :
    Expr.Wp [] Q Qret A
      (.sliceIndex (.var (V := Val) src) (.var (V := Val) base +ₕ size k)) m := by
  have hPs := sliceBytes_props_of_sep hm
  have hSum : (base + k).toNat = base.toNat + k.toNat :=
    bv64_add_toNat base k hIdx (Nat.le_of_lt hPs.2.2)
  exact wp_sliceIndexByte_off base k (hSum ▸ hIdx) hm (by simpa only [hSum] using hQ)

theorem wp_sliceStoreByte {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (v : BitVec 8) (hi : i.toNat < bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (h : ∀ m', (sliceBytes s (bs.set i.toNat (UInt8.ofBitVec v)) ⋆ R) m' → Q () m') :
    Expr.Wp ρ Q Qret A
      (Expr.sliceStore (t := .u8) (.var (V := Val) s) (.var i) (.var v)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : i.toNat < s.len.toNat := hProps.2.1 ▸ hi
  obtain ⟨p, hp, hok, hm'⟩ := store_sliceBytes v hi hm
  dsimp only [Expr.Wp]
  simp only [hsLen, ↓reduceIte]
  exact ⟨p, hp, hok, h _ hm'⟩

theorem wp_sliceStoreByte_idx {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (v : BitVec 8) (hi : i.toNat < bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hCont : ∀ m', (sliceBytes s (bs.set i.toNat (UInt8.ofBitVec v)) ⋆ R) m' → Q () m') :
    Expr.Wp ρ Q Qret A
      (.sliceStore (.var (V := Val) s) (.var (V := Val) i) (.var (t := .u8) (V := Val) v)) m :=
  wp_sliceStoreByte i v hi hm hCont

theorem wp_sliceStoreByte_const {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (v : BitVec 8) (hi : i.toNat < bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hCont : ∀ m', (sliceBytes s (bs.set i.toNat (UInt8.ofBitVec v)) ⋆ R) m' → Q () m') :
    Expr.Wp ρ Q Qret A
      (.sliceStore (.var (V := Val) s) (.const (t := .size) i) (.const (t := .u8) v)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hlt : i.toNat < s.len.toNat := hProps.2.1 ▸ hi
  dsimp only [Expr.Wp]
  simp only [hlt, ↓reduceIte]
  obtain ⟨p, hp, hok, hm1⟩ := store_sliceBytes v hi hm
  exact ⟨p, hp, hok, hCont _ hm1⟩

theorem wp_sliceStore_var {retTy : HareTy} {dst : SliceVal} {pref ys : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy}
    {A : AbortPost} (idx : BitVec 64) (v : BitVec 8)
    (hIdx : idx.toNat = pref.length) (hy : 1 ≤ ys.length)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hCont : ∀ m',
      (sliceBytes dst ((pref ++ [UInt8.ofBitVec v]) ++ ys.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A
      (.sliceStore (.var (V := Val) dst) (.var (V := Val) idx)
        (.var (t := .u8) (V := Val) v)) m := by
  have hLen : pref.length < (pref ++ ys).length := by rw [List.length_append]; omega
  refine wp_sliceStoreByte idx v (hIdx ▸ hLen) hm fun m' hm' => hCont m' ?_
  simpa only [hIdx, list_set_single_append pref ys hy (UInt8.ofBitVec v)] using hm'

theorem wp_sliceStore_off {retTy : HareTy} {dst : SliceVal} {pref ys : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy}
    {A : AbortPost} (base k : BitVec 64) (v : BitVec 8)
    (hIdx : base.toNat + k.toNat = pref.length) (hy : 1 ≤ ys.length)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hCont : ∀ m',
      (sliceBytes dst ((pref ++ [UInt8.ofBitVec v]) ++ ys.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A
      (.sliceStore (.var (V := Val) dst) (.var (V := Val) base +ₕ size k)
        (.var (t := .u8) (V := Val) v)) m := by
  have hPd := sliceBytes_props_of_sep hm
  have hLen : pref.length < (pref ++ ys).length := by rw [List.length_append]; omega
  have hSum : (base + k).toNat = base.toNat + k.toNat :=
    bv64_add_toNat base k (hIdx ▸ hLen) (Nat.le_of_lt hPd.2.2)
  have hIdx' : (base + k).toNat < (pref ++ ys).length := by omega
  dsimp only [Expr.Wp, BinOp.wp]
  simp only [show (base + k).toNat < dst.len.toNat from hPd.2.1 ▸ hIdx', ↓reduceIte]
  obtain ⟨pd, hpd, hok, hm1⟩ := store_sliceBytes v hIdx' hm
  refine ⟨pd, hpd, hok, hCont _ ?_⟩
  simpa only [hSum, hIdx, list_set_single_append pref ys hy (UInt8.ofBitVec v)] using hm1

theorem wp_sliceStore_const {retTy : HareTy} {dst : SliceVal} {pref ys : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy}
    {A : AbortPost} (base k : BitVec 64) (v : BitVec 8)
    (hBaseK : base.toNat + k.toNat = pref.length) (h1ys : 1 ≤ ys.length)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hQ : ∀ m', (sliceBytes dst (pref ++ [⟨v⟩] ++ ys.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A ((Expr.var dst).sliceStore (.var base +ₕ size k) (u8 v)) m :=
  wp_sliceStore_off (retTy := retTy) (Qret := Qret) (A := A) base k v hBaseK h1ys hm hQ

theorem wp_sliceStore_var_const {retTy : HareTy} {dst : SliceVal} {pref ys : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy}
    {A : AbortPost} (base off : BitVec 64) (v : BitVec 8)
    (hBaseK : base.toNat + off.toNat = pref.length) (h1ys : 1 ≤ ys.length)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hQ : ∀ m', (sliceBytes dst (pref ++ [⟨v⟩] ++ ys.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A ((Expr.var dst).sliceStore (.var base +ₕ .var off) (u8 v)) m :=
  wp_sliceStore_const (retTy := retTy) (Qret := Qret) (A := A) base off v hBaseK h1ys hm hQ

end

/-! ## 5. Pure Endian Round-Trip & Strict Canonicality Theorems (`<= std3`) -/

theorem encodeLEAux_length (n val : Nat) : (encodeLEAux n val).length = n := by
  induction n generalizing val with
  | zero => rfl
  | succ n ih => simp [encodeLEAux, ih]

theorem endianBytesOfNat_length (isBig : Bool) (nBytes val : Nat) :
    (endianBytesOfNat isBig nBytes val).length = nBytes := by
  cases isBig <;> simp [endianBytesOfNat, encodeLEAux_length]

theorem decodeLEAux_lt (bs : List UInt8) : decodeLEAux bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [decodeLEAux]
  | cons b tl ih =>
      have hb := b.toNat_lt
      simp only [decodeLEAux, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have h256 : 2 ^ 8 = 256 := by decide
      rw [h256]
      omega

theorem decodeLEAux_encodeLEAux (n val : Nat) :
    decodeLEAux (encodeLEAux n val) = val % 2 ^ (8 * n) := by
  induction n generalizing val with
  | zero => simp [encodeLEAux, decodeLEAux, Nat.mod_one]
  | succ n ih =>
      simp only [encodeLEAux, decodeLEAux, ih, UInt8.toNat_ofNat']
      have h1 : val % 256 < 256 := Nat.mod_lt val (by decide)
      rw [Nat.mod_eq_of_lt h1]
      have hpow : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, show 2 ^ 8 = 256 by decide]
      rw [hpow]
      generalize hPeq : 2 ^ (8 * n) = P at *
      have hP : 0 < P := hPeq ▸ Nat.pow_pos (by decide)
      have hmod1 : val / 256 % P < P := Nat.mod_lt _ hP
      have hb2 : (val / 256 % P + 1) * 256 ≤ P * 256 := Nat.mul_le_mul_right 256 hmod1
      rw [Nat.add_mul, Nat.one_mul] at hb2
      have hlt : val % 256 + 256 * (val / 256 % P) < P * 256 := by omega
      have hdiv1 : val = 256 * (val / 256) + val % 256 := (Nat.div_add_mod val 256).symm
      have hdiv2 : val / 256 = P * (val / 256 / P) + val / 256 % P :=
        (Nat.div_add_mod (val / 256) P).symm
      have hdecomp :
          val = (val % 256 + 256 * (val / 256 % P)) + (val / 256 / P) * (P * 256) := by
        have hq : val = 256 * (val / 256) + val % 256 := (Nat.div_add_mod val 256).symm
        have hqp : val / 256 = P * (val / 256 / P) + val / 256 % P :=
          (Nat.div_add_mod (val / 256) P).symm
        generalize val / 256 / P = qp at hqp ⊢
        generalize val / 256 % P = rp at hqp ⊢
        generalize val / 256 = q at hq hqp ⊢
        generalize val % 256 = r at hq ⊢
        subst hq; subst hqp
        rw [Nat.mul_add, ← Nat.mul_assoc 256 P qp, Nat.mul_comm 256 P, Nat.mul_comm (P * 256) qp]
        ac_rfl
      conv => rhs; rw [hdecomp]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem encodeLEAux_decodeLEAux (bs : List UInt8) :
    encodeLEAux bs.length (decodeLEAux bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      have hb := b.toNat_lt
      simp only [List.length_cons, decodeLEAux, encodeLEAux]
      have hm : (b.toNat + 256 * decodeLEAux tl) % 256 = b.toNat := by omega
      have hd : (b.toNat + 256 * decodeLEAux tl) / 256 = decodeLEAux tl := by omega
      rw [hm, hd, UInt8.ofNat_toNat, ih]

theorem decodeEndianNat_lt (isBig : Bool) (nBytes : Nat) (bs : List UInt8) (val : Nat)
    (h : decodeEndianNat isBig nBytes bs = some val) : val < 2 ^ (8 * nBytes) := by
  unfold decodeEndianNat at h
  split at h
  · cases h
  · next hnot =>
      simp only [Option.some.injEq] at h
      subst h
      have hle : (bs.take nBytes).length = nBytes := List.length_take_of_le (by omega)
      cases isBig
      · simpa [hle] using decodeLEAux_lt (bs.take nBytes)
      · have hrev : (bs.take nBytes).reverse.length = nBytes := by simpa using hle
        simpa [hrev] using decodeLEAux_lt (bs.take nBytes).reverse

theorem decodeEndianNat_encode_append (isBig : Bool) (nBytes val : Nat)
    (hval : val < 2 ^ (8 * nBytes)) (rest : List UInt8) :
    decodeEndianNat isBig nBytes (endianBytesOfNat isBig nBytes val ++ rest) = some val := by
  have hlen : (endianBytesOfNat isBig nBytes val).length = nBytes :=
    endianBytesOfNat_length isBig nBytes val
  unfold decodeEndianNat
  have hge : ¬ (endianBytesOfNat isBig nBytes val ++ rest).length < nBytes := by
    simp [hlen]
  simp only [hge, ↓reduceIte, List.take_left' hlen]
  cases isBig <;> simp [endianBytesOfNat, decodeLEAux_encodeLEAux, Nat.mod_eq_of_lt hval]

theorem endianBytesOfNat_of_decode (isBig : Bool) (nBytes : Nat) (bs : List UInt8) (val : Nat)
    (h : decodeEndianNat isBig nBytes bs = some val) :
    endianBytesOfNat isBig nBytes val = bs.take nBytes := by
  unfold decodeEndianNat at h
  split at h
  · cases h
  · next hnot =>
      simp only [Option.some.injEq] at h
      subst h
      have hlen : (bs.take nBytes).length = nBytes := List.length_take_of_le (by omega)
      cases isBig
      · simp only [endianBytesOfNat, Bool.false_eq_true, ↓reduceIte]
        conv => lhs; arg 1; rw [← hlen]
        rw [encodeLEAux_decodeLEAux]
      · simp only [endianBytesOfNat, ↓reduceIte]
        have hlenRev : (bs.take nBytes).reverse.length = nBytes := by simpa using hlen
        conv => lhs; arg 1; arg 1; rw [← hlenRev]
        rw [encodeLEAux_decodeLEAux, List.reverse_reverse]

theorem decodeEndianBV_encode_append {nBytes : Nat} (isBig : Bool) (v : BitVec (8 * nBytes))
    (rest : List UInt8) :
    decodeEndianBV nBytes isBig (encodeEndianBV isBig v ++ rest) = some v := by
  unfold decodeEndianBV encodeEndianBV
  rw [decodeEndianNat_encode_append isBig nBytes v.toNat v.isLt rest]
  simp

theorem encodeEndianBV_of_decode {nBytes : Nat} (isBig : Bool) (bs : List UInt8)
    (v : BitVec (8 * nBytes)) (h : decodeEndianBV nBytes isBig bs = some v) :
    encodeEndianBV isBig v = bs.take nBytes := by
  unfold decodeEndianBV at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨val, hdec, rfl⟩ := h
  have hlt := decodeEndianNat_lt isBig nBytes bs val hdec
  unfold encodeEndianBV
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact endianBytesOfNat_of_decode isBig nBytes bs val hdec

theorem endian_write_then_read_roundtrip {nBytes : Nat} (isBig : Bool)
    (v : BitVec (8 * nBytes)) (bs : List UInt8) :
    decodeEndianBV nBytes isBig (endianWriteBytes isBig v bs) = some v :=
  decodeEndianBV_encode_append isBig v (bs.drop nBytes)

/-! ## 6. Bit-Exact Connection to `endianGetStep` / `endianPutStep` & `ClosedModule.toT_ok` -/

private theorem encodeLEAux_getElem {n val i : Nat} (hi : i < n) :
    (encodeLEAux n val)[i]'(by rw [encodeLEAux_length]; exact hi) =
      UInt8.ofNat ((val >>> (8 * i)) % 256) := by
  induction n generalizing val i with
  | zero => cases hi
  | succ n ih =>
      cases i with
      | zero => simp [encodeLEAux]
      | succ i =>
          simp only [encodeLEAux, List.getElem_cons_succ, Nat.mul_add, Nat.mul_one]
          rw [ih (by omega)]
          congr 2
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.add_comm (8 * i) 8,
            Nat.pow_add, show 2 ^ 8 = 256 by decide, Nat.div_div_eq_div_mul, Nat.mul_comm 256]

private theorem endianBytesOfNat_getElem {isBig : Bool} {nBytes val i : Nat} (hi : i < nBytes) :
    (endianBytesOfNat isBig nBytes val)[i]'(by rw [endianBytesOfNat_length]; exact hi) =
      UInt8.ofNat ((val >>> endianShift isBig nBytes i) % 256) := by
  cases isBig
  · simp only [endianBytesOfNat, Bool.false_eq_true, ↓reduceIte, endianShift]
    exact encodeLEAux_getElem hi
  · simp only [endianBytesOfNat, ↓reduceIte, endianShift, List.getElem_reverse]
    have hlen : (encodeLEAux nBytes val).length = nBytes := encodeLEAux_length nBytes val
    simp only [hlen]
    exact encodeLEAux_getElem (by omega)

private theorem nat_testBit_eq_decide (x k : Nat) :
    x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := by
  simp only [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> simp [h]

private theorem decodeLEAux_testBit (bs : List UInt8) (m : Nat) :
    (decodeLEAux bs).testBit m =
      if _ : m / 8 < bs.length then bs[m / 8].toNat.testBit (m % 8) else false := by
  induction bs generalizing m with
  | nil => simp [decodeLEAux]
  | cons b tl ih =>
      simp only [decodeLEAux, List.length_cons]
      have hb := b.toNat_lt
      by_cases hm8 : m < 8
      · have hdiv : m / 8 = 0 := Nat.div_eq_of_lt hm8
        have hrem : m % 8 = m := Nat.mod_eq_of_lt hm8
        simp only [hdiv, List.getElem_cons_zero, hrem, nat_testBit_eq_decide]
        have hpow : 256 = 2 ^ m * (2 * 2 ^ (7 - m)) := by
          rw [← Nat.pow_succ', ← Nat.succ_sub (Nat.le_of_lt_succ hm8), ← Nat.pow_add,
            Nat.add_sub_of_le (Nat.le_of_lt hm8)]
        have hmul : b.toNat + 256 * decodeLEAux tl =
            b.toNat + (2 * 2 ^ (7 - m) * decodeLEAux tl) * 2 ^ m := by
          rw [hpow, Nat.mul_assoc, Nat.mul_comm (2 ^ m), Nat.mul_assoc]
        rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
          Nat.mul_assoc 2, Nat.mul_comm 2, Nat.add_mul_mod_self_right]
        simp only [Nat.zero_lt_succ, ↓reduceDIte]
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 8 :=
          ⟨m - 8, (Nat.sub_add_cancel (Nat.not_lt.mp hm8)).symm⟩
        have hdiv : (m' + 8) / 8 = m' / 8 + 1 := Nat.add_div_right m' (by decide)
        have hrem : (m' + 8) % 8 = m' % 8 := Nat.add_mod_right m' 8
        have hq : (b.toNat + 256 * decodeLEAux tl) / 256 = decodeLEAux tl := by
          rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
        have hdivShift : (b.toNat + 256 * decodeLEAux tl).testBit (m' + 8) =
            (decodeLEAux tl).testBit m' := by
          rw [nat_testBit_eq_decide, Nat.add_comm m' 8, Nat.pow_add,
            show 2 ^ 8 = 256 by decide, ← Nat.div_div_eq_div_mul, hq, ← nat_testBit_eq_decide]
        rw [hdivShift, ih m', hdiv, hrem]
        by_cases hlt : m' / 8 < tl.length <;> simp [hlt]

/-- Pure specification matching `endianGetStep` for `k ≤ nBytes`. -/
private noncomputable def getStepSpec (isBig : Bool) (nBytes : Nat) (bs : List UInt8) :
    Nat → BitVec (8 * nBytes)
  | 0 => 0#(8 * nBytes)
  | 1 =>
      let bv : BitVec 8 := if _ : 0 < bs.length then bs[0].toBitVec else 0#8
      (bv.setWidth (8 * nBytes)) <<< endianShift isBig nBytes 0
  | k + 2 =>
      let sh := endianShift isBig nBytes (k + 1)
      let bv : BitVec 8 := if _ : k + 1 < bs.length then bs[k + 1].toBitVec else 0#8
      getStepSpec isBig nBytes bs (k + 1) ||| ((bv.setWidth (8 * nBytes)) <<< sh)

private theorem term_getLsbD (isBig : Bool) (nBytes k m : Nat) (b : UInt8)
    (hk : k + 1 ≤ nBytes) (hm : m < 8 * nBytes) :
    (((b.toBitVec.setWidth (8 * nBytes)) <<< endianShift isBig nBytes k).getLsbD m) =
      let idx := if isBig then nBytes - 1 - m / 8 else m / 8
      if idx = k then b.toBitVec.getLsbD (m % 8) else false := by
  have hmDiv : m / 8 < nBytes := by omega
  cases isBig <;> simp only [endianShift, Bool.false_eq_true, ↓reduceIte] <;>
    rw [BitVec.getLsbD_shiftLeft]
  · by_cases hle : 8 * k ≤ m
    · have hnot : decide (m < 8 * k) = false := decide_eq_false (by omega)
      have hsubLt : m - 8 * k < 8 * nBytes := by omega
      simp only [hm, decide_true, hnot, Bool.not_false, Bool.true_and, Bool.and_true,
        BitVec.getLsbD_setWidth, hsubLt]
      by_cases hin : m - 8 * k < 8
      · have heq : m / 8 = k := by omega
        have hmod : m - 8 * k = m % 8 := by omega
        simp [heq, hmod]
      · have hne : m / 8 ≠ k := by omega
        have hge : 8 ≤ m - 8 * k := by omega
        simp [hne, BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hge))
    · have hne : m / 8 ≠ k := by omega
      simp [Nat.lt_of_not_le hle, hne]
  · by_cases hle : 8 * (nBytes - 1 - k) ≤ m
    · have hnot : decide (m < 8 * (nBytes - 1 - k)) = false := decide_eq_false (by omega)
      have hsubLt : m - 8 * (nBytes - 1 - k) < 8 * nBytes := by omega
      simp only [hm, decide_true, hnot, Bool.not_false, Bool.true_and, Bool.and_true,
        BitVec.getLsbD_setWidth, hsubLt]
      by_cases hin : m - 8 * (nBytes - 1 - k) < 8
      · have heq : nBytes - 1 - m / 8 = k := by omega
        have hmod : m - 8 * (nBytes - 1 - k) = m % 8 := by omega
        simp [heq, hmod]
      · have hne : nBytes - 1 - m / 8 ≠ k := by omega
        have hge : 8 ≤ m - 8 * (nBytes - 1 - k) := by omega
        simp [hne, BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hge))
    · have hne : nBytes - 1 - m / 8 ≠ k := by omega
      simp [Nat.lt_of_not_le hle, hne]

private theorem getStepSpec_getLsbD (isBig : Bool) (nBytes : Nat) (bs : List UInt8)
    (hlen : nBytes ≤ bs.length) :
    ∀ k (_hk : k ≤ nBytes), ∀ m < 8 * nBytes,
      (getStepSpec isBig nBytes bs k).getLsbD m =
        let idx := if isBig then nBytes - 1 - m / 8 else m / 8
        if idx < k then (bs[idx]?.map (fun b => b.toBitVec.getLsbD (m % 8))).getD false
        else false := by
  intro k hk m hm
  induction k with
  | zero => simp [getStepSpec]
  | succ k ih =>
      have hklt : k < bs.length := by omega
      cases k with
      | zero =>
          simp only [getStepSpec, hklt, ↓reduceDIte]
          rw [term_getLsbD isBig nBytes 0 m bs[0] hk hm]
          dsimp only
          by_cases heq : (if isBig then nBytes - 1 - m / 8 else m / 8) = 0
          · simp [heq, List.getElem?_eq_getElem hklt]
          · have hlt1 : ¬ (if isBig then nBytes - 1 - m / 8 else m / 8) < 1 := by omega
            simp [heq, hlt1]
      | succ k' =>
          change (getStepSpec isBig nBytes bs (k' + 1) |||
            (((if _ : k' + 1 < bs.length then bs[k' + 1].toBitVec else 0#8).setWidth
              (8 * nBytes)) <<< endianShift isBig nBytes (k' + 1))).getLsbD m = _
          simp only [hklt, ↓reduceDIte, BitVec.getLsbD_or, ih (by omega),
            term_getLsbD isBig nBytes (k' + 1) m bs[k' + 1] hk hm]
          by_cases hlt : (if isBig then nBytes - 1 - m / 8 else m / 8) < k' + 1
          · have hlt2 : (if isBig then nBytes - 1 - m / 8 else m / 8) < k' + 2 := by omega
            have hne : (if isBig then nBytes - 1 - m / 8 else m / 8) ≠ k' + 1 := by omega
            simp [hlt, hlt2, hne]
          · by_cases heq : (if isBig then nBytes - 1 - m / 8 else m / 8) = k' + 1
            · simp [heq, List.getElem?_eq_getElem hklt]
            · have hlt2 : ¬ (if isBig then nBytes - 1 - m / 8 else m / 8) < k' + 2 := by omega
              simp [hlt, hlt2, heq]

theorem getStepSpec_eq_decodeEndianBV (isBig : Bool) (nBytes : Nat) (bs : List UInt8)
    (hlen : nBytes ≤ bs.length) :
    decodeEndianBV nBytes isBig bs = some (getStepSpec isBig nBytes bs nBytes) := by
  unfold decodeEndianBV decodeEndianNat
  have hnot : ¬ bs.length < nBytes := by omega
  simp only [hnot, ↓reduceIte, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  rw [getStepSpec_getLsbD isBig nBytes bs hlen nBytes (Nat.le_refl _) m hm]
  simp only [BitVec.getLsbD_ofNat, hm, decide_true, Bool.true_and]
  rw [decodeLEAux_testBit]
  have hmDiv : m / 8 < nBytes := by omega
  have htakeLen : (bs.take nBytes).length = nBytes := List.length_take_of_le hlen
  cases isBig
  · have hmLtBs : m / 8 < bs.length := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hmDiv, ↓reduceIte,
      List.getElem?_eq_getElem hmLtBs, Option.map_some, Option.getD_some,
      htakeLen, ↓reduceDIte, List.getElem_take]
    rfl
  · have hrevLen : (bs.take nBytes).reverse.length = nBytes := by simpa using htakeLen
    have hidxLt : nBytes - 1 - m / 8 < nBytes := by omega
    have hidxLtBs : nBytes - 1 - m / 8 < bs.length := by omega
    simp only [↓reduceIte, hidxLt, List.getElem?_eq_getElem hidxLtBs, Option.map_some,
      Option.getD_some, hrevLen, hmDiv, ↓reduceDIte, List.getElem_reverse, htakeLen,
      List.getElem_take]
    rfl

private theorem bv_setWidth_cast {m n : Nat} (h : m = n) (x : BitVec 8) :
    (x.setWidth n).cast h.symm = x.setWidth m := by
  subst h; rfl

private theorem bv_shiftLeft_cast {m n : Nat} (h : m = n) (x : BitVec n) (k : Nat) :
    (x <<< k).cast h.symm = (x.cast h.symm) <<< k := by
  subst h; rfl

private theorem bv_or_cast {m n : Nat} (h : m = n) (x y : BitVec n) :
    (x ||| y).cast h.symm = (x.cast h.symm) ||| (y.cast h.symm) := by
  subst h; rfl

private theorem endianShift_lt (isBig : Bool) {nBytes k : Nat} (hk : k < nBytes) :
    endianShift isBig nBytes k < 8 * nBytes := by
  cases isBig <;> simp only [endianShift, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem endianGetStep_wp {retTy : HareTy} (isBig : Bool) (it : IntTy) (nBytes : Nat)
    (hw : it.width = 8 * nBytes) (hsig : it.isSigned = false)
    (s : SliceVal) (bs : List UInt8) (R : _root_.Mem 64 → Prop) (m : _root_.Mem 64)
    (hlen : nBytes ≤ bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    (Q : Post (.int it)) (Qret : Post retTy) (A : AbortPost) :
    ∀ k ≤ nBytes,
      Q ((getStepSpec isBig nBytes bs k).cast hw.symm) m →
      Expr.Wp [] Q Qret A (endianGetStep isBig it nBytes s k) m := by
  intro k hk hQ
  have hProps := sliceBytes_props_of_sep hm
  induction k generalizing Q with
  | zero => exact hQ
  | succ k ih =>
      have hkLt : k < bs.length := by omega
      have hk64 : k < 2 ^ 64 := Nat.lt_trans hkLt hProps.2.2
      have hkS : (BitVec.ofNat 64 k).toNat < s.len.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, hProps.2.1]
        exact hkLt
      obtain ⟨p, hpData, hpLoad⟩ := loadHare_sliceBytes hkLt hm
      have hLoadIdx :
          loadHare m .u8 (p.addr + BitVec.ofNat 64 ((BitVec.ofNat 64 k).toNat * HareTy.u8.stride)) =
            some bs[k].toBitVec := by
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
      have hterm : ∀ (Q1 : Post (.int it)),
          Q1 (((bs[k].toBitVec.setWidth (8 * nBytes)) <<< endianShift isBig nBytes k).cast
            hw.symm) m →
          Expr.Wp [] Q1 Qret A
            (let sh := endianShift isBig nBytes k
             let byteExpr : Expr Val Label FnSpec retTy (.int it) :=
               .cast (.intCast .u8 it) (.sliceIndex (.var s) (size (BitVec.ofNat 64 k)))
             if sh == 0 then byteExpr
             else byteExpr <<ₕ .const (t := .u32) (BitVec.ofNat 32 sh)) m := by
        intro Q1 hQ1
        dsimp only
        split
        · next hsh0 =>
            have hshEq : endianShift isBig nBytes k = 0 := beq_iff_eq.mp hsh0
            dsimp only [Expr.Wp, CastOp.wp]
            simp only [hkS, ↓reduceIte]
            refine ⟨p, bs[k].toBitVec, hpData, hLoadIdx, ?_⟩
            unfold evalIntCast
            simp only [IntTy.isSigned, Bool.false_eq_true, ↓reduceIte]
            rw [hshEq, BitVec.shiftLeft_zero, bv_setWidth_cast hw] at hQ1
            exact hQ1
        · next hshNe =>
            have hshLt : endianShift isBig nBytes k < it.width :=
              hw ▸ endianShift_lt isBig (by omega)
            have hshLt32 : endianShift isBig nBytes k < 2 ^ 32 :=
              Nat.lt_trans hshLt (by cases it <;> decide)
            dsimp only [Expr.Wp, CastOp.wp, BinOp.wp, shlWp, IntTy.isSigned]
            simp only [hkS, ↓reduceIte]
            refine ⟨p, bs[k].toBitVec, hpData, hLoadIdx, ?_⟩
            intro r hr
            have hkSh : (BitVec.ofNat 32 (endianShift isBig nBytes k)).toNat < it.width := by
              simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hshLt32] using hshLt
            rw [hr hkSh]
            unfold evalShlExact evalIntCast
            simp only [IntTy.isSigned, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hshLt32]
            rw [bv_shiftLeft_cast hw, bv_setWidth_cast hw] at hQ1
            exact hQ1
      cases k with
      | zero =>
          apply hterm
          dsimp only [getStepSpec] at hQ
          simp only [hkLt, ↓reduceDIte] at hQ
          exact hQ
      | succ k' =>
          change Expr.Wp [] Q Qret A
            (Builders.bitOr (endianGetStep isBig it nBytes s (k' + 1)) _) m
          dsimp only [Expr.Wp, BinOp.wp]
          refine ih _ (by omega) ?_
          apply hterm
          change Q (BitVec.cast _ (getStepSpec isBig nBytes bs (k' + 1) ||| _)) m at hQ
          simp only [hkLt, ↓reduceDIte, bv_or_cast hw] at hQ
          exact hQ

private theorem endianGetBody_wp (isBig : Bool) (it : IntTy) (nBytes : Nat)
    (hw : it.width = 8 * nBytes) (hsig : it.isSigned = false) (hn : nBytes < 2 ^ 64)
    {s : SliceVal} {m : _root_.Mem 64}
    {Q : Post (.tagged [.int it, errTruncated])} {A : AbortPost}
    (hspec : endianGetSpec isBig it nBytes hw (s, ()) m Q A) :
    Func.wpBody (fun (x : Tup Val [.slice .u8]) => endianGetBody isBig it nBytes x.1)
      (s, PUnit.unit) m Q A := by
  obtain ⟨bs, R, hm, hpost⟩ := hspec
  have hProps := sliceBytes_props_of_sep hm
  unfold Func.wpBody endianGetBody
  dsimp only [Expr.Wp, Expr.mkTagged, BinOp.wp, CastOp.wp, HareCmp.evalBits]
  constructor
  · intro hcmp
    have hlt : bs.length < nBytes := by
      have h1 : s.len.ult (BitVec.ofNat 64 nBytes) = true := hcmp
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, hProps.2.1,
        decide_eq_true_eq] at h1
      exact h1
    have hnone : decodeEndianBV nBytes isBig bs = none := by
      simp [decodeEndianBV, decodeEndianNat, hlt]
    rw [hnone] at hpost
    exact hpost
  · intro hcmp
    have hge : nBytes ≤ bs.length := by
      have h1 : s.len.ult (BitVec.ofNat 64 nBytes) = false := hcmp
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, hProps.2.1,
        decide_eq_false_iff_not] at h1
      omega
    rw [getStepSpec_eq_decodeEndianBV isBig nBytes bs hge] at hpost
    dsimp only at hpost
    exact endianGetStep_wp isBig it nBytes hw hsig s bs R m hge hm _ _ _ nBytes
      (Nat.le_refl _) hpost

private theorem foldl_set_length (f : Nat → UInt8) (xs : List Nat) (bs : List UInt8) :
    (List.foldl (fun acc j => acc.set j (f j)) bs xs).length = bs.length := by
  induction xs generalizing bs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp

private theorem endianPutStep_wp {retTy : HareTy} (isBig : Bool) (it : IntTy) (nBytes : Nat)
    (hw : it.width = 8 * nBytes) (hsig : it.isSigned = false)
    (s : SliceVal) (v : BitVec it.width) (bs : List UInt8) (R : _root_.Mem 64 → Prop)
    (m : _root_.Mem 64) (hlen : nBytes ≤ bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    (Q : Post .void) (Qret : Post retTy) (A : AbortPost) :
    ∀ k ≤ nBytes,
      (∀ m', (sliceBytes s (List.foldl (fun acc j =>
          acc.set j (UInt8.ofBitVec
            (((v >>> endianShift isBig nBytes j).setWidth 8)))) bs (List.range k)) ⋆ R) m' →
        Q () m') →
      Expr.Wp [] Q Qret A (endianPutStep isBig it nBytes s v k) m := by
  intro k hk hQ
  have hProps0 := sliceBytes_props_of_sep hm
  induction k generalizing Q with
  | zero => exact hQ m (by simpa using hm)
  | succ k ih =>
      have hkLt : k < bs.length := by omega
      have hk64 : k < 2 ^ 64 := Nat.lt_trans hkLt hProps0.2.2
      have hstep : ∀ (bsCur : List UInt8) (mCur : _root_.Mem 64) (Q1 : Post .void),
          bsCur.length = bs.length → (sliceBytes s bsCur ⋆ R) mCur →
          (∀ m', (sliceBytes s (bsCur.set k (UInt8.ofBitVec
              ((v >>> endianShift isBig nBytes k).setWidth 8))) ⋆ R) m' → Q1 () m') →
          Expr.Wp [] Q1 Qret A
            (let sh := endianShift isBig nBytes k
             let shifted : Expr Val Label FnSpec retTy (.int it) :=
               if sh == 0 then .var v
               else .var v >>ₕ .const (t := .u32) (BitVec.ofNat 32 sh)
             let byteVal : Expr Val Label FnSpec retTy .u8 := .cast (.intCast it .u8) shifted
             .sliceStore (.var s) (size (BitVec.ofNat 64 k)) byteVal) mCur := by
        intro bsCur mCur Q1 hlenCur hmCur hQ1
        have hProps := sliceBytes_props_of_sep hmCur
        have hkS : (BitVec.ofNat 64 k).toNat < s.len.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, hProps.2.1, hlenCur]
          exact hkLt
        dsimp only [Expr.Wp]
        simp only [hkS, ↓reduceIte]
        by_cases hsh0 : (endianShift isBig nBytes k == 0) = true
        · simp only [hsh0, ↓reduceIte]
          have hshEq : endianShift isBig nBytes k = 0 := beq_iff_eq.mp hsh0
          dsimp only [Expr.Wp, CastOp.wp]
          unfold evalIntCast
          simp only [hsig, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨p, hpData, hok, hm1⟩ :=
            store_sliceBytes (v.setWidth 8) (hlenCur ▸ hkLt) hmCur
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
          refine ⟨p, hpData, hok, hQ1 _ ?_⟩
          simpa [hshEq] using hm1
        · simp only [hsh0]
          have hshLt : endianShift isBig nBytes k < it.width :=
            hw ▸ endianShift_lt isBig (by omega)
          have hshLt32 : endianShift isBig nBytes k < 2 ^ 32 :=
            Nat.lt_trans hshLt (by cases it <;> decide)
          dsimp only [Expr.Wp, CastOp.wp, BinOp.wp, shrWp, IntTy.isSigned]
          intro r hr
          have hkSh : (BitVec.ofNat 32 (endianShift isBig nBytes k)).toNat < it.width := by
            simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hshLt32] using hshLt
          rw [hr hkSh]
          unfold evalShrExact evalIntCast
          simp only [hsig, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hshLt32]
          obtain ⟨p, hpData, hok, hm1⟩ :=
            store_sliceBytes ((v >>> endianShift isBig nBytes k).setWidth 8)
              (hlenCur ▸ hkLt) hmCur
          rw [Nat.mod_eq_of_lt hk64]
          exact ⟨p, hpData, hok, hQ1 _ hm1⟩
      cases k with
      | zero =>
          apply hstep bs m Q rfl hm
          simpa using hQ
      | succ k' =>
          change Expr.Wp [] Q Qret A ((endianPutStep isBig it nBytes s v (k' + 1)) ;ₕ _) m
          dsimp only [Expr.Wp, Expr.seq]
          refine ih _ (by omega) ?_
          intro m' hm'
          apply hstep _ m' Q
            (foldl_set_length
              (fun j => UInt8.ofBitVec ((v >>> endianShift isBig nBytes j).setWidth 8))
              (List.range (k' + 1)) bs)
            hm'
          intro m'' hm''
          apply hQ
          rwa [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem foldl_endian_eq_writeBytes (isBig : Bool) (nBytes : Nat)
    (bs : List UInt8) (v : BitVec (8 * nBytes)) (hlen : nBytes ≤ bs.length) :
    List.foldl (fun acc j =>
      acc.set j (UInt8.ofBitVec ((v >>> endianShift isBig nBytes j).setWidth 8)))
      bs (List.range nBytes) = endianWriteBytes isBig v bs := by
  have go : ∀ (k : Nat), k ≤ nBytes →
      ∃ hlenRes : (List.foldl (fun acc j =>
        acc.set j (UInt8.ofBitVec ((v >>> endianShift isBig nBytes j).setWidth 8)))
        bs (List.range k)).length = bs.length,
      ∀ i (hi : i < bs.length),
        (List.foldl (fun acc j =>
          acc.set j (UInt8.ofBitVec ((v >>> endianShift isBig nBytes j).setWidth 8)))
          bs (List.range k))[i]'(by rw [hlenRes]; exact hi) =
          if i < k then
            UInt8.ofBitVec ((v >>> endianShift isBig nBytes i).setWidth 8)
          else bs[i] := by
    intro k hk
    induction k with
    | zero => refine ⟨rfl, fun i hi => by simp⟩
    | succ k ih =>
        obtain ⟨hlenk, hgetk⟩ := ih (by omega)
        have hlenSucc : (List.foldl (fun acc j =>
            acc.set j (UInt8.ofBitVec ((v >>> endianShift isBig nBytes j).setWidth 8)))
            bs (List.range (k + 1))).length = bs.length := by
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.length_set]
          exact hlenk
        refine ⟨hlenSucc, fun i hi => ?_⟩
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hik : i = k
        · subst hik
          rw [List.getElem_set_self (by rw [List.length_set, hlenk]; omega)]
          simp
        · have hne : k ≠ i := Ne.symm hik
          have hilen : i < ((List.foldl (fun acc j =>
              acc.set j (UInt8.ofBitVec ((v >>> endianShift isBig nBytes j).setWidth 8)))
              bs (List.range k)).set k
              (UInt8.ofBitVec ((v >>> endianShift isBig nBytes k).setWidth 8))).length := by
            rw [List.length_set, hlenk]
            exact hi
          rw [List.getElem_set_ne hne hilen]
          rw [hgetk i hi]
          by_cases hlt : i < k
          · simp [hlt, show i < k + 1 by omega]
          · simp [hlt, show ¬ i < k + 1 by omega]
  obtain ⟨hlenOut, hgetOut⟩ := go nBytes (Nat.le_refl _)
  have hlenEnc : (endianBytesOfNat isBig nBytes v.toNat).length = nBytes :=
    endianBytesOfNat_length isBig nBytes v.toNat
  have hlenRhs : (endianWriteBytes isBig v bs).length = bs.length := by
    simp only [endianWriteBytes, encodeEndianBV, List.length_append, hlenEnc, List.length_drop]
    omega
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  rw [hgetOut i (by omega)]
  unfold endianWriteBytes encodeEndianBV at hi2 ⊢
  by_cases hlt : i < nBytes
  · have hltEnc : i < (endianBytesOfNat isBig nBytes v.toNat).length := by omega
    simp only [hlt, ↓reduceIte]
    rw [List.getElem_append_left hltEnc, endianBytesOfNat_getElem hlt]
    apply UInt8.toNat.inj
    simp only [UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight]
    have hmod : (v.toNat >>> endianShift isBig nBytes i) % 256 < 256 := Nat.mod_lt _ (by decide)
    rw [show (2 ^ 8 : Nat) = 256 by decide, Nat.mod_eq_of_lt hmod]
  · have hleEnc : (endianBytesOfNat isBig nBytes v.toNat).length ≤ i := by omega
    simp only [hlt, ↓reduceIte]
    simp only [List.getElem_append_right hleEnc, hlenEnc, List.getElem_drop]
    congr 1
    omega

private theorem endianPutBody_wp (isBig : Bool) (it : IntTy) (nBytes : Nat)
    (hw : it.width = 8 * nBytes) (hsig : it.isSigned = false) (hn : nBytes < 2 ^ 64)
    {s : SliceVal} {v : BitVec it.width} {m : _root_.Mem 64}
    {Q : Post (.tagged [.void, errTruncated])} {A : AbortPost}
    (hspec : endianPutSpec isBig it nBytes hw (s, v, ()) m Q A) :
    Func.wpBody (fun (x : Tup Val [.slice .u8, .int it]) => endianPutBody isBig it nBytes x.1 x.2.1)
      (s, v, PUnit.unit) m Q A := by
  obtain ⟨bs, R, hm, hpost⟩ := hspec
  have hProps := sliceBytes_props_of_sep hm
  unfold Func.wpBody endianPutBody
  dsimp only [Expr.Wp, Expr.mkTagged, Expr.seq, BinOp.wp, CastOp.wp, HareCmp.evalBits]
  constructor
  · intro hcmp
    have hlt : ¬ nBytes ≤ bs.length := by
      have h1 : s.len.ult (BitVec.ofNat 64 nBytes) = true := hcmp
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, hProps.2.1,
        decide_eq_true_eq] at h1
      omega
    simp only [hlt, ↓reduceIte] at hpost
    exact hpost
  · intro hcmp
    have hge : nBytes ≤ bs.length := by
      have h1 : s.len.ult (BitVec.ofNat 64 nBytes) = false := hcmp
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, hProps.2.1,
        decide_eq_false_iff_not] at h1
      omega
    simp only [hge, ↓reduceIte] at hpost
    apply endianPutStep_wp isBig it nBytes hw hsig s v bs R m hge hm _ _ _ nBytes (Nat.le_refl _)
    intro m' hm'
    apply hpost m'
    have hfold := foldl_endian_eq_writeBytes isBig nBytes bs (v.cast hw) hge
    have hcast : ∀ j,
        ((v >>> endianShift isBig nBytes j).setWidth 8) =
          ((v.cast hw >>> endianShift isBig nBytes j).setWidth 8) := by
      intro j
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_cast]
    simp only [hcast, hfold] at hm'
    exact hm'

private theorem endianGetStep_wf {V₁ V₂ : HareTy → Type} {L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} (isBig : Bool) (it : IntTy) (nBytes : Nat)
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    ∀ k, Expr.Wf (retTy := retTy) Gv Gl Gf
      (endianGetStep isBig it nBytes s₁ k) (endianGetStep isBig it nBytes s₂ k)
  | 0 => .const _
  | 1 => by
      dsimp only [endianGetStep]
      split
      · exact .cast _ (.sliceIndex (.var hs) (.const _))
      · exact .binop _ (.cast _ (.sliceIndex (.var hs) (.const _))) (.const _)
  | k + 2 => by
      have ih : Expr.Wf (retTy := retTy) Gv Gl Gf
          (endianGetStep isBig it nBytes s₁ (k + 1)) (endianGetStep isBig it nBytes s₂ (k + 1)) :=
        endianGetStep_wf isBig it nBytes hs (k + 1)
      change Expr.Wf Gv Gl Gf (Builders.bitOr (endianGetStep isBig it nBytes s₁ (k + 1)) _)
        (Builders.bitOr (endianGetStep isBig it nBytes s₂ (k + 1)) _)
      refine .binop _ ih ?_
      split
      · exact .cast _ (.sliceIndex (.var hs) (.const _))
      · exact .binop _ (.cast _ (.sliceIndex (.var hs) (.const _))) (.const _)

private theorem endianPutStep_wf {V₁ V₂ : HareTy → Type} {L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} (isBig : Bool) (it : IntTy) (nBytes : Nat)
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} {v₁ : V₁ (.int it)} {v₂ : V₂ (.int it)}
    (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) (hv : ⟨.int it, v₁, v₂⟩ ∈ Gv) :
    ∀ k, Expr.Wf (retTy := retTy) Gv Gl Gf
      (endianPutStep isBig it nBytes s₁ v₁ k) (endianPutStep isBig it nBytes s₂ v₂ k)
  | 0 => .const _
  | 1 => by
      dsimp only [endianPutStep]
      refine .sliceStore (.var hs) (.const _) (.cast _ ?_)
      split
      · exact .var hv
      · exact .binop _ (.var hv) (.const _)
  | k + 2 => by
      have ih : Expr.Wf (retTy := retTy) Gv Gl Gf
          (endianPutStep isBig it nBytes s₁ v₁ (k + 1))
          (endianPutStep isBig it nBytes s₂ v₂ (k + 1)) :=
        endianPutStep_wf isBig it nBytes hs hv (k + 1)
      change Expr.Wf Gv Gl Gf ((endianPutStep isBig it nBytes s₁ v₁ (k + 1)) ;ₕ _)
        ((endianPutStep isBig it nBytes s₂ v₂ (k + 1)) ;ₕ _)
      refine .let_ ih (fun _ _ => ?_)
      refine .sliceStore (.var (.tail _ hs)) (.const _) (.cast _ ?_)
      split
      · exact .var (.tail _ hv)
      · exact .binop _ (.var (.tail _ hv)) (.const _)

private theorem endianGetBody_wf {V₁ V₂ : HareTy → Type} {L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} (isBig : Bool) (it : IntTy) (nBytes : Nat)
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf Gv Gl Gf (endianGetBody isBig it nBytes s₁) (endianGetBody isBig it nBytes s₂) :=
  .if_ (.binop _ (.sliceLen (.var hs)) (.const _)) (.cast _ (.const _))
    (.cast _ (endianGetStep_wf isBig it nBytes hs nBytes))

private theorem endianPutBody_wf {V₁ V₂ : HareTy → Type} {L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} (isBig : Bool) (it : IntTy) (nBytes : Nat)
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} {v₁ : V₁ (.int it)} {v₂ : V₂ (.int it)}
    (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) (hv : ⟨.int it, v₁, v₂⟩ ∈ Gv) :
    Expr.Wf Gv Gl Gf (endianPutBody isBig it nBytes s₁ v₁)
      (endianPutBody isBig it nBytes s₂ v₂) :=
  .if_ (.binop _ (.sliceLen (.var hs)) (.const _)) (.cast _ (.const _))
    (.let_ (endianPutStep_wf isBig it nBytes hs hv nBytes) (fun _ _ => .cast _ (.const _)))

public section

/-- Well-formedness of `endianMod`. -/
theorem endianMod_wf : endianMod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂
  unfold endianMod
  refine .letFn _ (fun _ _ => endianGetBody_wf true .u16 2 (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => endianGetBody_wf false .u16 2 (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => endianGetBody_wf true .u32 4 (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => endianGetBody_wf false .u32 4 (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => endianGetBody_wf true .u64 8 (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => endianGetBody_wf false .u64 8 (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => endianPutBody_wf true .u16 2 (.head _) (.tail _ (.head _)))
    fun _ _ => ?_
  refine .letFn _ (fun _ _ => endianPutBody_wf false .u16 2 (.head _) (.tail _ (.head _)))
    fun _ _ => ?_
  refine .letFn _ (fun _ _ => endianPutBody_wf true .u32 4 (.head _) (.tail _ (.head _)))
    fun _ _ => ?_
  refine .letFn _ (fun _ _ => endianPutBody_wf false .u32 4 (.head _) (.tail _ (.head _)))
    fun _ _ => ?_
  refine .letFn _ (fun _ _ => endianPutBody_wf true .u64 8 (.head _) (.tail _ (.head _)))
    fun _ _ => ?_
  refine .letFn _ (fun _ _ => endianPutBody_wf false .u64 8 (.head _) (.tail _ (.head _)))
    fun _ _ => ?_
  refine .letFn _ (fun _ _ => by hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by hare_wf) fun _ _ => ?_
  refine .export_ ?_
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact .head _
    | apply List.Mem.tail)

/-- Total abort-free WP correctness of `endianMod` (`<= std3`). -/
theorem endianMod_wp : endianMod.Wp endianSpecs := by
  unfold ClosedModule.Wp endianMod
  dsimp only [Module.Wp]
  refine ⟨endianGetSpec true .u16 2 rfl, fun ⟨s, ()⟩ m Q A h =>
      endianGetBody_wp true .u16 2 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianGetSpec false .u16 2 rfl, fun ⟨s, ()⟩ m Q A h =>
      endianGetBody_wp false .u16 2 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianGetSpec true .u32 4 rfl, fun ⟨s, ()⟩ m Q A h =>
      endianGetBody_wp true .u32 4 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianGetSpec false .u32 4 rfl, fun ⟨s, ()⟩ m Q A h =>
      endianGetBody_wp false .u32 4 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianGetSpec true .u64 8 rfl, fun ⟨s, ()⟩ m Q A h =>
      endianGetBody_wp true .u64 8 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianGetSpec false .u64 8 rfl, fun ⟨s, ()⟩ m Q A h =>
      endianGetBody_wp false .u64 8 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianPutSpec true .u16 2 rfl, fun ⟨s, v, ()⟩ m Q A h =>
      endianPutBody_wp true .u16 2 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianPutSpec false .u16 2 rfl, fun ⟨s, v, ()⟩ m Q A h =>
      endianPutBody_wp false .u16 2 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianPutSpec true .u32 4 rfl, fun ⟨s, v, ()⟩ m Q A h =>
      endianPutBody_wp true .u32 4 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianPutSpec false .u32 4 rfl, fun ⟨s, v, ()⟩ m Q A h =>
      endianPutBody_wp false .u32 4 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianPutSpec true .u64 8 rfl, fun ⟨s, v, ()⟩ m Q A h =>
      endianPutBody_wp true .u64 8 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianPutSpec false .u64 8 rfl, fun ⟨s, v, ()⟩ m Q A h =>
      endianPutBody_wp false .u64 8 rfl rfl (by decide) h, ?_⟩
  refine ⟨endianGetSpec false .u16 2 rfl, fun ⟨s, ()⟩ m Q A h =>
      wp_call_fwd1 _ s m Q A h, ?_⟩
  refine ⟨endianGetSpec false .u32 4 rfl, fun ⟨s, ()⟩ m Q A h =>
      wp_call_fwd1 _ s m Q A h, ?_⟩
  refine ⟨endianGetSpec false .u64 8 rfl, fun ⟨s, ()⟩ m Q A h =>
      wp_call_fwd1 _ s m Q A h, ?_⟩
  refine ⟨endianPutSpec false .u16 2 rfl, fun ⟨s, v, ()⟩ m Q A h =>
      wp_call_fwd2 _ s v m Q A h, ?_⟩
  refine ⟨endianPutSpec false .u32 4 rfl, fun ⟨s, v, ()⟩ m Q A h =>
      wp_call_fwd2 _ s v m Q A h, ?_⟩
  refine ⟨endianPutSpec false .u64 8 rfl, fun ⟨s, v, ()⟩ m Q A h =>
      wp_call_fwd2 _ s v m Q A h, ?_⟩
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact (fun _ _ _ _ h => h))

/-- End-to-end compiler correctness for `endianMod` via `ClosedModule.toT_ok` (`<= std3`). -/
theorem endianMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ endianTMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        endianSpecs endianMod.exportSyms :=
  endianMod.toT_ok endianMod_wf endianMod_wp

end

end LeanQbe.T.Frontend.Hare.Std
