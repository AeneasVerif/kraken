/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Base64
public import LeanQbe.T.Frontend.Bare.Utf8
public import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `encoding::utf8` Package (`Hare.Std.Utf8`)

Implements Hare's `encoding::utf8` standard-library package in verified Hare Core PHOAS:
* `utf8_sz (r : rune) : (size | invalid)` — canonical byte width (`1..4`) or `invalid`
* `utf8_runesz (b : u8) : (size | invalid)` — expected sequence width from lead byte
* `utf8_encoderune (dst : []u8, r : rune) : (size | invalid | truncated)`
* `utf8_decode_one (src : []u8) : ((rune, size) | more | invalid)`
* `utf8_validate (src : []u8) : bool` — exact parity with `Bare.utf8ValidList` & `IsValidUTF8`
* `utf8_next (src : []u8, pos : size) : ((rune, size) | more | invalid)`
* `utf8_encode_all (dst : []u8, src : []rune) : (size | invalid | truncated)`
* `utf8_decode_all (dst : []rune, src : []u8) : (size | invalid | truncated)`

Guarantees strict RFC 3629 canonicality (rejects overlongs, UTF-16 surrogates
`U+D800..U+DFFF`, code points `> U+10FFFF`, stray continuation bytes, and truncated tails),
exact encode/decode round-trip, `≤ 6` GPR arguments and `≤ 4` GPR returns on every internal and
exported function, zero `.rodata` LUTs, and total abort-freedom (`A := fun _ _ => False`) via
`ClosedModule.toT_ok <= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel Ty loadVal storeOk storeMem array bytes i8 ModuleOk)
open LeanQbe.T.Frontend.Bare
  (isUnicodeScalar utf8EncodeScalar Utf8ValidList isUtf8Cont utf8ValidList
    isUtf8Cont_iff utf8ValidList_iff_Utf8ValidList utf8ValidBytes utf8ValidBytes_iff_isValidUTF8)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation
open Std.ExtHashMap

/-! ## 1. Pure RFC 3629 Spec & Ret/Helper Type Abbreviations -/

@[expose] public section

/-- Marker error for incomplete UTF-8 sequence needing more input bytes (`more`). -/
abbrev errMore : HareTy := .err .void

/-- Tagged return type `(size | invalid)` for `utf8_sz`, `utf8_runesz`, and `utf8_count_runes`. -/
abbrev Utf8SizeRetTy : HareTy := .tagged [.size, errInvalid]

/-- Tagged return type `((rune, size) | more | invalid)` for `utf8_decode_one` & `utf8_next`. -/
abbrev Utf8DecodeOneRetTy : HareTy := .tagged [.tuple [.rune, .size], errMore, errInvalid]

/-- Internal flat helper tuple `(tag : u8, cp : rune, sz : size)` (`tag`: `0=more, 1=ok, 2=invalid`;
flattens to 3 GPRs `[qi8, qi32, qi64]`). -/
abbrev Utf8StepRawTy : HareTy := .tuple [.u8, .rune, .size]

/-- Internal flat helper tuple `(ok : bool, count : size)` avoiding any sentinel collision. -/
abbrev Utf8CountRetTy : HareTy := .tuple [.bool, .size]

/-- Outcome of one RFC 3629 single-rune decoding step. -/
inductive Utf8StepResult where
  | ok (cp : BitVec 32) (sz : Nat)
  | more
  | invalid
  deriving DecidableEq, Repr

/-- Outcome of bulk `utf8_decode_all`. -/
inductive Utf8DecodeAllResult where
  | invalid
  | truncated
  | ok (out : List (BitVec 32))
  deriving DecidableEq, Repr

/-- Canonical UTF-8 byte width for a scalar code point (`none` on surrogates / `> 0x10FFFF`). -/
def utf8ScalarLenNat (cp : Nat) : Option Nat :=
  if isUnicodeScalar cp then
    some (if cp ≤ 0x7f then 1 else if cp ≤ 0x7ff then 2 else if cp ≤ 0xffff then 3 else 4)
  else none

/-- Expected UTF-8 rune byte width from a lead byte (`none` on `80..C1` and `F5..FF`). -/
def utf8RuneSzNat (b : UInt8) : Option Nat :=
  if b.toNat < 0x80 then some 1
  else if 0xC2 ≤ b.toNat && b.toNat ≤ 0xDF then some 2
  else if 0xE0 ≤ b.toNat && b.toNat ≤ 0xEF then some 3
  else if 0xF0 ≤ b.toNat && b.toNat ≤ 0xF4 then some 4
  else none

/-- Strict single-rune RFC 3629 decode step over a byte list. -/
def utf8StepList : List UInt8 → Utf8StepResult
  | [] => .more
  | b0 :: rest =>
      if b0.toNat < 0x80 then
        .ok (b0.toBitVec.setWidth 32) 1
      else if 0xC2 ≤ b0.toNat && b0.toNat ≤ 0xDF then
        match rest with
        | b1 :: _ =>
            if isUtf8Cont b1 then
              .ok (BitVec.ofNat 32 ((b0.toNat % 32) * 64 + b1.toNat % 64)) 2
            else .invalid
        | _ => .more
      else if 0xE0 ≤ b0.toNat && b0.toNat ≤ 0xEF then
        match rest with
        | b1 :: b2 :: _ =>
            if isUtf8Cont b1 && isUtf8Cont b2 &&
                !(decide (b0.toNat = 0xE0) && decide (b1.toNat < 0xA0)) &&
                !(decide (b0.toNat = 0xED) && decide (0xA0 ≤ b1.toNat)) then
              .ok (BitVec.ofNat 32
                ((b0.toNat % 16) * 4096 + (b1.toNat % 64) * 64 + b2.toNat % 64)) 3
            else .invalid
        | _ => .more
      else if 0xF0 ≤ b0.toNat && b0.toNat ≤ 0xF4 then
        match rest with
        | b1 :: b2 :: b3 :: _ =>
            if isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
                !(decide (b0.toNat = 0xF0) && decide (b1.toNat < 0x90)) &&
                !(decide (b0.toNat = 0xF4) && decide (0x90 ≤ b1.toNat)) then
              .ok (BitVec.ofNat 32
                ((b0.toNat % 8) * 262144 + (b1.toNat % 64) * 4096 +
                  (b2.toNat % 64) * 64 + b3.toNat % 64)) 4
            else .invalid
        | _ => .more
      else .invalid

/-- Single-rune step at byte offset `pos`. -/
def utf8StepPure (bs : List UInt8) (pos : Nat) : Utf8StepResult :=
  utf8StepList (bs.drop pos)

/-- Strict RFC 3629 full-buffer UTF-8 decoder into scalar `BitVec 32` runes. -/
def utf8DecodeList : List UInt8 → Option (List (BitVec 32))
  | [] => some []
  | b0 :: rest =>
      if b0.toNat < 0x80 then
        (utf8DecodeList rest).map (b0.toBitVec.setWidth 32 :: ·)
      else if 0xC2 ≤ b0.toNat && b0.toNat ≤ 0xDF then
        match rest with
        | b1 :: rest' =>
            if isUtf8Cont b1 then
              let cp := BitVec.ofNat 32 ((b0.toNat % 32) * 64 + b1.toNat % 64)
              (utf8DecodeList rest').map (cp :: ·)
            else none
        | _ => none
      else if 0xE0 ≤ b0.toNat && b0.toNat ≤ 0xEF then
        match rest with
        | b1 :: b2 :: rest' =>
            if isUtf8Cont b1 && isUtf8Cont b2 &&
                !(decide (b0.toNat = 0xE0) && decide (b1.toNat < 0xA0)) &&
                !(decide (b0.toNat = 0xED) && decide (0xA0 ≤ b1.toNat)) then
              let cp := BitVec.ofNat 32
                ((b0.toNat % 16) * 4096 + (b1.toNat % 64) * 64 + b2.toNat % 64)
              (utf8DecodeList rest').map (cp :: ·)
            else none
        | _ => none
      else if 0xF0 ≤ b0.toNat && b0.toNat ≤ 0xF4 then
        match rest with
        | b1 :: b2 :: b3 :: rest' =>
            if isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
                !(decide (b0.toNat = 0xF0) && decide (b1.toNat < 0x90)) &&
                !(decide (b0.toNat = 0xF4) && decide (0x90 ≤ b1.toNat)) then
              let cp := BitVec.ofNat 32
                ((b0.toNat % 8) * 262144 + (b1.toNat % 64) * 4096 +
                  (b2.toNat % 64) * 64 + b3.toNat % 64)
              (utf8DecodeList rest').map (cp :: ·)
            else none
        | _ => none
      else none

/-- Strict RFC 3629 full-buffer UTF-8 encoder (`none` if any code point is not a scalar). -/
def utf8EncodeList : List (BitVec 32) → Option (List UInt8)
  | [] => some []
  | r :: rs =>
      if isUnicodeScalar r.toNat then
        (utf8EncodeList rs).map (utf8EncodeScalar r.toNat ++ ·)
      else none

/-- Pure spec for `utf8_encoderune(dst, r)`. -/
def utf8EncodeRunePureSpec (dstLen : Nat) (r : BitVec 32) : HexDecodeResult :=
  if isUnicodeScalar r.toNat then
    let bs := utf8EncodeScalar r.toNat
    if dstLen < bs.length then .truncated else .ok bs
  else .invalid

/-- Pure spec for `utf8_encode_all(dst, src)`. -/
def utf8EncodeAllPureSpec (dstLen : Nat) (rs : List (BitVec 32)) : HexDecodeResult :=
  match utf8EncodeList rs with
  | none => .invalid
  | some out => if dstLen < out.length then .truncated else .ok out

/-- Pure spec for `utf8_decode_all(dst, src)`. -/
def utf8DecodeAllPureSpec (dstLen : Nat) (bs : List UInt8) : Utf8DecodeAllResult :=
  match utf8DecodeList bs with
  | none => .invalid
  | some rs => if dstLen < rs.length then .truncated else .ok rs

/-- Separation-logic assertion linking a Hare `[]rune` slice `s` to its `List (BitVec 32)` contents
in `Mem 64` at `qi32` alignment/stride (`4` bytes per rune), enforcing non-wraparound. -/
def sliceRunes (s : SliceVal) (rs : List (BitVec 32)) (m : _root_.Mem 64) : Prop :=
  s.Wf ∧
  s.len.toNat = rs.length ∧
  match s.data with
  | none => rs = [] ∧ m = ∅
  | some p => p.addr.toNat + 4 * rs.length ≤ 2 ^ 64 ∧ array (t := qi32) p.addr rs m

end

/-! ## 2. RFC 3629 Strict Canonicality, Inverse & Round-Trip Theorems (`<= std3`) -/

public section

/-- UTF-8 byte length of a valid scalar equals `(utf8EncodeScalar cp).length`. -/
theorem utf8ScalarLenNat_of_valid {cp : Nat} (h : isUnicodeScalar cp = true) :
    utf8ScalarLenNat cp = some (utf8EncodeScalar cp).length := by
  simp only [utf8ScalarLenNat, utf8EncodeScalar, h, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- `utf8ScalarLenNat cp = none` iff `cp` is invalid (`0xD800..0xDFFF` or `> 0x10FFFF`). -/
theorem utf8ScalarLenNat_eq_none_iff (cp : Nat) :
    utf8ScalarLenNat cp = none ↔ isUnicodeScalar cp = false := by
  cases h : isUnicodeScalar cp <;> simp [utf8ScalarLenNat, h]

private theorem utf8Cont_of_range {n : Nat} (hlo : 0x80 ≤ n) (hhi : n ≤ 0xBF) :
    isUtf8Cont (UInt8.ofNat n) = true := by
  rw [isUtf8Cont_iff]
  have hlt : n < 256 := by omega
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  exact ⟨hlo, hhi⟩

public theorem cp_lt_110000_of_isUnicodeScalar {cp : Nat} (h : isUnicodeScalar cp = true) :
    cp ≤ 0x10FFFF := by
  simp only [isUnicodeScalar, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

public theorem scalar_not_surrogate {cp : Nat} (h : isUnicodeScalar cp = true) :
    cp < 0xD800 ∨ 0xDFFF < cp := by
  simp only [isUnicodeScalar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h
  have := h.2
  omega

public theorem ui8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; simp only [UInt8.toNat] at h
  have : _ = _ := congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq h)
  simpa using this

private theorem ui8_ofNat_toNat {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem not_and_decide {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) :
    !(decide P && decide Q) = true := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq] at h ⊢

/-- Decoding the head of `utf8EncodeScalar cp ++ suf` recovers `(BitVec.ofNat 32 cp, width)`. -/
theorem utf8StepList_encodeScalar {cp : Nat} (h : isUnicodeScalar cp = true) (suf : List UInt8) :
    utf8StepList (utf8EncodeScalar cp ++ suf) =
      .ok (BitVec.ofNat 32 cp) (utf8EncodeScalar cp).length := by
  have hmax := cp_lt_110000_of_isUnicodeScalar h
  have hsur := scalar_not_surrogate h
  by_cases h1 : cp ≤ 0x7f
  · have hcp : cp < 256 := by omega
    simp only [utf8EncodeScalar, h1, ↓reduceIte, List.cons_append, List.nil_append, utf8StepList,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt hcp, show cp < 0x80 by omega, List.length_singleton]
    apply congrArg (fun x => Utf8StepResult.ok x 1)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, ui8_ofNat_toNat hcp, BitVec.toNat_ofNat]
  · by_cases h2 : cp ≤ 0x7ff
    · have hc0_lt : 0xC0 + cp / 64 < 256 := by omega
      have hc1_lt : 0x80 + cp % 64 < 256 := by omega
      have hb0_lo : 0xC2 ≤ (UInt8.ofNat (0xC0 + cp / 64)).toNat := by
        rw [ui8_ofNat_toNat hc0_lt]; omega
      have hb0_hi : (UInt8.ofNat (0xC0 + cp / 64)).toNat ≤ 0xDF := by
        rw [ui8_ofNat_toNat hc0_lt]; omega
      have hb0_nlt80 : ¬ (UInt8.ofNat (0xC0 + cp / 64)).toNat < 0x80 := by
        rw [ui8_ofNat_toNat hc0_lt]; omega
      have hcont1 : isUtf8Cont (UInt8.ofNat (0x80 + cp % 64)) = true :=
        utf8Cont_of_range (by omega) (by omega)
      have hYes2 : (decide (0xC2 ≤ (UInt8.ofNat (0xC0 + cp / 64)).toNat) &&
          decide ((UInt8.ofNat (0xC0 + cp / 64)).toNat ≤ 0xDF)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hb0_lo, hb0_hi⟩
      simp only [utf8EncodeScalar, h1, h2, ↓reduceIte, List.cons_append, List.nil_append,
        utf8StepList, hb0_nlt80, hYes2, hcont1, List.length_cons, List.length_nil]
      apply congrArg (fun x => Utf8StepResult.ok x 2)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, ui8_ofNat_toNat hc0_lt, ui8_ofNat_toNat hc1_lt]
      have hEq : ((0xC0 + cp / 64) % 32) * 64 + (0x80 + cp % 64) % 64 = cp := by omega
      rw [hEq, Nat.mod_eq_of_lt (by omega)]
    · by_cases h3 : cp ≤ 0xffff
      · have hc0_lt : 0xE0 + cp / 4096 < 256 := by omega
        have hc1_lt : 0x80 + (cp / 64) % 64 < 256 := by omega
        have hc2_lt : 0x80 + cp % 64 < 256 := by omega
        have hb0_lo : 0xE0 ≤ (UInt8.ofNat (0xE0 + cp / 4096)).toNat := by
          rw [ui8_ofNat_toNat hc0_lt]; omega
        have hb0_hi : (UInt8.ofNat (0xE0 + cp / 4096)).toNat ≤ 0xEF := by
          rw [ui8_ofNat_toNat hc0_lt]; omega
        have hb0_nlt80 : ¬ (UInt8.ofNat (0xE0 + cp / 4096)).toNat < 0x80 := by
          rw [ui8_ofNat_toNat hc0_lt]; omega
        have hcont1 : isUtf8Cont (UInt8.ofNat (0x80 + (cp / 64) % 64)) = true :=
          utf8Cont_of_range (by omega) (by omega)
        have hcont2 : isUtf8Cont (UInt8.ofNat (0x80 + cp % 64)) = true :=
          utf8Cont_of_range (by omega) (by omega)
        have hNo2 : (decide (0xC2 ≤ (UInt8.ofNat (0xE0 + cp / 4096)).toNat) &&
            decide ((UInt8.ofNat (0xE0 + cp / 4096)).toNat ≤ 0xDF)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have hYes3 : (decide (0xE0 ≤ (UInt8.ofNat (0xE0 + cp / 4096)).toNat) &&
            decide ((UInt8.ofNat (0xE0 + cp / 4096)).toNat ≤ 0xEF)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hb0_lo, hb0_hi⟩
        simp only [utf8EncodeScalar, h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append,
          utf8StepList, hb0_nlt80, hNo2, Bool.false_eq_true, hYes3, hcont1, hcont2,
          Bool.and_self, List.length_cons, List.length_nil]
        split
        · apply congrArg (fun x => Utf8StepResult.ok x 3)
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat, ui8_ofNat_toNat hc0_lt, ui8_ofNat_toNat hc1_lt,
            ui8_ofNat_toNat hc2_lt]
          have hEq : ((0xE0 + cp / 4096) % 16) * 4096 +
              ((0x80 + (cp / 64) % 64) % 64) * 64 + (0x80 + cp % 64) % 64 = cp := by omega
          rw [hEq, Nat.mod_eq_of_lt (by omega)]
        · rename_i hcond
          exfalso
          simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
            Bool.and_eq_false_iff, decide_eq_false_iff_not] at hcond
          rw [ui8_ofNat_toNat hc0_lt, ui8_ofNat_toNat hc1_lt] at hcond
          omega
      · have hc0_lt : 0xF0 + cp / 262144 < 256 := by omega
        have hc1_lt : 0x80 + (cp / 4096) % 64 < 256 := by omega
        have hc2_lt : 0x80 + (cp / 64) % 64 < 256 := by omega
        have hc3_lt : 0x80 + cp % 64 < 256 := by omega
        have hb0_lo : 0xF0 ≤ (UInt8.ofNat (0xF0 + cp / 262144)).toNat := by
          rw [ui8_ofNat_toNat hc0_lt]; omega
        have hb0_hi : (UInt8.ofNat (0xF0 + cp / 262144)).toNat ≤ 0xF4 := by
          rw [ui8_ofNat_toNat hc0_lt]; omega
        have hb0_nlt80 : ¬ (UInt8.ofNat (0xF0 + cp / 262144)).toNat < 0x80 := by
          rw [ui8_ofNat_toNat hc0_lt]; omega
        have hcont1 : isUtf8Cont (UInt8.ofNat (0x80 + (cp / 4096) % 64)) = true :=
          utf8Cont_of_range (by omega) (by omega)
        have hcont2 : isUtf8Cont (UInt8.ofNat (0x80 + (cp / 64) % 64)) = true :=
          utf8Cont_of_range (by omega) (by omega)
        have hcont3 : isUtf8Cont (UInt8.ofNat (0x80 + cp % 64)) = true :=
          utf8Cont_of_range (by omega) (by omega)
        have hNo2 : (decide (0xC2 ≤ (UInt8.ofNat (0xF0 + cp / 262144)).toNat) &&
            decide ((UInt8.ofNat (0xF0 + cp / 262144)).toNat ≤ 0xDF)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have hNo3 : (decide (0xE0 ≤ (UInt8.ofNat (0xF0 + cp / 262144)).toNat) &&
            decide ((UInt8.ofNat (0xF0 + cp / 262144)).toNat ≤ 0xEF)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have hYes4 : (decide (0xF0 ≤ (UInt8.ofNat (0xF0 + cp / 262144)).toNat) &&
            decide ((UInt8.ofNat (0xF0 + cp / 262144)).toNat ≤ 0xF4)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hb0_lo, hb0_hi⟩
        simp only [utf8EncodeScalar, h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append,
          utf8StepList, hb0_nlt80, hNo2, hNo3, Bool.false_eq_true, hYes4, hcont1, hcont2,
          hcont3, Bool.and_self, List.length_cons, List.length_nil]
        split
        · apply congrArg (fun x => Utf8StepResult.ok x 4)
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat, ui8_ofNat_toNat hc0_lt, ui8_ofNat_toNat hc1_lt,
            ui8_ofNat_toNat hc2_lt, ui8_ofNat_toNat hc3_lt]
          have hEq : ((0xF0 + cp / 262144) % 8) * 262144 +
              ((0x80 + (cp / 4096) % 64) % 64) * 4096 +
              ((0x80 + (cp / 64) % 64) % 64) * 64 + (0x80 + cp % 64) % 64 = cp := by omega
          rw [hEq, Nat.mod_eq_of_lt (by omega)]
        · rename_i hcond
          exfalso
          simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
            Bool.and_eq_false_iff, decide_eq_false_iff_not] at hcond
          rw [ui8_ofNat_toNat hc0_lt, ui8_ofNat_toNat hc1_lt] at hcond
          omega

/-- Canonicality & shortest-form guarantee of a successful `utf8StepList` decode step. -/
theorem utf8StepList_ok_spec {bs : List UInt8} {cp : BitVec 32} {sz : Nat}
    (h : utf8StepList bs = .ok cp sz) :
    0 < sz ∧ sz ≤ bs.length ∧ isUnicodeScalar cp.toNat = true ∧
      utf8EncodeScalar cp.toNat = bs.take sz := by
  rcases bs with _ | ⟨b0, rest⟩
  · cases h
  dsimp only [utf8StepList] at h
  by_cases h1 : b0.toNat < 0x80
  · simp only [h1, ↓reduceIte, Utf8StepResult.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hlt : b0.toNat < 0x80 := h1
    have hcp : (b0.toBitVec.setWidth 32).toNat = b0.toNat := by
      rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega)]
    have hscal : isUnicodeScalar (b0.toBitVec.setWidth 32).toNat = true := by
      rw [hcp]; simp only [isUnicodeScalar, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    refine ⟨by omega, by simp, hscal, ?_⟩
    simp only [utf8EncodeScalar, hcp, show b0.toNat ≤ 0x7f by omega, ↓reduceIte,
      List.take_succ_cons, List.take_zero, UInt8.ofNat_toNat]
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF
    · have h2b : (decide (0xC2 ≤ b0.toNat) && decide (b0.toNat ≤ 0xDF)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2
      simp only [h2b, ↓reduceIte] at h
      rcases rest with _ | ⟨b1, rest'⟩
      · cases h
      dsimp only at h
      by_cases hc1 : isUtf8Cont b1 = true
      · simp only [hc1, ↓reduceIte] at h
        simp only [Utf8StepResult.ok.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hb1 := (isUtf8Cont_iff b1).mp hc1
        let cpN := (b0.toNat % 32) * 64 + b1.toNat % 64
        have hRange : 0x80 ≤ cpN ∧ cpN ≤ 0x7FF := by dsimp [cpN]; omega
        have hbv : (BitVec.ofNat 32 cpN).toNat = cpN := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hscal : isUnicodeScalar cpN = true := by
          simp only [isUnicodeScalar, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        refine ⟨by omega, by simp, by rw [hbv]; exact hscal, ?_⟩
        rw [hbv]
        simp only [utf8EncodeScalar, show ¬ (cpN ≤ 0x7f) by omega,
          show cpN ≤ 0x7ff by omega, ↓reduceIte, List.take_succ_cons, List.take_zero]
        have e0 : UInt8.ofNat (0xC0 + cpN / 64) = b0 := by
          apply ui8_eq_of_toNat_eq; rw [ui8_ofNat_toNat (by omega)]; dsimp [cpN]; omega
        have e1 : UInt8.ofNat (0x80 + cpN % 64) = b1 := by
          apply ui8_eq_of_toNat_eq; rw [ui8_ofNat_toNat (by omega)]; dsimp [cpN]; omega
        rw [e0, e1]
      · simp [hc1] at h
    · have h2f : (decide (0xC2 ≤ b0.toNat) && decide (b0.toNat ≤ 0xDF)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF
      · have h3b : (decide (0xE0 ≤ b0.toNat) && decide (b0.toNat ≤ 0xEF)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h3
        simp only [h3b, ↓reduceIte] at h
        rcases rest with _ | ⟨b1, _ | ⟨b2, rest'⟩⟩
        · cases h
        · cases h
        dsimp only at h
        split at h
        · rename_i hcond
          simp only [Utf8StepResult.ok.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not, isUtf8Cont_iff] at hcond
          rcases hcond with ⟨⟨⟨hb1, hb2⟩, hOver⟩, hSur⟩
          let cpN := (b0.toNat % 16) * 4096 + (b1.toNat % 64) * 64 + b2.toNat % 64
          have hRange : 0x800 ≤ cpN ∧ cpN ≤ 0xFFFF := by dsimp [cpN]; omega
          have hNoSur : cpN < 0xD800 ∨ 0xDFFF < cpN := by dsimp [cpN]; omega
          have hbv : (BitVec.ofNat 32 cpN).toNat = cpN := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hscal : isUnicodeScalar cpN = true := by
            simp only [isUnicodeScalar, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          refine ⟨by omega, by simp, by rw [hbv]; exact hscal, ?_⟩
          rw [hbv]
          simp only [utf8EncodeScalar, show ¬ (cpN ≤ 0x7f) by omega,
            show ¬ (cpN ≤ 0x7ff) by omega, show cpN ≤ 0xffff by omega,
            ↓reduceIte, List.take_succ_cons, List.take_zero]
          have e0 : UInt8.ofNat (0xE0 + cpN / 4096) = b0 := by
            apply ui8_eq_of_toNat_eq; rw [ui8_ofNat_toNat (by omega)]; dsimp [cpN]; omega
          have e1 : UInt8.ofNat (0x80 + (cpN / 64) % 64) = b1 := by
            apply ui8_eq_of_toNat_eq; rw [ui8_ofNat_toNat (by omega)]; dsimp [cpN]; omega
          have e2 : UInt8.ofNat (0x80 + cpN % 64) = b2 := by
            apply ui8_eq_of_toNat_eq; rw [ui8_ofNat_toNat (by omega)]; dsimp [cpN]; omega
          rw [e0, e1, e2]
        · cases h
      · have h3f : (decide (0xE0 ≤ b0.toNat) && decide (b0.toNat ≤ 0xEF)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [h3f, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
        · have h4b : (decide (0xF0 ≤ b0.toNat) && decide (b0.toNat ≤ 0xF4)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h4
          simp only [h4b, ↓reduceIte] at h
          rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest'⟩⟩⟩
          · cases h
          · cases h
          · cases h
          dsimp only at h
          split at h
          · rename_i hcond
            simp only [Utf8StepResult.ok.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not, isUtf8Cont_iff] at hcond
            rcases hcond with ⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hOver⟩, hMax⟩
            let cpN := (b0.toNat % 8) * 262144 + (b1.toNat % 64) * 4096 +
              (b2.toNat % 64) * 64 + b3.toNat % 64
            have hRange : 0x10000 ≤ cpN ∧ cpN ≤ 0x10FFFF := by dsimp [cpN]; omega
            have hbv : (BitVec.ofNat 32 cpN).toNat = cpN := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hscal : isUnicodeScalar cpN = true := by
              simp only [isUnicodeScalar, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            refine ⟨by omega, by simp, by rw [hbv]; exact hscal, ?_⟩
            rw [hbv]
            simp only [utf8EncodeScalar, show ¬ (cpN ≤ 0x7f) by omega,
              show ¬ (cpN ≤ 0x7ff) by omega, show ¬ (cpN ≤ 0xffff) by omega,
              ↓reduceIte, List.take_succ_cons, List.take_zero]
            have e0 : UInt8.ofNat (0xF0 + cpN / 262144) = b0 := by
              apply ui8_eq_of_toNat_eq; rw [ui8_ofNat_toNat (by omega)]; dsimp [cpN]; omega
            have e1 : UInt8.ofNat (0x80 + (cpN / 4096) % 64) = b1 := by
              apply ui8_eq_of_toNat_eq; rw [ui8_ofNat_toNat (by omega)]; dsimp [cpN]; omega
            have e2 : UInt8.ofNat (0x80 + (cpN / 64) % 64) = b2 := by
              apply ui8_eq_of_toNat_eq; rw [ui8_ofNat_toNat (by omega)]; dsimp [cpN]; omega
            have e3 : UInt8.ofNat (0x80 + cpN % 64) = b3 := by
              apply ui8_eq_of_toNat_eq; rw [ui8_ofNat_toNat (by omega)]; dsimp [cpN]; omega
            rw [e0, e1, e2, e3]
          · cases h
        · have h4f : (decide (0xF0 ≤ b0.toNat) && decide (b0.toNat ≤ 0xF4)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [h4f, Bool.false_eq_true, ↓reduceIte] at h
          cases h

/-- Relating a single decode step to `utf8DecodeList` cleanly (`bs ≠ []`). -/
theorem utf8DecodeList_eq_step {bs : List UInt8} (hne : bs ≠ []) :
    utf8DecodeList bs =
      match utf8StepList bs with
      | .ok cp sz => (utf8DecodeList (bs.drop sz)).map (cp :: ·)
      | .more | .invalid => none := by
  rcases bs with _ | ⟨b0, rest⟩
  · exact absurd rfl hne
  conv => lhs; rw [utf8DecodeList.eq_def]
  conv => rhs; rw [utf8StepList.eq_def]
  by_cases h1 : b0.toNat < 0x80
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (0xC2 ≤ b0.toNat && b0.toNat ≤ 0xDF) = true
    · simp only [h2, ↓reduceIte]
      rcases rest with _ | ⟨b1, rest'⟩
      · rfl
      · dsimp only; split <;> simp
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (0xE0 ≤ b0.toNat && b0.toNat ≤ 0xEF) = true
      · simp only [h3, ↓reduceIte]
        rcases rest with _ | ⟨b1, _ | ⟨b2, rest'⟩⟩
        · rfl
        · rfl
        · dsimp only; split <;> simp
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (0xF0 ≤ b0.toNat && b0.toNat ≤ 0xF4) = true
        · simp only [h4, ↓reduceIte]
          rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest'⟩⟩⟩
          · rfl
          · rfl
          · rfl
          · dsimp only; split <;> simp
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]

private theorem utf8_cond3_eq (b0 b1 b2 : UInt8) :
    (isUtf8Cont b1 && isUtf8Cont b2 &&
      !(decide (b0.toNat = 0xE0) && decide (b1.toNat < 0xA0)) &&
      !(decide (b0.toNat = 0xED) && decide (0xA0 ≤ b1.toNat))) =
    (isUtf8Cont b1 && isUtf8Cont b2 &&
      !decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) &&
      !decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat)) := by
  by_cases h0 : b0.toNat = 0xE0 <;> by_cases h1 : b1.toNat < 0xA0 <;>
    by_cases h2 : b0.toNat = 0xED <;> by_cases h3 : 0xA0 ≤ b1.toNat <;>
    simp [h0, h1, h2, h3]

private theorem utf8_cond4_eq (b0 b1 b2 b3 : UInt8) :
    (isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
      !(decide (b0.toNat = 0xF0) && decide (b1.toNat < 0x90)) &&
      !(decide (b0.toNat = 0xF4) && decide (0x90 ≤ b1.toNat))) =
    (isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
      !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
      !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat)) := by
  by_cases h0 : b0.toNat = 0xF0 <;> by_cases h1 : b1.toNat < 0x90 <;>
    by_cases h2 : b0.toNat = 0xF4 <;> by_cases h3 : 0x90 ≤ b1.toNat <;>
    simp [h0, h1, h2, h3]

/-- `utf8DecodeList bs` succeeds iff `Bare.utf8ValidList bs = true`. -/
theorem utf8DecodeList_isSome_iff_validList (bs : List UInt8) :
    (utf8DecodeList bs).isSome ↔ utf8ValidList bs = true := by
  suffices h : ∀ n (xs : List UInt8), xs.length ≤ n →
      ((utf8DecodeList xs).isSome ↔ utf8ValidList xs = true) by
    exact h bs.length bs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro xs hlen
      rcases xs with _ | _
      · simp [utf8DecodeList, utf8ValidList]
      · simp at hlen
  | succ n ih =>
      intro xs hlen
      rcases xs with _ | ⟨b0, rest⟩
      · simp [utf8DecodeList, utf8ValidList]
      · conv => lhs; rw [utf8DecodeList.eq_def]
        conv => rhs; rw [utf8ValidList.eq_def]
        by_cases h1 : b0.toNat < 0x80
        · simp only [h1, ↓reduceIte, Option.isSome_map]
          exact ih rest (by simp at hlen; omega)
        · simp only [h1, ↓reduceIte]
          by_cases h2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF
          · have h2b : (decide (0xC2 ≤ b0.toNat) && decide (b0.toNat ≤ 0xDF)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2
            conv => lhs; simp only [h2b, ↓reduceIte]
            conv => rhs; simp only [h2, ↓reduceIte]
            rcases rest with _ | ⟨b1, rest'⟩
            · simp
            · dsimp only
              cases hc1 : isUtf8Cont b1
              · simp
              · simp only [↓reduceIte, Option.isSome_map, Bool.true_and]
                exact ih rest' (by simp at hlen; omega)
          · have h2f : (decide (0xC2 ≤ b0.toNat) && decide (b0.toNat ≤ 0xDF)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            conv => lhs; simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            conv => rhs; simp only [h2, ↓reduceIte]
            by_cases h3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF
            · have h3b : (decide (0xE0 ≤ b0.toNat) && decide (b0.toNat ≤ 0xEF)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h3
              conv => lhs; simp only [h3b, ↓reduceIte]
              conv => rhs; simp only [h3, ↓reduceIte]
              rcases rest with _ | ⟨b1, _ | ⟨b2, rest'⟩⟩
              · simp
              · simp
              · dsimp only
                rw [utf8_cond3_eq b0 b1 b2]
                cases hb : isUtf8Cont b1 && isUtf8Cont b2 &&
                    !decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) &&
                    !decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat)
                · simp
                · simp only [↓reduceIte, Option.isSome_map, Bool.true_and]
                  exact ih rest' (by simp at hlen; omega)
            · have h3f : (decide (0xE0 ≤ b0.toNat) && decide (b0.toNat ≤ 0xEF)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              conv => lhs; simp only [h3f, Bool.false_eq_true, ↓reduceIte]
              conv => rhs; simp only [h3, ↓reduceIte]
              by_cases h4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
              · have h4b : (decide (0xF0 ≤ b0.toNat) && decide (b0.toNat ≤ 0xF4)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h4
                conv => lhs; simp only [h4b, ↓reduceIte]
                conv => rhs; simp only [h4, ↓reduceIte]
                rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest'⟩⟩⟩
                · simp
                · simp
                · simp
                · dsimp only
                  rw [utf8_cond4_eq b0 b1 b2 b3]
                  cases hb : isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
                      !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
                      !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat)
                  · simp
                  · simp only [↓reduceIte, Option.isSome_map, Bool.true_and]
                    exact ih rest' (by simp at hlen; omega)
              · have h4f : (decide (0xF0 ≤ b0.toNat) && decide (b0.toNat ≤ 0xF4)) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                simp [h4f, h4]

/-- Exact parity between `utf8DecodeList` success and Lean's `ByteArray.IsValidUTF8`. -/
theorem utf8DecodeList_isSome_iff_isValidUTF8 (bs : List UInt8) :
    (utf8DecodeList bs).isSome ↔ (ByteArray.mk bs.toArray).IsValidUTF8 := by
  rw [utf8DecodeList_isSome_iff_validList]
  simpa [utf8ValidBytes] using utf8ValidBytes_iff_isValidUTF8 (ByteArray.mk bs.toArray)

/-- Exact parity between `utf8DecodeList` success and `Bare.Utf8ValidList`. -/
theorem utf8DecodeList_isSome_iff_Utf8ValidList (bs : List UInt8) :
    (utf8DecodeList bs).isSome ↔ Utf8ValidList bs :=
  (utf8DecodeList_isSome_iff_validList bs).trans (utf8ValidList_iff_Utf8ValidList bs)

/-- Every decoded byte list re-encodes identically back to the original UTF-8 byte sequence. -/
theorem utf8EncodeList_decodeList {bs : List UInt8} {rs : List (BitVec 32)}
    (h : utf8DecodeList bs = some rs) : utf8EncodeList rs = some bs := by
  suffices gen : ∀ n (xs : List UInt8) rs, xs.length ≤ n →
      utf8DecodeList xs = some rs → utf8EncodeList rs = some xs by
    exact gen bs.length bs rs (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
      intro xs rs hlen hd
      rcases xs with _ | _
      · simp [utf8DecodeList] at hd; subst hd; rfl
      · simp at hlen
  | succ n ih =>
      intro xs rs hlen hd
      rcases xs with _ | ⟨b0, rest⟩
      · simp [utf8DecodeList] at hd; subst hd; rfl
      · have hne : (b0 :: rest) ≠ [] := List.cons_ne_nil _ _
        rw [utf8DecodeList_eq_step hne] at hd
        cases hstep : utf8StepList (b0 :: rest) with
        | more => rw [hstep] at hd; cases hd
        | invalid => rw [hstep] at hd; cases hd
        | ok cp sz =>
            rw [hstep] at hd
            simp only [Option.map_eq_some_iff] at hd
            rcases hd with ⟨rs', hrs', rfl⟩
            have hspec := utf8StepList_ok_spec hstep
            have hszPos : 0 < sz := hspec.1
            have hdropLen : ((b0 :: rest).drop sz).length ≤ n := by
              rw [List.length_drop]; omega
            have ihRes := ih ((b0 :: rest).drop sz) rs' hdropLen hrs'
            simp only [utf8EncodeList, hspec.2.2.1, ↓reduceIte, ihRes, Option.map_some,
              Option.some.injEq, hspec.2.2.2]
            exact List.take_append_drop sz (b0 :: rest)

/-- Every valid Unicode scalar list encodes and decodes back to the exact same scalar list. -/
theorem utf8DecodeList_encodeList {rs : List (BitVec 32)} {bs : List UInt8}
    (h : utf8EncodeList rs = some bs) : utf8DecodeList bs = some rs := by
  induction rs generalizing bs with
  | nil => simp [utf8EncodeList] at h; subst h; rfl
  | cons r rs ih =>
      simp only [utf8EncodeList] at h
      split at h
      · rename_i hscal
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨bs', hbs', rfl⟩
        have hstep := utf8StepList_encodeScalar hscal bs'
        have hne : utf8EncodeScalar r.toNat ++ bs' ≠ [] := by
          simp only [utf8EncodeScalar]
          split
          · simp
          · split
            · simp
            · split <;> simp
        rw [utf8DecodeList_eq_step hne, hstep]
        dsimp only
        have hdrop : (utf8EncodeScalar r.toNat ++ bs').drop (utf8EncodeScalar r.toNat).length =
            bs' := by simp
        have hcp : BitVec.ofNat 32 r.toNat = r := by simp
        rw [hdrop, ih hbs', hcp]; rfl
      · cases h

private theorem utf8EncodeList_all_scalar {rs : List (BitVec 32)} {bs : List UInt8}
    (h : utf8EncodeList rs = some bs) : ∀ r ∈ rs, isUnicodeScalar r.toNat = true := by
  induction rs generalizing bs with
  | nil => intro r hr; cases hr
  | cons x xs ih =>
      simp only [utf8EncodeList] at h
      split at h
      · rename_i hx
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨bs', hbs', _⟩
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr'
        · exact hx
        · exact ih hbs' r hr'
      · cases h

/-- Strict canonicality: overlong encodings, UTF-16 surrogates, and `> 0x10FFFF` are rejected
by `utf8DecodeList`, and every decoded rune is a canonical scalar `≤ 0x10FFFF` excluding
`0xD800..0xDFFF`. -/
theorem utf8DecodeList_canonical {bs : List UInt8} {rs : List (BitVec 32)}
    (h : utf8DecodeList bs = some rs) :
    ∀ r ∈ rs, isUnicodeScalar r.toNat = true :=
  utf8EncodeList_all_scalar (utf8EncodeList_decodeList h)

/-- Overlong lead bytes (`0xC0..0xC1`), stray continuations (`0x80..0xBF`), and `≥ 0xF5` are
immediately rejected by `utf8DecodeList`. -/
theorem utf8DecodeList_rejects_bad_lead (b0 : UInt8) (rest : List UInt8)
    (hbad : (0x80 ≤ b0.toNat ∧ b0.toNat ≤ 0xC1) ∨ 0xF5 ≤ b0.toNat) :
    utf8DecodeList (b0 :: rest) = none := by
  rw [utf8DecodeList.eq_def]
  have hn1 : ¬ b0.toNat < 0x80 := by omega
  have hn2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) := by omega
  have hn3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) := by omega
  have hn4 : ¬ (0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) := by omega
  simp [hn1, hn2, hn3, hn4]

/-- Encoding preserves canonicality uniquely: equal encoded UTF-8 implies equal scalar lists. -/
theorem utf8EncodeList_inj {rs₁ rs₂ : List (BitVec 32)} {bs : List UInt8}
    (h1 : utf8EncodeList rs₁ = some bs) (h2 : utf8EncodeList rs₂ = some bs) : rs₁ = rs₂ := by
  have d1 := utf8DecodeList_encodeList h1
  have d2 := utf8DecodeList_encodeList h2
  rw [d1] at d2
  exact Option.some.inj d2

end

/-! ## 3. Shared Slice-Rune & Byte Load/Store WP Infrastructure -/

public theorem u_sep_swap2 {key value : Type} [BEq key] [EquivBEq key] [Hashable key]
    [LawfulHashable key] [LawfulBEq key]
    (P Q R : Std.ExtHashMap key value → Prop) : (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm P Q, Std.ExtHashMap.sep_assoc]

private theorem sliceRunes_sep_elim {s : SliceVal} {rs : List (BitVec 32)}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} (hm : (sliceRunes s rs ⋆ R) m) :
    s.Wf ∧ s.len.toNat = rs.length ∧
      match s.data with
      | none => rs = [] ∧ R m
      | some p => p.addr.toNat + 4 * rs.length ≤ 2 ^ 64 ∧ (array (t := qi32) p.addr rs ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdisj, ⟨hwf, hlen, hdata⟩, hR⟩ := LeanQbe.T.sep_iff.mp hm
  refine ⟨hwf, hlen, ?_⟩
  cases hd : s.data with
  | none =>
      rw [hd] at hdata
      rcases hdata with ⟨rfl, rfl⟩
      have hemp : (emp ⋆ R) m :=
        LeanQbe.T.sep_iff.mpr ⟨∅, m2, hu, hdisj, (LeanQbe.T.emp_iff).mpr rfl, hR⟩
      rw [Std.ExtHashMap.emp_sep] at hemp
      exact ⟨rfl, hemp⟩
  | some p =>
      rw [hd] at hdata
      exact ⟨hdata.1, LeanQbe.T.sep_iff.mpr ⟨m1, m2, hu, hdisj, hdata.2, hR⟩⟩

public theorem sliceRunes_props_of_sep {s : SliceVal} {rs : List (BitVec 32)}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} (hm : (sliceRunes s rs ⋆ R) m) :
    s.Wf ∧ s.len.toNat = rs.length ∧ 4 * rs.length < 2 ^ 64 := by
  have h := sliceRunes_sep_elim hm
  refine ⟨h.1, h.2.1, ?_⟩
  cases hd : s.data with
  | none =>
      have hnone := h.2.2
      rw [hd] at hnone
      rw [hnone.1]; decide
  | some p =>
      have hsome := h.2.2
      rw [hd] at hsome
      have hp : 1 ≤ p.addr.toNat := by
        by_cases h0 : p.addr.toNat = 0
        · exfalso
          apply p.ne_zero
          exact BitVec.eq_of_toNat_eq h0
        · omega
      omega

private theorem loadHare_sliceRunes {s : SliceVal} {rs : List (BitVec 32)} {i : Nat}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} (hi : i < rs.length)
    (hm : (sliceRunes s rs ⋆ R) m) :
    ∃ p : NonNullPtr,
      s.data = some p ∧
      loadHare m .rune (p.addr + BitVec.ofNat 64 (i * HareTy.rune.stride)) = some rs[i] := by
  have h := sliceRunes_sep_elim hm
  cases hd : s.data with
  | none =>
      rw [hd] at h
      have hnil := h.2.2.1
      rw [hnil] at hi
      cases hi
  | some p =>
      rw [hd] at h
      refine ⟨p, rfl, ?_⟩
      change loadVal m qi32 (p.addr + BitVec.ofNat 64 (i * 4)) = some rs[i]
      rw [Nat.mul_comm i 4]
      exact LeanQbe.T.loadVal_array (t := qi32) (by decide) hi h.2.2.2

private theorem store_sliceRunes {s : SliceVal} {rs : List (BitVec 32)} {i : Nat}
    (v : BitVec 32) {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} (hi : i < rs.length)
    (hm : (sliceRunes s rs ⋆ R) m) :
    ∃ p : NonNullPtr,
      s.data = some p ∧
      storeOkHare m .rune (p.addr + BitVec.ofNat 64 (i * HareTy.rune.stride)) v ∧
      (sliceRunes s (rs.set i v) ⋆ R)
        (storeMemHare m .rune (p.addr + BitVec.ofNat 64 (i * HareTy.rune.stride)) v) := by
  have h := sliceRunes_sep_elim hm
  cases hd : s.data with
  | none =>
      rw [hd] at h
      have hnil := h.2.2.1
      rw [hnil] at hi
      cases hi
  | some p =>
      rw [hd] at h
      have hst := LeanQbe.T.store_array (t := qi32) v (by decide) hi h.2.2.2
      refine ⟨p, rfl, ?_, ?_⟩
      · change storeOk m qi32 (p.addr + BitVec.ofNat 64 (i * 4))
        rw [Nat.mul_comm i 4]
        exact hst.1
      · change (sliceRunes s (rs.set i v) ⋆ R)
          (storeMem m qi32 (p.addr + BitVec.ofNat 64 (i * 4)) v)
        obtain ⟨m1, m2, hu, hdisj, hm1, hm2⟩ := LeanQbe.T.sep_iff.mp hst.2
        have hu' : m1.union m2 = storeMem m qi32 (p.addr + BitVec.ofNat 64 (i * 4)) v := by
          rw [Nat.mul_comm i 4]; exact hu
        refine LeanQbe.T.sep_iff.mpr ⟨m1, m2, hu', hdisj, ⟨h.1, ?_, ?_⟩, hm2⟩
        · rw [List.length_set]; exact h.2.1
        · rw [hd]; exact ⟨by rw [List.length_set]; exact h.2.2.1, hm1⟩

public theorem u_wp_let {retTy t₁ t₂ : HareTy} {ρ : _} {Q : Post t₂} {Qret : Post retTy}
    {A : AbortPost} {e₁ : Expr Val Label FnSpec retTy t₁}
    {e₂ : Val t₁ → Expr Val Label FnSpec retTy t₂} {m : _root_.Mem 64}
    (h : Expr.Wp ρ (fun v m' => Expr.Wp ρ Q Qret A (e₂ v) m') Qret A e₁ m) :
    Expr.Wp ρ Q Qret A (Expr.let_ e₁ e₂) m := h

public theorem u_wp_if {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} {c : Expr Val Label FnSpec retTy .bool}
    {tBr fBr : Expr Val Label FnSpec retTy t} {m : _root_.Mem 64}
    (h : Expr.Wp ρ (fun (b : Val .bool) m' =>
      (b = true → Expr.Wp ρ Q Qret A tBr m') ∧
      (b = false → Expr.Wp ρ Q Qret A fBr m')) Qret A c m) :
    Expr.Wp ρ Q Qret A (Expr.if_ c tBr fBr) m := h

public theorem u_wp_const {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} (v : Val t) (m : _root_.Mem 64) (h : Q v m) :
    Expr.Wp ρ Q Qret A (.const v) m := h

public theorem u_wp_cmpSize {retTy : HareTy} {ρ : _} (op : HareCmp) (a b : BitVec 64)
    (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (op.evalBits false a b) m) :
    Expr.Wp ρ Q Qret A
      (Builders.cmp op (.var (V := Val) (t := .size) a) (.const (t := .size) b)) m := h

private theorem wp_cmpSize_vars {retTy : HareTy} {ρ : _} (op : HareCmp) (a b : BitVec 64)
    (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (op.evalBits false a b) m) :
    Expr.Wp ρ Q Qret A
      (Builders.cmp op (.var (V := Val) (t := .size) a) (.var (V := Val) (t := .size) b)) m := h

public theorem wp_cmpU8 {retTy : HareTy} {ρ : _} (op : HareCmp) (a b : BitVec 8)
    (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (op.evalBits false a b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp op (.var (V := Val) a) (.const (t := .u8) b)) m := h

public theorem wp_cmpU32 {retTy : HareTy} {ρ : _} (op : HareCmp) (a b : BitVec 32)
    (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (op.evalBits false a b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp op (.var (V := Val) a) (.const (t := .u32) b)) m := h

public theorem u_wp_sliceLen {retTy : HareTy} (elem : HareTy) {ρ : _} (s : SliceVal)
    (m : _root_.Mem 64) {Q : Post .size} {Qret : Post retTy} {A : AbortPost} (h : Q s.len m) :
    Expr.Wp ρ Q Qret A (Expr.sliceLen (.var (V := Val) (t := .slice elem) s)) m := h

public theorem wp_sliceIndexByte {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (hi : i.toNat < bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (h : Q (bs[i.toNat]'hi).toBitVec m) :
    Expr.Wp ρ Q Qret A (Expr.sliceIndex (t := .u8) (.var (V := Val) s) (.var i)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : i.toNat < s.len.toNat := by rw [hProps.2.1]; exact hi
  obtain ⟨p, hp, hld⟩ := loadHare_sliceBytes hi hm
  dsimp only [Expr.Wp]
  simp only [hsLen, ↓reduceIte]
  exact ⟨p, (bs[i.toNat]'hi).toBitVec, hp, hld, h⟩

public theorem wp_sliceStoreByte {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (v : BitVec 8) (hi : i.toNat < bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (h : ∀ m', (sliceBytes s (bs.set i.toNat (UInt8.ofBitVec v)) ⋆ R) m' → Q () m') :
    Expr.Wp ρ Q Qret A (Expr.sliceStore (t := .u8) (.var (V := Val) s) (.var i) (.var v)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : i.toNat < s.len.toNat := by rw [hProps.2.1]; exact hi
  obtain ⟨p, hp, hok, hm'⟩ := store_sliceBytes v hi hm
  dsimp only [Expr.Wp]
  simp only [hsLen, ↓reduceIte]
  exact ⟨p, hp, hok, h _ hm'⟩

public theorem wp_sliceIndexRune {retTy : HareTy} {ρ : _} {s : SliceVal}
    {rs : List (BitVec 32)} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (hi : i.toNat < rs.length) (hm : (sliceRunes s rs ⋆ R) m)
    {Q : Post .rune} {Qret : Post retTy} {A : AbortPost}
    (h : Q (rs[i.toNat]'hi) m) :
    Expr.Wp ρ Q Qret A (Expr.sliceIndex (t := .rune) (.var (V := Val) s) (.var i)) m := by
  have hProps := sliceRunes_props_of_sep hm
  have hsLen : i.toNat < s.len.toNat := by rw [hProps.2.1]; exact hi
  obtain ⟨p, hp, hld⟩ := loadHare_sliceRunes hi hm
  dsimp only [Expr.Wp]
  simp only [hsLen, ↓reduceIte]
  exact ⟨p, rs[i.toNat]'hi, hp, hld, h⟩

public theorem wp_sliceStoreRune {retTy : HareTy} {ρ : _} {s : SliceVal}
    {rs : List (BitVec 32)} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (v : BitVec 32) (hi : i.toNat < rs.length) (hm : (sliceRunes s rs ⋆ R) m)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (h : ∀ m', (sliceRunes s (rs.set i.toNat v) ⋆ R) m' → Q () m') :
    Expr.Wp ρ Q Qret A
      (Expr.sliceStore (t := .rune) (.var (V := Val) s) (.var i) (.var v)) m := by
  have hProps := sliceRunes_props_of_sep hm
  have hsLen : i.toNat < s.len.toNat := by rw [hProps.2.1]; exact hi
  obtain ⟨p, hp, hok, hm'⟩ := store_sliceRunes v hi hm
  dsimp only [Expr.Wp]
  simp only [hsLen, ↓reduceIte]
  exact ⟨p, hp, hok, h _ hm'⟩

public theorem wp_var_ltSize {retTy : HareTy} {ρ : _} (a b : BitVec 64) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} (h : Q (a.ult b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp .lt (.var (V := Val) (t := .size) a)
      (.var (V := Val) (t := .size) b)) m := h

public theorem wp_var_leSize {retTy : HareTy} {ρ : _} (a b : BitVec 64) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} (h : Q (a.ule b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp .le (.var (V := Val) (t := .size) a)
      (.var (V := Val) (t := .size) b)) m := h

private theorem wp_mkTuple2 {retTy t₁ t₂ : HareTy} {ρ : _} {Q : Post (.tuple [t₁, t₂])}
    {Qret : Post retTy} {A : AbortPost} (v₁ : Val t₁) (v₂ : Val t₂) (m : _root_.Mem 64)
    (h : Q (v₁, (v₂, ())) m) :
    Expr.Wp ρ Q Qret A (.mkTuple (.cons (.var v₁) (.cons (.var v₂) .nil))) m := h

private theorem wp_mkTuple3 {retTy t₁ t₂ t₃ : HareTy} {ρ : _}
    {Q : Post (.tuple [t₁, t₂, t₃])} {Qret : Post retTy} {A : AbortPost}
    (v₁ : Val t₁) (v₂ : Val t₂) (v₃ : Val t₃) (m : _root_.Mem 64)
    (h : Q (v₁, (v₂, (v₃, ()))) m) :
    Expr.Wp ρ Q Qret A
      (.mkTuple (.cons (.var v₁) (.cons (.var v₂) (.cons (.var v₃) .nil)))) m := h

public theorem wp_call1 {retTy a r : HareTy} {ρ : _} (f : FnSpec [a] r) (x : Val a)
    (m : _root_.Mem 64) {Q : Post r} {Qret : Post retTy} {A : AbortPost}
    (P : Post r) (hf : f (x, ()) m P (fun _ _ => False))
    (hQ : ∀ v m', P v m' → Q v m') (hr : r ≠ .never := by decide) :
    Expr.Wp ρ Q Qret A (Builders.call1 f (.var x)) m := by
  dsimp only [Builders.call1, Expr.Wp, ExprList.Wp]
  cases r with
  | never => exact absurd rfl hr
  | _ => exact ⟨P, (fun _ _ => False), hf, hQ, fun _ _ hF => False.elim hF⟩

public theorem wp_call2 {retTy a b r : HareTy} {ρ : _} (f : FnSpec [a, b] r)
    (x : Val a) (y : Val b) (m : _root_.Mem 64) {Q : Post r} {Qret : Post retTy} {A : AbortPost}
    (P : Post r) (hf : f (x, (y, ())) m P (fun _ _ => False))
    (hQ : ∀ v m', P v m' → Q v m') (hr : r ≠ .never := by decide) :
    Expr.Wp ρ Q Qret A (Builders.call2 f (.var x) (.var y)) m := by
  dsimp only [Builders.call2, Expr.Wp, ExprList.Wp]
  cases r with
  | never => exact absurd rfl hr
  | _ => exact ⟨P, (fun _ _ => False), hf, hQ, fun _ _ hF => False.elim hF⟩

private theorem wp_call3 {retTy a b c r : HareTy} {ρ : _} (f : FnSpec [a, b, c] r)
    (x : Val a) (y : Val b) (z : Val c) (m : _root_.Mem 64) {Q : Post r} {Qret : Post retTy}
    {A : AbortPost} (P : Post r)
    (hf : f (x, (y, (z, ()))) m P (fun _ _ => False)) (hQ : ∀ v m', P v m' → Q v m')
    (hr : r ≠ .never := by decide) :
    Expr.Wp ρ Q Qret A (Builders.call3 f (.var x) (.var y) (.var z)) m := by
  dsimp only [Builders.call3, Expr.Wp, ExprList.Wp]
  cases r with
  | never => exact absurd rfl hr
  | _ => exact ⟨P, (fun _ _ => False), hf, hQ, fun _ _ hF => False.elim hF⟩

public theorem wp_call3_const2 {retTy a b c r : HareTy} {ρ : _} (f : FnSpec [a, b, c] r)
    (x : Val a) (y : Val b) (z : Val c) (m : _root_.Mem 64) {Q : Post r} {Qret : Post retTy}
    {A : AbortPost} (P : Post r)
    (hf : f (x, (y, (z, ()))) m P (fun _ _ => False)) (hQ : ∀ v m', P v m' → Q v m')
    (hr : r ≠ .never := by decide) :
    Expr.Wp ρ Q Qret A (Builders.call3 f (.var x) (.const y) (.var z)) m := by
  dsimp only [Builders.call3, Expr.Wp, ExprList.Wp]
  cases r with
  | never => exact absurd rfl hr
  | _ => exact ⟨P, (fun _ _ => False), hf, hQ, fun _ _ hF => False.elim hF⟩

/-! ## 4. Hare Core PHOAS Functions, `utf8Mod`, Specifications & Exports -/

@[expose] public section

/-- Canonical byte width (`1..4`) for valid scalar runes, `0` otherwise (`rune → size`). -/
def utf8ScalarLenBody {V L F retTy} (r : V .rune) : Expr V L F retTy .size :=
  letₕ u := .cast .runeToU32 (.var r);
  ifₕ (.var u <=ₕ u32 0x7f#32) thenₕ size 1#64
  elseₕ ifₕ (.var u <=ₕ u32 0x7ff#32) thenₕ size 2#64
  elseₕ ifₕ (.var u <ₕ u32 0xd800#32) thenₕ size 3#64
  elseₕ ifₕ (.var u <=ₕ u32 0xdfff#32) thenₕ size 0#64
  elseₕ ifₕ (.var u <=ₕ u32 0xffff#32) thenₕ size 3#64
  elseₕ ifₕ (.var u <=ₕ u32 0x10ffff#32) thenₕ size 4#64
  elseₕ size 0#64

/-- `utf8_sz(r) : (size | invalid)`. -/
def utf8SzBody {V L F retTy} (fScalLen : F [.rune] .size) (r : V .rune) :
    Expr V L F retTy Utf8SizeRetTy :=
  letₕ n := Builders.call1 fScalLen (.var r);
  ifₕ (.var n ==ₕ size 0#64) thenₕ .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ .mkTagged .here (.var n)

/-- `utf8_runesz(b) : (size | invalid)`. -/
def utf8RuneSzBody {V L F retTy} (b : V .u8) : Expr V L F retTy Utf8SizeRetTy :=
  ifₕ (.var b <ₕ u8 0x80#8) thenₕ .mkTagged .here (size 1#64)
  elseₕ ifₕ (u8 0xC2#8 <=ₕ .var b &&ₕ .var b <=ₕ u8 0xDF#8) thenₕ .mkTagged .here (size 2#64)
  elseₕ ifₕ (u8 0xE0#8 <=ₕ .var b &&ₕ .var b <=ₕ u8 0xEF#8) thenₕ .mkTagged .here (size 3#64)
  elseₕ ifₕ (u8 0xF0#8 <=ₕ .var b &&ₕ .var b <=ₕ u8 0xF4#8) thenₕ .mkTagged .here (size 4#64)
  elseₕ .mkTagged (.there .here) (.const (t := errInvalid) ())

/-- Helper writing a validated scalar `r` into `dst[pos ..< pos + w]` and returning `w`. -/
def utf8WriteRuneBody {V L F retTy} (dst : V (.slice .u8)) (pos : V .size) (r : V .rune) :
    Expr V L F retTy .size :=
  letₕ u := .cast .runeToU32 (.var r);
  ifₕ (.var u <=ₕ u32 0x7f#32) thenₕ
    (.sliceStore (.var dst) (.var pos) (.cast (.intCast .u32 .u8) (.var u)) ;ₕ size 1#64)
  elseₕ ifₕ (.var u <=ₕ u32 0x7ff#32) thenₕ
    letₕ b0 := Builders.bitOr (u8 0xC0#8)
      (.cast (.intCast .u32 .u8) (Builders.bitAnd (.var u >>ₕ u32 6#32) (u32 0x1F#32)));
    letₕ b1 := Builders.bitOr (u8 0x80#8)
      (.cast (.intCast .u32 .u8) (Builders.bitAnd (.var u) (u32 0x3F#32)));
    (.sliceStore (.var dst) (.var pos) (.var b0) ;ₕ
     .sliceStore (.var dst) (.var pos +ₕ size 1#64) (.var b1) ;ₕ size 2#64)
  elseₕ ifₕ (.var u <=ₕ u32 0xffff#32) thenₕ
    letₕ b0 := Builders.bitOr (u8 0xE0#8)
      (.cast (.intCast .u32 .u8) (Builders.bitAnd (.var u >>ₕ u32 12#32) (u32 0x0F#32)));
    letₕ b1 := Builders.bitOr (u8 0x80#8)
      (.cast (.intCast .u32 .u8) (Builders.bitAnd (.var u >>ₕ u32 6#32) (u32 0x3F#32)));
    letₕ b2 := Builders.bitOr (u8 0x80#8)
      (.cast (.intCast .u32 .u8) (Builders.bitAnd (.var u) (u32 0x3F#32)));
    (.sliceStore (.var dst) (.var pos) (.var b0) ;ₕ
     .sliceStore (.var dst) (.var pos +ₕ size 1#64) (.var b1) ;ₕ
     .sliceStore (.var dst) (.var pos +ₕ size 2#64) (.var b2) ;ₕ size 3#64)
  elseₕ
    letₕ b0 := Builders.bitOr (u8 0xF0#8)
      (.cast (.intCast .u32 .u8) (Builders.bitAnd (.var u >>ₕ u32 18#32) (u32 0x07#32)));
    letₕ b1 := Builders.bitOr (u8 0x80#8)
      (.cast (.intCast .u32 .u8) (Builders.bitAnd (.var u >>ₕ u32 12#32) (u32 0x3F#32)));
    letₕ b2 := Builders.bitOr (u8 0x80#8)
      (.cast (.intCast .u32 .u8) (Builders.bitAnd (.var u >>ₕ u32 6#32) (u32 0x3F#32)));
    letₕ b3 := Builders.bitOr (u8 0x80#8)
      (.cast (.intCast .u32 .u8) (Builders.bitAnd (.var u) (u32 0x3F#32)));
    (.sliceStore (.var dst) (.var pos) (.var b0) ;ₕ
     .sliceStore (.var dst) (.var pos +ₕ size 1#64) (.var b1) ;ₕ
     .sliceStore (.var dst) (.var pos +ₕ size 2#64) (.var b2) ;ₕ
     .sliceStore (.var dst) (.var pos +ₕ size 3#64) (.var b3) ;ₕ size 4#64)

/-- `utf8_encoderune(dst, r) : (size | invalid | truncated)`. -/
def utf8EncoderuneBody {V L F retTy} (fScalLen : F [.rune] .size)
    (fWrite : F [.slice .u8, .size, .rune] .size) (dst : V (.slice .u8)) (r : V .rune) :
    Expr V L F retTy HexDecodeRetTy :=
  letₕ n := Builders.call1 fScalLen (.var r);
  ifₕ (.var n ==ₕ size 0#64) thenₕ .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ ifₕ (.sliceLen (.var dst) <ₕ .var n) thenₕ
    .mkTagged (.there (.there .here)) (.const (t := errTruncated) ())
  elseₕ
    letₕ w := Builders.call3 fWrite (.var dst) (size 0#64) (.var r);
    .mkTagged .here (.var w)

abbrev utf8IsContExpr {V L F retTy} (b : Expr V L F retTy .u8) :
    Expr V L F retTy .bool :=
  Builders.bitAnd b (u8 0xC0#8) ==ₕ u8 0x80#8

abbrev utf8ContValExpr {V L F retTy} (b : V .u8) : Expr V L F retTy .u32 :=
  .cast (.intCast .u8 .u32) (Builders.bitAnd (.var b) (u8 0x3F#8))

abbrev utf8RawTuple {V L F retTy} (tag : BitVec 8) (cp : Expr V L F retTy .rune)
    (sz : Expr V L F retTy .size) : Expr V L F retTy Utf8StepRawTy :=
  .mkTuple (.cons (.const (t := .u8) tag) (.cons cp (.cons sz .nil)))

/-- Internal single-rune RFC 3629 decode step (`(tag, cp, sz)` with `0=more, 1=ok, 2=invalid`). -/
def utf8StepBody {V L F retTy} (src : V (.slice .u8)) (pos : V .size) :
    Expr V L F retTy Utf8StepRawTy :=
  let mkMore : Expr V L F retTy Utf8StepRawTy := utf8RawTuple 0#8 (rune_ 0#32) (size 0#64)
  let mkInv : Expr V L F retTy Utf8StepRawTy := utf8RawTuple 2#8 (rune_ 0#32) (size 0#64)
  letₕ n := .sliceLen (.var src);
  ifₕ (.var n <=ₕ .var pos) thenₕ mkMore
  elseₕ
    letₕ rem := .var n -ₕ .var pos;
    letₕ b0 := .sliceIndex (.var src) (.var pos);
    ifₕ (.var b0 <ₕ u8 0x80#8) thenₕ
      utf8RawTuple 1#8 (.cast .u32ToRune (.cast (.intCast .u8 .u32) (.var b0))) (size 1#64)
    elseₕ ifₕ (u8 0xC2#8 <=ₕ .var b0 &&ₕ .var b0 <=ₕ u8 0xDF#8) thenₕ
      ifₕ (.var rem <ₕ size 2#64) thenₕ mkMore
      elseₕ
        letₕ b1 := .sliceIndex (.var src) (.var pos +ₕ size 1#64);
        ifₕ utf8IsContExpr (.var b1) thenₕ
          letₕ cp := Builders.bitOr
            (.cast (.intCast .u8 .u32) (Builders.bitAnd (.var b0) (u8 0x1F#8)) <<ₕ u32 6#32)
            (utf8ContValExpr b1);
          utf8RawTuple 1#8 (.cast .u32ToRune (.var cp)) (size 2#64)
        elseₕ mkInv
    elseₕ ifₕ (u8 0xE0#8 <=ₕ .var b0 &&ₕ .var b0 <=ₕ u8 0xEF#8) thenₕ
      ifₕ (.var rem <ₕ size 3#64) thenₕ mkMore
      elseₕ
        letₕ b1 := .sliceIndex (.var src) (.var pos +ₕ size 1#64);
        letₕ b2 := .sliceIndex (.var src) (.var pos +ₕ size 2#64);
        ifₕ (utf8IsContExpr (.var b1) &&ₕ utf8IsContExpr (.var b2) &&ₕ
            !ₕ (.var b0 ==ₕ u8 0xE0#8 &&ₕ .var b1 <ₕ u8 0xA0#8) &&ₕ
            !ₕ (.var b0 ==ₕ u8 0xED#8 &&ₕ u8 0xA0#8 <=ₕ .var b1)) thenₕ
          letₕ cp := Builders.bitOr
            (Builders.bitOr
              (.cast (.intCast .u8 .u32) (Builders.bitAnd (.var b0) (u8 0x0F#8)) <<ₕ u32 12#32)
              (utf8ContValExpr b1 <<ₕ u32 6#32))
            (utf8ContValExpr b2);
          utf8RawTuple 1#8 (.cast .u32ToRune (.var cp)) (size 3#64)
        elseₕ mkInv
    elseₕ ifₕ (u8 0xF0#8 <=ₕ .var b0 &&ₕ .var b0 <=ₕ u8 0xF4#8) thenₕ
      ifₕ (.var rem <ₕ size 4#64) thenₕ mkMore
      elseₕ
        letₕ b1 := .sliceIndex (.var src) (.var pos +ₕ size 1#64);
        letₕ b2 := .sliceIndex (.var src) (.var pos +ₕ size 2#64);
        letₕ b3 := .sliceIndex (.var src) (.var pos +ₕ size 3#64);
        ifₕ (utf8IsContExpr (.var b1) &&ₕ utf8IsContExpr (.var b2) &&ₕ
            utf8IsContExpr (.var b3) &&ₕ
            !ₕ (.var b0 ==ₕ u8 0xF0#8 &&ₕ .var b1 <ₕ u8 0x90#8) &&ₕ
            !ₕ (.var b0 ==ₕ u8 0xF4#8 &&ₕ u8 0x90#8 <=ₕ .var b1)) thenₕ
          letₕ cp := Builders.bitOr
            (Builders.bitOr
              (Builders.bitOr
                (.cast (.intCast .u8 .u32) (Builders.bitAnd (.var b0) (u8 0x07#8)) <<ₕ u32 18#32)
                (utf8ContValExpr b1 <<ₕ u32 12#32))
              (utf8ContValExpr b2 <<ₕ u32 6#32))
            (utf8ContValExpr b3);
          utf8RawTuple 1#8 (.cast .u32ToRune (.var cp)) (size 4#64)
        elseₕ mkInv
    elseₕ mkInv

/-- Shared dispatcher converting raw `Utf8StepRawTy` into `((rune, size) | more | invalid)`. -/
def utf8StepToTaggedExpr {V L F retTy} (stepE : Expr V L F retTy Utf8StepRawTy) :
    Expr V L F retTy Utf8DecodeOneRetTy :=
  letₕ step := stepE;
  letₕ tag := .projTuple .here (.var step);
  ifₕ (.var tag ==ₕ u8 1#8) thenₕ
    letₕ cp := .projTuple (.there .here) (.var step);
    letₕ sz := .projTuple (.there (.there .here)) (.var step);
    .mkTagged .here (.mkTuple (.cons (.var cp) (.cons (.var sz) .nil)))
  elseₕ ifₕ (.var tag ==ₕ u8 0#8) thenₕ
    .mkTagged (.there .here) (.const (t := errMore) ())
  elseₕ
    .mkTagged (.there (.there .here)) (.const (t := errInvalid) ())

/-- `utf8_decode_one(src)`. -/
def utf8DecodeOneBody {V L F retTy} (fStep : F [.slice .u8, .size] Utf8StepRawTy)
    (src : V (.slice .u8)) : Expr V L F retTy Utf8DecodeOneRetTy :=
  utf8StepToTaggedExpr (Builders.call2 fStep (.var src) (size 0#64))

/-- `utf8_next(src, pos)`. -/
def utf8NextBody {V L F retTy} (fStep : F [.slice .u8, .size] Utf8StepRawTy)
    (src : V (.slice .u8)) (pos : V .size) : Expr V L F retTy Utf8DecodeOneRetTy :=
  utf8StepToTaggedExpr (Builders.call2 fStep (.var src) (.var pos))

/-- Internal full-buffer UTF-8 validator and scalar counter `(ok, count)`. -/
def utf8CountRunesBody {V L F retTy} (fStep : F [.slice .u8, .size] Utf8StepRawTy)
    (src : V (.slice .u8)) : Expr V L F retTy Utf8CountRetTy :=
  letₕ n := .sliceLen (.var src);
  Expr.forWhile
    (.mkTuple (.cons (size 0#64) (.cons (size 0#64) .nil)))
    (fun st => .projTuple .here (.var st) <ₕ .var n)
    (fun _ lBrk st =>
      letₕ pos := .projTuple .here (.var st);
      letₕ cnt := .projTuple (.there .here) (.var st);
      letₕ step := Builders.call2 fStep (.var src) (.var pos);
      letₕ tag := .projTuple .here (.var step);
      letₕ sz := .projTuple (.there (.there .here)) (.var step);
      ifₕ (.var tag ==ₕ u8 1#8) thenₕ
        .mkTuple (.cons (.var pos +ₕ .var sz) (.cons (.var cnt +ₕ size 1#64) .nil))
      elseₕ
        .jump lBrk (.mkTuple (.cons (bool_ false) (.cons (size 0#64) .nil))))
    (fun st =>
      .mkTuple (.cons (bool_ true) (.cons (.projTuple (.there .here) (.var st)) .nil)))

/-- `utf8_validate(src) : bool`. -/
def utf8ValidateBody {V L F retTy} (fCount : F [.slice .u8] Utf8CountRetTy)
    (src : V (.slice .u8)) : Expr V L F retTy .bool :=
  letₕ res := Builders.call1 fCount (.var src);
  .projTuple .here (.var res)

/-- Internal UTF-8 encoded length validator & accumulator `(ok, byteLen)`. -/
def utf8EncodeLenBody {V L F retTy} (fScalLen : F [.rune] .size) (src : V (.slice .rune)) :
    Expr V L F retTy Utf8CountRetTy :=
  letₕ n := .sliceLen (.var src);
  Expr.forWhile
    (.mkTuple (.cons (size 0#64) (.cons (size 0#64) .nil)))
    (fun st => .projTuple .here (.var st) <ₕ .var n)
    (fun _ lBrk st =>
      letₕ i := .projTuple .here (.var st);
      letₕ tot := .projTuple (.there .here) (.var st);
      letₕ r := .sliceIndex (.var src) (.var i);
      letₕ w := Builders.call1 fScalLen (.var r);
      ifₕ (.var w ==ₕ size 0#64) thenₕ
        .jump lBrk (.mkTuple (.cons (bool_ false) (.cons (size 0#64) .nil)))
      elseₕ
        .mkTuple (.cons (.var i +ₕ size 1#64) (.cons (.var tot +ₕ .var w) .nil)))
    (fun st =>
      .mkTuple (.cons (bool_ true) (.cons (.projTuple (.there .here) (.var st)) .nil)))

/-- `utf8_encode_all(dst, src) : (size | invalid | truncated)`. -/
def utf8EncodeAllBody {V L F retTy} (fEncLen : F [.slice .rune] Utf8CountRetTy)
    (fWrite : F [.slice .u8, .size, .rune] .size)
    (dst : V (.slice .u8)) (src : V (.slice .rune)) : Expr V L F retTy HexDecodeRetTy :=
  letₕ res := Builders.call1 fEncLen (.var src);
  letₕ ok := .projTuple .here (.var res);
  letₕ need := .projTuple (.there .here) (.var res);
  ifₕ (!ₕ .var ok) thenₕ .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ ifₕ (.sliceLen (.var dst) <ₕ .var need) thenₕ
    .mkTagged (.there (.there .here)) (.const (t := errTruncated) ())
  elseₕ
    letₕ n := .sliceLen (.var src);
    Expr.forWhile
      (.mkTuple (.cons (size 0#64) (.cons (size 0#64) .nil)))
      (fun st => .projTuple .here (.var st) <ₕ .var n)
      (fun _ _ st =>
        letₕ i := .projTuple .here (.var st);
        letₕ pos := .projTuple (.there .here) (.var st);
        letₕ r := .sliceIndex (.var src) (.var i);
        letₕ w := Builders.call3 fWrite (.var dst) (.var pos) (.var r);
        .mkTuple (.cons (.var i +ₕ size 1#64) (.cons (.var pos +ₕ .var w) .nil)))
      (fun st => .mkTagged .here (.projTuple (.there .here) (.var st)))

/-- `utf8_decode_all(dst, src) : (size | invalid | truncated)`. -/
def utf8DecodeAllBody {V L F retTy} (fCount : F [.slice .u8] Utf8CountRetTy)
    (fStep : F [.slice .u8, .size] Utf8StepRawTy)
    (dst : V (.slice .rune)) (src : V (.slice .u8)) : Expr V L F retTy HexDecodeRetTy :=
  letₕ cntRes := Builders.call1 fCount (.var src);
  letₕ ok := .projTuple .here (.var cntRes);
  letₕ need := .projTuple (.there .here) (.var cntRes);
  ifₕ (!ₕ .var ok) thenₕ .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ ifₕ (.sliceLen (.var dst) <ₕ .var need) thenₕ
    .mkTagged (.there (.there .here)) (.const (t := errTruncated) ())
  elseₕ
    letₕ n := .sliceLen (.var src);
    letₕ dLen := .sliceLen (.var dst);
    Expr.forWhile
      (.mkTuple (.cons (size 0#64) (.cons (size 0#64) .nil)))
      (fun st => .projTuple .here (.var st) <ₕ .var n)
      (fun _ lBrk st =>
        letₕ pos := .projTuple .here (.var st);
        letₕ outIdx := .projTuple (.there .here) (.var st);
        letₕ step := Builders.call2 fStep (.var src) (.var pos);
        letₕ tag := .projTuple .here (.var step);
        letₕ cp := .projTuple (.there .here) (.var step);
        letₕ sz := .projTuple (.there (.there .here)) (.var step);
        ifₕ (.var tag ==ₕ u8 1#8 &&ₕ .var outIdx <ₕ .var dLen) thenₕ
          (.sliceStore (.var dst) (.var outIdx) (.var cp) ;ₕ
           .mkTuple (.cons (.var pos +ₕ .var sz) (.cons (.var outIdx +ₕ size 1#64) .nil)))
        elseₕ
          .jump lBrk (.mkTagged (.there .here) (.const (t := errInvalid) ())))
      (fun st => .mkTagged .here (.projTuple (.there .here) (.var st)))

/-- Exported signatures of `utf8Mod` (8 public exports, all `≤ 6` GPR args and `≤ 4` rets). -/
abbrev utf8Exports : List FnSig :=
  [ ([.rune], Utf8SizeRetTy)
  , ([.u8], Utf8SizeRetTy)
  , ([.slice .u8, .rune], HexDecodeRetTy)
  , ([.slice .u8], Utf8DecodeOneRetTy)
  , ([.slice .u8], .bool)
  , ([.slice .u8, .size], Utf8DecodeOneRetTy)
  , ([.slice .u8, .slice .rune], HexDecodeRetTy)
  , ([.slice .rune, .slice .u8], HexDecodeRetTy)
  ]

/-- Verified Hare `encoding::utf8` closed module (`≤ 6` GPR args, 0 LUTs, total abort-freedom). -/
def utf8Mod : ClosedModule utf8Exports :=
  fun _ _ _ =>
    .letFn (as := [.rune]) (r := .size) "utf8_scalar_len"
      (fun (r, ()) => utf8ScalarLenBody r) fun fScalLen =>
    .letFn (as := [.slice .u8, .size, .rune]) (r := .size) "utf8_write_rune"
      (fun (dst, pos, r, ()) => utf8WriteRuneBody dst pos r) fun fWrite =>
    .letFn (as := [.slice .u8, .size]) (r := Utf8StepRawTy) "utf8_step"
      (fun (src, pos, ()) => utf8StepBody src pos) fun fStep =>
    .letFn (as := [.slice .u8]) (r := Utf8CountRetTy) "utf8_count_runes"
      (fun (src, ()) => utf8CountRunesBody fStep src) fun fCount =>
    .letFn (as := [.slice .rune]) (r := Utf8CountRetTy) "utf8_encode_len"
      (fun (src, ()) => utf8EncodeLenBody fScalLen src) fun fEncLen =>
    .letFn (as := [.rune]) (r := Utf8SizeRetTy) "utf8_sz"
      (fun (r, ()) => utf8SzBody fScalLen r) fun fSz =>
    .letFn (as := [.u8]) (r := Utf8SizeRetTy) "utf8_runesz"
      (fun (b, ()) => utf8RuneSzBody b) fun fRuneSz =>
    .letFn (as := [.slice .u8, .rune]) (r := HexDecodeRetTy) "utf8_encoderune"
      (fun (dst, r, ()) => utf8EncoderuneBody fScalLen fWrite dst r) fun fEncRune =>
    .letFn (as := [.slice .u8]) (r := Utf8DecodeOneRetTy) "utf8_decode_one"
      (fun (src, ()) => utf8DecodeOneBody fStep src) fun fDecOne =>
    .letFn (as := [.slice .u8]) (r := .bool) "utf8_validate"
      (fun (src, ()) => utf8ValidateBody fCount src) fun fVal =>
    .letFn (as := [.slice .u8, .size]) (r := Utf8DecodeOneRetTy) "utf8_next"
      (fun (src, pos, ()) => utf8NextBody fStep src pos) fun fNext =>
    .letFn (as := [.slice .u8, .slice .rune]) (r := HexDecodeRetTy) "utf8_encode_all"
      (fun (dst, src, ()) => utf8EncodeAllBody fEncLen fWrite dst src) fun fEncAll =>
    .letFn (as := [.slice .rune, .slice .u8]) (r := HexDecodeRetTy) "utf8_decode_all"
      (fun (dst, src, ()) => utf8DecodeAllBody fCount fStep dst src) fun fDecAll =>
    .export_ (fSz, fRuneSz, fEncRune, fDecOne, fVal, fNext, fEncAll, fDecAll, ())

/-- Lowered `LeanQbe.T.Module` produced by `utf8Mod.toT`. -/
def utf8TMod : LeanQbe.T.Module := utf8Mod.toT

/-- Specification of `utf8_sz(r)`. -/
def utf8SzSpec : FnSpec [.rune] Utf8SizeRetTy :=
  fun (r, ()) m Q _ =>
    match utf8ScalarLenNat r.toNat with
    | none => Q (ValTagged.inj (ts := [.size, errInvalid]) (.there .here) ()) m
    | some n => Q (ValTagged.inj (ts := [.size, errInvalid]) .here (BitVec.ofNat 64 n)) m

/-- Specification of `utf8_runesz(b)`. -/
def utf8RuneSzSpec : FnSpec [.u8] Utf8SizeRetTy :=
  fun (b, ()) m Q _ =>
    match utf8RuneSzNat (UInt8.ofBitVec b) with
    | none => Q (ValTagged.inj (ts := [.size, errInvalid]) (.there .here) ()) m
    | some n => Q (ValTagged.inj (ts := [.size, errInvalid]) .here (BitVec.ofNat 64 n)) m

/-- Specification of `utf8_encoderune(dst, r)`. -/
def utf8EncoderuneSpec : FnSpec [.slice .u8, .rune] HexDecodeRetTy :=
  fun (dst, r, ()) m Q _ =>
    ∃ dbs R, (sliceBytes dst dbs ⋆ R) m ∧
      match utf8EncodeRunePureSpec dbs.length r with
      | .invalid =>
          Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) (.there .here) ()) m
      | .truncated =>
          Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) (.there (.there .here)) ()) m
      | .ok out =>
          ∀ m', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ R) m' →
            Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) .here
              (BitVec.ofNat 64 out.length)) m'

/-- Specification of `utf8_decode_one(src)`. -/
def utf8DecodeOneSpec : FnSpec [.slice .u8] Utf8DecodeOneRetTy :=
  fun (src, ()) m Q _ =>
    ∃ sbs R, (sliceBytes src sbs ⋆ R) m ∧
      match utf8StepList sbs with
      | .more =>
          Q (ValTagged.inj (ts := [.tuple [.rune, .size], errMore, errInvalid])
            (.there .here) ()) m
      | .invalid =>
          Q (ValTagged.inj (ts := [.tuple [.rune, .size], errMore, errInvalid])
            (.there (.there .here)) ()) m
      | .ok cp sz =>
          Q (ValTagged.inj (ts := [.tuple [.rune, .size], errMore, errInvalid])
            .here (cp, (BitVec.ofNat 64 sz, ()))) m

/-- Specification of `utf8_validate(src)`. -/
def utf8ValidateSpec : FnSpec [.slice .u8] .bool :=
  fun (src, ()) m Q _ =>
    ∃ sbs R, (sliceBytes src sbs ⋆ R) m ∧ Q (utf8ValidList sbs) m

/-- Specification of `utf8_next(src, pos)`. -/
def utf8NextSpec : FnSpec [.slice .u8, .size] Utf8DecodeOneRetTy :=
  fun (src, pos, ()) m Q _ =>
    ∃ sbs R, (sliceBytes src sbs ⋆ R) m ∧
      match utf8StepPure sbs pos.toNat with
      | .more =>
          Q (ValTagged.inj (ts := [.tuple [.rune, .size], errMore, errInvalid])
            (.there .here) ()) m
      | .invalid =>
          Q (ValTagged.inj (ts := [.tuple [.rune, .size], errMore, errInvalid])
            (.there (.there .here)) ()) m
      | .ok cp sz =>
          Q (ValTagged.inj (ts := [.tuple [.rune, .size], errMore, errInvalid])
            .here (cp, (BitVec.ofNat 64 sz, ()))) m

/-- Specification of `utf8_encode_all(dst, src)`. -/
def utf8EncodeAllSpec : FnSpec [.slice .u8, .slice .rune] HexDecodeRetTy :=
  fun (dst, src, ()) m Q _ =>
    ∃ dbs srs R, (sliceBytes dst dbs ⋆ (sliceRunes src srs ⋆ R)) m ∧
      match utf8EncodeAllPureSpec dbs.length srs with
      | .invalid =>
          Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) (.there .here) ()) m
      | .truncated =>
          Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) (.there (.there .here)) ()) m
      | .ok out =>
          ∀ m', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceRunes src srs ⋆ R)) m' →
            Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) .here
              (BitVec.ofNat 64 out.length)) m'

/-- Specification of `utf8_decode_all(dst, src)`. -/
def utf8DecodeAllSpec : FnSpec [.slice .rune, .slice .u8] HexDecodeRetTy :=
  fun (dst, src, ()) m Q _ =>
    ∃ drs sbs R, (sliceRunes dst drs ⋆ (sliceBytes src sbs ⋆ R)) m ∧
      match utf8DecodeAllPureSpec drs.length sbs with
      | .invalid =>
          Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) (.there .here) ()) m
      | .truncated =>
          Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) (.there (.there .here)) ()) m
      | .ok out =>
          ∀ m', (sliceRunes dst (out ++ drs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m' →
            Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) .here
              (BitVec.ofNat 64 out.length)) m'

/-- Tuple of exported `utf8Mod` specifications. -/
abbrev utf8Specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) utf8Exports :=
  ( utf8SzSpec
  , utf8RuneSzSpec
  , utf8EncoderuneSpec
  , utf8DecodeOneSpec
  , utf8ValidateSpec
  , utf8NextSpec
  , utf8EncodeAllSpec
  , utf8DecodeAllSpec
  , () )

end

end LeanQbe.T.Frontend.Hare.Std
