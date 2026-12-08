/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
import LeanQbe.T.Examples.Codecs.CborSpec
public import LeanQbe.T.Examples.Codecs.JsonSpec
public import LeanQbe.T.Examples.Codecs.JsonProgram
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Grind

/-!
# Verified RFC 8259 Strict UTF-8 JSON Scanner Proofs — Part 1 (`Codecs.JsonProofs1`)

Specifications for all 27 functions in `jsonModule` (`<= std3`), bit-vector / list
prefix lemmas, and WP proofs for scalar classifiers, number scanning, escape scanning,
and strict UTF-8 JSON string scanning.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes

@[expose] public section

/-- Encode an `Option Nat` scanner offset into the `u64` ABI (`0xffffffffffffffff` on error). -/
def jsonOptPosVal : Option Nat → BitVec 64
  | some p => BitVec.ofNat 64 p
  | none => 0xffffffffffffffff#64

/-- Specification-level atom scanner matching `json_scan_atom` when `pos < bs.length`. -/
def jsonScanAtomPos (bs : List UInt8) (pos : Nat) : Option Nat :=
  if h : pos < bs.length then
    let b := bs[pos]
    if b == 0x22 then jsonScanStringAt bs pos
    else if b == 0x74 then
      if jsonMatchLit bs [0x74, 0x72, 0x75, 0x65] pos then some (pos + 4) else none
    else if b == 0x66 then
      if jsonMatchLit bs [0x66, 0x61, 0x6c, 0x73, 0x65] pos then some (pos + 5) else none
    else if b == 0x6e then
      if jsonMatchLit bs [0x6e, 0x75, 0x6c, 0x6c] pos then some (pos + 4) else none
    else if b == 0x2d || isAsciiDigit b then jsonScanNumberAt bs pos
    else none
  else none

/-- Inductive invariant relating `jsonRun` to the C0 scalar and byte-stack state. -/
def JsonCoreInv (maxCap : Nat) (bs : List UInt8) (st : JsonScanSt) : Prop :=
  st.done = false ∧ st.pos ≤ bs.length ∧
  (st.mode = jsonModeVal ∨ st.mode = jsonModeAfter ∨ st.mode = jsonModeObjKey) ∧
  st.stk.length ≤ maxCap ∧ st.stk.length ≤ st.pos ∧
  st.valCount ≤ st.pos ∧ st.maxDepth ≤ st.pos ∧ st.rootKind ≤ 6 ∧
  ∀ f ∈ st.stk, f = jsonFrmArr ∨ f = jsonFrmObj

/-- Byte-stack invariant for `((u8 *)work)[0 .. st.stk.length - 1]`. -/
def JsonStackMem (stk : List UInt8) (wb : List UInt8) : Prop :=
  stk.length ≤ wb.length ∧ wb.take stk.length = stk.reverse

/-- `json_is_ws(b)` spec. -/
def jsonIsWsSpec : Spec [i64] [i64] :=
  fun (b, ()) m Q _ => b.toNat < 256 ∧
    Q (if isJsonWs (UInt8.ofNat b.toNat) then 1#64 else 0#64, ()) m

/-- `json_is_digit(b)` spec. -/
def jsonIsDigitSpec : Spec [i64] [i64] :=
  fun (b, ()) m Q _ => b.toNat < 256 ∧
    Q (if isAsciiDigit (UInt8.ofNat b.toNat) then 1#64 else 0#64, ()) m

/-- `json_is_hex(b)` spec. -/
def jsonIsHexSpec : Spec [i64] [i64] :=
  fun (b, ()) m Q _ => b.toNat < 256 ∧
    Q (if isAsciiHex (UInt8.ofNat b.toNat) then 1#64 else 0#64, ()) m

/-- `json_is_simple_esc(b)` spec. -/
def jsonIsSimpleEscSpec : Spec [i64] [i64] :=
  fun (b, ()) m Q _ => b.toNat < 256 ∧
    Q (if isJsonSimpleEsc (UInt8.ofNat b.toNat) then 1#64 else 0#64, ()) m

/-- `json_is_exp_ch(b)` spec. -/
def jsonIsExpChSpec : Spec [i64] [i64] :=
  fun (b, ()) m Q _ => b.toNat < 256 ∧
    Q (if UInt8.ofNat b.toNat == 0x65 || UInt8.ofNat b.toNat == 0x45 then 1#64 else 0#64, ()) m

/-- `json_utf8_step(state, b)` spec. -/
def jsonUtf8StepSpec : Spec [i64, i64] [i64] :=
  fun (st, b, ()) m Q _ => st.toNat < 9 ∧ b.toNat < 256 ∧
    Q (BitVec.ofNat 64 (utf8DfaStep st.toNat (utf8ByteClass (UInt8.ofNat b.toNat))), ()) m

/-- `json_skip_ws(buf, len, pos)` spec. -/
def jsonSkipWsSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, pos, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ pos.toNat ≤ len.toNat ∧
    (bytes bufPtr src ⋆ R) m ∧
    Q (BitVec.ofNat 64 (jsonSkipWsAt (src.take len.toNat) pos.toNat), ()) m

/-- `json_skip_digits(buf, len, pos)` spec. -/
def jsonSkipDigitsSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, pos, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ pos.toNat ≤ len.toNat ∧
    (bytes bufPtr src ⋆ R) m ∧
    Q (BitVec.ofNat 64 (jsonSkipDigitsAt (src.take len.toNat) pos.toNat), ()) m

/-- `json_scan_frac(buf, len, p2)` spec. -/
def jsonScanFracSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, p2, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ len.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
    p2.toNat ≤ len.toNat ∧ (bytes bufPtr src ⋆ R) m ∧
    Q (jsonOptPosVal (jsonScanFracAt (src.take len.toNat) p2.toNat), ()) m

/-- `json_exp_digit_pos(buf, len, p3)` spec. -/
def jsonExpDigitPosSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, p3, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ len.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
    p3.toNat < len.toNat ∧ (bytes bufPtr src ⋆ R) m ∧
    Q (BitVec.ofNat 64 (jsonExpDigitPos (src.take len.toNat) p3.toNat), ()) m

/-- `json_scan_exp(buf, len, p3)` spec. -/
def jsonScanExpSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, p3, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ len.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
    p3.toNat ≤ len.toNat ∧ (bytes bufPtr src ⋆ R) m ∧
    Q (jsonOptPosVal (jsonScanExpAt (src.take len.toNat) p3.toNat), ()) m

/-- `json_scan_num_tail(buf, len, p2)` spec. -/
def jsonScanNumTailSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, p2, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ len.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
    p2.toNat ≤ len.toNat ∧ (bytes bufPtr src ⋆ R) m ∧
    Q (jsonOptPosVal (jsonScanNumberTail (src.take len.toNat) p2.toNat), ()) m

/-- `json_num_int_start(buf, pos)` spec. -/
def jsonNumIntStartSpec : Spec [i64, i64] [i64] :=
  fun (bufPtr, pos, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    pos.toNat + 1 < 2 ^ 64 ∧ pos.toNat < src.length ∧ src.length ≤ 2 ^ 64 ∧
    (bytes bufPtr src ⋆ R) m ∧
    Q (BitVec.ofNat 64 (if h : pos.toNat < src.length then
      (if src[pos.toNat]'h == 0x2d then pos.toNat + 1 else pos.toNat) else pos.toNat), ()) m

/-- `json_lead_zero_bad(buf, len, p2)` spec. -/
def jsonLeadZeroBadSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, p2, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ (bytes bufPtr src ⋆ R) m ∧
    Q (if h : p2.toNat < len.toNat ∧ p2.toNat < src.length then
      (if isAsciiDigit (src[p2.toNat]'h.2) then 1#64 else 0#64) else 0#64, ()) m

/-- `json_scan_number(buf, len, pos)` spec. -/
def jsonScanNumberSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, pos, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ len.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
    (bytes bufPtr src ⋆ R) m ∧
    Q (jsonOptPosVal (jsonScanNumberAt (src.take len.toNat) pos.toNat), ()) m

/-- `json_scan_escape(buf, len, p)` spec. -/
def jsonScanEscapeSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, p, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ len.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
    p.toNat < len.toNat ∧ (bytes bufPtr src ⋆ R) m ∧
    Q (jsonOptPosVal (jsonScanStrEscape (src.take len.toNat) some p.toNat), ()) m

/-- `json_scan_string(buf, len, pos)` spec. -/
def jsonScanStringSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, pos, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ len.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
    (bytes bufPtr src ⋆ R) m ∧
    Q (jsonOptPosVal (jsonScanStringAt (src.take len.toNat) pos.toNat), ()) m

/-- `json_match_true(buf, len, pos)` spec. -/
def jsonMatchTrueSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, pos, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ len.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
    pos.toNat ≤ len.toNat ∧ (bytes bufPtr src ⋆ R) m ∧
    Q (if jsonMatchLit (src.take len.toNat) [0x74, 0x72, 0x75, 0x65] pos.toNat
      then pos + 4#64 else 0xffffffffffffffff#64, ()) m

/-- `json_match_false(buf, len, pos)` spec. -/
def jsonMatchFalseSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, pos, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ len.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
    pos.toNat ≤ len.toNat ∧ (bytes bufPtr src ⋆ R) m ∧
    Q (if jsonMatchLit (src.take len.toNat) [0x66, 0x61, 0x6c, 0x73, 0x65] pos.toNat
      then pos + 5#64 else 0xffffffffffffffff#64, ()) m

/-- `json_match_null(buf, len, pos)` spec. -/
def jsonMatchNullSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, pos, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ len.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
    pos.toNat ≤ len.toNat ∧ (bytes bufPtr src ⋆ R) m ∧
    Q (if jsonMatchLit (src.take len.toNat) [0x6e, 0x75, 0x6c, 0x6c] pos.toNat
      then pos + 4#64 else 0xffffffffffffffff#64, ()) m

/-- `json_scan_atom(buf, len, p)` spec. -/
def jsonScanAtomSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, len, p, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ src.length ∧ len.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
    p.toNat < len.toNat ∧ (bytes bufPtr src ⋆ R) m ∧
    Q (jsonOptPosVal (jsonScanAtomPos (src.take len.toNat) p.toNat), ()) m

/-- `json_atom_kind(b)` spec. -/
def jsonAtomKindSpec : Spec [i64] [i64] :=
  fun (b, ()) m Q _ =>
    Q (BitVec.ofNat 64 (if b == 34#64 then jsonKindStr
      else if b == 116#64 || b == 102#64 then jsonKindBool
      else if b == 110#64 then jsonKindNull else jsonKindNum), ()) m

/-- `json_next_rk(rk, kind)` spec. -/
def jsonNextRkSpec : Spec [i64, i64] [i64] :=
  fun (rk, kind, ()) m Q _ => Q (if rk == 0#64 then kind else rk, ()) m

/-- `json_max_u64(a, b)` spec. -/
def jsonMaxU64Spec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ => Q (if b < a then a else b, ()) m

/-- `json_scan_core(buf, len, work, work_cap, out_stats, write_stats)` spec. -/
def jsonScanCoreSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (srcPtr, srcLen, workPtr, workCap, outPtr, writeStats, ()) m Q _ =>
    ∃ (src wb : List UInt8) (R : Mem 64 → Prop),
      srcLen.toNat ≤ src.length ∧ srcLen.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
      workCap.toNat ≤ wb.length ∧ wb.length ≤ 2 ^ 64 ∧
      ((writeStats = 0#64 ∧ (bytes srcPtr src ⋆ bytes workPtr wb ⋆ R) m ∧
        ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
          rc = (if (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat)).isSome
                then 1#64 else 0#64) →
          (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R) m' → Q (rc, ()) m') ∨
       (writeStats ≠ 0#64 ∧ ∃ outBs : List UInt8, 24 ≤ outBs.length ∧ outBs.length ≤ 2 ^ 64 ∧
         (bytes srcPtr src ⋆ bytes workPtr wb ⋆ bytes outPtr outBs ⋆ R) m ∧
         ∀ (rc : BitVec 64) (wb' outBs' : List UInt8) (m' : Mem 64),
           wb'.length = wb.length → outBs'.length = outBs.length →
           (match jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat) with
            | some (vc, md, rk) => rc = 1#64 ∧ outBs'.take 24 =
                bytesOf (t := i64) [BitVec.ofNat 64 vc, BitVec.ofNat 64 md, BitVec.ofNat 64 rk]
            | none => rc = 0#64 ∧ outBs' = outBs) →
           (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ bytes outPtr outBs' ⋆ R) m' → Q (rc, ()) m'))

/-- `json_validate_bytes(buf, len, work, work_cap)` spec. -/
def jsonValidateBytesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (srcPtr, srcLen, workPtr, workCap, ()) m Q _ =>
    ∃ (src wb : List UInt8) (R : Mem 64 → Prop),
      srcLen.toNat ≤ src.length ∧ srcLen.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
      workCap.toNat ≤ wb.length ∧ wb.length ≤ 2 ^ 64 ∧
      (bytes srcPtr src ⋆ bytes workPtr wb ⋆ R) m ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        rc = (if (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat)).isSome
              then 1#64 else 0#64) →
        (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R) m' → Q (rc, ()) m'

/-- `json_scan_stats(buf, len, work, work_cap, out_stats)` spec. -/
def jsonScanStatsSpec_fn : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (srcPtr, srcLen, workPtr, workCap, outPtr, ()) m Q _ =>
    ∃ (src wb outBs : List UInt8) (R : Mem 64 → Prop),
      srcLen.toNat ≤ src.length ∧ srcLen.toNat < 2 ^ 64 - 1 ∧ src.length ≤ 2 ^ 64 ∧
      workCap.toNat ≤ wb.length ∧ wb.length ≤ 2 ^ 64 ∧
      24 ≤ outBs.length ∧ outBs.length ≤ 2 ^ 64 ∧
      (bytes srcPtr src ⋆ bytes workPtr wb ⋆ bytes outPtr outBs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (wb' outBs' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → outBs'.length = outBs.length →
        (match jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat) with
         | some (vc, md, rk) => rc = 1#64 ∧ outBs'.take 24 =
             bytesOf (t := i64) [BitVec.ofNat 64 vc, BitVec.ofNat 64 md, BitVec.ofNat 64 rk]
         | none => rc = 0#64 ∧ outBs' = outBs) →
        (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ bytes outPtr outBs' ⋆ R) m' → Q (rc, ()) m'

end

public section

theorem bv64_add_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt; have hb := b.isLt; rw [BitVec.toNat_sub]; omega

theorem bv64_u8_ofNat_id {b : BitVec 64} (hb : b.toNat < 256) :
    (UInt8.ofNat b.toNat).toNat = b.toNat := by
  simp [UInt8.ofNat, Nat.mod_eq_of_lt hb]

theorem u8_load_take {src : List UInt8} {n i : Nat} (hn : n ≤ src.length) (hi : i < n) :
    (src.take n)[i]'(by simp [List.length_take_of_le hn]; exact hi) = src[i]'(by omega) :=
  List.getElem_take

theorem bv64_load_setWidth_lt (b : UInt8) :
    (BitVec.setWidth 64 b.toBitVec).toNat < 256 := by
  have := b.toNat_lt; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact this

theorem bv64_load_u8_ofNat (b : UInt8) :
    UInt8.ofNat (BitVec.setWidth 64 b.toBitVec).toNat = b := by
  apply UInt8.toNat_inj.mp
  have := b.toNat_lt
  simp only [UInt8.ofNat, UInt8.toNat_ofBitVec, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp

theorem optPos_ne_err {p : Nat} (hp : p < 2 ^ 64 - 1) :
    jsonOptPosVal (some p) ≠ 0xffffffffffffffff#64 := by
  intro h; have := congrArg BitVec.toNat h
  simp only [jsonOptPosVal, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this; omega

theorem optPos_toNat {p : Nat} (hp : p < 2 ^ 64 - 1) :
    (jsonOptPosVal (some p)).toNat = p := by
  simp [jsonOptPosVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)]

theorem bv64_eq_ofNat {n : Nat} (hn : n < 2 ^ 64) {x : BitVec 64} (hx : x.toNat = n) :
    x = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by simp [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])

theorem u8_setWidth1_toBytes (v : UInt8) :
    Int.toBytes 1 (BitVec.setWidth 8 (BitVec.ofNat 64 v.toNat)).toInt = [v] := by
  have hv := v.toNat_lt
  have h8 : BitVec.setWidth 8 (BitVec.ofNat 64 v.toNat) = BitVec.ofNat 8 v.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [h8]
  have hmod : ((BitVec.ofNat 8 v.toNat).toInt % 256).toNat = v.toNat := by
    simp only [BitVec.toInt_eq_msb_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]; split <;> omega
  simp only [Int.toBytes, Int.take, show (2 : Int) ^ 8 = 256 by decide, hmod]
  exact congrArg (· :: []) (UInt8.toNat_inj.mp (by simp))

theorem bytesOf_three_i64 (a b c : BitVec 64) :
    bytesOf (t := i64) [a, b, c] =
      Int.toBytes 8 a.toInt ++ Int.toBytes 8 b.toInt ++ Int.toBytes 8 c.toInt := by
  simp only [bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, toBits]
  rw [show i64.bytes = 8 from rfl, show 8 * 8 = 64 from rfl, BitVec.setWidth_eq,
    BitVec.setWidth_eq, BitVec.setWidth_eq, List.append_assoc]

theorem u8_load_iff_eq {src : List UInt8} {len pos : BitVec 64} {k : Nat} {v : UInt8}
    (hlen : len.toNat ≤ src.length) (_hltMax : len.toNat < 2 ^ 64 - 1)
    (hk : pos.toNat + k < len.toNat)
    (hkBv : (pos + BitVec.ofNat 64 k).toNat = pos.toNat + k) :
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (pos + BitVec.ofNat 64 k).toNat).take 1))) = BitVec.ofNat 64 v.toNat) ↔
      (src.take len.toNat)[pos.toNat + k]'(by rw [List.length_take_of_le hlen]; exact hk) = v := by
  have hidx : pos.toNat + k < src.length := by omega
  rw [FC.ofInt_ofBytes_take1 src (pos + BitVec.ofNat 64 k).toNat (by rw [hkBv]; exact hidx),
    u8_load_take hlen hk]
  have hu := src[(pos + BitVec.ofNat 64 k).toNat].toNat_lt
  constructor
  · intro h; apply UInt8.toNat_inj.mp; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := v.toNat_lt; omega)] at this
    simpa [hkBv] using this
  · intro h; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := v.toNat_lt; omega)]
    simp [hkBv, h]

theorem u8_of_ofInt (src : List UInt8) (i : Nat) (hi : i < src.length) :
    UInt8.ofNat (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1)))).toNat =
      src[i]'hi := by
  rw [FC.ofInt_ofBytes_take1 src i hi, bv64_load_u8_ofNat]

theorem u8_of_ofInt_mod (src : List UInt8) (i : Nat) (hi : i < src.length) :
    UInt8.ofNat ((BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))).toNat % 2 ^ 64) =
      src[i]'hi := by
  simpa [BitVec.toNat_setWidth] using u8_of_ofInt src i hi

theorem u8_load_toNat (src : List UInt8) (i : Nat) (hi : i < src.length) :
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1)))).toNat =
      (src[i]'hi).toNat := by
  rw [FC.ofInt_ofBytes_take1 src i hi, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := src[i].toNat_lt; omega)]
  rfl

theorem u8_load_toNat_mod (src : List UInt8) (i : Nat) (hi : i < src.length) :
    (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))).toNat % 2 ^ 64 =
      (src[i]'hi).toNat := by
  simpa [BitVec.toNat_setWidth] using u8_load_toNat src i hi

theorem u8_load_eq_of {bs src : List UInt8} {len i : Nat}
    (hbs : bs = src.take len) (hlen : len ≤ src.length) (hi : i < len) :
    bs[i]'(by rw [hbs, List.length_take_of_le hlen]; exact hi) =
      src[i]'(Nat.lt_of_lt_of_le hi hlen) := by
  subst hbs; exact u8_load_take hlen hi

theorem u8_load_eq_iff (src : List UInt8) (i : Nat) (hi : i < src.length)
    (k : Nat) (hk : k < 256) :
    BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))) = BitVec.ofNat 64 k ↔
      src[i]'hi = UInt8.ofNat k := by
  constructor
  · intro h; apply UInt8.toNat_inj.mp
    have := congrArg BitVec.toNat h
    rw [u8_load_toNat src i hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp [this, Nat.mod_eq_of_lt hk]
  · intro h
    rw [FC.ofInt_ofBytes_take1 src i hi]
    apply bv64_eq_ofNat (by omega)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := src[i].toNat_lt; omega), h]
    simp [Nat.mod_eq_of_lt hk]

theorem bv64_add_one_toNat {n : Nat} (hn : n + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 n + 1#64).toNat = n + 1 := by
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

theorem bv64_add_const_toNat {p : BitVec 64} {k : Nat} (hk : p.toNat + k < 2 ^ 64)
    (hkLt : k < 2 ^ 64) : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt, Nat.mod_eq_of_lt hk]

theorem bv64_add_const_eq {p : BitVec 64} {k : Nat} (hk : p.toNat + k < 2 ^ 64)
    (hkLt : k < 2 ^ 64) : p + BitVec.ofNat 64 k = BitVec.ofNat 64 (p.toNat + k) :=
  bv64_eq_ofNat hk (bv64_add_const_toNat hk hkLt)

theorem bv64_add1_toNat {p : BitVec 64} (hp : p.toNat + 1 < 2 ^ 64) :
    (p + 1#64).toNat = p.toNat + 1 :=
  bv64_add_const_toNat hp (by decide)

theorem bv64_add1_eq {p : BitVec 64} (hp : p.toNat + 1 < 2 ^ 64) :
    p + 1#64 = BitVec.ofNat 64 (p.toNat + 1) :=
  bv64_add_const_eq hp (by decide)

theorem bv64_sub_le_iff {len p : BitVec 64} {k : Nat} (hp : p.toNat ≤ len.toNat) (hk : k < 2 ^ 64) :
    (len - p ≤ BitVec.ofNat 64 k) ↔ len.toNat - p.toNat ≤ k := by
  rw [BitVec.le_def, bv64_sub_toNat hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem bv64_sub_lt_iff {len p : BitVec 64} {k : Nat} (hp : p.toNat ≤ len.toNat) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k < len - p) ↔ k < len.toNat - p.toNat := by
  rw [BitVec.lt_def, bv64_sub_toNat hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem jsonExpDigitPos_le (bs : List UInt8) (p : Nat) :
    jsonExpDigitPos bs p ≤ p + 2 := by
  unfold jsonExpDigitPos; split <;> (try split) <;> omega

private theorem bv64_u8_beq_iff {b : BitVec 64} (hb : b.toNat < 256) (k : UInt8) :
    (UInt8.ofNat b.toNat == k) = (b == BitVec.ofNat 64 k.toNat) := by
  apply Bool.eq_iff_iff.mpr
  have hk := k.toNat_lt
  simp only [beq_iff_eq]
  rw [← UInt8.toNat_inj, bv64_u8_ofNat_id hb]
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h
  · intro h; have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this

private theorem bv64_u8_le_iff {b : BitVec 64} (hb : b.toNat < 256) (k : UInt8) :
    (k ≤ UInt8.ofNat b.toNat ↔ k.toNat ≤ b.toNat) ∧
    (UInt8.ofNat b.toNat ≤ k ↔ b.toNat ≤ k.toNat) := by
  simp [UInt8.le_iff_toNat_le, bv64_u8_ofNat_id hb]

theorem eq_false_of_ite_bv {b : Bool} (h : (if b then (1#64 : BitVec 64) else 0#64) = 0#64) :
    b = false := by cases b <;> simp_all

theorem eq_true_of_ite_bv {b : Bool} (h : (if b then (1#64 : BitVec 64) else 0#64) ≠ 0#64) :
    b = true := by cases b <;> simp_all

theorem jsonIsWs_wp (Γ : Env) :
    ∀ xs m Q X, jsonIsWsSpec xs m Q X → Func.wp Γ json_is_ws_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X ⟨hb, hQ⟩; unfold Func.wp json_is_ws_body
  have heq : isJsonWs (UInt8.ofNat b.toNat) =
      (b == 32#64 || b == 9#64 || b == 10#64 || b == 13#64) := by
    simp only [isJsonWs, bv64_u8_beq_iff hb]; rfl
  rw [heq] at hQ
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      first
      | (have h1 : b = 32#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b = 9#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b = 10#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b = 13#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b ≠ 32#64 := by grind
         have h2 : b ≠ 9#64 := by grind
         have h3 : b ≠ 10#64 := by grind
         have h4 : b ≠ 13#64 := by grind
         simpa [h1, h2, h3, h4] using hQ)

theorem jsonIsDigit_wp (Γ : Env) :
    ∀ xs m Q X, jsonIsDigitSpec xs m Q X → Func.wp Γ json_is_digit_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X ⟨hb, hQ⟩; unfold Func.wp json_is_digit_body
  have h0 := bv64_u8_ofNat_id hb
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      by_cases hd : isAsciiDigit (UInt8.ofNat b.toNat) = true
      · simp only [hd, ↓reduceIte] at hQ
        simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, h0]
          at hd
        grind
      · have hdf : isAsciiDigit (UInt8.ofNat b.toNat) = false := Bool.eq_false_iff.mpr hd
        simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hQ
        simp only [isAsciiDigit, Bool.and_eq_false_iff, decide_eq_false_iff_not,
          UInt8.le_iff_toNat_le, h0] at hdf
        grind

theorem jsonIsHex_wp (Γ : Env) :
    ∀ xs m Q X, jsonIsHexSpec xs m Q X → Func.wp Γ json_is_hex_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X ⟨hb, hQ⟩; unfold Func.wp json_is_hex_body
  have h0 := bv64_u8_ofNat_id hb
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      have hi : isAsciiHex (UInt8.ofNat b.toNat) =
          (decide (48 ≤ b.toNat ∧ b.toNat ≤ 57) || decide (65 ≤ b.toNat ∧ b.toNat ≤ 70) ||
           decide (97 ≤ b.toNat ∧ b.toNat ≤ 102)) := by
        simp [isAsciiHex, isAsciiDigit, UInt8.le_iff_toNat_le, h0]
      by_cases hx : isAsciiHex (UInt8.ofNat b.toNat) = true
      · simp only [hx, ↓reduceIte] at hQ; rw [hi] at hx
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hx; grind
      · have hxf : isAsciiHex (UInt8.ofNat b.toNat) = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte] at hQ; rw [hi] at hxf
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hxf; grind

theorem jsonIsSimpleEsc_wp (Γ : Env) :
    ∀ xs m Q X, jsonIsSimpleEscSpec xs m Q X →
      Func.wp Γ json_is_simple_esc_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X ⟨hb, hQ⟩; unfold Func.wp json_is_simple_esc_body
  have heq : isJsonSimpleEsc (UInt8.ofNat b.toNat) =
      (b == 34#64 || b == 92#64 || b == 47#64 || b == 98#64 ||
       b == 102#64 || b == 110#64 || b == 114#64 || b == 116#64) := by
    simp only [isJsonSimpleEsc, bv64_u8_beq_iff hb]; rfl
  rw [heq] at hQ
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      first
      | (have h1 : b = 34#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b = 92#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b = 47#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b = 98#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b = 102#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b = 110#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b = 114#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b = 116#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b ≠ 34#64 := by grind
         have h2 : b ≠ 92#64 := by grind
         have h3 : b ≠ 47#64 := by grind
         have h4 : b ≠ 98#64 := by grind
         have h5 : b ≠ 102#64 := by grind
         have h6 : b ≠ 110#64 := by grind
         have h7 : b ≠ 114#64 := by grind
         have h8 : b ≠ 116#64 := by grind
         simpa [h1, h2, h3, h4, h5, h6, h7, h8] using hQ)

theorem jsonIsExpCh_wp (Γ : Env) :
    ∀ xs m Q X, jsonIsExpChSpec xs m Q X → Func.wp Γ json_is_exp_ch_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X ⟨hb, hQ⟩; unfold Func.wp json_is_exp_ch_body
  have heq : (UInt8.ofNat b.toNat == 0x65 || UInt8.ofNat b.toNat == 0x45) =
      (b == 101#64 || b == 69#64) := by
    simp only [bv64_u8_beq_iff hb]; rfl
  rw [heq] at hQ
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      first
      | (have h1 : b = 101#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b = 69#64 := by grind
         simpa [h1] using hQ)
      | (have h1 : b ≠ 101#64 := by grind
         have h2 : b ≠ 69#64 := by grind
         simpa [h1, h2] using hQ)

theorem jsonUtf8Step_wp (Γ : Env) :
    ∀ xs m Q X, jsonUtf8StepSpec xs m Q X → Func.wp Γ json_utf8_step_body xs m Q X := by
  rintro ⟨st, b, ⟨⟩⟩ mem Q X ⟨hst, hb, hQ⟩; unfold Func.wp json_utf8_step_body
  sym =>
    fsteps_nogrp
    tactic =>
      have hsEq : st = BitVec.ofNat 64 st.toNat := by simp
      have hc0 : c0Utf8ByteClass b = BitVec.ofNat 64 (utf8ByteClass (UInt8.ofNat b.toNat)) := by
        simpa [Nat.mod_eq_of_lt hb] using c0Utf8ByteClass_eq (UInt8.ofNat b.toNat)
      have hcl : (c0Utf8ByteClass b).toNat < 12 := by
        rw [hc0, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans (utf8ByteClass_lt _) (by decide))]
        exact utf8ByteClass_lt _
      have hd0 := c0Utf8DfaStep_eq hst (utf8ByteClass_lt (UInt8.ofNat b.toNat))
      rw [← hsEq, ← hc0] at hd0; change Q (c0StepRaw st (c0ByteClsRaw b), ()) mem
      rw [c0ByteClsRaw_eq b hb, c0StepRaw_eq hst hcl, hd0]; exact hQ

theorem jsonAtomKind_wp (Γ : Env) :
    ∀ xs m Q X, jsonAtomKindSpec xs m Q X → Func.wp Γ json_atom_kind_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X hQ; dsimp only [jsonAtomKindSpec] at hQ; unfold Func.wp json_atom_kind_body
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      first
      | (have h1 : b = 34#64 := by grind
         simpa [h1, jsonKindStr] using hQ)
      | (have h1 : b ≠ 34#64 := by grind
         have h2 : b = 116#64 := by grind
         simpa [h1, h2, jsonKindBool] using hQ)
      | (have h1 : b ≠ 34#64 := by grind
         have h2 : b ≠ 116#64 := by grind
         have h3 : b = 102#64 := by grind
         simpa [h1, h2, h3, jsonKindBool] using hQ)
      | (have h1 : b ≠ 34#64 := by grind
         have h2 : b ≠ 116#64 := by grind
         have h3 : b ≠ 102#64 := by grind
         have h4 : b = 110#64 := by grind
         simpa [h1, h2, h3, h4, jsonKindNull] using hQ)
      | (have h1 : b ≠ 34#64 := by grind
         have h2 : b ≠ 116#64 := by grind
         have h3 : b ≠ 102#64 := by grind
         have h4 : b ≠ 110#64 := by grind
         simpa [h1, h2, h3, h4, jsonKindNum] using hQ)

theorem jsonNextRk_wp (Γ : Env) :
    ∀ xs m Q X, jsonNextRkSpec xs m Q X → Func.wp Γ json_next_rk_body xs m Q X := by
  rintro ⟨rk, kind, ⟨⟩⟩ mem Q X hQ; dsimp only [jsonNextRkSpec] at hQ
  unfold Func.wp json_next_rk_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have h : rk = 0#64 := by grind
        simpa [h] using hQ
    · tactic =>
        have h : rk ≠ 0#64 := by grind
        simpa [h] using hQ

theorem jsonMaxU64_wp (Γ : Env) :
    ∀ xs m Q X, jsonMaxU64Spec xs m Q X → Func.wp Γ json_max_u64_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ; dsimp only [jsonMaxU64Spec] at hQ
  unfold Func.wp json_max_u64_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have h : b < a := by grind
        simpa [h] using hQ
    · tactic =>
        have h : ¬ b < a := by grind
        simpa [h] using hQ

private theorem jsonSkipWhile_wp {pred : UInt8 → Bool} {fnSym : String}
    {fnBody : Func [i64, i64, i64] [i64]} {fnSpec : Spec [i64] [i64]} {Γ : Env}
    (hPred : Γ.Has fnSym fnSpec)
    (hSpec : ∀ b m Q X, fnSpec (b, ()) m Q X ↔
      b.toNat < 256 ∧ Q (if pred (UInt8.ofNat b.toNat) then 1#64 else 0#64, ()) m)
    (hCall : fnBody = json_skip_ws_body ∧ pred = isJsonWs ∧ fnSym = "json_is_ws" ∨
             fnBody = json_skip_digits_body ∧ pred = isAsciiDigit ∧ fnSym = "json_is_digit") :
    ∀ xs m Q X, (fun (bufPtr, len, pos, ()) m Q _ =>
      ∃ (src : List UInt8) (R : Mem 64 → Prop),
        len.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ pos.toNat ≤ len.toNat ∧
        (bytes bufPtr src ⋆ R) m ∧
        Q (BitVec.ofNat 64 (jsonSkipWhileLoop pred (src.take len.toNat)
          ((src.take len.toNat).length - pos.toNat) pos.toNat), ()) m) xs m Q X →
      Func.wp Γ fnBody xs m Q X := by
  rintro ⟨bufPtr, len, pos, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hfit, hpos, hm, hQ⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : List UInt8, bs = src.take len.toNat := ⟨_, rfl⟩
  rw [← hbs] at hQ
  have hbsLen : bs.length = len.toNat := by rw [hbs]; exact List.length_take_of_le hlen
  have hP : Γ.Has fnSym ((fun (b, ()) m Q _ =>
      b.toNat < 256 ∧ Q (if pred (UInt8.ofNat b.toNat) then 1#64 else 0#64, ()) m) :
      Spec [i64] [i64]) := fun ⟨b, ⟨⟩⟩ m' Q' X' h => hPred _ _ _ _ ((hSpec b m' Q' X').mpr h)
  rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · unfold Func.wp json_skip_ws_body
    sym =>
      fsteps_nogrp; tactic =>
        refine wp_loop_inv (ts := [i64]) (fun (pCur, ()) m => m = mem ∧ pCur.toNat ≤ len.toNat ∧
            jsonSkipWhileLoop isJsonWs bs (bs.length - pos.toNat) pos.toNat =
              jsonSkipWhileLoop isJsonWs bs (bs.length - pCur.toNat) pCur.toNat)
          (fun (pCur, ()) _ => len.toNat - pCur.toNat)
          (fun _ _ => by sym => fsteps; tactic => exact ⟨rfl, hpos, rfl⟩)
          (fun _ ⟨pCur, ⟨⟩⟩ m hi _ => by
            rcases hi with ⟨rfl, hpLe, hloopEq⟩; dsimp only
            sym =>
              fsteps_nogrp
              · fcall hP
                · fsteps_nogrp
                  · tactic =>
                      have hpLt : pCur.toNat < len.toNat := by
                        have hlt : pCur < len := by assumption
                        exact BitVec.lt_def.mp hlt
                      have hidx : pCur.toNat < src.length := by omega
                      have hbEq : bs[pCur.toNat]'(by rw [hbsLen]; exact hpLt) =
                          src[pCur.toNat]'hidx := u8_load_eq_of hbs hlen hpLt
                      have hstep := jsonSkipWhileLoop_step isJsonWs bs pCur.toNat
                        (by rw [hbsLen]; exact hpLt)
                      have hws : isJsonWs bs[pCur.toNat] = false := by
                        refine eq_false_of_ite_bv ?_
                        try dsimp +zetaDelta only at hc
                        simp only [u8_of_ofInt_mod src pCur.toNat hidx, ← hbEq] at hc
                        exact hc
                      simp only [hws, Bool.false_eq_true, ↓reduceIte] at hstep
                      rw [hloopEq, hstep] at hQ
                      simpa [BitVec.ofNat_toNat] using hQ
                  · tactic =>
                      have hpLt : pCur.toNat < len.toNat := by
                        have hlt : pCur < len := by assumption
                        exact BitVec.lt_def.mp hlt
                      have hp1 : (pCur + 1#64).toNat = pCur.toNat + 1 :=
                        bv64_add1_toNat (by have := len.isLt; omega)
                      rw [hp1]; omega
                  · tactic =>
                      have hpLt : pCur.toNat < len.toNat := by
                        have hlt : pCur < len := by assumption
                        exact BitVec.lt_def.mp hlt
                      have hidx : pCur.toNat < src.length := by omega
                      have hbEq : bs[pCur.toNat]'(by rw [hbsLen]; exact hpLt) =
                          src[pCur.toNat]'hidx := u8_load_eq_of hbs hlen hpLt
                      have hp1 : (pCur + 1#64).toNat = pCur.toNat + 1 :=
                        bv64_add1_toNat (by have := len.isLt; omega)
                      have hstep := jsonSkipWhileLoop_step isJsonWs bs pCur.toNat
                        (by rw [hbsLen]; exact hpLt)
                      have hws : isJsonWs bs[pCur.toNat] = true := by
                        refine eq_true_of_ite_bv ?_
                        try dsimp +zetaDelta only at hc
                        simp only [u8_of_ofInt_mod src pCur.toNat hidx, ← hbEq] at hc
                        exact hc
                      simp only [hws, ↓reduceIte] at hstep
                      exact ⟨rfl, by rw [hp1]; omega, by rw [hloopEq, hstep, hp1]⟩
                all_goals try tactic => exact bv64_load_setWidth_lt _
              · tactic =>
                  have hpEq : pCur.toNat = len.toNat := by
                    have hnlt : ¬ pCur < len := by assumption
                    rw [BitVec.lt_def] at hnlt; omega
                  have hstep : jsonSkipWhileLoop isJsonWs bs (bs.length - pCur.toNat) pCur.toNat =
                      pCur.toNat := by
                    rw [hbsLen, hpEq, Nat.sub_self]; simp [jsonSkipWhileLoop]
                  rw [hloopEq, hstep] at hQ
                  simpa [BitVec.ofNat_toNat] using hQ)
  · unfold Func.wp json_skip_digits_body
    sym =>
      fsteps_nogrp; tactic =>
        refine wp_loop_inv (ts := [i64]) (fun (pCur, ()) m => m = mem ∧ pCur.toNat ≤ len.toNat ∧
            jsonSkipWhileLoop isAsciiDigit bs (bs.length - pos.toNat) pos.toNat =
              jsonSkipWhileLoop isAsciiDigit bs (bs.length - pCur.toNat) pCur.toNat)
          (fun (pCur, ()) _ => len.toNat - pCur.toNat)
          (fun _ _ => by sym => fsteps; tactic => exact ⟨rfl, hpos, rfl⟩)
          (fun _ ⟨pCur, ⟨⟩⟩ m hi _ => by
            rcases hi with ⟨rfl, hpLe, hloopEq⟩; dsimp only
            sym =>
              fsteps_nogrp
              · fcall hP
                · fsteps_nogrp
                  · tactic =>
                      have hpLt : pCur.toNat < len.toNat := by
                        have hlt : pCur < len := by assumption
                        exact BitVec.lt_def.mp hlt
                      have hidx : pCur.toNat < src.length := by omega
                      have hbEq : bs[pCur.toNat]'(by rw [hbsLen]; exact hpLt) =
                          src[pCur.toNat]'hidx := u8_load_eq_of hbs hlen hpLt
                      have hstep := jsonSkipWhileLoop_step isAsciiDigit bs pCur.toNat
                        (by rw [hbsLen]; exact hpLt)
                      have hws : isAsciiDigit bs[pCur.toNat] = false := by
                        refine eq_false_of_ite_bv ?_
                        try dsimp +zetaDelta only at hc
                        simp only [u8_of_ofInt_mod src pCur.toNat hidx, ← hbEq] at hc
                        exact hc
                      simp only [hws, Bool.false_eq_true, ↓reduceIte] at hstep
                      rw [hloopEq, hstep] at hQ
                      simpa [BitVec.ofNat_toNat] using hQ
                  · tactic =>
                      have hpLt : pCur.toNat < len.toNat := by
                        have hlt : pCur < len := by assumption
                        exact BitVec.lt_def.mp hlt
                      have hp1 : (pCur + 1#64).toNat = pCur.toNat + 1 :=
                        bv64_add1_toNat (by have := len.isLt; omega)
                      rw [hp1]; omega
                  · tactic =>
                      have hpLt : pCur.toNat < len.toNat := by
                        have hlt : pCur < len := by assumption
                        exact BitVec.lt_def.mp hlt
                      have hidx : pCur.toNat < src.length := by omega
                      have hbEq : bs[pCur.toNat]'(by rw [hbsLen]; exact hpLt) =
                          src[pCur.toNat]'hidx := u8_load_eq_of hbs hlen hpLt
                      have hp1 : (pCur + 1#64).toNat = pCur.toNat + 1 :=
                        bv64_add1_toNat (by have := len.isLt; omega)
                      have hstep := jsonSkipWhileLoop_step isAsciiDigit bs pCur.toNat
                        (by rw [hbsLen]; exact hpLt)
                      have hws : isAsciiDigit bs[pCur.toNat] = true := by
                        refine eq_true_of_ite_bv ?_
                        try dsimp +zetaDelta only at hc
                        simp only [u8_of_ofInt_mod src pCur.toNat hidx, ← hbEq] at hc
                        exact hc
                      simp only [hws, ↓reduceIte] at hstep
                      exact ⟨rfl, by rw [hp1]; omega, by rw [hloopEq, hstep, hp1]⟩
                all_goals try tactic => exact bv64_load_setWidth_lt _
              · tactic =>
                  have hpEq : pCur.toNat = len.toNat := by
                    have hnlt : ¬ pCur < len := by assumption
                    rw [BitVec.lt_def] at hnlt; omega
                  have hstep : jsonSkipWhileLoop isAsciiDigit bs (bs.length - pCur.toNat)
                      pCur.toNat = pCur.toNat := by
                    rw [hbsLen, hpEq, Nat.sub_self]; simp [jsonSkipWhileLoop]
                  rw [hloopEq, hstep] at hQ
                  simpa [BitVec.ofNat_toNat] using hQ)

theorem jsonSkipWs_wp (Γ : Env) (hWs : Γ.Has "json_is_ws" jsonIsWsSpec) :
    ∀ xs m Q X, jsonSkipWsSpec xs m Q X → Func.wp Γ json_skip_ws_body xs m Q X :=
  jsonSkipWhile_wp hWs (fun _ _ _ _ => Iff.rfl) (Or.inl ⟨rfl, rfl, rfl⟩)

theorem jsonSkipDigits_wp (Γ : Env) (hDig : Γ.Has "json_is_digit" jsonIsDigitSpec) :
    ∀ xs m Q X, jsonSkipDigitsSpec xs m Q X → Func.wp Γ json_skip_digits_body xs m Q X :=
  jsonSkipWhile_wp hDig (fun _ _ _ _ => Iff.rfl) (Or.inr ⟨rfl, rfl, rfl⟩)

theorem jsonScanFrac_wp (Γ : Env) (hDig : Γ.Has "json_is_digit" jsonIsDigitSpec)
    (hSkipDig : Γ.Has "json_skip_digits" jsonSkipDigitsSpec) :
    ∀ xs m Q X, jsonScanFracSpec xs m Q X → Func.wp Γ json_scan_frac_body xs m Q X := by
  rintro ⟨bufPtr, len, p2, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hltMax, hfit, hp2, hm, hQ⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : List UInt8, bs = src.take len.toNat := ⟨_, rfl⟩
  rw [← hbs] at hQ
  have hbsLen : bs.length = len.toNat := by rw [hbs]; exact List.length_take_of_le hlen
  unfold Func.wp json_scan_frac_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hle : len ≤ p2 := by assumption
        rw [BitVec.le_def] at hle
        have hnot : ¬ p2.toNat < bs.length := by rw [hbsLen]; omega
        unfold jsonScanFracAt at hQ; simp only [hnot, ↓reduceDIte, jsonOptPosVal] at hQ
        simpa [BitVec.ofNat_toNat] using hQ
    · tactic =>
        have hp2Lt : p2.toNat < len.toNat := by
          have hn : ¬ len ≤ p2 := by assumption
          rw [BitVec.le_def] at hn; omega
        have hidx : p2.toNat < src.length := by omega
        have hbEq : bs[p2.toNat]'(by rw [hbsLen]; exact hp2Lt) = src[p2.toNat]'hidx :=
          u8_load_eq_of hbs hlen hp2Lt
        have h2b : p2.toNat < bs.length := by rw [hbsLen]; exact hp2Lt
        have hneBv : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
            ((src.drop p2.toNat).take 1))) ≠ 46#64 := by assumption
        have hne46 : bs[p2.toNat]'h2b ≠ 0x2e := by
          rw [hbEq]; exact (mt (u8_load_eq_iff src p2.toNat hidx 46 (by decide)).mpr) hneBv
        unfold jsonScanFracAt at hQ
        simp only [h2b, ↓reduceDIte, beq_false_of_ne hne46, jsonOptPosVal] at hQ
        simpa [BitVec.ofNat_toNat] using hQ
    · tactic =>
        have hp2Lt : p2.toNat < len.toNat := by
          have hn : ¬ len ≤ p2 := by assumption
          rw [BitVec.le_def] at hn; omega
        have hidx : p2.toNat < src.length := by omega
        have hbEq : bs[p2.toNat]'(by rw [hbsLen]; exact hp2Lt) = src[p2.toNat]'hidx :=
          u8_load_eq_of hbs hlen hp2Lt
        have h2b : p2.toNat < bs.length := by rw [hbsLen]; exact hp2Lt
        have hle : len - p2 ≤ 1#64 := by assumption
        have hsub : len.toNat - p2.toNat ≤ 1 := (bv64_sub_le_iff hp2 (by decide)).mp hle
        have hn3 : ¬ p2.toNat + 1 < bs.length := by rw [hbsLen]; omega
        have h46bv : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
            ((src.drop p2.toNat).take 1))) = 46#64 := by
          dsimp +zetaDelta only at *; exact by assumption
        have h46 : bs[p2.toNat]'h2b = 0x2e := by
          rw [hbEq]; exact (u8_load_eq_iff src p2.toNat hidx 46 (by decide)).mp h46bv
        unfold jsonScanFracAt at hQ; simp only [h2b, ↓reduceDIte, h46, hn3, jsonOptPosVal] at hQ
        exact hQ
    · tactic =>
        have hp2Lt : p2.toNat < len.toNat := by
          have hn : ¬ len ≤ p2 := by assumption
          rw [BitVec.le_def] at hn; omega
        have hidx : p2.toNat < src.length := by omega
        have hbEq : bs[p2.toNat]'(by rw [hbsLen]; exact hp2Lt) = src[p2.toNat]'hidx :=
          u8_load_eq_of hbs hlen hp2Lt
        have h2b : p2.toNat < bs.length := by rw [hbsLen]; exact hp2Lt
        have hgt : ¬ (len - p2 ≤ 1#64) := by assumption
        have hsub : 1 < len.toNat - p2.toNat := by
          have := mt (bv64_sub_le_iff hp2 (by decide)).mpr hgt; exact Nat.lt_of_not_le this
        have hp21Lt : p2.toNat + 1 < len.toNat := by omega
        have hp21 : (p2 + 1#64).toNat = p2.toNat + 1 := bv64_add1_toNat (by omega)
        have hidx1 : p2.toNat + 1 < src.length := by omega
        have hbEq1 : bs[p2.toNat + 1]'(by rw [hbsLen]; exact hp21Lt) =
            src[p2.toNat + 1]'hidx1 := u8_load_eq_of hbs hlen hp21Lt
        have h46bv : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
            ((src.drop p2.toNat).take 1))) = 46#64 := by
          dsimp +zetaDelta only at *; exact by assumption
        have h46 : bs[p2.toNat]'h2b = 0x2e := by
          rw [hbEq]; exact (u8_load_eq_iff src p2.toNat hidx 46 (by decide)).mp h46bv
        have h21b : p2.toNat + 1 < bs.length := by rw [hbsLen]; exact hp21Lt
        sym =>
          fcall hDig
          · fsteps_nogrp
            · tactic =>
                have hnotD : isAsciiDigit (bs[p2.toNat + 1]'h21b) = false := by
                  refine eq_false_of_ite_bv ?_
                  dsimp +zetaDelta only at hc
                  simp only [hp21, u8_of_ofInt_mod src _ hidx1, ← hbEq1] at hc
                  exact hc
                unfold jsonScanFracAt at hQ
                simp only [h2b, h21b, ↓reduceDIte, h46, hnotD, jsonOptPosVal] at hQ
                exact hQ
            · fcall hSkipDig
              · fsteps
                · tactic =>
                    have hdigT : isAsciiDigit (bs[p2.toNat + 1]'h21b) = true := by
                      refine eq_true_of_ite_bv ?_
                      dsimp +zetaDelta only at hc
                      simp only [hp21, u8_of_ofInt_mod src _ hidx1, ← hbEq1] at hc
                      exact hc
                    have hp22 : (p2 + 2#64).toNat = p2.toNat + 2 :=
                      bv64_add_const_toNat (by omega) (by decide)
                    unfold jsonScanFracAt at hQ
                    simp only [h2b, h21b, ↓reduceDIte, h46, hdigT, jsonOptPosVal] at hQ
                    rw [hbs] at hQ; simpa [hp22] using hQ
              all_goals tactic =>
                first
                | exact hlen
                | exact hfit
                | (rw [bv64_add_const_toNat (by omega) (by decide)]; omega)
          all_goals try tactic => exact bv64_load_setWidth_lt _

theorem jsonExpDigitPos_wp (Γ : Env) :
    ∀ xs m Q X, jsonExpDigitPosSpec xs m Q X → Func.wp Γ json_exp_digit_pos_body xs m Q X := by
  rintro ⟨bufPtr, len, p3, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hltMax, _hfit, hp3, _hm, hQ⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : List UInt8, bs = src.take len.toNat := ⟨_, rfl⟩
  rw [← hbs] at hQ
  have hbsLen : bs.length = len.toNat := by rw [hbs]; exact List.length_take_of_le hlen
  have hp3Len : p3.toNat < len.toNat := hp3
  have hlt64 : p3.toNat + 1 < 2 ^ 64 := by have := p3.isLt; omega
  unfold Func.wp json_exp_digit_pos_body
  refine wp_join_group
    (fun _ m => m = mem ∧ jsonExpDigitPos bs p3.toNat = p3.toNat + 1)
    (fun _ _ m ⟨rfl, hp5⟩ => by
      sym => fsteps; tactic =>
        simpa [hp5, bv64_add1_eq hlt64] using hQ)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · tactic =>
            have hgt : (1#64 : BitVec 64) < len - p3 := by assumption
            have hsub := (bv64_sub_lt_iff (Nat.le_of_lt hp3Len) (by decide)).mp hgt
            have hp31Lt : p3.toNat + 1 < len.toNat := by omega
            have hp31 : (p3 + 1#64).toNat = p3.toNat + 1 := bv64_add1_toNat hlt64
            have hp32 : p3 + 2#64 = BitVec.ofNat 64 (p3.toNat + 2) :=
              bv64_add_const_eq (by omega) (by decide)
            have h43 : bs[p3.toNat + 1]'(by rw [hbsLen]; exact hp31Lt) = 0x2b := by
              subst hbs; exact (u8_load_iff_eq hlen hltMax hp31Lt hp31).mp (by assumption)
            have h5p : p3.toNat + 1 < bs.length := by rw [hbsLen]; exact hp31Lt
            unfold jsonExpDigitPos at hQ; simp only [h5p, ↓reduceDIte] at hQ
            have h43eq : (bs[p3.toNat + 1]'h5p == 0x2b) = true := beq_iff_eq.mpr h43
            simp only [h43eq] at hQ
            simpa [hp32] using hQ
        · tactic =>
            have hgt : (1#64 : BitVec 64) < len - p3 := by assumption
            have hsub := (bv64_sub_lt_iff (Nat.le_of_lt hp3Len) (by decide)).mp hgt
            have hp31Lt : p3.toNat + 1 < len.toNat := by omega
            have hp31 : (p3 + 1#64).toNat = p3.toNat + 1 := bv64_add1_toNat hlt64
            have hp32 : p3 + 2#64 = BitVec.ofNat 64 (p3.toNat + 2) :=
              bv64_add_const_eq (by omega) (by decide)
            have h45 : bs[p3.toNat + 1]'(by rw [hbsLen]; exact hp31Lt) = 0x2d := by
              subst hbs; exact (u8_load_iff_eq hlen hltMax hp31Lt hp31).mp (by assumption)
            have h5p : p3.toNat + 1 < bs.length := by rw [hbsLen]; exact hp31Lt
            unfold jsonExpDigitPos at hQ; simp only [h5p, ↓reduceDIte] at hQ
            have h45eq : (bs[p3.toNat + 1]'h5p == 0x2d) = true := beq_iff_eq.mpr h45
            have h43ne : (bs[p3.toNat + 1]'h5p == 0x2b) = false :=
              beq_false_of_ne (by rw [h45]; decide)
            simp only [h43ne, h45eq] at hQ
            simpa [hp32] using hQ
        · tactic =>
            have hgt : (1#64 : BitVec 64) < len - p3 := by assumption
            have hsub := (bv64_sub_lt_iff (Nat.le_of_lt hp3Len) (by decide)).mp hgt
            have hp31Lt : p3.toNat + 1 < len.toNat := by omega
            have hp31 : (p3 + 1#64).toNat = p3.toNat + 1 := bv64_add1_toNat hlt64
            have hne43 : bs[p3.toNat + 1]'(by rw [hbsLen]; exact hp31Lt) ≠ 0x2b := fun h => by
              subst hbs
              exact (by assumption : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                ((src.drop (p3 + 1#64).toNat).take 1))) ≠ 43#64)
                ((u8_load_iff_eq hlen hltMax hp31Lt hp31).mpr h)
            have hne45 : bs[p3.toNat + 1]'(by rw [hbsLen]; exact hp31Lt) ≠ 0x2d := fun h => by
              subst hbs
              exact (by assumption : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                ((src.drop (p3 + 1#64).toNat).take 1))) ≠ 45#64)
                ((u8_load_iff_eq hlen hltMax hp31Lt hp31).mpr h)
            have h5p : p3.toNat + 1 < bs.length := by rw [hbsLen]; exact hp31Lt
            exact ⟨rfl, by unfold jsonExpDigitPos; simp [h5p, hne43, hne45]⟩
        · tactic =>
            have hno : ¬ p3.toNat + 1 < len.toNat := by
              have hle : ¬ (1#64 : BitVec 64) < len - p3 := by assumption
              have := mt (bv64_sub_lt_iff (Nat.le_of_lt hp3Len) (by decide)).mpr hle
              omega
            have h5p : ¬ p3.toNat + 1 < bs.length := by rw [hbsLen]; exact hno
            exact ⟨rfl, by unfold jsonExpDigitPos; simp [h5p]⟩)

theorem jsonScanExp_wp (Γ : Env) (hExp : Γ.Has "json_is_exp_ch" jsonIsExpChSpec)
    (hEdp : Γ.Has "json_exp_digit_pos" jsonExpDigitPosSpec)
    (hDig : Γ.Has "json_is_digit" jsonIsDigitSpec)
    (hSkipDig : Γ.Has "json_skip_digits" jsonSkipDigitsSpec) :
    ∀ xs m Q X, jsonScanExpSpec xs m Q X → Func.wp Γ json_scan_exp_body xs m Q X := by
  rintro ⟨bufPtr, len, p3, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hltMax, hfit, hp3, hm, hQ⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : List UInt8, bs = src.take len.toNat := ⟨_, rfl⟩
  rw [← hbs] at hQ
  have hbsLen : bs.length = len.toNat := by rw [hbs]; exact List.length_take_of_le hlen
  unfold Func.wp json_scan_exp_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hle : len ≤ p3 := by assumption
        rw [BitVec.le_def] at hle
        have hnot : ¬ p3.toNat < bs.length := by rw [hbsLen]; omega
        unfold jsonScanExpAt at hQ; simp only [hnot, ↓reduceDIte, jsonOptPosVal] at hQ
        simpa [BitVec.ofNat_toNat] using hQ
    · tactic =>
        have hp3Lt : p3.toNat < len.toNat := by
          have hn : ¬ len ≤ p3 := by assumption
          rw [BitVec.le_def] at hn; omega
        have hidx : p3.toNat < src.length := by omega
        have hbEq : bs[p3.toNat]'(by rw [hbsLen]; exact hp3Lt) = src[p3.toNat]'hidx :=
          u8_load_eq_of hbs hlen hp3Lt
        have h3b : p3.toNat < bs.length := by rw [hbsLen]; exact hp3Lt
        sym =>
          fcall hExp
          · fsteps_nogrp
            · tactic =>
                have hnExp : (bs[p3.toNat] == 0x65 || bs[p3.toNat] == 0x45) = false := by
                  refine eq_false_of_ite_bv ?_
                  dsimp +zetaDelta only at hc
                  simp only [u8_of_ofInt_mod src p3.toNat hidx, ← hbEq] at hc
                  exact hc
                unfold jsonScanExpAt at hQ
                simp only [h3b, ↓reduceDIte, hnExp, jsonOptPosVal] at hQ
                simpa [BitVec.ofNat_toNat] using hQ
            · tactic =>
                have hExpT : (bs[p3.toNat] == 0x65 || bs[p3.toNat] == 0x45) = true := by
                  refine eq_true_of_ite_bv ?_
                  dsimp +zetaDelta only at hc
                  simp only [u8_of_ofInt_mod src p3.toNat hidx, ← hbEq] at hc
                  exact hc
                have hle := jsonExpDigitPos_le bs p3.toNat
                have hp5lt64 : jsonExpDigitPos bs p3.toNat < 2 ^ 64 := by omega
                have hp5Nat : (BitVec.ofNat 64 (jsonExpDigitPos bs p3.toNat)).toNat =
                    jsonExpDigitPos bs p3.toNat := Nat.mod_eq_of_lt hp5lt64
                sym =>
                  fcall hEdp
                  · fsteps_nogrp
                    · tactic =>
                        rw [← hbs, Nat.mod_eq_of_lt hp5lt64] at hc
                        have hnot5 : ¬ jsonExpDigitPos bs p3.toNat < bs.length := by
                          rw [hbsLen]; omega
                        unfold jsonScanExpAt at hQ
                        simp only [h3b, ↓reduceDIte, hExpT, hnot5, jsonOptPosVal] at hQ
                        exact hQ
                    · tactic =>
                        rw [← hbs] at hc
                        rw [Nat.mod_eq_of_lt hp5lt64] at hc
                        have hp5Lt : jsonExpDigitPos bs p3.toNat < len.toNat := by omega
                        have hidx5 : jsonExpDigitPos bs p3.toNat < src.length := by omega
                        have hbEq5 : bs[jsonExpDigitPos bs p3.toNat]'(by rw [hbsLen]; exact hp5Lt) =
                            src[jsonExpDigitPos bs p3.toNat]'hidx5 := u8_load_eq_of hbs hlen hp5Lt
                        have h5b : jsonExpDigitPos bs p3.toNat < bs.length := by
                          rw [hbsLen]; exact hp5Lt
                        sym =>
                          fsteps_nogrp
                          · fcall hDig
                            · fsteps_nogrp
                              · tactic =>
                                  have hnD : isAsciiDigit (bs[jsonExpDigitPos bs p3.toNat]'h5b) =
                                      false := by
                                    refine eq_false_of_ite_bv ?_
                                    dsimp +zetaDelta only at hc
                                    simp only [← hbs] at hc
                                    simp only [u8_of_ofInt_mod src _ hidx5, ← hbEq5] at hc
                                    exact hc
                                  unfold jsonScanExpAt at hQ
                                  simp only [h3b, ↓reduceDIte, hExpT, h5b, hnD,
                                    jsonOptPosVal] at hQ
                                  exact hQ
                              · fcall hSkipDig
                                · fsteps
                                  · tactic =>
                                      have hDT : isAsciiDigit
                                          (bs[jsonExpDigitPos bs p3.toNat]'h5b) = true := by
                                        refine eq_true_of_ite_bv ?_
                                        dsimp +zetaDelta only at hc
                                        simp only [← hbs] at hc
                                        simp only [u8_of_ofInt_mod src _ hidx5, ← hbEq5] at hc
                                        exact hc
                                      have hp51m : (jsonExpDigitPos bs p3.toNat + 1) % 2 ^ 64 =
                                          jsonExpDigitPos bs p3.toNat + 1 :=
                                        Nat.mod_eq_of_lt (by omega)
                                      unfold jsonScanExpAt at hQ
                                      simp only [h3b, ↓reduceDIte, hExpT, h5b, hDT,
                                        jsonOptPosVal] at hQ
                                      rw [hbs] at hQ hp51m; simpa [hp51m] using hQ
                                all_goals tactic =>
                                  first
                                  | exact hlen
                                  | exact hfit
                                  | (rw [bv64_add1_toNat (by rw [hp5Nat]; omega), hp5Nat]; omega)
                            all_goals try tactic => exact bv64_load_setWidth_lt _
                  all_goals tactic =>
                    first | exact hlen | exact hltMax | exact hfit | exact hp3Lt
          all_goals try tactic => exact bv64_load_setWidth_lt _

theorem jsonScanNumTail_wp (Γ : Env) (hFrac : Γ.Has "json_scan_frac" jsonScanFracSpec)
    (hExp : Γ.Has "json_scan_exp" jsonScanExpSpec) :
    ∀ xs m Q X, jsonScanNumTailSpec xs m Q X → Func.wp Γ json_scan_num_tail_body xs m Q X := by
  rintro ⟨bufPtr, len, p2, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hltMax, hfit, hp2, hm, hQ⟩
  let bs := src.take len.toNat
  have hbsLen : bs.length = len.toNat := List.length_take_of_le hlen
  unfold Func.wp json_scan_num_tail_body
  sym =>
    fcall hFrac
    · fsteps_nogrp
      · tactic =>
          have hp2' : p2.toNat ≤ (src.take len.toNat).length := by
            simpa [List.length_take_of_le hlen] using hp2
          cases hf : jsonScanFracAt (src.take len.toNat) p2.toNat with
          | none =>
              unfold jsonScanNumberTail at hQ
              simp only [hf, jsonOptPosVal] at hQ; exact hQ
          | some p3 =>
              have ⟨_, hp3Le⟩ := jsonScanFracAt_ge hp2' hf
              rw [List.length_take_of_le hlen] at hp3Le
              rw [hf] at hc; exact absurd hc (optPos_ne_err (by omega))
      · fcall hExp
        · fsteps
          · tactic =>
              have hp2' : p2.toNat ≤ (src.take len.toNat).length := by
                simpa [List.length_take_of_le hlen] using hp2
              cases hf : jsonScanFracAt (src.take len.toNat) p2.toNat with
              | none => simp [hf, jsonOptPosVal] at *
              | some p3 =>
                  have ⟨_, hp3Le⟩ := jsonScanFracAt_ge hp2' hf
                  rw [List.length_take_of_le hlen] at hp3Le
                  unfold jsonScanNumberTail at hQ
                  simp only [hf] at hQ
                  simpa [hf, optPos_toNat (by omega : p3 < 2 ^ 64 - 1)] using hQ
        all_goals tactic =>
          have hp2' : p2.toNat ≤ (src.take len.toNat).length := by
            simpa [List.length_take_of_le hlen] using hp2
          cases hf : jsonScanFracAt (src.take len.toNat) p2.toNat with
          | none => simp [hf, jsonOptPosVal] at *
          | some p3 =>
              have ⟨_, hp3Le⟩ := jsonScanFracAt_ge hp2' hf
              rw [List.length_take_of_le hlen] at hp3Le
              first
              | exact hlen
              | exact hltMax
              | exact hfit
              | (rw [optPos_toNat (by omega : p3 < 2 ^ 64 - 1)]; exact hp3Le)
    all_goals tactic => first | exact hlen | exact hltMax | exact hfit | exact hp2

theorem jsonNumIntStart_wp (Γ : Env) :
    ∀ xs m Q X, jsonNumIntStartSpec xs m Q X → Func.wp Γ json_num_int_start_body xs m Q X := by
  rintro ⟨bufPtr, pos, ⟨⟩⟩ mem Q X ⟨src, R, hlt64, hpos, hfit, hm, hQ⟩
  unfold Func.wp json_num_int_start_body
  sym =>
    fsteps_nogrp
    · tactic =>
        dsimp +zetaDelta only at hc; rw [FC.ofInt_ofBytes_take1 src pos.toNat hpos] at hc
        have h45 : src[pos.toNat]'hpos = 0x2d := by
          apply UInt8.toNat_inj.mp; have := congrArg BitVec.toNat hc
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
            (by have := src[pos.toNat].toNat_lt; omega)] at this
          simpa using this
        have hp1 : (pos + 1#64).toNat = pos.toNat + 1 := bv64_add_lt hlt64
        simpa [hpos, h45, bv64_eq_ofNat hlt64 hp1] using hQ
    · tactic =>
        have hne : src[pos.toNat]'hpos ≠ 0x2d := by
          intro h; apply (by assumption : _ ≠ 45#64)
          dsimp +zetaDelta only
          rw [FC.ofInt_ofBytes_take1 src pos.toNat hpos]
          apply bv64_eq_ofNat (by decide)
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
            (by have := src[pos.toNat].toNat_lt; omega)]; simp [h]
        have hpEq : BitVec.ofNat 64 pos.toNat = pos := by simp
        simpa [hpos, hne, hpEq] using hQ

theorem jsonLeadZeroBad_wp (Γ : Env) (hDig : Γ.Has "json_is_digit" jsonIsDigitSpec) :
    ∀ xs m Q X, jsonLeadZeroBadSpec xs m Q X → Func.wp Γ json_lead_zero_bad_body xs m Q X := by
  rintro ⟨bufPtr, len, p2, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hfit, hm, hQ⟩
  unfold Func.wp json_lead_zero_bad_body
  sym =>
    fsteps_nogrp
    · tactic => have hn : ¬ (p2.toNat < len.toNat ∧ p2.toNat < src.length) := by grind
                simpa [hn] using hQ
    · fcall hDig
      · fsteps
        · tactic =>
            have hp2 : p2.toNat < len.toNat := by grind
            have hidx : p2.toNat < src.length := by omega
            dsimp +zetaDelta only
            simp only [u8_of_ofInt src p2.toNat hidx]
            simpa [hp2, hidx] using hQ

theorem jsonScanNumber_wp (Γ : Env) (hInt : Γ.Has "json_num_int_start" jsonNumIntStartSpec)
    (hLzb : Γ.Has "json_lead_zero_bad" jsonLeadZeroBadSpec)
    (hTail : Γ.Has "json_scan_num_tail" jsonScanNumTailSpec)
    (hSkipDig : Γ.Has "json_skip_digits" jsonSkipDigitsSpec) :
    ∀ xs m Q X, jsonScanNumberSpec xs m Q X → Func.wp Γ json_scan_number_body xs m Q X := by
  rintro ⟨bufPtr, len, pos, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hltMax, hfit, hm, hQ⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : List UInt8, bs = src.take len.toNat := ⟨_, rfl⟩
  rw [← hbs] at hQ
  have hbsLen : bs.length = len.toNat := by rw [hbs]; exact List.length_take_of_le hlen
  unfold Func.wp json_scan_number_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hle : len ≤ pos := by assumption
        rw [BitVec.le_def] at hle
        have hnot : ¬ pos.toNat < bs.length := by rw [hbsLen]; omega
        unfold jsonScanNumberAt at hQ; simp only [hnot, ↓reduceDIte, jsonOptPosVal] at hQ
        exact hQ
    · tactic =>
        have hposLt : pos.toNat < len.toNat := by
          have hn : ¬ len ≤ pos := by assumption
          rw [BitVec.le_def] at hn; omega
        have hidx : pos.toNat < src.length := by omega
        have hbEq : bs[pos.toNat]'(by rw [hbsLen]; exact hposLt) = src[pos.toNat]'hidx :=
          u8_load_eq_of hbs hlen hposLt
        have hpb : pos.toNat < bs.length := by rw [hbsLen]; exact hposLt
        obtain ⟨p1, hp1Eq⟩ : ∃ p1 : Nat, p1 = jsonNumIntStart bs pos.toNat := ⟨_, rfl⟩
        have hp1Def : p1 = if src[pos.toNat]'hidx == 0x2d then pos.toNat + 1 else pos.toNat := by
          rw [hp1Eq]; unfold jsonNumIntStart; simp [hpb, hbEq]
        have hp1RetEq : (if h : pos.toNat < src.length then
            (if src[pos.toNat]'h = 45 then pos.toNat + 1 else pos.toNat) else pos.toNat) =
            p1 := by simp only [hidx, ↓reduceDIte, hp1Def, beq_iff_eq]
        have hp1RetBeq : (if h : pos.toNat < src.length then
            (if (src[pos.toNat]'h == 45) = true then pos.toNat + 1 else pos.toNat) else pos.toNat) =
            p1 := by simp only [hidx, ↓reduceDIte, hp1Def]
        have hp1Le : p1 ≤ len.toNat := by rw [hp1Def]; split <;> omega
        have hp164 : p1 < 2 ^ 64 := by omega
        have hp1Nat : (BitVec.ofNat 64 p1).toNat = p1 := Nat.mod_eq_of_lt hp164
        sym =>
          fcall hInt
          · tactic =>
              rw [hp1RetBeq]
              sym =>
                fsteps_nogrp
                · tactic =>
                    rw [Nat.mod_eq_of_lt hp164] at hc
                    have hnot1 : ¬ p1 < bs.length := by rw [hbsLen]; omega
                    unfold jsonScanNumberAt at hQ
                    rw [← hp1Eq] at hQ
                    simp only [hpb, hnot1, ↓reduceDIte, jsonOptPosVal] at hQ
                    exact hQ
                · tactic =>
                    dsimp +zetaDelta only at *
                    have hp1Lt : p1 < len.toNat := by
                      have hn : ¬ len.toNat ≤ p1 := by
                        rw [← Nat.mod_eq_of_lt hp164]; exact by assumption
                      omega
                    have hidx1 : p1 < src.length := by omega
                    have hb1Eq : bs[p1]'(by rw [hbsLen]; exact hp1Lt) = src[p1]'hidx1 :=
                      u8_load_eq_of hbs hlen hp1Lt
                    have h1b : p1 < bs.length := by rw [hbsLen]; exact hp1Lt
                    have hp11 : (BitVec.ofNat 64 p1 + 1#64).toNat = p1 + 1 :=
                      bv64_add_one_toNat (by omega)
                    have hp11m : (p1 + 1) % 2 ^ 64 = p1 + 1 := Nat.mod_eq_of_lt (by omega)
                    have h48bv : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                        ((src.drop p1).take 1))) = 48#64 := by assumption
                    have h48 : bs[p1]'h1b = 0x30 := by
                      rw [hb1Eq]; exact (u8_load_eq_iff src p1 hidx1 48 (by decide)).mp h48bv
                    sym =>
                      fcall hLzb
                      · fsteps_nogrp
                        · tactic =>
                            simp only [hp11m] at hc
                            have hb2 : p1 + 1 < len.toNat := by
                              by_cases h : p1 + 1 < len.toNat
                              · exact h
                              · exfalso; simp [h] at hc
                            have hb2' : p1 + 1 < bs.length := by rw [hbsLen]; exact hb2
                            have h2i : p1 + 1 < src.length := by omega
                            have h2eq : bs[p1 + 1]'hb2' = src[p1 + 1]'h2i :=
                              u8_load_eq_of hbs hlen hb2
                            have hd : isAsciiDigit (bs[p1 + 1]'hb2') = true := by
                              refine eq_true_of_ite_bv ?_
                              simpa [hb2, h2i, ← h2eq] using hc
                            unfold jsonScanNumberAt at hQ
                            simp only [hpb, ← hp1Eq, h1b, ↓reduceDIte, h48, hb2', hd,
                              jsonOptPosVal] at hQ
                            exact hQ
                        · fcall hTail
                          · fsteps
                            · tactic =>
                                simp only [hp11m] at hc
                                unfold jsonScanNumberAt at hQ
                                simp only [hpb, ← hp1Eq, h1b, ↓reduceDIte, h48] at hQ
                                by_cases hb2 : p1 + 1 < len.toNat
                                · have hb2' : p1 + 1 < bs.length := by rw [hbsLen]; exact hb2
                                  have h2i : p1 + 1 < src.length := by omega
                                  have h2eq : bs[p1 + 1]'hb2' = src[p1 + 1]'h2i :=
                                    u8_load_eq_of hbs hlen hb2
                                  have hnd : isAsciiDigit (bs[p1 + 1]'hb2') = false := by
                                    refine eq_false_of_ite_bv ?_
                                    simpa [hb2, h2i, ← h2eq] using hc
                                  simp only [hb2', ↓reduceDIte, hnd, Bool.false_eq_true,
                                    ↓reduceIte] at hQ
                                  rw [hbs] at hQ
                                  simpa [hp11, Nat.mod_eq_of_lt (by omega : p1 + 1 < 2 ^ 64)] using
                                    hQ
                                · have hb2' : ¬ p1 + 1 < bs.length := by rw [hbsLen]; exact hb2
                                  simp only [hb2', ↓reduceDIte] at hQ
                                  rw [hbs] at hQ
                                  simpa [hp11, Nat.mod_eq_of_lt (by omega : p1 + 1 < 2 ^ 64)] using
                                    hQ
                          all_goals tactic =>
                            rw [hbs]
                            first
                            | exact hlen
                            | exact hltMax
                            | exact hfit
                            | (rw [hp11]; omega)
                      all_goals tactic => first | exact hlen | exact hfit
                · tactic =>
                    dsimp +zetaDelta only at *
                    have hp1Lt : p1 < len.toNat := by
                      have hn : ¬ len.toNat ≤ p1 := by
                        rw [← Nat.mod_eq_of_lt hp164]; exact by assumption
                      omega
                    have hidx1 : p1 < src.length := by omega
                    have hb1Eq : bs[p1]'(by rw [hbsLen]; exact hp1Lt) = src[p1]'hidx1 :=
                      u8_load_eq_of hbs hlen hp1Lt
                    have h1b : p1 < bs.length := by rw [hbsLen]; exact hp1Lt
                    have hne48bv : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                        ((src.drop p1).take 1))) ≠ 48#64 := by assumption
                    have hne48 : bs[p1]'h1b ≠ 0x30 := by
                      rw [hb1Eq]
                      exact (mt (u8_load_eq_iff src p1 hidx1 48 (by decide)).mpr) hne48bv
                    have hlt49 : (src[p1]'hidx1).toNat < 49 := by
                      have hlt : (BitVec.ofInt 8 (Int.ofBytes
                          ((src.drop p1).take 1))).toNat % 2 ^ 64 < OfNat.ofNat 49 % 2 ^ 64 := by
                        assumption
                      rw [u8_load_toNat_mod src p1 hidx1] at hlt
                      simpa using hlt
                    rw [← hb1Eq] at hlt49
                    have hnd : (0x31 ≤ bs[p1]'h1b && bs[p1]'h1b ≤ 0x39) = false := by
                      simp [UInt8.le_iff_toNat_le]; omega
                    unfold jsonScanNumberAt at hQ
                    simp only [hpb, ← hp1Eq, h1b, ↓reduceDIte, beq_false_of_ne hne48,
                      Bool.false_eq_true, ↓reduceIte, hnd, jsonOptPosVal] at hQ
                    exact hQ
                · tactic =>
                    dsimp +zetaDelta only at *
                    have hp1Lt : p1 < len.toNat := by
                      have hn : ¬ len.toNat ≤ p1 := by
                        rw [← Nat.mod_eq_of_lt hp164]; exact by assumption
                      omega
                    have hidx1 : p1 < src.length := by omega
                    have hb1Eq : bs[p1]'(by rw [hbsLen]; exact hp1Lt) = src[p1]'hidx1 :=
                      u8_load_eq_of hbs hlen hp1Lt
                    have h1b : p1 < bs.length := by rw [hbsLen]; exact hp1Lt
                    have hne48bv : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                        ((src.drop p1).take 1))) ≠ 48#64 := by assumption
                    have hne48 : bs[p1]'h1b ≠ 0x30 := by
                      rw [hb1Eq]
                      exact (mt (u8_load_eq_iff src p1 hidx1 48 (by decide)).mpr) hne48bv
                    have hgt57 : 57 < (src[p1]'hidx1).toNat := by
                      have hgt : OfNat.ofNat 57 % 2 ^ 64 < (BitVec.ofInt 8 (Int.ofBytes
                          ((src.drop p1).take 1))).toNat % 2 ^ 64 := by assumption
                      rw [u8_load_toNat_mod src p1 hidx1] at hgt
                      simpa using hgt
                    rw [← hb1Eq] at hgt57
                    have hnd : (0x31 ≤ bs[p1]'h1b && bs[p1]'h1b ≤ 0x39) = false := by
                      simp [UInt8.le_iff_toNat_le]; omega
                    unfold jsonScanNumberAt at hQ
                    simp only [hpb, ← hp1Eq, h1b, ↓reduceDIte, beq_false_of_ne hne48,
                      Bool.false_eq_true, ↓reduceIte, hnd, jsonOptPosVal] at hQ
                    exact hQ
                · tactic =>
                    dsimp +zetaDelta only at *
                    have hp1Lt : p1 < len.toNat := by
                      have hn : ¬ len.toNat ≤ p1 := by
                        rw [← Nat.mod_eq_of_lt hp164]; exact by assumption
                      omega
                    have hidx1 : p1 < src.length := by omega
                    have hb1Eq : bs[p1]'(by rw [hbsLen]; exact hp1Lt) = src[p1]'hidx1 :=
                      u8_load_eq_of hbs hlen hp1Lt
                    have h1b : p1 < bs.length := by rw [hbsLen]; exact hp1Lt
                    have hp11 : (BitVec.ofNat 64 p1 + 1#64).toNat = p1 + 1 :=
                      bv64_add_one_toNat (by omega)
                    have hne48bv : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                        ((src.drop p1).take 1))) ≠ 48#64 := by assumption
                    have hne48 : bs[p1]'h1b ≠ 0x30 := by
                      rw [hb1Eq]
                      exact (mt (u8_load_eq_iff src p1 hidx1 48 (by decide)).mpr) hne48bv
                    have hd1 : 49 ≤ (src[p1]'hidx1).toNat := by
                      have hnot : ¬ (BitVec.ofInt 8 (Int.ofBytes
                          ((src.drop p1).take 1))).toNat % 2 ^ 64 < OfNat.ofNat 49 % 2 ^ 64 := by
                        assumption
                      rw [u8_load_toNat_mod src p1 hidx1] at hnot
                      exact Nat.le_of_not_lt (by simpa using hnot)
                    have hd9 : (src[p1]'hidx1).toNat ≤ 57 := by
                      have hnot : ¬ OfNat.ofNat 57 % 2 ^ 64 < (BitVec.ofInt 8 (Int.ofBytes
                          ((src.drop p1).take 1))).toNat % 2 ^ 64 := by assumption
                      rw [u8_load_toNat_mod src p1 hidx1] at hnot
                      exact Nat.le_of_not_lt (by simpa using hnot)
                    rw [← hb1Eq] at hd1 hd9
                    have hdigR : (0x31 ≤ bs[p1]'h1b && bs[p1]'h1b ≤ 0x39) = true := by
                      simp [UInt8.le_iff_toNat_le]; omega
                    have hleSkip := jsonSkipDigitsAt_le bs (p1 + 1) (by rw [hbsLen]; exact hp1Lt)
                    rw [hbsLen] at hleSkip
                    sym =>
                      fcall hSkipDig
                      · fcall hTail
                        · fsteps
                          · tactic =>
                              unfold jsonScanNumberAt at hQ
                              simp only [hpb, ← hp1Eq, h1b, ↓reduceDIte, beq_false_of_ne hne48,
                                Bool.false_eq_true, ↓reduceIte, hdigR] at hQ
                              rw [hbs] at hQ hleSkip
                              simpa [hp11, Nat.mod_eq_of_lt (by omega :
                                jsonSkipDigitsAt (List.take len.toNat src) (p1 + 1) < 2 ^ 64)]
                                using hQ
                        all_goals tactic =>
                          rw [hbs]
                          first
                          | exact hlen
                          | exact hltMax
                          | exact hfit
                          | (rw [hp11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)];
                             exact hleSkip)
                      all_goals tactic =>
                        rw [hbs]
                        first | exact hlen | exact hfit | (rw [hp11]; exact hp1Lt)
          all_goals try tactic => omega

theorem jsonScanEscape_wp (Γ : Env) (hSimp : Γ.Has "json_is_simple_esc" jsonIsSimpleEscSpec)
    (hHex : Γ.Has "json_is_hex" jsonIsHexSpec) :
    ∀ xs m Q X, jsonScanEscapeSpec xs m Q X → Func.wp Γ json_scan_escape_body xs m Q X := by
  rintro ⟨bufPtr, len, p, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hltMax, hfit, hp, hm, hQ⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : List UInt8, bs = src.take len.toNat := ⟨_, rfl⟩
  rw [← hbs] at hQ
  have hbsLen : bs.length = len.toNat := by rw [hbs]; exact List.length_take_of_le hlen
  have hpLe : p.toNat ≤ len.toNat := Nat.le_of_lt hp
  unfold Func.wp json_scan_escape_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hle1 : len - p ≤ 1#64 := by assumption
        have hsub1 := (bv64_sub_le_iff hpLe (by decide)).mp hle1
        have hn1 : ¬ p.toNat + 1 < bs.length := by rw [hbsLen]; omega
        unfold jsonScanStrEscape at hQ; simp only [hn1, ↓reduceDIte, jsonOptPosVal] at hQ
        exact hQ
    · tactic =>
        have hnle1 : ¬ (len - p ≤ 1#64) := by assumption
        have hgt1 : 1 < len.toNat - p.toNat :=
          Nat.lt_of_not_le (mt (bv64_sub_le_iff hpLe (by decide)).mpr hnle1)
        have hp1Lt : p.toNat + 1 < len.toNat := by omega
        have hp1 : (p + 1#64).toNat = p.toNat + 1 := bv64_add1_toNat (by omega)
        have hidx1 : p.toNat + 1 < src.length := by omega
        have hb1Eq : bs[p.toNat + 1]'(by rw [hbsLen]; exact hp1Lt) = src[p.toNat + 1]'hidx1 :=
          u8_load_eq_of hbs hlen hp1Lt
        have h1b : p.toNat + 1 < bs.length := by rw [hbsLen]; exact hp1Lt
        sym =>
          fcall hSimp
          · fsteps_nogrp
            · tactic =>
                have hST : isJsonSimpleEsc (bs[p.toNat + 1]'h1b) = true := by
                  refine eq_true_of_ite_bv ?_
                  dsimp +zetaDelta only at hc
                  simp only [hp1, u8_of_ofInt_mod src _ hidx1, ← hb1Eq] at hc
                  exact hc
                unfold jsonScanStrEscape at hQ
                simp only [h1b, ↓reduceDIte, hST, ↓reduceIte, jsonOptPosVal] at hQ
                have hp2 : p + 2#64 = BitVec.ofNat 64 (p.toNat + 2) :=
                  bv64_add_const_eq (by omega) (by decide)
                simpa [hp2] using hQ
            · tactic =>
                dsimp +zetaDelta only at hc
                rw [hp1] at hc
                have hneU : bs[p.toNat + 1]'h1b ≠ 0x75 := by
                  rw [hb1Eq]
                  exact (mt (u8_load_eq_iff src (p.toNat + 1) hidx1 117 (by decide)).mpr) hc
                have hSFbv : (if isJsonSimpleEsc (bs[p.toNat + 1]'h1b) = true
                    then 1#64 else 0#64) = 0#64 := by
                  dsimp +zetaDelta only at *
                  simp only [hp1, u8_of_ofInt_mod src _ hidx1, ← hb1Eq] at *
                  exact by assumption
                have hSF : isJsonSimpleEsc (bs[p.toNat + 1]'h1b) = false :=
                  eq_false_of_ite_bv hSFbv
                unfold jsonScanStrEscape at hQ
                simp only [h1b, ↓reduceDIte, hSF, Bool.false_eq_true, ↓reduceIte,
                  beq_false_of_ne hneU, jsonOptPosVal] at hQ
                exact hQ
            · tactic =>
                have hSFbv : (if isJsonSimpleEsc (bs[p.toNat + 1]'h1b) = true
                    then 1#64 else 0#64) = 0#64 := by
                  dsimp +zetaDelta only at *
                  simp only [hp1, u8_of_ofInt_mod src _ hidx1, ← hb1Eq] at *
                  exact by assumption
                have hSF : isJsonSimpleEsc (bs[p.toNat + 1]'h1b) = false :=
                  eq_false_of_ite_bv hSFbv
                have h117 : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                    ((src.drop (p.toNat + 1)).take 1))) = 117#64 := by
                  dsimp +zetaDelta only at *; simp only [hp1] at *; exact by assumption
                have hU : bs[p.toNat + 1]'h1b = 0x75 := by
                  rw [hb1Eq]; exact (u8_load_eq_iff src (p.toNat + 1) hidx1 117 (by decide)).mp h117
                have hle5 : len - p ≤ 5#64 := by assumption
                have hsub5 := (bv64_sub_le_iff hpLe (by decide)).mp hle5
                have hn5 : ¬ p.toNat + 5 < bs.length := by rw [hbsLen]; omega
                unfold jsonScanStrEscape at hQ
                simp only [h1b, ↓reduceDIte, hSF] at hQ
                simp only [hU, hn5, jsonOptPosVal] at hQ
                exact hQ
            · tactic =>
                have hSFbv : (if isJsonSimpleEsc (bs[p.toNat + 1]'h1b) = true
                    then 1#64 else 0#64) = 0#64 := by
                  dsimp +zetaDelta only at *
                  simp only [hp1, u8_of_ofInt_mod src _ hidx1, ← hb1Eq] at *
                  exact by assumption
                have hSF : isJsonSimpleEsc (bs[p.toNat + 1]'h1b) = false :=
                  eq_false_of_ite_bv hSFbv
                have h117 : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
                    ((src.drop (p.toNat + 1)).take 1))) = 117#64 := by
                  dsimp +zetaDelta only at *; simp only [hp1] at *; exact by assumption
                have hU : bs[p.toNat + 1]'h1b = 0x75 := by
                  rw [hb1Eq]; exact (u8_load_eq_iff src (p.toNat + 1) hidx1 117 (by decide)).mp h117
                have hnle5 : ¬ (len - p ≤ 5#64) := by assumption
                have hgt5 : 5 < len.toNat - p.toNat :=
                  Nat.lt_of_not_le (mt (bv64_sub_le_iff hpLe (by decide)).mpr hnle5)
                have hp5Lt : p.toNat + 5 < len.toNat := by omega
                have hp2 : (p + 2#64).toNat = p.toNat + 2 :=
                  bv64_add_const_toNat (by omega) (by decide)
                have hp3 : (p + 3#64).toNat = p.toNat + 3 :=
                  bv64_add_const_toNat (by omega) (by decide)
                have hp4 : (p + 4#64).toNat = p.toNat + 4 :=
                  bv64_add_const_toNat (by omega) (by decide)
                have hp5 : (p + 5#64).toNat = p.toNat + 5 :=
                  bv64_add_const_toNat (by omega) (by decide)
                have h5b : p.toNat + 5 < bs.length := by rw [hbsLen]; exact hp5Lt
                have hi2 : p.toNat + 2 < src.length := by omega
                have hi3 : p.toNat + 3 < src.length := by omega
                have hi4 : p.toNat + 4 < src.length := by omega
                have hi5 : p.toNat + 5 < src.length := by omega
                have hb2 : bs[p.toNat + 2]'(by rw [hbsLen]; omega) =
                    src[p.toNat + 2]'hi2 := u8_load_eq_of hbs hlen (by omega)
                have hb3 : bs[p.toNat + 3]'(by rw [hbsLen]; omega) =
                    src[p.toNat + 3]'hi3 := u8_load_eq_of hbs hlen (by omega)
                have hb4 : bs[p.toNat + 4]'(by rw [hbsLen]; omega) =
                    src[p.toNat + 4]'hi4 := u8_load_eq_of hbs hlen (by omega)
                have hb5 : bs[p.toNat + 5]'h5b = src[p.toNat + 5]'hi5 :=
                  u8_load_eq_of hbs hlen hp5Lt
                unfold jsonScanStrEscape at hQ
                simp only [h1b, ↓reduceDIte, hSF] at hQ
                simp only [hU, h5b, BEq.refl] at hQ
                sym =>
                fcall hHex
                · fsteps_nogrp
                  · tactic =>
                      have hf2 : isAsciiHex (bs[p.toNat + 2]'(by rw [hbsLen]; omega)) =
                          false := by
                        refine eq_false_of_ite_bv ?_
                        dsimp +zetaDelta only at hc
                        simp only [hp2, u8_of_ofInt_mod src _ hi2, ← hb2] at hc
                        exact hc
                      simp only [hf2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                        jsonOptPosVal] at hQ
                      exact hQ
                  · tactic =>
                      have ht2 : isAsciiHex (bs[p.toNat + 2]'(by rw [hbsLen]; omega)) =
                          true := by
                        refine eq_true_of_ite_bv ?_
                        dsimp +zetaDelta only at hc
                        simp only [hp2, u8_of_ofInt_mod src _ hi2, ← hb2] at hc
                        exact hc
                      simp only [ht2, Bool.true_and] at hQ
                      sym =>
                        fcall hHex
                        · fsteps_nogrp
                          · tactic =>
                              have hf3 : isAsciiHex (bs[p.toNat + 3]'
                                  (by rw [hbsLen]; omega)) = false := by
                                refine eq_false_of_ite_bv ?_
                                dsimp +zetaDelta only at hc
                                simp only [hp3, u8_of_ofInt_mod src _ hi3, ← hb3] at hc
                                exact hc
                              simp only [hf3, Bool.false_and, Bool.false_eq_true,
                                ↓reduceIte, jsonOptPosVal] at hQ
                              exact hQ
                          · tactic =>
                              have ht3 : isAsciiHex (bs[p.toNat + 3]'
                                  (by rw [hbsLen]; omega)) = true := by
                                refine eq_true_of_ite_bv ?_
                                dsimp +zetaDelta only at hc
                                simp only [hp3, u8_of_ofInt_mod src _ hi3, ← hb3] at hc
                                exact hc
                              simp only [ht3, Bool.true_and] at hQ
                              sym =>
                                fcall hHex
                                · fsteps_nogrp
                                  · tactic =>
                                      have hf4 : isAsciiHex (bs[p.toNat + 4]'
                                          (by rw [hbsLen]; omega)) = false := by
                                        refine eq_false_of_ite_bv ?_
                                        dsimp +zetaDelta only at hc
                                        simp only [hp4, u8_of_ofInt_mod src _ hi4, ← hb4] at hc
                                        exact hc
                                      simp only [hf4, Bool.false_and, Bool.false_eq_true,
                                        ↓reduceIte, jsonOptPosVal] at hQ
                                      exact hQ
                                  · tactic =>
                                      have ht4 : isAsciiHex (bs[p.toNat + 4]'
                                          (by rw [hbsLen]; omega)) = true := by
                                        refine eq_true_of_ite_bv ?_
                                        dsimp +zetaDelta only at hc
                                        simp only [hp4, u8_of_ofInt_mod src _ hi4, ← hb4] at hc
                                        exact hc
                                      simp only [ht4, Bool.true_and] at hQ
                                      sym =>
                                        fcall hHex
                                        · fsteps_nogrp
                                          · tactic =>
                                              have hf5 : isAsciiHex (bs[p.toNat + 5]'h5b) =
                                                  false := by
                                                refine eq_false_of_ite_bv ?_
                                                dsimp +zetaDelta only at hc
                                                simp only [hp5, u8_of_ofInt_mod src _ hi5,
                                                  ← hb5] at hc
                                                exact hc
                                              simp only [hf5, Bool.false_eq_true,
                                                ↓reduceIte, jsonOptPosVal] at hQ
                                              exact hQ
                                          · tactic =>
                                              have ht5 : isAsciiHex (bs[p.toNat + 5]'h5b) =
                                                  true := by
                                                refine eq_true_of_ite_bv ?_
                                                dsimp +zetaDelta only at hc
                                                simp only [hp5, u8_of_ofInt_mod src _ hi5,
                                                  ← hb5] at hc
                                                exact hc
                                              have h6 : p + 6#64 =
                                                  BitVec.ofNat 64 (p.toNat + 6) :=
                                                bv64_add_const_eq (by omega) (by decide)
                                              simp only [ht5, ↓reduceIte,
                                                jsonOptPosVal] at hQ
                                              simpa [h6] using hQ
                                        all_goals try tactic => exact bv64_load_setWidth_lt _
                                all_goals try tactic => exact bv64_load_setWidth_lt _
                        all_goals try tactic => exact bv64_load_setWidth_lt _
                all_goals try tactic => exact bv64_load_setWidth_lt _
          all_goals try tactic => exact bv64_load_setWidth_lt _

theorem jsonScanStr_step0_eof {bs : List UInt8} {st : Nat} :
    jsonScanStrAtPos bs bs.length st = none := by
  simp [jsonScanStrAtPos, jsonScanStrLoop]

theorem jsonScanStrEscape_map (bs : List UInt8) (f : Nat → Option Nat) (p : Nat) :
    jsonScanStrEscape bs f p =
      match jsonScanStrEscape bs some p with
      | none => none
      | some np => f np := by
  unfold jsonScanStrEscape
  by_cases h1 : p + 1 < bs.length
  · simp only [h1, ↓reduceDIte]
    by_cases hs : isJsonSimpleEsc bs[p + 1]
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : bs[p + 1] == 0x75
      · simp only [hu, ↓reduceIte]
        by_cases h5 : p + 5 < bs.length
        · simp only [h5, ↓reduceDIte]
          by_cases hh : isAsciiHex bs[p + 2] && isAsciiHex bs[p + 3] &&
              isAsciiHex bs[p + 4] && isAsciiHex bs[p + 5] <;> simp [hh]
        · simp [h5]
      · simp [hu]
  · simp [h1]

theorem jsonScanStrEscape_bounds {bs : List UInt8} {p np : Nat}
    (h : jsonScanStrEscape bs some p = some np) : p + 2 ≤ np ∧ np ≤ bs.length := by
  unfold jsonScanStrEscape at h
  by_cases h1 : p + 1 < bs.length
  · simp only [h1, ↓reduceDIte] at h
    by_cases hs : isJsonSimpleEsc bs[p + 1]
    · simp only [hs, ↓reduceIte, Option.some.injEq] at h; omega
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hu : bs[p + 1] == 0x75
      · simp only [hu, ↓reduceIte] at h
        by_cases h5 : p + 5 < bs.length
        · simp only [h5, ↓reduceDIte] at h
          by_cases hh : isAsciiHex bs[p + 2] && isAsciiHex bs[p + 3] &&
              isAsciiHex bs[p + 4] && isAsciiHex bs[p + 5]
          · simp only [hh, ↓reduceIte, Option.some.injEq] at h; omega
          · simp [hh] at h
        · simp [h5] at h
      · simp [hu] at h
  · simp [h1] at h

theorem jsonScanStrLoop_succ (bs : List UInt8) (fuel p state : Nat) :
    jsonScanStrLoop bs (fuel + 1) p state =
      if h : p < bs.length then
        if state == 0 then
          if bs[p] == 0x22 then some (p + 1)
          else if bs[p] == 0x5c then
            jsonScanStrEscape bs (fun q => jsonScanStrLoop bs fuel q 0) p
          else if bs[p] < 0x20 then none
          else if utf8DfaStep 0 (utf8ByteClass bs[p]) == 1 then none
          else jsonScanStrLoop bs fuel (p + 1) (utf8DfaStep 0 (utf8ByteClass bs[p]))
        else
          if utf8DfaStep state (utf8ByteClass bs[p]) == 1 then none
          else jsonScanStrLoop bs fuel (p + 1) (utf8DfaStep state (utf8ByteClass bs[p]))
      else none := rfl

theorem jsonScanStr_esc_eq {bs : List UInt8} {p : Nat}
    (hp : p < bs.length) (hb92 : bs[p] = 0x5c) (_hbne34 : bs[p] ≠ 0x22) :
    jsonScanStrAtPos bs p 0 =
      match jsonScanStrEscape bs some p with
      | none => none
      | some np => jsonScanStrAtPos bs np 0 := by
  have hLhs : jsonScanStrAtPos bs p 0 = jsonScanStrLoop bs ((bs.length - p - 1) + 1) p 0 := by
    unfold jsonScanStrAtPos; congr 1; omega
  rw [hLhs, jsonScanStrLoop_succ]
  simp only [hp, ↓reduceDIte, beq_self_eq_true, ↓reduceIte, hb92]
  have hf34 : (0x5c == (0x22 : UInt8)) = false := by decide
  simp only [hf34, Bool.false_eq_true, ↓reduceIte]
  rw [jsonScanStrEscape_map]
  cases he : jsonScanStrEscape bs some p with
  | none => rfl
  | some np =>
      have ⟨hge, _⟩ := jsonScanStrEscape_bounds he
      dsimp only; unfold jsonScanStrAtPos
      exact jsonScanStrLoop_fuel_indep bs (bs.length - p - 1) (bs.length - np) np 0
        (by omega) (le_refl _)

theorem jsonScanStr_step_utf8 {bs : List UInt8} {p st : Nat} (hp : p < bs.length)
    (hst : st ≠ 0 ∨ (st = 0 ∧ bs[p] ≠ 0x22 ∧ bs[p] ≠ 0x5c ∧ ¬ bs[p] < 0x20)) :
    let st' := utf8DfaStep st (utf8ByteClass bs[p])
    jsonScanStrAtPos bs p st =
      if st' == 1 then none else jsonScanStrAtPos bs (p + 1) st' := by
  have hLhs : jsonScanStrAtPos bs p st = jsonScanStrLoop bs ((bs.length - (p + 1)) + 1) p st := by
    unfold jsonScanStrAtPos; congr 1; omega
  rw [hLhs, jsonScanStrLoop_succ]
  unfold jsonScanStrAtPos
  simp only [hp, ↓reduceDIte]
  rcases hst with hnz | ⟨rfl, h34, h92, h20⟩
  · simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte]
  · simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne h34, Bool.false_eq_true,
      beq_false_of_ne h92, h20, ↓reduceIte]

end

end LeanQbe.T.Examples.Codecs
