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
import LeanQbe.T.Examples.Codecs.ProofKit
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
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := (ProofKit.bv64_sub_of_le h).1

theorem bv64_u8_ofNat_id {b : BitVec 64} (hb : b.toNat < 256) :
    (UInt8.ofNat b.toNat).toNat = b.toNat := by simp [UInt8.ofNat, Nat.mod_eq_of_lt hb]

theorem u8_load_take {src : List UInt8} {n i : Nat} (hn : n ≤ src.length) (hi : i < n) :
    (src.take n)[i]'(by simp [List.length_take_of_le hn]; exact hi) =
      src[i]'(Nat.lt_of_lt_of_le hi hn) := List.getElem_take

theorem bv64_load_setWidth_lt (b : UInt8) : (BitVec.setWidth 64 b.toBitVec).toNat < 256 :=
  ProofKit.u8_zext64_lt256 b.toBitVec

theorem bv64_load_u8_ofNat (b : UInt8) : UInt8.ofNat (BitVec.setWidth 64 b.toBitVec).toNat = b :=
  ProofKit.bv64_load_u8_ofNat_eq b

theorem optPos_ne_err {p : Nat} (hp : p < 2 ^ 64 - 1) :
    jsonOptPosVal (some p) ≠ 0xffffffffffffffff#64 := by
  intro h; have := congrArg BitVec.toNat h; simp only [jsonOptPosVal, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this; omega

theorem optPos_toNat {p : Nat} (hp : p < 2 ^ 64 - 1) : (jsonOptPosVal (some p)).toNat = p := by
  simp [jsonOptPosVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)]

theorem bv64_eq_ofNat {n : Nat} (hn : n < 2 ^ 64) {x : BitVec 64} (hx : x.toNat = n) :
    x = BitVec.ofNat 64 n := ProofKit.bv64_eq_ofNat_of_lt hn hx

theorem u8_setWidth1_toBytes (v : UInt8) :
    Int.toBytes 1 (BitVec.setWidth 8 (BitVec.ofNat 64 v.toNat)).toInt = [v] := by
  rw [ProofKit.u8_setWidth_toBytes, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans v.toNat_lt (by decide)),
    Nat.mod_eq_of_lt v.toNat_lt, UInt8.ofNat_toNat]

theorem bytesOf_three_i64 (a b c : BitVec 64) :
    bytesOf (t := i64) [a, b, c] =
      Int.toBytes 8 a.toInt ++ Int.toBytes 8 b.toInt ++ Int.toBytes 8 c.toInt := by
  simp only [bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, toBits]
  rw [show i64.bytes = 8 from rfl, show 8 * 8 = 64 from rfl, BitVec.setWidth_eq,
    BitVec.setWidth_eq, BitVec.setWidth_eq, List.append_assoc]

theorem u8_load_iff_eq {src : List UInt8} {len pos : BitVec 64} {k : Nat} {v : UInt8}
    (hlen : len.toNat ≤ src.length) (_hltMax : len.toNat < 2 ^ 64 - 1)
    (hk : pos.toNat + k < len.toNat) (hkBv : (pos + BitVec.ofNat 64 k).toNat = pos.toNat + k) :
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (pos + BitVec.ofNat 64 k).toNat).take 1))) = BitVec.ofNat 64 v.toNat) ↔
      (src.take len.toNat)[pos.toNat + k]'(by rw [List.length_take_of_le hlen]; exact hk) = v :=
  ProofKit.u8_slice_load_eq_iff hlen hk hkBv v

theorem u8_of_ofInt (src : List UInt8) (i : Nat) (hi : i < src.length) :
    UInt8.ofNat (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1)))).toNat =
      src[i]'hi := (ProofKit.u8_load_facts src hi).2.2.2.1

theorem u8_of_ofInt_mod (src : List UInt8) (i : Nat) (hi : i < src.length) :
    UInt8.ofNat ((BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))).toNat % 2 ^ 64) =
      src[i]'hi := (ProofKit.u8_load_facts src hi).2.2.2.2

theorem u8_load_toNat (src : List UInt8) (i : Nat) (hi : i < src.length) :
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1)))).toNat =
      (src[i]'hi).toNat := (ProofKit.u8_load_facts src hi).2.1

theorem u8_load_toNat_mod (src : List UInt8) (i : Nat) (hi : i < src.length) :
    (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))).toNat % 2 ^ 64 =
      (src[i]'hi).toNat := (ProofKit.u8_load_facts src hi).2.2.1

theorem u8_load_eq_of {bs src : List UInt8} {len i : Nat}
    (hbs : bs = src.take len) (hlen : len ≤ src.length) (hi : i < len) :
    bs[i]'(by rw [hbs, List.length_take_of_le hlen]; exact hi) =
      src[i]'(Nat.lt_of_lt_of_le hi hlen) := by subst hbs; exact List.getElem_take

theorem u8_load_eq_iff (src : List UInt8) (i : Nat) (hi : i < src.length)
    (k : Nat) (hk : k < 256) :
    BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))) = BitVec.ofNat 64 k ↔
      src[i]'hi = UInt8.ofNat k := ProofKit.u8_load_eq_nat_iff src hi k hk

theorem bv64_add_one_toNat {n : Nat} (hn : n + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 n + 1#64).toNat = n + 1 := by
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hn), Nat.mod_eq_of_lt hn]

theorem bv64_add_const_toNat {p : BitVec 64} {k : Nat} (hk : p.toNat + k < 2 ^ 64)
    (hkLt : k < 2 ^ 64) : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt, Nat.mod_eq_of_lt hk]

theorem bv64_add_const_eq {p : BitVec 64} {k : Nat} (hk : p.toNat + k < 2 ^ 64)
    (hkLt : k < 2 ^ 64) : p + BitVec.ofNat 64 k = BitVec.ofNat 64 (p.toNat + k) :=
  bv64_eq_ofNat hk (bv64_add_const_toNat hk hkLt)

theorem bv64_add1_toNat {p : BitVec 64} (hp : p.toNat + 1 < 2 ^ 64) :
    (p + 1#64).toNat = p.toNat + 1 := bv64_add_const_toNat hp (by decide)

theorem bv64_add1_eq {p : BitVec 64} (hp : p.toNat + 1 < 2 ^ 64) :
    p + 1#64 = BitVec.ofNat 64 (p.toNat + 1) := bv64_add_const_eq hp (by decide)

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
  have hk64 : k.toNat < 2 ^ 64 := Nat.lt_trans k.toNat_lt (by decide)
  simp only [beq_iff_eq, ← UInt8.toNat_inj, bv64_u8_ofNat_id hb]
  exact ⟨fun h => BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact h),
    fun h => by
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at this⟩

private theorem bv64_add_lt_of_not_sub_le {len p : BitVec 64} {k : Nat}
    (hp : p.toNat ≤ len.toNat) (hk : k < 2 ^ 64) (hc : ¬ len - p ≤ BitVec.ofNat 64 k) :
    p.toNat + k < len.toNat :=
  Decidable.not_not.mp (mt (ProofKit.bv64_sub_le_const_iff hp hk).1.mpr hc)

private theorem u8_bs_beq_of_load {bs src : List UInt8} {n i rawIdx : Nat}
    (hbs : bs = src.take n) (hn : n ≤ src.length) (hi : i < n) (hraw : rawIdx = i) (v : UInt8) :
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop rawIdx).take 1))) =
        BitVec.ofNat 64 v.toNat →
      (bs[i]'(by rw [hbs, List.length_take_of_le hn]; exact hi) == v) = true) ∧
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop rawIdx).take 1))) ≠
        BitVec.ofNat 64 v.toNat →
      (bs[i]'(by rw [hbs, List.length_take_of_le hn]; exact hi) == v) = false) := by
  subst hbs; exact ProofKit.u8_slice_beq_of_load hn hi hraw v

private theorem u8_bs_pred_of_load {pred : UInt8 → Bool} {bs src : List UInt8} {n i rawIdx : Nat}
    (hbs : bs = src.take n) (hn : n ≤ src.length) (hi : i < n) (hraw : rawIdx = i) :
    (((if pred (UInt8.ofNat ((BitVec.ofInt 8 (Int.ofBytes ((src.drop rawIdx).take 1))).toNat %
          2 ^ 64)) = true then (1#64 : BitVec 64) else 0#64) = 0#64) →
      pred (bs[i]'(by rw [hbs, List.length_take_of_le hn]; exact hi)) = false) ∧
    (((if pred (UInt8.ofNat ((BitVec.ofInt 8 (Int.ofBytes ((src.drop rawIdx).take 1))).toNat %
          2 ^ 64)) = true then (1#64 : BitVec 64) else 0#64) ≠ 0#64) →
      pred (bs[i]'(by rw [hbs, List.length_take_of_le hn]; exact hi)) = true) := by
  subst hbs; exact ProofKit.u8_slice_pred_of_load hn hi hraw

theorem eq_false_of_ite_bv {b : Bool} (h : (if b then (1#64 : BitVec 64) else 0#64) = 0#64) :
    b = false := ProofKit.bv64_ite_bool.1 h

theorem eq_true_of_ite_bv {b : Bool} (h : (if b then (1#64 : BitVec 64) else 0#64) ≠ 0#64) :
    b = true := ProofKit.bv64_ite_bool.2 h

theorem jsonIsWs_wp (Γ : Env) :
    ∀ xs m Q X, jsonIsWsSpec xs m Q X → Func.wp Γ json_is_ws_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X ⟨hb, hQ⟩; unfold Func.wp json_is_ws_body
  have heq : isJsonWs (UInt8.ofNat b.toNat) =
      (b == 32#64 || b == 9#64 || b == 10#64 || b == 13#64) := by
    simp only [isJsonWs, bv64_u8_beq_iff hb]; rfl
  rw [heq] at hQ
  sym => fsteps_nogrp; all_goals tactic => simp_all

theorem jsonIsDigit_wp (Γ : Env) :
    ∀ xs m Q X, jsonIsDigitSpec xs m Q X → Func.wp Γ json_is_digit_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X ⟨hb, hQ⟩; unfold Func.wp json_is_digit_body
  have hi : isAsciiDigit (UInt8.ofNat b.toNat) = decide (48 ≤ b.toNat ∧ b.toNat ≤ 57) := by
    simp [isAsciiDigit, UInt8.le_iff_toNat_le, bv64_u8_ofNat_id hb]
  rw [hi] at hQ
  sym =>
    fsteps_nogrp
    · tactic =>
        have hc' : b.toNat < 48 := hc
        rw [decide_eq_false (fun h => Nat.not_le_of_lt hc' h.1)] at hQ; exact hQ
    · tactic => rw [decide_eq_true ⟨Nat.le_of_not_lt (by assumption), hc⟩] at hQ; exact hQ
    · tactic => rw [decide_eq_false (fun h => hc h.2)] at hQ; exact hQ

theorem jsonIsHex_wp (Γ : Env) :
    ∀ xs m Q X, jsonIsHexSpec xs m Q X → Func.wp Γ json_is_hex_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X ⟨hb, hQ⟩; unfold Func.wp json_is_hex_body
  rw [show isAsciiHex (UInt8.ofNat b.toNat) = (decide (48 ≤ b.toNat ∧ b.toNat ≤ 57) ||
      decide (65 ≤ b.toNat ∧ b.toNat ≤ 70) || decide (97 ≤ b.toNat ∧ b.toNat ≤ 102)) by
    simp [isAsciiHex, isAsciiDigit, UInt8.le_iff_toNat_le, bv64_u8_ofNat_id hb]] at hQ
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      by_cases hx : (decide (48 ≤ b.toNat ∧ b.toNat ≤ 57) ||
          decide (65 ≤ b.toNat ∧ b.toNat ≤ 70) || decide (97 ≤ b.toNat ∧ b.toNat ≤ 102)) = true
      · simp only [hx, ↓reduceIte] at hQ
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hx; grind
      · have hxf := Bool.eq_false_iff.mpr hx; simp only [hxf, Bool.false_eq_true, ↓reduceIte] at hQ
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hxf; grind

theorem jsonIsSimpleEsc_wp (Γ : Env) :
    ∀ xs m Q X, jsonIsSimpleEscSpec xs m Q X →
      Func.wp Γ json_is_simple_esc_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X ⟨hb, hQ⟩; unfold Func.wp json_is_simple_esc_body
  rw [show isJsonSimpleEsc (UInt8.ofNat b.toNat) = (b == 34#64 || b == 92#64 || b == 47#64 ||
      b == 98#64 || b == 102#64 || b == 110#64 || b == 114#64 || b == 116#64) by
    simp only [isJsonSimpleEsc, bv64_u8_beq_iff hb]; rfl] at hQ
  sym => fsteps_nogrp; all_goals tactic => simp_all

theorem jsonIsExpCh_wp (Γ : Env) :
    ∀ xs m Q X, jsonIsExpChSpec xs m Q X → Func.wp Γ json_is_exp_ch_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X ⟨hb, hQ⟩; unfold Func.wp json_is_exp_ch_body
  rw [show (UInt8.ofNat b.toNat == 0x65 || UInt8.ofNat b.toNat == 0x45) =
      (b == 101#64 || b == 69#64) by simp only [bv64_u8_beq_iff hb]; rfl] at hQ
  sym => fsteps_nogrp; all_goals tactic => simp_all

theorem jsonUtf8Step_wp (Γ : Env) :
    ∀ xs m Q X, jsonUtf8StepSpec xs m Q X → Func.wp Γ json_utf8_step_body xs m Q X := by
  rintro ⟨st, b, ⟨⟩⟩ mem Q X ⟨hst, hb, hQ⟩; unfold Func.wp json_utf8_step_body
  sym =>
    fsteps_nogrp; tactic =>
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
    all_goals tactic => simp_all [jsonKindStr, jsonKindBool, jsonKindNull, jsonKindNum]

theorem jsonNextRk_wp (Γ : Env) :
    ∀ xs m Q X, jsonNextRkSpec xs m Q X → Func.wp Γ json_next_rk_body xs m Q X := by
  rintro ⟨rk, kind, ⟨⟩⟩ mem Q X hQ; dsimp only [jsonNextRkSpec] at hQ
  unfold Func.wp json_next_rk_body; sym => fsteps_nogrp; all_goals tactic => simp_all

theorem jsonMaxU64_wp (Γ : Env) :
    ∀ xs m Q X, jsonMaxU64Spec xs m Q X → Func.wp Γ json_max_u64_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ; dsimp only [jsonMaxU64Spec] at hQ; unfold Func.wp json_max_u64_body
  sym =>
    fsteps_nogrp
    · tactic => simpa [BitVec.lt_def.mpr hc] using hQ
    · tactic => simpa [mt BitVec.lt_def.mp hc] using hQ

private theorem jsonSkipWhile_stop {pred : UInt8 → Bool} {src : List UInt8}
    {len pos pCur : BitVec 64}
    (hlen : len.toNat ≤ src.length) (hpLt : pCur.toNat < len.toNat)
    (hloopEq : jsonSkipWhileLoop pred (src.take len.toNat)
        ((src.take len.toNat).length - pos.toNat) pos.toNat =
      jsonSkipWhileLoop pred (src.take len.toNat)
        ((src.take len.toNat).length - pCur.toNat) pCur.toNat)
    (hc : (if pred (UInt8.ofNat ((BitVec.ofInt 8 (Int.ofBytes
        ((src.drop pCur.toNat).take 1))).toNat % 2 ^ 64)) = true
      then (1#64 : BitVec 64) else 0#64) = 0#64) :
    BitVec.ofNat 64 (jsonSkipWhileLoop pred (src.take len.toNat)
      ((src.take len.toNat).length - pos.toNat) pos.toNat) = pCur := by
  have hbLt : pCur.toNat < (src.take len.toNat).length := by
    rw [List.length_take_of_le hlen]; exact hpLt
  have hstep := jsonSkipWhileLoop_step pred (src.take len.toNat) pCur.toNat hbLt
  rw [(ProofKit.u8_slice_pred_of_load hlen hpLt rfl).1 hc] at hstep
  simp only [Bool.false_eq_true, ↓reduceIte] at hstep
  rw [hloopEq, hstep]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pCur.isLt])

private theorem jsonSkipWhile_adv {pred : UInt8 → Bool} {src : List UInt8}
    {len pos pCur : BitVec 64}
    (hlen : len.toNat ≤ src.length) (hpLt : pCur.toNat < len.toNat)
    (hloopEq : jsonSkipWhileLoop pred (src.take len.toNat)
        ((src.take len.toNat).length - pos.toNat) pos.toNat =
      jsonSkipWhileLoop pred (src.take len.toNat)
        ((src.take len.toNat).length - pCur.toNat) pCur.toNat)
    (hc : (if pred (UInt8.ofNat ((BitVec.ofInt 8 (Int.ofBytes
        ((src.drop pCur.toNat).take 1))).toNat % 2 ^ 64)) = true
      then (1#64 : BitVec 64) else 0#64) ≠ 0#64) :
    (pCur + 1#64).toNat ≤ len.toNat ∧
    jsonSkipWhileLoop pred (src.take len.toNat)
        ((src.take len.toNat).length - pos.toNat) pos.toNat =
      jsonSkipWhileLoop pred (src.take len.toNat)
        ((src.take len.toNat).length - (pCur + 1#64).toNat) (pCur + 1#64).toNat := by
  have hbLt : pCur.toNat < (src.take len.toNat).length := by
    rw [List.length_take_of_le hlen]; exact hpLt
  obtain ⟨hp1, hp1Le, _, _⟩ := ProofKit.bv64_step1_bv hpLt
  have hstep := jsonSkipWhileLoop_step pred (src.take len.toNat) pCur.toNat hbLt
  rw [(ProofKit.u8_slice_pred_of_load hlen hpLt rfl).2 hc] at hstep
  simp only [↓reduceIte] at hstep
  exact ⟨hp1Le, by rw [hloopEq, hstep, hp1]⟩

private theorem jsonSkipWhile_eof {pred : UInt8 → Bool} {src : List UInt8}
    {len pos pCur : BitVec 64}
    (hlen : len.toNat ≤ src.length) (hpLe : pCur.toNat ≤ len.toNat)
    (hnlt : ¬ pCur.toNat < len.toNat)
    (hloopEq : jsonSkipWhileLoop pred (src.take len.toNat)
        ((src.take len.toNat).length - pos.toNat) pos.toNat =
      jsonSkipWhileLoop pred (src.take len.toNat)
        ((src.take len.toNat).length - pCur.toNat) pCur.toNat) :
    BitVec.ofNat 64 (jsonSkipWhileLoop pred (src.take len.toNat)
      ((src.take len.toNat).length - pos.toNat) pos.toNat) = pCur := by
  have hpEq := ProofKit.nat_eq_of_le_not_lt hpLe hnlt
  rw [hloopEq, List.length_take_of_le hlen, hpEq, Nat.sub_self]
  simp [jsonSkipWhileLoop, ← hpEq]

theorem jsonSkipWs_wp (Γ : Env) (hWs : Γ.Has "json_is_ws" jsonIsWsSpec) :
    ∀ xs m Q X, jsonSkipWsSpec xs m Q X → Func.wp Γ json_skip_ws_body xs m Q X := by
  rintro ⟨bufPtr, len, pos, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hfit, hpos, hm, hQ⟩
  unfold jsonSkipWsAt at hQ; unfold Func.wp json_skip_ws_body
  sym =>
    fsteps_nogrp; tactic =>
      refine wp_loop_inv (ts := [i64]) (fun (pCur, ()) m => m = mem ∧ pCur.toNat ≤ len.toNat ∧
          jsonSkipWhileLoop isJsonWs (src.take len.toNat)
            ((src.take len.toNat).length - pos.toNat) pos.toNat =
          jsonSkipWhileLoop isJsonWs (src.take len.toNat)
            ((src.take len.toNat).length - pCur.toNat) pCur.toNat)
        (fun (pCur, ()) _ => len.toNat - pCur.toNat)
        (fun _ _ => by sym => fsteps; tactic => exact ⟨rfl, hpos, rfl⟩)
        (fun _ ⟨pCur, ⟨⟩⟩ m ⟨rfl, hpLe, hloopEq⟩ _ => by
          sym =>
            fsteps_nogrp
            · fcall hWs
              · fsteps_nogrp
                · tactic => rwa [jsonSkipWhile_stop hlen (BitVec.lt_def.mp (by assumption))
                    hloopEq hc] at hQ
                · tactic => exact (ProofKit.bv64_step1_bv (BitVec.lt_def.mp (by assumption))).2.2.1
                · tactic => exact ⟨rfl, jsonSkipWhile_adv hlen (BitVec.lt_def.mp (by assumption))
                    hloopEq hc⟩
              all_goals try tactic => exact bv64_load_setWidth_lt _
            · tactic => rwa [jsonSkipWhile_eof hlen hpLe (mt BitVec.lt_def.mpr (by assumption))
                hloopEq] at hQ)

theorem jsonSkipDigits_wp (Γ : Env) (hDig : Γ.Has "json_is_digit" jsonIsDigitSpec) :
    ∀ xs m Q X, jsonSkipDigitsSpec xs m Q X → Func.wp Γ json_skip_digits_body xs m Q X := by
  rintro ⟨bufPtr, len, pos, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hfit, hpos, hm, hQ⟩
  unfold jsonSkipDigitsAt at hQ; unfold Func.wp json_skip_digits_body
  sym =>
    fsteps_nogrp; tactic =>
      refine wp_loop_inv (ts := [i64]) (fun (pCur, ()) m => m = mem ∧ pCur.toNat ≤ len.toNat ∧
          jsonSkipWhileLoop isAsciiDigit (src.take len.toNat)
            ((src.take len.toNat).length - pos.toNat) pos.toNat =
          jsonSkipWhileLoop isAsciiDigit (src.take len.toNat)
            ((src.take len.toNat).length - pCur.toNat) pCur.toNat)
        (fun (pCur, ()) _ => len.toNat - pCur.toNat)
        (fun _ _ => by sym => fsteps; tactic => exact ⟨rfl, hpos, rfl⟩)
        (fun _ ⟨pCur, ⟨⟩⟩ m ⟨rfl, hpLe, hloopEq⟩ _ => by
          sym =>
            fsteps_nogrp
            · fcall hDig
              · fsteps_nogrp
                · tactic => rwa [jsonSkipWhile_stop hlen (BitVec.lt_def.mp (by assumption))
                    hloopEq hc] at hQ
                · tactic => exact (ProofKit.bv64_step1_bv (BitVec.lt_def.mp (by assumption))).2.2.1
                · tactic => exact ⟨rfl, jsonSkipWhile_adv hlen (BitVec.lt_def.mp (by assumption))
                    hloopEq hc⟩
              all_goals try tactic => exact bv64_load_setWidth_lt _
            · tactic => rwa [jsonSkipWhile_eof hlen hpLe (mt BitVec.lt_def.mpr (by assumption))
                hloopEq] at hQ)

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
        have hnot : ¬ p2.toNat < bs.length := hbsLen.symm ▸ Nat.not_lt.mpr (BitVec.le_def.mp hc)
        unfold jsonScanFracAt at hQ
        simpa [hnot, jsonOptPosVal, BitVec.ofNat_toNat] using hQ
    · tactic =>
        have hp2Lt : p2.toNat < len.toNat := Nat.lt_of_not_le (mt BitVec.le_def.mpr (by assumption))
        have hne46 := (u8_bs_beq_of_load hbs hlen hp2Lt rfl 0x2e).2 hc
        unfold jsonScanFracAt at hQ
        simpa [hbsLen.symm ▸ hp2Lt, hne46, jsonOptPosVal, BitVec.ofNat_toNat] using hQ
    · tactic =>
        have hp2Lt : p2.toNat < len.toNat := Nat.lt_of_not_le (mt BitVec.le_def.mpr (by assumption))
        have h46 := (u8_bs_beq_of_load hbs hlen hp2Lt rfl 0x2e).1 (by assumption)
        have hn1 := hbsLen.symm ▸
          (ProofKit.bv64_sub_le_const_iff hp2 (by decide : 1 < 2 ^ 64)).1.mp hc
        unfold jsonScanFracAt at hQ
        simpa [hbsLen.symm ▸ hp2Lt, h46, hn1, jsonOptPosVal] using hQ
    · tactic =>
        have hp2Lt : p2.toNat < len.toNat := Nat.lt_of_not_le (mt BitVec.le_def.mpr (by assumption))
        have h46 := (u8_bs_beq_of_load hbs hlen hp2Lt rfl 0x2e).1 (by assumption)
        have hp21Lt := bv64_add_lt_of_not_sub_le hp2 (by decide) hc
        have hp21 := (ProofKit.bv64_step1_bv hp2Lt).1
        have hp22 := (ProofKit.bv64_add_const_of_le (k := 2) hp21Lt len.isLt).1
        sym =>
          fcall hDig
          · fsteps_nogrp
            · tactic =>
                have hnotD := (u8_bs_pred_of_load hbs hlen hp21Lt hp21).1 hc
                unfold jsonScanFracAt at hQ
                simpa [hbsLen.symm ▸ hp2Lt, hbsLen.symm ▸ hp21Lt, h46, hnotD,
                  jsonOptPosVal] using hQ
            · fcall hSkipDig
              · fsteps
                · tactic =>
                    have hdigT := (u8_bs_pred_of_load hbs hlen hp21Lt hp21).2 hc
                    unfold jsonScanFracAt at hQ
                    simp only [hbsLen.symm ▸ hp2Lt, hbsLen.symm ▸ hp21Lt, ↓reduceDIte, h46,
                      hdigT, jsonOptPosVal] at hQ
                    rw [hbs] at hQ; simpa [hp22] using hQ
              all_goals tactic =>
                first | exact hlen | exact hfit | (rw [hp22]; exact hp21Lt)
          all_goals try tactic => exact bv64_load_setWidth_lt _

theorem jsonExpDigitPos_wp (Γ : Env) :
    ∀ xs m Q X, jsonExpDigitPosSpec xs m Q X → Func.wp Γ json_exp_digit_pos_body xs m Q X := by
  rintro ⟨bufPtr, len, p3, ⟨⟩⟩ mem Q X ⟨src, R, hlen, _hltMax, _hfit, hp3, _hm, hQ⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : List UInt8, bs = src.take len.toNat := ⟨_, rfl⟩
  rw [← hbs] at hQ
  have hbsLen : bs.length = len.toNat := by rw [hbs]; exact List.length_take_of_le hlen
  obtain ⟨hp31, _, _, hp31Eq⟩ := ProofKit.bv64_step1_bv hp3
  have hiff1 := ProofKit.bv64_sub_le_const_iff (len := len) (p := p3) (k := 1)
    (Nat.le_of_lt hp3) (by decide)
  unfold Func.wp json_exp_digit_pos_body
  refine wp_join_group
    (fun _ m => m = mem ∧ jsonExpDigitPos bs p3.toNat = p3.toNat + 1)
    (fun _ _ _ ⟨rfl, hp5⟩ => by sym => fsteps; tactic => simpa [hp5, hp31Eq] using hQ)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · tactic =>
            have hp31Lt := hiff1.2.mp (by assumption)
            unfold jsonExpDigitPos at hQ
            simpa [hbsLen.symm ▸ hp31Lt, (u8_bs_beq_of_load hbs hlen hp31Lt hp31 0x2b).1 hc,
              (ProofKit.bv64_add_const_of_le (k := 2) hp31Lt len.isLt).2] using hQ
        · tactic =>
            have hp31Lt := hiff1.2.mp (by assumption)
            unfold jsonExpDigitPos at hQ
            simpa [hbsLen.symm ▸ hp31Lt,
              (u8_bs_beq_of_load hbs hlen hp31Lt hp31 0x2b).2 (by assumption),
              (u8_bs_beq_of_load hbs hlen hp31Lt hp31 0x2d).1 hc,
              (ProofKit.bv64_add_const_of_le (k := 2) hp31Lt len.isLt).2] using hQ
        · tactic =>
            have hp31Lt := hiff1.2.mp (by assumption)
            exact ⟨rfl, by
              unfold jsonExpDigitPos; simp [hbsLen.symm ▸ hp31Lt,
                (u8_bs_beq_of_load hbs hlen hp31Lt hp31 0x2b).2 (by assumption),
                (u8_bs_beq_of_load hbs hlen hp31Lt hp31 0x2d).2 hc]⟩
        · tactic => exact ⟨rfl, by unfold jsonExpDigitPos; simp [hbsLen.symm ▸ mt hiff1.2.mpr hc]⟩)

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
        have hnot : ¬ p3.toNat < bs.length := hbsLen.symm ▸ Nat.not_lt.mpr (BitVec.le_def.mp hc)
        unfold jsonScanExpAt at hQ
        simpa [hnot, jsonOptPosVal, BitVec.ofNat_toNat] using hQ
    · tactic =>
        have hp3Lt : p3.toNat < len.toNat := Nat.lt_of_not_le (mt BitVec.le_def.mpr (by assumption))
        sym =>
          fcall hExp
          · fsteps_nogrp
            · tactic =>
                have hnExp := (u8_bs_pred_of_load
                  (pred := fun c => c == 0x65 || c == 0x45) hbs hlen hp3Lt rfl).1 hc
                unfold jsonScanExpAt at hQ
                simpa [hbsLen.symm ▸ hp3Lt, hnExp, jsonOptPosVal, BitVec.ofNat_toNat] using hQ
            · tactic =>
                have hExpT := (u8_bs_pred_of_load
                  (pred := fun c => c == 0x65 || c == 0x45) hbs hlen hp3Lt rfl).2 hc
                have hp5lt64 : jsonExpDigitPos bs p3.toNat < 2 ^ 64 :=
                  Nat.lt_of_le_of_lt (jsonExpDigitPos_le bs p3.toNat)
                    (by have := len.isLt; omega)
                have hp5Nat : (BitVec.ofNat 64 (jsonExpDigitPos bs p3.toNat)).toNat =
                    jsonExpDigitPos bs p3.toNat := Nat.mod_eq_of_lt hp5lt64
                sym =>
                  fcall hEdp
                  · fsteps_nogrp
                    · tactic =>
                        rw [← hbs, Nat.mod_eq_of_lt hp5lt64] at hc
                        have hnot5 : ¬ jsonExpDigitPos bs p3.toNat < bs.length :=
                          hbsLen.symm ▸ Nat.not_lt.mpr hc
                        unfold jsonScanExpAt at hQ
                        simpa [hbsLen.symm ▸ hp3Lt, hExpT, hnot5, jsonOptPosVal] using hQ
                    · tactic =>
                        rw [← hbs, Nat.mod_eq_of_lt hp5lt64] at hc
                        have hp5Lt : jsonExpDigitPos bs p3.toNat < len.toNat := Nat.lt_of_not_le hc
                        have hp51m : (jsonExpDigitPos bs p3.toNat + 1) % 2 ^ 64 =
                            jsonExpDigitPos bs p3.toNat + 1 :=
                          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp5Lt len.isLt)
                        sym =>
                          fsteps_nogrp
                          · fcall hDig
                            · fsteps_nogrp
                              · tactic =>
                                  dsimp +zetaDelta only at hc
                                  simp only [← hbs] at hc
                                  have hnD :=
                                    (u8_bs_pred_of_load hbs hlen hp5Lt rfl).1 hc
                                  unfold jsonScanExpAt at hQ
                                  simpa [hbsLen.symm ▸ hp3Lt, hExpT, hbsLen.symm ▸ hp5Lt,
                                    hnD, jsonOptPosVal] using hQ
                              · fcall hSkipDig
                                · fsteps
                                  · tactic =>
                                      dsimp +zetaDelta only at hc
                                      simp only [← hbs] at hc
                                      have hDT :=
                                        (u8_bs_pred_of_load hbs hlen hp5Lt rfl).2 hc
                                      unfold jsonScanExpAt at hQ
                                      simp only [hbsLen.symm ▸ hp3Lt, ↓reduceDIte, hExpT,
                                        hbsLen.symm ▸ hp5Lt, hDT, jsonOptPosVal] at hQ
                                      rw [hbs] at hQ hp51m; simpa [hp51m] using hQ
                                all_goals tactic =>
                                  first
                                  | exact hlen
                                  | exact hfit
                                  | (rw [← hbs]; exact
                                      (ProofKit.bv64_step1_bv (hp5Nat.symm ▸ hp5Lt)).2.1)
                            all_goals try tactic => exact bv64_load_setWidth_lt _
                  all_goals tactic =>
                    first | exact hlen | exact hltMax | exact hfit | exact hp3Lt
          all_goals try tactic => exact bv64_load_setWidth_lt _

theorem jsonScanNumTail_wp (Γ : Env) (hFrac : Γ.Has "json_scan_frac" jsonScanFracSpec)
    (hExp : Γ.Has "json_scan_exp" jsonScanExpSpec) :
    ∀ xs m Q X, jsonScanNumTailSpec xs m Q X → Func.wp Γ json_scan_num_tail_body xs m Q X := by
  rintro ⟨bufPtr, len, p2, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hltMax, hfit, hp2, hm, hQ⟩
  have hp2' : p2.toNat ≤ (src.take len.toNat).length := (List.length_take_of_le hlen).symm ▸ hp2
  unfold Func.wp json_scan_num_tail_body
  sym =>
    fcall hFrac
    · fsteps_nogrp
      · tactic =>
          cases hf : jsonScanFracAt (src.take len.toNat) p2.toNat with
          | none => unfold jsonScanNumberTail at hQ; simpa [hf, jsonOptPosVal] using hQ
          | some p3 =>
              have hp3Le : p3 ≤ len.toNat :=
                List.length_take_of_le hlen ▸ (jsonScanFracAt_ge hp2' hf).2
              rw [hf] at hc
              exact absurd hc (optPos_ne_err (Nat.lt_of_le_of_lt hp3Le hltMax))
      · fcall hExp
        · fsteps
          · tactic =>
              cases hf : jsonScanFracAt (src.take len.toNat) p2.toNat with
              | none => simp [hf, jsonOptPosVal] at *
              | some p3 =>
                  have hp3Le : p3 ≤ len.toNat :=
                    List.length_take_of_le hlen ▸ (jsonScanFracAt_ge hp2' hf).2
                  unfold jsonScanNumberTail at hQ
                  simpa [hf, optPos_toNat (Nat.lt_of_le_of_lt hp3Le hltMax)] using hQ
        all_goals tactic =>
          cases hf : jsonScanFracAt (src.take len.toNat) p2.toNat with
          | none => simp [hf, jsonOptPosVal] at *
          | some p3 =>
              have hp3Le : p3 ≤ len.toNat :=
                List.length_take_of_le hlen ▸ (jsonScanFracAt_ge hp2' hf).2
              first
              | exact hlen
              | exact hltMax
              | exact hfit
              | (rw [optPos_toNat (Nat.lt_of_le_of_lt hp3Le hltMax)]; exact hp3Le)
    all_goals tactic => first | exact hlen | exact hltMax | exact hfit | exact hp2

theorem jsonNumIntStart_wp (Γ : Env) :
    ∀ xs m Q X, jsonNumIntStartSpec xs m Q X → Func.wp Γ json_num_int_start_body xs m Q X := by
  rintro ⟨bufPtr, pos, ⟨⟩⟩ mem Q X ⟨src, R, hlt64, hpos, hfit, hm, hQ⟩
  unfold Func.wp json_num_int_start_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have h45 : src[pos.toNat]'hpos = 0x2d :=
          (ProofKit.u8_load_eq_nat_iff src hpos 45 (by decide)).mp hc
        rw [show pos + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) =
          BitVec.ofNat 64 (pos.toNat + 1) from bv64_add1_eq hlt64]
        simpa [hpos, h45] using hQ
    · tactic =>
        have hne : src[pos.toNat]'hpos ≠ 0x2d :=
          mt (ProofKit.u8_load_eq_nat_iff src hpos 45 (by decide)).mpr hc
        simpa [hpos, beq_false_of_ne hne] using hQ

theorem jsonLeadZeroBad_wp (Γ : Env) (hDig : Γ.Has "json_is_digit" jsonIsDigitSpec) :
    ∀ xs m Q X, jsonLeadZeroBadSpec xs m Q X → Func.wp Γ json_lead_zero_bad_body xs m Q X := by
  rintro ⟨bufPtr, len, p2, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hfit, hm, hQ⟩
  unfold Func.wp json_lead_zero_bad_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hn : ¬ (p2.toNat < len.toNat ∧ p2.toNat < src.length) :=
          fun h => Nat.not_lt.mpr (BitVec.le_def.mp hc) h.1
        simpa [hn] using hQ
    · fcall hDig
      · fsteps
        · tactic =>
            have hp2 : p2.toNat < len.toNat := Nat.lt_of_not_le (mt BitVec.le_def.mpr hc)
            have hidx : p2.toNat < src.length := Nat.lt_of_lt_of_le hp2 hlen
            dsimp +zetaDelta only
            simp only [u8_of_ofInt src p2.toNat hidx]
            simpa [hp2, hidx] using hQ

private theorem jsonScanNumber_zero_branch {bs src : List UInt8} {len pos : BitVec 64} {p1 : Nat}
    (hbs : bs = src.take len.toNat)
    (hlen : len.toNat ≤ src.length) (hltMax : len.toNat < 2 ^ 64 - 1)
    (hposLt : pos.toNat < len.toNat) (hp1Eq : p1 = jsonNumIntStart bs pos.toNat)
    (hp1Lt : p1 < len.toNat)
    (h48bv : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop p1).take 1))) = 48#64) :
    (BitVec.ofNat 64 p1 + 1#64).toNat = p1 + 1 ∧ p1 + 1 ≤ len.toNat ∧ (p1 + 1) % 2 ^ 64 = p1 + 1 ∧
    (((if h : p1 + 1 < len.toNat ∧ p1 + 1 < src.length then
        if isAsciiDigit (src[p1 + 1]'h.2) then (1#64 : BitVec 64) else 0#64 else 0#64) ≠ 0#64) →
      jsonScanNumberAt bs pos.toNat = none) ∧
    (((if h : p1 + 1 < len.toNat ∧ p1 + 1 < src.length then
        if isAsciiDigit (src[p1 + 1]'h.2) then (1#64 : BitVec 64) else 0#64 else 0#64) = 0#64) →
      jsonScanNumberAt bs pos.toNat = jsonScanNumberTail bs (p1 + 1)) := by
  have hbsLen : bs.length = len.toNat := by rw [hbs]; exact List.length_take_of_le hlen
  have h48 := (u8_bs_beq_of_load hbs hlen hp1Lt rfl 0x30).1 h48bv
  have hp11 : (BitVec.ofNat 64 p1 + 1#64).toNat = p1 + 1 := bv64_add_one_toNat (by omega)
  refine ⟨hp11, hp1Lt, Nat.mod_eq_of_lt (by omega), fun hne => ?_, fun heq => ?_⟩
  · by_cases hb2 : p1 + 1 < len.toNat
    · have h2i : p1 + 1 < src.length := Nat.lt_of_lt_of_le hb2 hlen
      simp only [hb2, h2i, and_self, ↓reduceDIte] at hne
      have hd : isAsciiDigit (bs[p1 + 1]'(hbsLen.symm ▸ hb2)) = true := by
        rw [u8_load_eq_of hbs hlen hb2]; exact eq_true_of_ite_bv hne
      unfold jsonScanNumberAt
      simp [hbsLen.symm ▸ hposLt, ← hp1Eq, hbsLen.symm ▸ hp1Lt, h48, hbsLen.symm ▸ hb2, hd]
    · simp [hb2] at hne
  · unfold jsonScanNumberAt
    simp only [hbsLen.symm ▸ hposLt, ← hp1Eq, hbsLen.symm ▸ hp1Lt, ↓reduceDIte, h48, ↓reduceIte]
    by_cases hb2 : p1 + 1 < len.toNat
    · have h2i : p1 + 1 < src.length := Nat.lt_of_lt_of_le hb2 hlen
      simp only [hb2, h2i, and_self, ↓reduceDIte] at heq
      have hnd : isAsciiDigit (bs[p1 + 1]'(hbsLen.symm ▸ hb2)) = false := by
        rw [u8_load_eq_of hbs hlen hb2]; exact eq_false_of_ite_bv heq
      simp [hbsLen.symm ▸ hb2, hnd]
    · simp [hbsLen.symm ▸ hb2]

private theorem jsonScanNumber_nonzero_branch {bs src : List UInt8} {len pos : BitVec 64}
    {p1 : Nat} (hbs : bs = src.take len.toNat)
    (hlen : len.toNat ≤ src.length) (hltMax : len.toNat < 2 ^ 64 - 1)
    (hposLt : pos.toNat < len.toNat) (hp1Eq : p1 = jsonNumIntStart bs pos.toNat)
    (hp1Lt : p1 < len.toNat)
    (hne48bv : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop p1).take 1))) ≠ 48#64) :
    let raw := (BitVec.ofInt 8 (Int.ofBytes ((src.drop p1).take 1))).toNat % 2 ^ 64
    (raw < 49 % 2 ^ 64 → jsonScanNumberAt bs pos.toNat = none) ∧
    (57 % 2 ^ 64 < raw → jsonScanNumberAt bs pos.toNat = none) ∧
    (¬ raw < 49 % 2 ^ 64 → ¬ 57 % 2 ^ 64 < raw →
      (BitVec.ofNat 64 p1 + 1#64).toNat = p1 + 1 ∧
      jsonSkipDigitsAt bs (p1 + 1) ≤ len.toNat ∧
      jsonSkipDigitsAt bs (p1 + 1) < 2 ^ 64 ∧
      jsonScanNumberAt bs pos.toNat = jsonScanNumberTail bs (jsonSkipDigitsAt bs (p1 + 1))) := by
  intro raw
  have hbsLen : bs.length = len.toNat := by rw [hbs]; exact List.length_take_of_le hlen
  have hs1 : p1 < src.length := Nat.lt_of_lt_of_le hp1Lt hlen
  have h1b : p1 < bs.length := hbsLen.symm ▸ hp1Lt
  have hne48 := (u8_bs_beq_of_load hbs hlen hp1Lt rfl 0x30).2 hne48bv
  have hraw : raw = (bs[p1]'h1b).toNat := by
    dsimp only [raw]; rw [(ProofKit.u8_load_facts src hs1).2.2.1, ← u8_load_eq_of hbs hlen hp1Lt]
  refine ⟨fun hlt => ?_, fun hgt => ?_, fun hn1 hn9 => ?_⟩
  · rw [hraw] at hlt
    have hnd : (0x31 ≤ bs[p1]'h1b && bs[p1]'h1b ≤ 0x39) = false := by
      simp [UInt8.le_iff_toNat_le]; omega
    unfold jsonScanNumberAt; simp [hbsLen.symm ▸ hposLt, ← hp1Eq, h1b, hne48, hnd]
  · rw [hraw] at hgt
    have hnd : (0x31 ≤ bs[p1]'h1b && bs[p1]'h1b ≤ 0x39) = false := by
      simp [UInt8.le_iff_toNat_le]; omega
    unfold jsonScanNumberAt; simp [hbsLen.symm ▸ hposLt, ← hp1Eq, h1b, hne48, hnd]
  · rw [hraw] at hn1 hn9
    have hdigR : (0x31 ≤ bs[p1]'h1b && bs[p1]'h1b ≤ 0x39) = true := by
      simp [UInt8.le_iff_toNat_le]; omega
    have hleSkip : jsonSkipDigitsAt bs (p1 + 1) ≤ len.toNat :=
      hbsLen ▸ jsonSkipDigitsAt_le bs (p1 + 1) h1b
    refine ⟨bv64_add_one_toNat (by omega), hleSkip, by omega, ?_⟩
    unfold jsonScanNumberAt; simp [hbsLen.symm ▸ hposLt, ← hp1Eq, h1b, hne48, hdigR]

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
        have hnot : ¬ pos.toNat < bs.length := hbsLen.symm ▸ Nat.not_lt.mpr (BitVec.le_def.mp hc)
        unfold jsonScanNumberAt at hQ; simpa [hnot, jsonOptPosVal] using hQ
    · tactic =>
        have hposLt : pos.toNat < len.toNat := Nat.lt_of_not_le (mt BitVec.le_def.mpr hc)
        have hidx : pos.toNat < src.length := Nat.lt_of_lt_of_le hposLt hlen
        obtain ⟨p1, hp1Eq⟩ : ∃ p1 : Nat, p1 = jsonNumIntStart bs pos.toNat := ⟨_, rfl⟩
        have hp1RetBeq : (if h : pos.toNat < src.length then
            (if (src[pos.toNat]'h == 45) = true then pos.toNat + 1 else pos.toNat)
          else pos.toNat) = p1 := by
          rw [hp1Eq]; unfold jsonNumIntStart
          simp [hbsLen.symm ▸ hposLt, hidx, u8_load_eq_of hbs hlen hposLt]
        have hp1Le : p1 ≤ len.toNat := by rw [← hp1RetBeq]; split <;> (try split) <;> omega
        have hp164 : p1 < 2 ^ 64 := Nat.lt_of_le_of_lt hp1Le len.isLt
        sym =>
          fcall hInt
          · tactic =>
              rw [hp1RetBeq]
              sym =>
                fsteps_nogrp
                · tactic =>
                    rw [Nat.mod_eq_of_lt hp164] at hc
                    have hnot1 : ¬ p1 < bs.length := hbsLen.symm ▸ Nat.not_lt.mpr hc
                    unfold jsonScanNumberAt at hQ
                    simpa [hbsLen.symm ▸ hposLt, ← hp1Eq, hnot1, jsonOptPosVal] using hQ
                · tactic =>
                    dsimp +zetaDelta only at *
                    have hn : ¬ len.toNat ≤ p1 % 2 ^ 64 := by assumption
                    rw [Nat.mod_eq_of_lt hp164] at hn
                    have hp1Lt := Nat.lt_of_not_le hn
                    obtain ⟨hp11, hp11Le, hp11m, hBad, hGood⟩ :=
                      jsonScanNumber_zero_branch hbs hlen hltMax hposLt hp1Eq hp1Lt (by assumption)
                    sym =>
                      fcall hLzb
                      · fsteps_nogrp
                        · tactic =>
                            simp only [hp11m] at hc
                            rwa [hBad hc, jsonOptPosVal] at hQ
                        · fcall hTail
                          · fsteps
                            · tactic =>
                                simp only [hp11m] at hc
                                rw [hGood hc, hbs] at hQ
                                simpa [hp11, Nat.mod_eq_of_lt
                                  (Nat.lt_of_le_of_lt hp11Le len.isLt)] using hQ
                          all_goals tactic =>
                            first
                            | exact hlen
                            | exact hltMax
                            | exact hfit
                            | (rw [hp11]; exact hp11Le)
                      all_goals tactic => first | exact hlen | exact hfit
                · tactic =>
                    dsimp +zetaDelta only at *
                    have hn : ¬ len.toNat ≤ p1 % 2 ^ 64 := by assumption
                    rw [Nat.mod_eq_of_lt hp164] at hn
                    rwa [(jsonScanNumber_nonzero_branch hbs hlen hltMax hposLt hp1Eq
                      (Nat.lt_of_not_le hn) (by assumption)).1 hc, jsonOptPosVal] at hQ
                · tactic =>
                    dsimp +zetaDelta only at *
                    have hn : ¬ len.toNat ≤ p1 % 2 ^ 64 := by assumption
                    rw [Nat.mod_eq_of_lt hp164] at hn
                    rwa [(jsonScanNumber_nonzero_branch hbs hlen hltMax hposLt hp1Eq
                      (Nat.lt_of_not_le hn) (by assumption)).2.1 hc, jsonOptPosVal] at hQ
                · tactic =>
                    dsimp +zetaDelta only at *
                    have hn : ¬ len.toNat ≤ p1 % 2 ^ 64 := by assumption
                    rw [Nat.mod_eq_of_lt hp164] at hn
                    obtain ⟨hp11, hleSkip, hltSkip64, hTailEq⟩ :=
                      (jsonScanNumber_nonzero_branch hbs hlen hltMax hposLt hp1Eq
                        (Nat.lt_of_not_le hn) (by assumption)).2.2 (by assumption) hc
                    sym =>
                      fcall hSkipDig
                      · fcall hTail
                        · fsteps
                          · tactic =>
                              rw [hTailEq] at hQ; rw [hbs] at hQ hltSkip64
                              simpa [hp11, Nat.mod_eq_of_lt hltSkip64] using hQ
                        all_goals tactic =>
                          first
                          | exact hlen
                          | exact hltMax
                          | exact hfit
                          | (rw [hp11, BitVec.toNat_ofNat, ← hbs, Nat.mod_eq_of_lt hltSkip64]
                             exact hleSkip)
                      all_goals tactic =>
                        first | exact hlen | exact hfit | (rw [hp11]; exact Nat.lt_of_not_le hn)
          all_goals tactic =>
            first
            | exact hidx
            | exact hfit
            | exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hposLt)
                (Nat.lt_trans hltMax (by decide))

theorem jsonScanEscape_wp (Γ : Env) (hSimp : Γ.Has "json_is_simple_esc" jsonIsSimpleEscSpec)
    (hHex : Γ.Has "json_is_hex" jsonIsHexSpec) :
    ∀ xs m Q X, jsonScanEscapeSpec xs m Q X → Func.wp Γ json_scan_escape_body xs m Q X := by
  rintro ⟨bufPtr, len, p, ⟨⟩⟩ mem Q X ⟨src, R, hlen, _hltMax, _hfit, hp, _hm, hQ⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : List UInt8, bs = src.take len.toNat := ⟨_, rfl⟩
  rw [← hbs] at hQ
  have hbsLen : bs.length = len.toNat := by rw [hbs]; exact List.length_take_of_le hlen
  have hpLe : p.toNat ≤ len.toNat := Nat.le_of_lt hp
  unfold Func.wp json_scan_escape_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hn1 := hbsLen.symm ▸
          (ProofKit.bv64_sub_le_const_iff hpLe (by decide : 1 < 2 ^ 64)).1.mp hc
        unfold jsonScanStrEscape at hQ; simpa [hn1, jsonOptPosVal] using hQ
    · tactic =>
        have hp1Lt := bv64_add_lt_of_not_sub_le hpLe (by decide) hc
        have hp1 := (ProofKit.bv64_step1_bv hp).1
        sym =>
          fcall hSimp
          · fsteps_nogrp
            · tactic =>
                have hST := (u8_bs_pred_of_load hbs hlen hp1Lt hp1).2 hc
                have hp2 := (ProofKit.bv64_add_const_of_le (k := 2) hp1Lt len.isLt).2
                unfold jsonScanStrEscape at hQ
                simpa [hbsLen.symm ▸ hp1Lt, hST, jsonOptPosVal, hp2] using hQ
            · tactic =>
                have hSF := (u8_bs_pred_of_load hbs hlen hp1Lt hp1).1 (by assumption)
                have hneU := (u8_bs_beq_of_load hbs hlen hp1Lt hp1 0x75).2 hc
                unfold jsonScanStrEscape at hQ
                simpa [hbsLen.symm ▸ hp1Lt, hSF, hneU, jsonOptPosVal] using hQ
            · tactic =>
                have hSF := (u8_bs_pred_of_load hbs hlen hp1Lt hp1).1 (by assumption)
                have hU := (u8_bs_beq_of_load hbs hlen hp1Lt hp1 0x75).1 (by assumption)
                have hn5 := hbsLen.symm ▸
                  (ProofKit.bv64_sub_le_const_iff hpLe (by decide : 5 < 2 ^ 64)).1.mp hc
                unfold jsonScanStrEscape at hQ
                simpa [hbsLen.symm ▸ hp1Lt, hSF, hU, hn5, jsonOptPosVal] using hQ
            · tactic =>
                have hSF := (u8_bs_pred_of_load hbs hlen hp1Lt hp1).1 (by assumption)
                have hU := (u8_bs_beq_of_load hbs hlen hp1Lt hp1 0x75).1 (by assumption)
                have hp5Lt := bv64_add_lt_of_not_sub_le hpLe (by decide) hc
                have hLtK (k : Nat) (hk : k ≤ 5) : p.toNat + k < len.toNat :=
                  Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) hp5Lt
                have hp2Lt := hLtK 2 (by decide); have hp3Lt := hLtK 3 (by decide)
                have hp4Lt := hLtK 4 (by decide)
                have hp2 := (ProofKit.bv64_add_const_of_le (k := 2) (Nat.le_of_lt hp2Lt) len.isLt).1
                have hp3 := (ProofKit.bv64_add_const_of_le (k := 3) (Nat.le_of_lt hp3Lt) len.isLt).1
                have hp4 := (ProofKit.bv64_add_const_of_le (k := 4) (Nat.le_of_lt hp4Lt) len.isLt).1
                have hp5 := (ProofKit.bv64_add_const_of_le (k := 5) (Nat.le_of_lt hp5Lt) len.isLt).1
                have hp6 := (ProofKit.bv64_add_const_of_le (k := 6) hp5Lt len.isLt).2
                unfold jsonScanStrEscape at hQ
                simp only [hbsLen.symm ▸ hp1Lt, ↓reduceDIte, hSF, Bool.false_eq_true, ↓reduceIte,
                  hU, hbsLen.symm ▸ hp5Lt] at hQ
                sym =>
                  fcall hHex
                  · fsteps_nogrp
                    · tactic =>
                        rw [(u8_bs_pred_of_load hbs hlen hp2Lt hp2).1 hc] at hQ
                        simpa [jsonOptPosVal] using hQ
                    · tactic =>
                        rw [(u8_bs_pred_of_load hbs hlen hp2Lt hp2).2 hc, Bool.true_and] at hQ
                        sym =>
                          fcall hHex
                          · fsteps_nogrp
                            · tactic =>
                                rw [(u8_bs_pred_of_load hbs hlen hp3Lt hp3).1 hc] at hQ
                                simpa [jsonOptPosVal] using hQ
                            · tactic =>
                                rw [(u8_bs_pred_of_load hbs hlen hp3Lt hp3).2 hc,
                                  Bool.true_and] at hQ
                                sym =>
                                  fcall hHex
                                  · fsteps_nogrp
                                    · tactic =>
                                        rw [(u8_bs_pred_of_load hbs hlen hp4Lt hp4).1 hc] at hQ
                                        simpa [jsonOptPosVal] using hQ
                                    · tactic =>
                                        rw [(u8_bs_pred_of_load hbs hlen hp4Lt hp4).2 hc,
                                          Bool.true_and] at hQ
                                        sym =>
                                          fcall hHex
                                          · fsteps_nogrp
                                            · tactic =>
                                                rw [(u8_bs_pred_of_load hbs hlen hp5Lt hp5).1 hc]
                                                  at hQ
                                                simpa [jsonOptPosVal] using hQ
                                            · tactic =>
                                                rw [(u8_bs_pred_of_load hbs hlen hp5Lt hp5).2 hc]
                                                  at hQ
                                                simpa [jsonOptPosVal, hp6] using hQ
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
      match jsonScanStrEscape bs some p with | none => none | some np => f np := by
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
              isAsciiHex bs[p + 4] && isAsciiHex bs[p + 5] <;> simp [hh] at h; omega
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
  simp only [hp, ↓reduceDIte, beq_self_eq_true, ↓reduceIte, hb92,
    show (0x5c == (0x22 : UInt8)) = false by decide, Bool.false_eq_true]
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
  rw [hLhs, jsonScanStrLoop_succ]; unfold jsonScanStrAtPos
  simp only [hp, ↓reduceDIte]
  rcases hst with hnz | ⟨rfl, h34, h92, h20⟩
  · simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte]
  · simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne h34, Bool.false_eq_true,
      beq_false_of_ne h92, h20, ↓reduceIte]

end

end LeanQbe.T.Examples.Codecs
