/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
public import LeanQbe.T.Examples.Codecs.CborSpec
public import LeanQbe.T.Examples.Codecs.CborProgram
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
# Verified Deterministic CBOR Codec Separation-Logic Proofs (`Codecs.CborProofs1`)

Full `FrameCalc` / `C0Stepper` WP verification (`<= std3`) of every function in
`cborModule`, establishing `ModuleOk cborEnv cborModule` and sequential encode/decode
round-trip soundness.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes

@[expose] public section

/-- `cbor_head_len(val)` spec. -/
def cborHeadLenSpec : Spec [i64] [i64] :=
  fun (val, ()) m Q _ => Q (BitVec.ofNat 64 (cborHeadLen val.toNat), ()) m
/-- `cbor_head_arg_ok(mt, val)` spec. -/
def cborHeadArgOkSpec : Spec [i64, i64] [i64] :=
  fun (mt, val, ()) m Q _ => Q (if cborHeadArgValid mt.toNat val.toNat then 1#64 else 0#64, ()) m
/-- `cbor_ext_len(ai)` spec. -/
def cborExtLenSpec : Spec [i64] [i64] :=
  fun (ai, ()) m Q _ => Q (if 24 ≤ ai.toNat ∧ ai.toNat ≤ 27 then
    BitVec.ofNat 64 (cborArgBytes ai.toNat) else 0#64, ()) m
/-- `cbor_ext_min(mt, ai)` spec. -/
def cborExtMinSpec : Spec [i64, i64] [i64] :=
  fun (mt, ai, ()) m Q _ =>
    Q (if mt == 7#64 then (if ai == 24#64 then 32#64 else 0xffffffffffffffff#64)
       else if 24 ≤ ai.toNat ∧ ai.toNat ≤ 27 then BitVec.ofNat 64 (cborArgMin ai.toNat)
       else 0xffffffffffffffff#64, ()) m
/-- `cbor_encode_head(dst, dst_cap, mt, val)` spec. -/
def cborEncodeHeadSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstPtr, dstCap, mt, val, ()) m Q _ => ∃ (dst : List UInt8) (R : Mem 64 → Prop),
    dstCap.toNat ≤ dst.length ∧ dst.length ≤ 2 ^ 64 ∧ (bytes dstPtr dst ⋆ R) m ∧
    ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
      (match cborEncodeHead mt.toNat val.toNat with
       | some h => if h.length ≤ dstCap.toNat then rc = BitVec.ofNat 64 h.length ∧
           dst'.take h.length = h else rc = 0xffffffffffffffff#64 ∧ dst' = dst
       | none => rc = 0xffffffffffffffff#64 ∧ dst' = dst) →
      (bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m'
/-- `cbor_read_be(src, off, k)` spec. -/
def cborReadBeSpec : Spec [i64, i64, i64] [i64] :=
  fun (srcPtr, off, k, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    off.toNat + k.toNat ≤ src.length ∧ k.toNat ≤ 8 ∧ src.length ≤ 2 ^ 64 ∧
    (bytes srcPtr src ⋆ R) m ∧
    Q (BitVec.ofNat 64 (decodeBeNat (sliceRange src off.toNat (off.toNat + k.toNat))), ()) m
/-- `cbor_copy_range(dst, dst_off, src, src_off, len)` spec. -/
def cborCopyRangeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (dstPtr, dstOff, srcPtr, srcOff, len, ()) m Q _ =>
    ∃ (dst src : List UInt8) (R : Mem 64 → Prop),
      srcOff.toNat + len.toNat ≤ src.length ∧ dstOff.toNat + len.toNat ≤ dst.length ∧
      src.length ≤ 2 ^ 64 ∧ dst.length ≤ 2 ^ 64 ∧ (bytes dstPtr dst ⋆ bytes srcPtr src ⋆ R) m ∧
      ∀ (dst' : List UInt8) (m' : Mem 64),
        dst' = dst.take dstOff.toNat ++ sliceRange src srcOff.toNat (srcOff.toNat + len.toNat) ++
          dst.drop (dstOff.toNat + len.toNat) → (bytes dstPtr dst' ⋆ bytes srcPtr src ⋆ R) m' →
        Q (len, ()) m'
/-- `cbor_decode_head(src, src_len, out_mt_val)` spec. -/
def cborDecodeHeadSpec : Spec [i64, i64, i64] [i64] :=
  fun (srcPtr, srcLen, outPtr, ()) m Q _ => ∃ (src outBs : List UInt8) (R : Mem 64 → Prop),
    srcLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ 16 ≤ outBs.length ∧ outBs.length ≤ 2 ^ 64 ∧
    (bytes srcPtr src ⋆ bytes outPtr outBs ⋆ R) m ∧
    ∀ (rc : BitVec 64) (outBs' : List UInt8) (m' : Mem 64), outBs'.length = outBs.length →
      (match cborDecodeHead (src.take srcLen.toNat) with
       | some (mt, val, _) => rc = BitVec.ofNat 64 (cborHeadLen val) ∧
           outBs'.take 16 = bytesOf (t := i64) [BitVec.ofNat 64 mt, BitVec.ofNat 64 val]
       | none => rc = 0xffffffffffffffff#64 ∧ outBs' = outBs) →
      (bytes srcPtr src ⋆ bytes outPtr outBs' ⋆ R) m' → Q (rc, ()) m'
/-- `cbor_utf8_step(state, b)` spec. -/
def cborUtf8StepSpec : Spec [i64, i64] [i64] :=
  fun (st, b, ()) m Q _ => st.toNat < 9 ∧ b.toNat < 256 ∧
    Q (BitVec.ofNat 64 (utf8DfaStep st.toNat (utf8ByteClass (UInt8.ofNat b.toNat))), ()) m
/-- `cbor_utf8_range(buf, off, len)` spec. -/
def cborUtf8RangeSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, off, len, ()) m Q _ => ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    off.toNat + len.toNat ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧ (bytes bufPtr bs ⋆ R) m ∧
    Q (if validUtf8 (sliceRange bs off.toNat (off.toNat + len.toNat)) then 1#64 else 0#64, ()) m
/-- `cbor_utf8_ok(buf, len)` spec. -/
def cborUtf8OkSpec : Spec [i64, i64] [i64] :=
  fun (bufPtr, len, ()) m Q _ => ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    len.toNat ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧ (bytes bufPtr bs ⋆ R) m ∧
    Q (if validUtf8 (bs.take len.toNat) then 1#64 else 0#64, ()) m
/-- `cbor_encode_bytes(src, src_len, dst, dst_cap, is_text)` spec. -/
def cborEncodeBytesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (srcPtr, srcLen, dstPtr, dstCap, isText, ()) m Q _ =>
    ∃ (src dst : List UInt8) (R : Mem 64 → Prop),
      srcLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ dstCap.toNat ≤ dst.length ∧
      dst.length ≤ 2 ^ 64 ∧ (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ R) m ∧
      ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
        (match cborEncodeBytes (isText != 0#64) (src.take srcLen.toNat) with
         | some e => if e.length ≤ dstCap.toNat then rc = BitVec.ofNat 64 e.length ∧
             dst'.take e.length = e else rc = 0xffffffffffffffff#64 ∧ dst' = dst
         | none => rc = 0xffffffffffffffff#64 ∧ dst' = dst) →
        (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m'
/-- `cbor_is_bytes_mt(mt)` spec. -/
def cborIsBytesMtSpec : Spec [i64] [i64] :=
  fun (mt, ()) m Q _ => Q (if mt == 2#64 || mt == 3#64 then 1#64 else 0#64, ()) m
/-- `cbor_bytes_copy(src, hlen, val, dst, expected_mt)` spec. -/
def cborBytesCopySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (srcPtr, hlen, val, dstPtr, expectedMt, ()) m Q _ =>
    ∃ (src dst : List UInt8) (R : Mem 64 → Prop),
      hlen.toNat + val.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ val.toNat ≤ dst.length ∧
      dst.length ≤ 2 ^ 64 ∧ (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ R) m ∧
      ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
        (let seg := sliceRange src hlen.toNat (hlen.toNat + val.toNat)
         if expectedMt == 3#64 && !validUtf8 seg then rc = 0xffffffffffffffff#64 ∧ dst' = dst
         else rc = val ∧ dst'.take val.toNat = seg) →
        (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m'
/-- `cbor_decode_bytes(src, src_len, dst, dst_cap, expected_mt)` spec. -/
def cborDecodeBytesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (srcPtr, srcLen, dstPtr, dstCap, expectedMt, ()) m Q _ =>
    ∃ (src dst : List UInt8) (R : Mem 64 → Prop),
      srcLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ dstCap.toNat ≤ dst.length ∧
      dst.length ≤ 2 ^ 64 ∧ (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ R) m ∧
      ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
        (match cborDecodeBytes expectedMt.toNat (src.take srcLen.toNat) with
         | some p => if p.length ≤ dstCap.toNat then rc = BitVec.ofNat 64 p.length ∧
             dst'.take p.length = p else rc = 0xffffffffffffffff#64 ∧ dst' = dst
         | none => rc = 0xffffffffffffffff#64 ∧ dst' = dst) →
        (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m'
/-- `cbor_f16_ok(fbits)` spec. -/
def cborF16OkSpec : Spec [i64] [i64] :=
  fun (fbits, ()) m Q _ => Q (if cborF16Canonical ⟨fbits⟩ then 1#64 else 0#64, ()) m
/-- `cbor_f32_ok(fbits)` spec. -/
def cborF32OkSpec : Spec [i64] [i64] :=
  fun (fbits, ()) m Q _ => Q (if cborF32Canonical ⟨fbits⟩ then 1#64 else 0#64, ()) m
/-- `cbor_f64_ok(fbits)` spec. -/
def cborF64OkSpec : Spec [i64] [i64] :=
  fun (fbits, ()) m Q _ => Q (if cborF64Canonical ⟨fbits⟩ then 1#64 else 0#64, ()) m
/-- `cbor_float_ok(ai, fbits)` spec. -/
def cborFloatOkSpec : Spec [i64, i64] [i64] :=
  fun (ai, fbits, ()) m Q _ =>
    Q (if (if ai == 25#64 then cborF16Canonical ⟨fbits⟩
           else if ai == 26#64 then cborF32Canonical ⟨fbits⟩
           else if ai == 27#64 then cborF64Canonical ⟨fbits⟩ else false)
       then 1#64 else 0#64, ()) m
/-- `cbor_u64_min(a, b)` spec. -/
def cborU64MinSpec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ => Q (if b.toNat < a.toNat then b else a, ()) m
/-- `cbor_lex_lt(src, s1, e1, s2, e2)` spec. -/
def cborLexLtSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (srcPtr, s1, e1, s2, e2, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    s1.toNat ≤ e1.toNat ∧ e1.toNat ≤ src.length ∧ s2.toNat ≤ e2.toNat ∧
    e2.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ (bytes srcPtr src ⋆ R) m ∧
    Q (if cborLexLt (sliceRange src s1.toNat e1.toNat) (sliceRange src s2.toNat e2.toNat)
       then 1#64 else 0#64, ()) m
/-- `cbor_pop_frames(src, pos, work, sp)` spec. -/
def cborPopFramesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (srcPtr, pos, workPtr, sp, ()) m Q _ =>
    ∃ (src : List UInt8) (ws : List (BitVec 64)) (stk : List CborFrame)
      (md sl : Nat) (R : Mem 64 → Prop),
      pos.toNat ≤ sl ∧ sl ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ 5 * md ≤ 2 ^ 61 ∧
      sp.toNat = stk.length ∧ CborStackMem md sl stk ws ∧ (∀ fr ∈ stk, fr.curStart ≤ pos.toNat) ∧
      (bytes srcPtr src ⋆ array64 workPtr ws ⋆ R) m ∧
      ∀ (rc : BitVec 64) (ws' : List (BitVec 64)) (m' : Mem 64), ws'.length = ws.length →
        (match cborPopFrames src pos.toNat stk with
         | some stk' => rc = BitVec.ofNat 64 stk'.length ∧ CborStackMem md sl stk' ws' ∧
             (∀ fr ∈ stk', fr.curStart ≤ pos.toNat)
         | none => rc = 0xffffffffffffffff#64) →
        (bytes srcPtr src ⋆ array64 workPtr ws' ⋆ R) m' → Q (rc, ()) m'
/-- `cbor_det_head_valid(src, pos, src_len)` spec. -/
def cborDetHeadValidSpec : Spec [i64, i64, i64] [i64] :=
  fun (srcPtr, pos, srcLen, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop),
    srcLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ (bytes srcPtr src ⋆ R) m ∧
    Q (if (cborDecodeDetHeadAt (src.take srcLen.toNat) pos.toNat).isSome then 1#64 else 0#64, ()) m
/-- `cbor_det_head_p1(src, pos)` spec. -/
def cborDetHeadP1Spec : Spec [i64, i64] [i64] :=
  fun (srcPtr, pos, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop) (mt val nextPos : Nat),
    pos.toNat < src.length ∧ src.length ≤ 2 ^ 64 ∧
    cborDecodeDetHeadAt src pos.toNat = some (mt, val, nextPos) ∧ (bytes srcPtr src ⋆ R) m ∧
    Q (BitVec.ofNat 64 nextPos, ()) m
/-- `cbor_det_head_val(src, pos)` spec. -/
def cborDetHeadValSpec : Spec [i64, i64] [i64] :=
  fun (srcPtr, pos, ()) m Q _ => ∃ (src : List UInt8) (R : Mem 64 → Prop) (mt val nextPos : Nat),
    pos.toNat < src.length ∧ src.length ≤ 2 ^ 64 ∧
    cborDecodeDetHeadAt src pos.toNat = some (mt, val, nextPos) ∧ val < 2 ^ 64 ∧
    (bytes srcPtr src ⋆ R) m ∧ Q (BitVec.ofNat 64 val, ()) m
/-- `cbor_is_scalar_mt(mt)` spec. -/
def cborIsScalarMtSpec : Spec [i64] [i64] :=
  fun (mt, ()) m Q _ => Q (if mt.toNat ≤ 1 ∨ mt.toNat = 7 then 1#64 else 0#64, ()) m
/-- `cbor_push_frame(work, sp, kind, rem, cstart)` spec. -/
def cborPushFrameSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, sp, kind, rem, cstart, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (stk : List CborFrame) (md sl : Nat) (R : Mem 64 → Prop),
      sp.toNat = stk.length ∧ stk.length < md ∧ 5 * md ≤ 2 ^ 61 ∧
      kind.toNat ≤ 3 ∧ cstart.toNat ≤ sl ∧ CborStackMem md sl stk ws ∧ (array64 workPtr ws ⋆ R) m ∧
      ∀ (ws' : List (BitVec 64)) (m' : Mem 64),
        CborStackMem md sl (⟨kind.toNat, rem.toNat, 0, 0, cstart.toNat⟩ :: stk) ws' →
        (array64 workPtr ws' ⋆ R) m' → Q (sp + 1#64, ()) m'
/-- `cbor_validate_det(src, src_len, work, work_cap)` spec. -/
def cborValidateDetSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (srcPtr, srcLen, workPtr, workCap, ()) m Q _ => ∃ (src wb : List UInt8) (R : Mem 64 → Prop),
    srcLen.toNat ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ workCap.toNat ≤ wb.length ∧
    wb.length ≤ 2 ^ 64 ∧ (bytes srcPtr src ⋆ bytes workPtr wb ⋆ R) m ∧
    ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      rc = (if cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat)
            then 1#64 else 0#64) →
      (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R) m' → Q (rc, ()) m'

end

public section

theorem cborHeadLen_wp (Γ : Env) :
    ∀ xs m Q X, cborHeadLenSpec xs m Q X → Func.wp Γ cbor_head_len_body xs m Q X := by
  rintro ⟨val, ⟨⟩⟩ mem Q X hQ; dsimp only [cborHeadLenSpec] at hQ; unfold Func.wp cbor_head_len_body
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      simp only [cborHeadLen] at hQ
      first
      | (have h1 := (by grind : val.toNat < 24); simpa [h1] using hQ)
      | (have h1 := (by grind : ¬ val.toNat < 24)
         first
         | (have h2 := (by grind : val.toNat < 0x100); simpa [h1, h2] using hQ)
         | (have h2 := (by grind : ¬ val.toNat < 0x100)
            first
            | (have h3 := (by grind : val.toNat < 0x10000); simpa [h1, h2, h3] using hQ)
            | (have h3 := (by grind : ¬ val.toNat < 0x10000)
               first
               | (have h4 := (by grind : val.toNat < 0x100000000)
                  simpa [h1, h2, h3, h4] using hQ)
               | (have h4 := (by grind : ¬ val.toNat < 0x100000000)
                  simpa [h1, h2, h3, h4] using hQ))))

theorem cborHeadArgOk_wp (Γ : Env) :
    ∀ xs m Q X, cborHeadArgOkSpec xs m Q X → Func.wp Γ cbor_head_arg_ok_body xs m Q X := by
  rintro ⟨mt, val, ⟨⟩⟩ mem Q X hQ; dsimp only [cborHeadArgOkSpec] at hQ
  unfold Func.wp cbor_head_arg_ok_body
  sym =>
    fsteps_nogrp
    all_goals tactic => first
      | (have hf : cborHeadArgValid mt.toNat val.toNat = false := by unfold cborHeadArgValid; grind
         simpa [hf] using hQ)
      | (have ht : cborHeadArgValid mt.toNat val.toNat = true := by unfold cborHeadArgValid; grind
         simpa [ht] using hQ)

theorem cborExtLen_wp (Γ : Env) :
    ∀ xs m Q X, cborExtLenSpec xs m Q X → Func.wp Γ cbor_ext_len_body xs m Q X := by
  rintro ⟨ai, ⟨⟩⟩ mem Q X hQ; dsimp only [cborExtLenSpec] at hQ; unfold Func.wp cbor_ext_len_body
  sym =>
    fsteps_nogrp
    all_goals tactic => first
      | (have h := (by grind : ai.toNat = 24); simpa [h, cborArgBytes] using hQ)
      | (have h := (by grind : ai.toNat = 25); simpa [h, cborArgBytes] using hQ)
      | (have h := (by grind : ai.toNat = 26); simpa [h, cborArgBytes] using hQ)
      | (have h := (by grind : ai.toNat = 27); simpa [h, cborArgBytes] using hQ)
      | (have h := (by grind : ¬ (24 ≤ ai.toNat ∧ ai.toNat ≤ 27)); simpa [h] using hQ)

theorem cborExtMin_wp (Γ : Env) :
    ∀ xs m Q X, cborExtMinSpec xs m Q X → Func.wp Γ cbor_ext_min_body xs m Q X := by
  rintro ⟨mt, ai, ⟨⟩⟩ mem Q X hQ; dsimp only [cborExtMinSpec] at hQ
  unfold Func.wp cbor_ext_min_body
  sym =>
    fsteps_nogrp
    all_goals tactic => first
      | (have h1 := (by grind : mt = 7#64); have h2 := (by grind : ai = 24#64)
         simpa [h1, h2] using hQ)
      | (have h1 := (by grind : mt = 7#64); have h2 := (by grind : ai ≠ 24#64)
         simpa [h1, h2] using hQ)
      | (have h7 := (by grind : mt ≠ 7#64)
         first
         | (have h := (by grind : ai.toNat = 24); simpa [h7, h, cborArgMin] using hQ)
         | (have h := (by grind : ai.toNat = 25); simpa [h7, h, cborArgMin] using hQ)
         | (have h := (by grind : ai.toNat = 26); simpa [h7, h, cborArgMin] using hQ)
         | (have h := (by grind : ai.toNat = 27); simpa [h7, h, cborArgMin] using hQ)
         | (have h := (by grind : ¬ (24 ≤ ai.toNat ∧ ai.toNat ≤ 27)); simpa [h7, h] using hQ))

theorem cborIsBytesMt_wp (Γ : Env) :
    ∀ xs m Q X, cborIsBytesMtSpec xs m Q X → Func.wp Γ cbor_is_bytes_mt_body xs m Q X := by
  rintro ⟨mt, ⟨⟩⟩ mem Q X hQ; dsimp only [cborIsBytesMtSpec] at hQ
  unfold Func.wp cbor_is_bytes_mt_body
  sym =>
    fsteps_nogrp
    all_goals tactic => first
      | (have h := (by grind : mt = 2#64); simpa [h] using hQ)
      | (have h := (by grind : mt = 3#64); simpa [h] using hQ)
      | (have h2 := (by grind : mt ≠ 2#64); have h3 := (by grind : mt ≠ 3#64)
         simpa [h2, h3] using hQ)

theorem cborIsScalarMt_wp (Γ : Env) :
    ∀ xs m Q X, cborIsScalarMtSpec xs m Q X → Func.wp Γ cbor_is_scalar_mt_body xs m Q X := by
  rintro ⟨mt, ⟨⟩⟩ mem Q X hQ; dsimp only [cborIsScalarMtSpec] at hQ
  unfold Func.wp cbor_is_scalar_mt_body
  sym =>
    fsteps_nogrp
    all_goals tactic => first
      | (have h := (by grind : mt.toNat ≤ 1); simpa [h] using hQ)
      | (have h := (by grind : mt.toNat = 7); simpa [h] using hQ)
      | (have h1 := (by grind : ¬ mt.toNat ≤ 1); have h7 := (by grind : mt.toNat ≠ 7)
         simpa [h1, h7] using hQ)

theorem cborU64Min_wp (Γ : Env) :
    ∀ xs m Q X, cborU64MinSpec xs m Q X → Func.wp Γ cbor_u64_min_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ; dsimp only [cborU64MinSpec] at hQ; unfold Func.wp cbor_u64_min_body
  sym =>
    fsteps_nogrp
    · tactic => have h := (by grind : b.toNat < a.toNat); simpa [h] using hQ
    · tactic => have h := (by grind : ¬ b.toNat < a.toNat); simpa [h] using hQ

theorem cborF16Ok_wp (Γ : Env) :
    ∀ xs m Q X, cborF16OkSpec xs m Q X → Func.wp Γ cbor_f16_ok_body xs m Q X := by
  rintro ⟨fbits, ⟨⟩⟩ mem Q X hQ; dsimp only [cborF16OkSpec] at hQ; unfold Func.wp cbor_f16_ok_body
  sym =>
    fsteps_nogrp
    all_goals tactic => first
      | (have h : cborF16Canonical ⟨fbits⟩ = false := by unfold cborF16Canonical; grind
         simpa [h] using hQ)
      | (have h : cborF16Canonical ⟨fbits⟩ = true := by unfold cborF16Canonical; grind
         simpa [h] using hQ)

theorem cborF32Ok_wp (Γ : Env) :
    ∀ xs m Q X, cborF32OkSpec xs m Q X → Func.wp Γ cbor_f32_ok_body xs m Q X := by
  rintro ⟨fbits, ⟨⟩⟩ mem Q X hQ; dsimp only [cborF32OkSpec] at hQ; unfold Func.wp cbor_f32_ok_body
  sym =>
    fsteps_nogrp
    all_goals tactic => first
      | (have h : cborF32Canonical ⟨fbits⟩ = false := by unfold cborF32Canonical; grind
         simpa [h] using hQ)
      | (have h : cborF32Canonical ⟨fbits⟩ = true := by unfold cborF32Canonical; grind
         simpa [h] using hQ)

theorem cborF64Ok_wp (Γ : Env) :
    ∀ xs m Q X, cborF64OkSpec xs m Q X → Func.wp Γ cbor_f64_ok_body xs m Q X := by
  rintro ⟨fbits, ⟨⟩⟩ mem Q X hQ; dsimp only [cborF64OkSpec] at hQ; unfold Func.wp cbor_f64_ok_body
  sym =>
    fsteps_nogrp
    all_goals tactic => first
      | (have h : cborF64Canonical ⟨fbits⟩ = false := by unfold cborF64Canonical; grind
         simpa [h] using hQ)
      | (have h : cborF64Canonical ⟨fbits⟩ = true := by unfold cborF64Canonical; grind
         simpa [h] using hQ)
      | (rw [cborF64Canonical_lo_band (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption),
          bne_eq_false_iff_eq.mpr (by assumption)] at hQ
         simpa using hQ)
      | (rw [cborF64Canonical_lo_band (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption), bne_iff_ne.mpr (by assumption)] at hQ
         simpa using hQ)

theorem cborFloatOk_wp (Γ : Env) (h16 : Γ.Has "cbor_f16_ok" cborF16OkSpec)
    (h32 : Γ.Has "cbor_f32_ok" cborF32OkSpec) (h64 : Γ.Has "cbor_f64_ok" cborF64OkSpec) :
    ∀ xs m Q X, cborFloatOkSpec xs m Q X → Func.wp Γ cbor_float_ok_body xs m Q X := by
  rintro ⟨ai, fbits, ⟨⟩⟩ mem Q X hQ; dsimp only [cborFloatOkSpec] at hQ
  unfold Func.wp cbor_float_ok_body
  sym =>
    fsteps_nogrp
    · fcall h16; fsteps_nogrp; tactic =>
        have h := (by grind : ai = 25#64); simpa [h] using hQ
    · fcall h32; fsteps_nogrp; tactic =>
        have h1 := (by grind : ai ≠ 25#64); have h2 := (by grind : ai = 26#64)
        simpa [h1, h2] using hQ
    · fcall h64; fsteps_nogrp; tactic =>
        have h1 := (by grind : ai ≠ 25#64); have h2 := (by grind : ai ≠ 26#64)
        have h3 := (by grind : ai = 27#64); simpa [h1, h2, h3] using hQ
    · tactic =>
        have h1 := (by grind : ai ≠ 25#64); have h2 := (by grind : ai ≠ 26#64)
        have h3 := (by grind : ai ≠ 27#64); simpa [h1, h2, h3] using hQ

theorem cborUtf8Step_wp (Γ : Env) :
    ∀ xs m Q X, cborUtf8StepSpec xs m Q X → Func.wp Γ cbor_utf8_step_body xs m Q X := by
  rintro ⟨st, b, ⟨⟩⟩ mem Q X ⟨hst, hb, hQ⟩; unfold Func.wp cbor_utf8_step_body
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

private theorem toBytes1_bv8 (x : BitVec 8) : Int.toBytes 1 x.toInt = [UInt8.ofBitVec x] := by
  have hx := x.isLt
  have hmod : (x.toInt % 256).toNat = x.toNat := by
    simp only [BitVec.toInt_eq_msb_cond]; split <;> omega
  simp only [Int.toBytes, Int.take, show (2 : Int) ^ 8 = 256 by decide, hmod]
  exact congrArg (· :: []) (UInt8.toNat_inj.mp (by simp))

private theorem u8_setWidth_and255_toBytes (x : BitVec 64) :
    Int.toBytes 1 (BitVec.setWidth 8 (x &&& 255#64)).toInt = [UInt8.ofNat x.toNat] := by
  have hsw : BitVec.setWidth 8 (x &&& 255#64) = BitVec.ofNat 8 x.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_and, Nat.and_two_pow_sub_one_eq_mod _ 8]
  rw [hsw, toBytes1_bv8]; rfl

private theorem cborEncHead_fail {dst : List UInt8} {dstPtr : BitVec 64} {dstCap mt val : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hQ : ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
      (match cborEncodeHead mt val with
       | some h => if h.length ≤ dstCap then rc = BitVec.ofNat 64 h.length ∧ dst'.take h.length = h
                   else rc = 0xffffffffffffffff#64 ∧ dst' = dst
       | none => rc = 0xffffffffffffffff#64 ∧ dst' = dst) →
      (bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m')
    (harg : cborHeadArgValid mt val = true) (hv : val < 2 ^ 64)
    (hlt : ¬ cborHeadLen val ≤ dstCap) (hm : (bytes dstPtr dst ⋆ R) m) :
    Q (0xffffffffffffffff#64, ()) m :=
  hQ 0xffffffffffffffff#64 dst m rfl
    (by simp [cborEncodeHead, harg, hv, cborHeadBytes_length, hlt]) hm

private theorem cborEncHead_ok (k : Nat) {dst dst' : List UInt8} {dstPtr : BitVec 64}
    {dstCap mt val : Nat} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i64]}
    (hQ : ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
      (match cborEncodeHead mt val with
       | some h => if h.length ≤ dstCap then rc = BitVec.ofNat 64 h.length ∧ dst'.take h.length = h
                   else rc = 0xffffffffffffffff#64 ∧ dst' = dst
       | none => rc = 0xffffffffffffffff#64 ∧ dst' = dst) →
      (bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m')
    (harg : cborHeadArgValid mt val = true) (hv : val < 2 ^ 64)
    (hlen : cborHeadLen val = k) (hok : k ≤ dstCap) (hdp : dst'.length = dst.length)
    (htake : dst'.take k = cborHeadBytes mt val) (hm' : (bytes dstPtr dst' ⋆ R) m') :
    Q (BitVec.ofNat 64 k, ()) m' :=
  hQ (BitVec.ofNat 64 k) dst' m' hdp
    (by simp [cborEncodeHead, harg, hv, cborHeadBytes_length, hlen, htake, hok]) hm'

private theorem cborEncHead_hb0 {mt k : BitVec 64} (hmt : mt.toNat < 8) (hk : k.toNat < 32) :
    Int.toBytes 1 (BitVec.setWidth 8 (mt <<< 5 ||| k)).toInt =
      [UInt8.ofNat ((mt.toNat % 8) * 32 + k.toNat)] := by
  rw [toBytes1_bv8, u8_bv64_eq_ofNat hmt hk, Nat.mod_eq_of_lt hmt]

private theorem cborEncHead_step_shr {p' p : List UInt8} {off sh : Nat} {val : BitVec 64}
    (hpe : p' = p.take off ++ Int.toBytes 1 (BitVec.setWidth 8 (val >>> sh &&& 255#64)).toInt ++
      p.drop (off + 1))
    (hof : off ≤ p.length) :
    p'.take (off + 1) = p.take off ++ [UInt8.ofNat (val.toNat / 2 ^ sh)] := by
  rw [hpe, u8_setWidth_and255_toBytes (val >>> sh), take_add1_splice p off _ hof,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem cborEncHead_step_low {p' p : List UInt8} {off : Nat} {val : BitVec 64}
    (hpe : p' = p.take off ++ Int.toBytes 1 (BitVec.setWidth 8 (val &&& 255#64)).toInt ++
      p.drop (off + 1))
    (hof : off ≤ p.length) : p'.take (off + 1) = p.take off ++ [UInt8.ofNat val.toNat] := by
  rw [hpe, u8_setWidth_and255_toBytes val, take_add1_splice p off _ hof]

theorem cborEncodeHead_wp (Γ : Env) (hArgOk : Γ.Has "cbor_head_arg_ok" cborHeadArgOkSpec)
    (hHeadLen : Γ.Has "cbor_head_len" cborHeadLenSpec) :
    ∀ xs m Q X, cborEncodeHeadSpec xs m Q X → Func.wp Γ cbor_encode_head_body xs m Q X := by
  rintro ⟨dstPtr, dstCap, mt, val, ⟨⟩⟩ mem Q X ⟨dst, R, hcap, hfit, hm, hQ⟩
  unfold Func.wp cbor_encode_head_body
  sym =>
    fsteps_nogrp; fcall hArgOk; fsteps_nogrp
    · tactic =>
        exact hQ 0xffffffffffffffff#64 dst mem rfl (by
          have hbad : cborHeadArgValid mt.toNat val.toNat = false := by
            by_cases hv : cborHeadArgValid mt.toNat val.toNat = true
            · exfalso
              have hc0 : (if cborHeadArgValid mt.toNat val.toNat = true then 1#64 else 0#64) =
                  0#64 := (by assumption)
              simp [hv] at hc0
            · simp [hv]
          simp [cborEncodeHead, hbad]) hm
    · fcall hHeadLen
      tactic =>
        obtain ⟨harg, hmt8⟩ := cborHeadArgValid_of_ne0 (by assumption)
        rcases cborHeadLen_cases val.toNat with ⟨hv1, hlen⟩ | ⟨hn1, hv2, hlen⟩ |
          ⟨hn1, hn2, hv3, hlen⟩ | ⟨hn1, hn2, hn3, hv5, hlen⟩ | ⟨hn1, hn2, hn3, hn5, hlen⟩
        · rw [hlen]; sym =>
            fsteps
            · tactic => exact cborEncHead_fail hQ harg val.isLt (by grind) hm
            · tactic =>
                rename_i m0 p0 p0_h hp0 hm0
                have htake : p0.take 1 = cborHeadBytes mt.toNat val.toNat := by
                  rw [p0_h, cborEncHead_hb0 hmt8 (by omega), take_add1_splice_zero]
                  simp [cborHeadBytes, hv1]
                exact cborEncHead_ok 1 hQ harg val.isLt hlen (by omega) hp0 htake hm0
            all_goals (tactic => grind)
        · rw [hlen]; sym =>
            fsteps
            · tactic => exact cborEncHead_fail hQ harg val.isLt (by grind) hm
            · tactic =>
                rename_i m0 p0 p0_h hp0 _ m1 p1 p1_h hp1 hm1
                have htake : p1.take 2 = cborHeadBytes mt.toNat val.toNat := by
                  rw [cborEncHead_step_low p1_h (by omega), p0_h, cborEncHead_hb0 hmt8 (by decide),
                    take_add1_splice_zero]
                  simp [cborHeadBytes, hn1, hv2, beBytesNat_len1]
                exact cborEncHead_ok 2 hQ harg val.isLt hlen (by omega) (hp1.trans hp0) htake hm1
            all_goals (tactic => grind)
        · rw [hlen]; sym =>
            fsteps
            · tactic => exact cborEncHead_fail hQ harg val.isLt (by grind) hm
            · tactic =>
                rename_i m0 p0 p0_h hp0 _ m1 p1 p1_h hp1 _ m2 p2 p2_h hp2 hm2
                have htake : p2.take 3 = cborHeadBytes mt.toNat val.toNat := by
                  rw [cborEncHead_step_low p2_h (by omega), cborEncHead_step_shr p1_h (by omega),
                    p0_h, cborEncHead_hb0 hmt8 (by decide), take_add1_splice_zero]
                  simp [cborHeadBytes, hn1, hn2, hv3, beBytesNat_len2 hv3]
                exact cborEncHead_ok 3 hQ harg val.isLt hlen (by omega)
                  (by rw [hp2, hp1, hp0]) htake hm2
            all_goals (tactic => grind)
        · rw [hlen]; sym =>
            fsteps
            · tactic => exact cborEncHead_fail hQ harg val.isLt (by grind) hm
            · tactic =>
                rename_i m0 p0 p0_h hp0 _ m1 p1 p1_h hp1 _ m2 p2 p2_h hp2 _
                  m3 p3 p3_h hp3 _ m4 p4 p4_h hp4 hm4
                have htake : p4.take 5 = cborHeadBytes mt.toNat val.toNat := by
                  rw [cborEncHead_step_low p4_h (by omega), cborEncHead_step_shr p3_h (by omega),
                    cborEncHead_step_shr p2_h (by omega), cborEncHead_step_shr p1_h (by omega),
                    p0_h, cborEncHead_hb0 hmt8 (by decide), take_add1_splice_zero]
                  simp [cborHeadBytes, hn1, hn2, hn3, hv5, beBytesNat_len4 hv5]
                exact cborEncHead_ok 5 hQ harg val.isLt hlen (by omega)
                  (by rw [hp4, hp3, hp2, hp1, hp0]) htake hm4
            all_goals (tactic => grind)
        · rw [hlen]; sym =>
            fsteps
            · tactic => exact cborEncHead_fail hQ harg val.isLt (by grind) hm
            · tactic =>
                rename_i m0 p0 p0_h hp0 _ m1 p1 p1_h hp1 _ m2 p2 p2_h hp2 _
                  m3 p3 p3_h hp3 _ m4 p4 p4_h hp4 _ m5 p5 p5_h hp5 _ m6 p6 p6_h hp6 _
                  m7 p7 p7_h hp7 _ m8 p8 p8_h hp8 hm8
                have htake : p8.take 9 = cborHeadBytes mt.toNat val.toNat := by
                  rw [cborEncHead_step_low p8_h (by omega), cborEncHead_step_shr p7_h (by omega),
                    cborEncHead_step_shr p6_h (by omega), cborEncHead_step_shr p5_h (by omega),
                    cborEncHead_step_shr p4_h (by omega), cborEncHead_step_shr p3_h (by omega),
                    cborEncHead_step_shr p2_h (by omega), cborEncHead_step_shr p1_h (by omega),
                    p0_h, cborEncHead_hb0 hmt8 (by decide), take_add1_splice_zero]
                  simp [cborHeadBytes, hn1, hn2, hn3, hn5, beBytesNat_len8]
                exact cborEncHead_ok 9 hQ harg val.isLt hlen (by omega)
                  (by rw [hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, hp0]) htake hm8
            all_goals (tactic => grind)

private theorem bv64_add_mod_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv64_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  simpa [show (1#64).toNat = 1 from rfl] using bv64_add_mod_lt (a := a) (b := 1#64) h

theorem cborReadBe_wp (Γ : Env) :
    ∀ xs m Q X, cborReadBeSpec xs m Q X → Func.wp Γ cbor_read_be_body xs m Q X := by
  rintro ⟨srcPtr, off, k, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hk8, hfit, hm, hQ⟩
  unfold Func.wp cbor_read_be_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i64, i64]) (fun (v, j, ()) m => m = mem ∧ j.toNat ≤ k.toNat ∧
        v.toNat = decodeBeNat (sliceRange src off.toNat (off.toNat + j.toNat)))
        (fun (_, j, ()) _ => k.toNat - j.toNat)
        (fun _ _ => by sym => fsteps; tactic =>
          exact ⟨rfl, Nat.zero_le _, by simp [sliceRange_self_empty, decodeBeNat, decodeBeNatGo]⟩)
        (fun _ ⟨v, j, ⟨⟩⟩ m hi _ => by
          rcases hi with ⟨rfl, hjLe, hvEq⟩; dsimp only
          sym =>
            fsteps
            · tactic =>
                have hjLt : j.toNat < k.toNat := hc
                rw [bv64_add1_toNat (by have := k.isLt; omega)]; omega
            · tactic =>
                have hjLt : j.toNat < k.toNat := hc
                have hidx : off.toNat + j.toNat < src.length := by omega
                have hofj : (off + j).toNat = off.toNat + j.toNat := bv64_add_mod_lt (by omega)
                have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
                  bv64_add1_toNat (by have := k.isLt; omega)
                have hslen : (sliceRange src off.toNat (off.toNat + j.toNat)).length = j.toNat :=
                  sliceRange_len_add src off.toNat j.toNat (by omega)
                have hvLt : v.toNat < 2 ^ 56 := by
                  rw [hvEq]
                  have := decodeBeNat_lt_pow (sliceRange src off.toNat (off.toNat + j.toNat))
                  rw [hslen] at this
                  have h256 := Nat.pow_le_pow_right (by decide : 0 < 256) (by omega : j.toNat ≤ 7)
                  have hpw : 256 ^ 7 = 2 ^ 56 := by decide
                  omega
                refine ⟨rfl, by rw [hj1]; omega, ?_⟩
                rw [hj1, sliceRange_succ src off.toNat j.toNat hidx, decodeBeNat_snoc, ← hvEq]
                dsimp +zetaDelta only
                rw [FC.ofInt_ofBytes_take1 src (off + j).toNat (by rw [hofj]; exact hidx)]
                have hbx : (BitVec.setWidth 64 src[(off + j).toNat].toBitVec).toNat =
                    src[off.toNat + j.toNat].toNat := by
                  rw [BitVec.toNat_setWidth,
                    Nat.mod_eq_of_lt (by have := src[(off + j).toNat].toNat_lt; omega)]
                  simp [hofj]
                have hres :=
                  bv64_shl8_or hvLt (by rw [hbx]; exact src[off.toNat + j.toNat].toNat_lt)
                rwa [hbx] at hres
            · tactic =>
                have hjEq : j.toNat = k.toNat := by grind
                have hveq : v =
                    BitVec.ofNat 64 (decodeBeNat (sliceRange src off.toNat (off.toNat +
                        k.toNat))) :=
                  BitVec.eq_of_toNat_eq (by
                    rw [hvEq, hjEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
                    have := decodeBeNat_lt_pow (sliceRange src off.toNat (off.toNat + k.toNat))
                    rw [sliceRange_len_add src off.toNat k.toNat hlen] at this
                    have h256 := Nat.pow_le_pow_right (by decide : 0 < 256) hk8
                    have hpw : 256 ^ 8 = 2 ^ 64 := by decide
                    omega)
                simpa [hveq] using hQ)

theorem cborCopyRange_wp (Γ : Env) :
    ∀ xs m Q X, cborCopyRangeSpec xs m Q X → Func.wp Γ cbor_copy_range_body xs m Q X := by
  rintro ⟨dstPtr, dstOff, srcPtr, srcOff, len, ⟨⟩⟩ mem Q X
    ⟨dst, src, R, hsrcLen, hdstLen, hsrcFit, hdstFit, hm, hQ⟩
  unfold Func.wp cbor_copy_range_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i64]) (fun (i, ()) m => ∃ dstCur, dstCur.length = dst.length ∧
        i.toNat ≤ len.toNat ∧ dstCur = dst.take dstOff.toNat ++
          sliceRange src srcOff.toNat (srcOff.toNat + i.toNat) ++
          dst.drop (dstOff.toNat + i.toNat) ∧ (bytes dstPtr dstCur ⋆ bytes srcPtr src ⋆ R) m)
        (fun (i, ()) _ => len.toNat - i.toNat)
        (fun _ _ => by sym => fsteps; tactic =>
          exact ⟨dst, rfl, Nat.zero_le _, by simp [sliceRange_self_empty], hm⟩)
        (fun _ ⟨i, ⟨⟩⟩ m hi _ => by
          rcases hi with ⟨dstCur, hCurLen, hiLe, hCurEq, hmCur⟩; dsimp only
          sym =>
            fsteps
            · tactic =>
                have hiLt : i.toNat < len.toNat := hc
                rw [bv64_add1_toNat (by have := len.isLt; omega)]; omega
            · tactic =>
                have hiLt : i.toNat < len.toNat := hc
                have hsIdx : srcOff.toNat + i.toNat < src.length := by omega
                have hsi : (srcOff + i).toNat = srcOff.toNat + i.toNat := bv64_add_mod_lt (by omega)
                have hdi : (dstOff + i).toNat = dstOff.toNat + i.toNat := bv64_add_mod_lt (by omega)
                have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
                  bv64_add1_toNat (by have := len.isLt; omega)
                rename_i m_nxt pk pk_h hpk hm_nxt
                refine ⟨pk, by rw [hpk, hCurLen], by rw [hi1]; omega, ?_, by framecalc using hm_nxt⟩
                rw [pk_h, hdi]; dsimp +zetaDelta only
                rw [FC.ofInt_ofBytes_take1 src (srcOff + i).toNat (by rw [hsi]; exact hsIdx),
                  toBytes1_bv8]
                have hb : [UInt8.ofBitVec src[(srcOff + i).toNat].toBitVec] =
                    [src[srcOff.toNat + i.toNat]] := by simp [hsi]
                rw [hb, splice_eq_set dstCur (dstOff.toNat + i.toNat) _ (by omega), hCurEq, hi1]
                exact list_take_slice_append_step dst src dstOff.toNat srcOff.toNat i.toNat
                  hsIdx (by omega)
            · tactic =>
                have hiEq : i.toNat = len.toNat := by grind
                rw [hiEq] at hCurEq; exact hQ dstCur m hCurEq hmCur)

theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by simp)

theorem bv64_and31_toNat (b : UInt8) :
    (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat = b.toNat % 32 := by
  have := UInt8.toNat_lt b; simp [BitVec.toNat_and, Nat.and_two_pow_sub_one_eq_mod _ 5]

private theorem cborArgBytes_pos_le8 {ai : Nat} (h1 : 24 ≤ ai) (h2 : ai ≤ 27) :
    1 ≤ cborArgBytes ai ∧ cborArgBytes ai ≤ 8 := by
  rcases (by omega : ai = 24 ∨ ai = 25 ∨ ai = 26 ∨ ai = 27) with
    h | h | h | h <;> simp [h, cborArgBytes]

theorem cborExtLen_eq0_gt27 (ib : UInt8) (_hn24 : ¬ ib.toNat % 32 < 24)
    (hc0 : (if 24 ≤ (BitVec.setWidth 64 ib.toBitVec &&& 31#64).toNat ∧
        (BitVec.setWidth 64 ib.toBitVec &&& 31#64).toNat ≤ 27 then
      BitVec.ofNat 64 (cborArgBytes (BitVec.setWidth 64 ib.toBitVec &&& 31#64).toNat)
      else 0#64) = 0#64) : ¬ ib.toNat % 32 ≤ 27 := fun hle => by
  have hge24 : 24 ≤ ib.toNat % 32 := by omega
  have hlt8 := cborArgBytes_pos_le8 hge24 hle
  simp only [bv64_and31_toNat ib, hge24, hle, and_self, ↓reduceIte] at hc0
  have htn := congrArg BitVec.toNat hc0
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : cborArgBytes (ib.toNat % 32) < 2 ^ 64)] at htn
  omega

theorem cborExtLen_ne0_bounds (ib : UInt8) (hn24 : ¬ ib.toNat % 32 < 24)
    (hcne : (if 24 ≤ (BitVec.setWidth 64 ib.toBitVec &&& 31#64).toNat ∧
        (BitVec.setWidth 64 ib.toBitVec &&& 31#64).toNat ≤ 27 then
      BitVec.ofNat 64 (cborArgBytes (BitVec.setWidth 64 ib.toBitVec &&& 31#64).toNat)
      else 0#64) ≠ 0#64) :
    24 ≤ ib.toNat % 32 ∧ ib.toNat % 32 ≤ 27 ∧ 1 ≤ cborArgBytes (ib.toNat % 32) ∧
    cborArgBytes (ib.toNat % 32) ≤ 8 ∧ cborArgMin (ib.toNat % 32) < 2 ^ 64 := by
  have hle27 : ib.toNat % 32 ≤ 27 := by
    by_cases h : ib.toNat % 32 ≤ 27; exact h; exfalso; apply hcne; simp [bv64_and31_toNat ib, h]
  have hb := cborArgBytes_pos_le8 (by omega) hle27
  have hmin : cborArgMin (ib.toNat % 32) < 2 ^ 64 := by
    rcases (by omega : ib.toNat % 32 = 24 ∨ ib.toNat % 32 = 25 ∨ ib.toNat % 32 = 26 ∨
      ib.toNat % 32 = 27) with h | h | h | h <;> simp [h, cborArgMin]
  exact ⟨by omega, hle27, hb.1, hb.2, hmin⟩

theorem decodeBeNat_lt_u64 {xs : List UInt8} (hle : xs.length ≤ 8) :
    decodeBeNat xs < 2 ^ 64 := by
  have h1 := decodeBeNat_lt_pow xs; have h2 := Nat.pow_le_pow_right (by decide : 0 < 256) hle
  have hpw : 256 ^ 8 = 2 ^ 64 := by decide
  omega

theorem bv64_sub_sub1_eq {a b : BitVec 64} (hlt : b.toNat < a.toNat) :
    (2 ^ 64 - OfNat.ofNat 1 % 2 ^ 64 + (2 ^ 64 - b.toNat + a.toNat)) % 2 ^ 64 =
      a.toNat - b.toNat - 1 := by
  have ha := a.isLt; have hb := b.isLt
  have he : 2 ^ 64 - OfNat.ofNat 1 % 2 ^ 64 + (2 ^ 64 - b.toNat + a.toNat) =
      2 ^ 64 * 2 + (a.toNat - b.toNat - 1) := by
    change 2 ^ 64 - 1 % 2 ^ 64 + (2 ^ 64 - b.toNat + a.toNat) = _; omega
  rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem bv64_extLen_toNat (b : UInt8) (h1 : 24 ≤ b.toNat % 32) (h2 : b.toNat % 32 ≤ 27) :
    (if 24 ≤ (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ∧
        (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ≤ 27
      then BitVec.ofNat 64 (cborArgBytes (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat)
      else 0#64).toNat = cborArgBytes (b.toNat % 32) := by
  have hle := (cborArgBytes_pos_le8 h1 h2).2
  simp [bv64_and31_toNat b, h1, h2, Nat.mod_eq_of_lt (by omega : cborArgBytes (b.toNat % 32) < 2 ^
      64)]

theorem bv64_extLen_lt_elim {a : Nat} (b : UInt8)
    (h1 : 24 ≤ b.toNat % 32) (h2 : b.toNat % 32 ≤ 27)
    (hc : a < (if 24 ≤ (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ∧
        (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ≤ 27 then
      BitVec.ofNat 64 (cborArgBytes (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat)
      else 0#64).toNat) : a < cborArgBytes (b.toNat % 32) := bv64_extLen_toNat b h1 h2 ▸ hc

theorem bv64_extLen_not_lt_elim {a : Nat} (b : UInt8)
    (h1 : 24 ≤ b.toNat % 32) (h2 : b.toNat % 32 ≤ 27)
    (hc : ¬ a < (if 24 ≤ (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ∧
        (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ≤ 27 then
      BitVec.ofNat 64 (cborArgBytes (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat)
      else 0#64).toNat) : ¬ a < cborArgBytes (b.toNat % 32) := bv64_extLen_toNat b h1 h2 ▸ hc

private theorem cborExtMin_is_mt7_bad (b : UInt8) (h1 : 24 ≤ b.toNat % 32) (h2 : b.toNat % 32 ≤ 27)
    (hc0 : (if BitVec.setWidth 64 b.toBitVec >>> 5 = 7#64 then
        if BitVec.setWidth 64 b.toBitVec &&& 31#64 = 24#64 then 32#64 else 0xffffffffffffffff#64
      else if 24 ≤ (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ∧
          (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ≤ 27 then
        BitVec.ofNat 64 (cborArgMin (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat)
      else 0xffffffffffffffff#64) = 0xffffffffffffffff#64) :
    b.toNat / 32 = 7 ∧ b.toNat % 32 ≠ 24 := by
  have hmt : b.toNat / 32 = 7 := by
    by_cases h7 : b.toNat / 32 = 7; exact h7; exfalso
    have hmne : BitVec.setWidth 64 b.toBitVec >>> 5 ≠ 7#64 := fun h =>
      h7 (by have := congrArg BitVec.toNat h; simpa [u8_bv64_div32 b] using this)
    simp [hmne, bv64_and31_toNat b, h1, h2] at hc0
    rcases (by omega : b.toNat % 32 = 24 ∨ b.toNat % 32 = 25 ∨ b.toNat % 32 = 26 ∨
      b.toNat % 32 = 27) with h | h | h | h <;> simp [h, cborArgMin] at hc0
  refine ⟨hmt, fun h24 => ?_⟩
  have hm7 : BitVec.setWidth 64 b.toBitVec >>> 5 = 7#64 :=
    BitVec.eq_of_toNat_eq (by simp [u8_bv64_div32 b, hmt])
  have ha24 : BitVec.setWidth 64 b.toBitVec &&& 31#64 = 24#64 :=
    BitVec.eq_of_toNat_eq (by simp [bv64_and31_toNat b, h24])
  simp [hm7, ha24] at hc0

private theorem cborExtMin_eq_thr (b : UInt8) (h1 : 24 ≤ b.toNat % 32) (h2 : b.toNat % 32 ≤ 27)
    (h7 : ¬ (b.toNat / 32 = 7 ∧ b.toNat % 32 ≠ 24)) :
    (if BitVec.setWidth 64 b.toBitVec >>> 5 = 7#64 then
        if BitVec.setWidth 64 b.toBitVec &&& 31#64 = 24#64 then 32#64 else 0xffffffffffffffff#64
     else if 24 ≤ (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ∧
         (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ≤ 27 then
       BitVec.ofNat 64 (cborArgMin (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat)
     else 0xffffffffffffffff#64).toNat =
      (if (b.toNat / 32 == 7) = true then 32 else cborArgMin (b.toNat % 32)) ∧
    cborArgMin (b.toNat % 32) ≤
      (if (b.toNat / 32 == 7) = true then 32 else cborArgMin (b.toNat % 32)) := by
  have hmt := u8_bv64_div32 b; have hai := bv64_and31_toNat b
  by_cases hm : b.toNat / 32 = 7
  · have hb24 : b.toNat % 32 = 24 :=
      if h24 : b.toNat % 32 = 24 then h24 else absurd ⟨hm, h24⟩ h7
    have hm7 : BitVec.setWidth 64 b.toBitVec >>> 5 = 7#64 :=
      BitVec.eq_of_toNat_eq (by simp [hmt, hm])
    have ha24 : BitVec.setWidth 64 b.toBitVec &&& 31#64 = 24#64 :=
      BitVec.eq_of_toNat_eq (by simp [hai, hb24])
    simp [hm7, ha24, hm, hb24, cborArgMin]
  · have hmne : BitVec.setWidth 64 b.toBitVec >>> 5 ≠ 7#64 :=
      fun h => hm (by have := congrArg BitVec.toNat h; simpa [hmt] using this)
    have hamin : cborArgMin (b.toNat % 32) < 2 ^ 64 := by
      rcases (by omega : b.toNat % 32 = 24 ∨ b.toNat % 32 = 25 ∨ b.toNat % 32 = 26 ∨
        b.toNat % 32 = 27) with h | h | h | h <;> simp [h, cborArgMin]
    simp [hmne, hai, h1, h2, hm, Nat.mod_eq_of_lt hamin]

private theorem bytesOf_two_i64 (a b : BitVec 64) :
    Int.toBytes 8 a.toInt ++ Int.toBytes 8 b.toInt = bytesOf (t := i64) [a, b] := by
  have hi : i64.bytes = 8 := rfl
  simp only [bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, toBits, hi]
  rw [show 8 * i64.bytes = 64 from rfl, BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem ofInt_ofBytes_head (xs : List UInt8) (h : 0 < xs.length) :
    BitVec.ofInt 8 (Int.ofBytes (xs.take 1)) = xs[0].toBitVec := by
  simpa using FC.ofInt_ofBytes_take1 xs 0 h

theorem cborDecodeHead_wp (Γ : Env) (hExtLen : Γ.Has "cbor_ext_len" cborExtLenSpec)
    (hExtMin : Γ.Has "cbor_ext_min" cborExtMinSpec)
    (hReadBe : Γ.Has "cbor_read_be" cborReadBeSpec) :
    ∀ xs m Q X, cborDecodeHeadSpec xs m Q X → Func.wp Γ cbor_decode_head_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, outPtr, ⟨⟩⟩ mem Q X ⟨src, outBs, R, hlen, hfit, h16, hofit, hm, hQ⟩
  unfold Func.wp cbor_decode_head_body
  by_cases h0 : srcLen.toNat = 0
  · have : srcLen = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    sym =>
      fsteps_nogrp
      tactic => exact hQ 0xffffffffffffffff#64 outBs mem rfl (by simp [h0, cborDecodeHead]) hm
  · have hpos : 0 < srcLen.toNat := Nat.pos_of_ne_zero h0
    cases htk : src.take srcLen.toNat with
    | nil =>
        have htl := congrArg List.length htk
        rw [List.length_take_of_le hlen] at htl; simp at htl; omega
    | cons b0 rest =>
        rw [htk] at hQ
        have hrl : rest.length = srcLen.toNat - 1 := by
          have := congrArg List.length htk
          simp only [List.length_take_of_le hlen, List.length_cons] at this; omega
        have hb0 : src[0]'(by omega) = b0 := Option.some.inj (by
          have hg := congrArg (·[0]?) htk
          simpa [List.getElem?_eq_getElem (by omega : 0 < src.length),
            List.getElem?_take, hpos] using hg)
        have hmtEq : (BitVec.setWidth 64 b0.toBitVec >>> 5).toNat = b0.toNat / 32 :=
          u8_bv64_div32 b0
        have haiEq : (BitVec.setWidth 64 b0.toBitVec &&& 31#64).toNat = b0.toNat % 32 :=
          bv64_and31_toNat b0
        have hmteq : BitVec.setWidth 64 b0.toBitVec >>> 5 = BitVec.ofNat 64 (b0.toNat / 32) :=
          BitVec.eq_of_toNat_eq
            (by rw [hmtEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := b0.toNat_lt; omega)])
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i m0 p0 p0_h hp0 _hm0 m1 p1 p1_h hp1 hm1
              dsimp +zetaDelta only at hc p0_h p1_h
              rw [ofInt_ofBytes_head src (by omega), hb0] at hc p0_h p1_h
              have hai : b0.toNat % 32 < 24 := by simpa [haiEq] using hc
              have haieq : BitVec.setWidth 64 b0.toBitVec &&& 31#64 =
                  BitVec.ofNat 64 (b0.toNat % 32) := BitVec.eq_of_toNat_eq
                (by rw [haiEq, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : b0.toNat % 32 < 2 ^ 64)])
              have htake : p1.take 16 = bytesOf (t := i64)
                  [BitVec.ofNat 64 (b0.toNat / 32), BitVec.ofNat 64 (b0.toNat % 32)] := by
                rw [p1_h]
                rw [List.take_left' (by
                  simp [List.length_take, hp0, Int.toBytes_length]; omega)]
                rw [p0_h, List.take_left' (by simp [Int.toBytes_length])]
                rw [← hmteq, ← haieq, bytesOf_two_i64]
              exact hQ 1#64 p1 m1 (hp1.trans hp0)
                (by simp [cborDecodeHead, hai, cborHeadLen, htake]) (by framecalc using hm1)
          · fcall hExtLen; fsteps_nogrp
            · tactic =>
                dsimp +zetaDelta only at *; simp only [ofInt_ofBytes_head src (by omega), hb0] at *
                have hn1 : ¬ b0.toNat % 32 < 24 := by rw [haiEq] at *; assumption
                have h27 := cborExtLen_eq0_gt27 b0 hn1 (by assumption)
                exact hQ 0xffffffffffffffff#64 outBs mem rfl (by simp [cborDecodeHead, hn1, h27]) hm
            · fcall hExtMin; fsteps_nogrp
              · tactic =>
                  dsimp +zetaDelta only at *
                  simp only [ofInt_ofBytes_head src (by omega), hb0] at *
                  have hn1 : ¬ b0.toNat % 32 < 24 := by rw [haiEq] at *; assumption
                  rcases cborExtLen_ne0_bounds b0 hn1 (by assumption) with ⟨h24, hle27, _, _, _⟩
                  obtain ⟨h7, hne24⟩ := cborExtMin_is_mt7_bad b0 h24 hle27 (by assumption)
                  exact hQ 0xffffffffffffffff#64 outBs mem rfl
                    (by simp [cborDecodeHead, hn1, h7, hne24]) hm
              · tactic =>
                  dsimp +zetaDelta only at *
                  simp only [ofInt_ofBytes_head src (by omega), hb0] at *
                  have hn1 : ¬ b0.toNat % 32 < 24 := by rw [haiEq] at *; assumption
                  rcases cborExtLen_ne0_bounds b0 hn1 (by assumption) with ⟨h24, hle27, _, _, _⟩
                  have hlt : rest.length < cborArgBytes (b0.toNat % 32) := by
                    have hc2 := bv64_extLen_lt_elim b0 h24 hle27 (by assumption)
                    have hsub1 : (2 ^ 64 - OfNat.ofNat 1 % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 =
                        srcLen.toNat - 1 := by
                      have := srcLen.isLt
                      change (2 ^ 64 - 1 % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 = _; omega
                    rw [hsub1] at hc2; omega
                  exact hQ 0xffffffffffffffff#64 outBs mem rfl (by simp [cborDecodeHead, hn1,
                      hlt]) hm
              · tactic =>
                  dsimp +zetaDelta only at *
                  simp only [ofInt_ofBytes_head src (by omega), hb0] at *
                  have hn1 : ¬ b0.toNat % 32 < 24 := by rw [haiEq] at *; assumption
                  rcases cborExtLen_ne0_bounds b0 hn1 (by assumption) with
                    ⟨h24, hle27, hkpos, hk8, hamin⟩
                  have hnotlt := bv64_extLen_not_lt_elim b0 h24 hle27 (by assumption)
                  have hsub1 : (2 ^ 64 - OfNat.ofNat 1 % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 =
                      srcLen.toNat - 1 := by
                    have := srcLen.isLt
                    change (2 ^ 64 - 1 % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 = _; omega
                  rw [hsub1] at hnotlt
                  have hge : cborArgBytes (b0.toNat % 32) ≤ rest.length := by omega
                  have h7neq : ¬ (b0.toNat / 32 = 7 ∧ b0.toNat % 32 ≠ 24) := fun ⟨h7, hne24⟩ => by
                    apply (by assumption : _ ≠ 0xffffffffffffffff#64)
                    have ha : BitVec.setWidth 64 b0.toBitVec &&& 31#64 ≠ 24#64 := fun h =>
                      hne24 (by have := congrArg BitVec.toNat h; simpa [haiEq] using this)
                    simp [hmteq, h7, ha]
                  have hsl : sliceRange src 1 (1 + cborArgBytes (b0.toNat % 32)) =
                      rest.take (cborArgBytes (b0.toNat % 32)) := by
                    simpa [htk] using sliceRange_1_drop src srcLen.toNat
                      (cborArgBytes (b0.toNat % 32)) hlen (by omega)
                  let v := decodeBeNat (rest.take (cborArgBytes (b0.toNat % 32)))
                  have hvlt : v < 2 ^ 64 := decodeBeNat_lt_u64 (by simp; omega)
                  have hmodk : (BitVec.ofNat 64 (cborArgBytes (b0.toNat % 32))).toNat =
                      cborArgBytes (b0.toNat % 32) := Nat.mod_eq_of_lt (by omega)
                  have h7false : ¬ ((b0.toNat / 32 == 7 && b0.toNat % 32 != 24) = true) :=
                    fun h => by
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h; exact h7neq h
                  obtain ⟨hthrEq, hminLe⟩ := cborExtMin_eq_thr b0 h24 hle27 h7neq
                  sym =>
                    fcall hReadBe; fsteps_nogrp
                    · tactic =>
                        rw [show (OfNat.ofNat 5 : Nat) = 5 from rfl,
                          show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31) = 31#64 from rfl,
                          hthrEq] at hc
                        simp only [haiEq, h24, hle27, and_self, ↓reduceIte, hmodk,
                          show (OfNat.ofNat 1 : Nat) % 2 ^ 64 = 1 from rfl, hsl] at hc
                        have hcm : decodeBeNat (rest.take (cborArgBytes (b0.toNat % 32))) % 2 ^ 64 =
                            v := Nat.mod_eq_of_lt hvlt
                        rw [hcm] at hc
                        exact hQ 0xffffffffffffffff#64 outBs mem rfl (by
                          unfold cborDecodeHead; dsimp only
                          rw [ite_eq_right hn1, ite_eq_right h7false, ite_eq_left hle27,
                            ite_eq_right (Nat.not_lt.mpr hge), ite_eq_left hc]; simp) hm
                    · tactic =>
                        rename_i m0 p0 p0_h hp0 _hm0 m1 p1 p1_h hp1 hm1
                        rw [show (OfNat.ofNat 5 : Nat) = 5 from rfl,
                          show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31) = 31#64 from rfl,
                          hthrEq] at hc
                        simp only [haiEq, h24, hle27, and_self, ↓reduceIte, hmodk,
                          show (OfNat.ofNat 1 : Nat) % 2 ^ 64 = 1 from rfl, hsl] at hc p0_h p1_h
                        have hcm : decodeBeNat (rest.take (cborArgBytes (b0.toNat % 32))) % 2 ^ 64 =
                            v := Nat.mod_eq_of_lt hvlt
                        rw [hcm] at hc
                        have hvbnd : v < 256 ^ cborArgBytes (b0.toNat % 32) := by
                          simpa [v, List.length_take_of_le hge] using
                            decodeBeNat_lt_pow (rest.take (cborArgBytes (b0.toNat % 32)))
                        have hlenEq :=
                          cborHeadLen_of_ext h24 hle27 (by omega : cborArgMin (b0.toNat % 32) ≤ v)
                            hvbnd
                        have htake : p1.take 16 = bytesOf (t := i64)
                            [BitVec.ofNat 64 (b0.toNat / 32), BitVec.ofNat 64 v] := by
                          rw [p1_h,
                            List.take_left'
                              (by simp [List.length_take, hp0, Int.toBytes_length]; omega),
                            p0_h, List.take_left' (by simp [Int.toBytes_length]),
                            ← hmteq, bytesOf_two_i64]
                        have hrc
                          : 1#64 + (if 24 ≤ (BitVec.setWidth 64 b0.toBitVec &&& 31#64).toNat ∧
                            (BitVec.setWidth 64 b0.toBitVec &&& 31#64).toNat ≤ 27 then
                            BitVec.ofNat 64
                              (cborArgBytes (BitVec.setWidth 64 b0.toBitVec &&& 31#64).toNat)
                            else 0#64) = BitVec.ofNat 64 (cborHeadLen v) :=
                          BitVec.eq_of_toNat_eq (by simp [haiEq, h24, hle27, hlenEq])
                        exact hQ _ p1 m1 (hp1.trans hp0) (by
                          have hsome : cborDecodeHead (b0 :: rest) =
                              some (b0.toNat / 32, v, rest.drop (cborArgBytes (b0.toNat % 32))) :=
                                by
                            unfold cborDecodeHead; dsimp only
                            rw [ite_eq_right hn1, ite_eq_right h7false, ite_eq_left hle27,
                              ite_eq_right (Nat.not_lt.mpr hge), ite_eq_right hc]
                          rw [hsome]; exact ⟨hrc, htake⟩) (by framecalc using hm1)

private theorem cborUtf8_sink_false {bs : List UInt8} {st off i len : BitVec 64}
    (hiLt : i.toNat < len.toNat) (hlen : off.toNat + len.toNat ≤ bs.length)
    (hofi : (off + i).toNat = off.toNat + i.toNat)
    (hstep9 : (BitVec.ofNat 64 (utf8DfaStep st.toNat
      (utf8ByteClass (bs[off.toNat + i.toNat]'(by omega))))).toNat =
      utf8DfaStep st.toNat (utf8ByteClass (bs[off.toNat + i.toNat]'(by omega))))
    (hrun : st.toNat = utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + i.toNat)))
    (hc : BitVec.ofNat 64 (utf8DfaStep st.toNat (utf8ByteClass (UInt8.ofNat
      ((bs[(off + i).toNat]'(by rw [hofi]; omega)).toBitVec.toNat % 2 ^ 64)))) = 1#64) :
    validUtf8 (sliceRange bs off.toNat (off.toNat + len.toNat)) = false := by
  have hidx : off.toNat + i.toNat < bs.length := by omega
  have hu2
    : UInt8.ofNat ((bs[(off + i).toNat]'(by rw [hofi]; exact hidx)).toBitVec.toNat % 2 ^ 64) =
      bs[off.toNat + i.toNat]'hidx := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have := (bs[(off + i).toNat]'(by rw [hofi]; exact hidx)).toNat_lt
    simp [hofi]
  rw [hu2] at hc
  have h1nat : utf8DfaStep st.toNat (utf8ByteClass (bs[off.toNat + i.toNat]'hidx)) = 1 := by
    have := congrArg BitVec.toNat hc; rwa [hstep9] at this
  have hrun1 : utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + (i.toNat + 1))) = 1 := by
    rw [sliceRange_succ bs off.toNat i.toNat hidx, utf8DfaRun_append, ← hrun]; exact h1nat
  rw [← validUtf8Dfa_eq_validUtf8, validUtf8Dfa,
    sliceRange_split bs off.toNat (off.toNat + (i.toNat + 1)) (off.toNat + len.toNat)
      (by omega) (by omega), utf8DfaRun_append, hrun1, utf8DfaRun_sink]; simp

theorem cborUtf8Range_wp (Γ : Env) (hStep : Γ.Has "cbor_utf8_step" cborUtf8StepSpec) :
    ∀ xs m Q X, cborUtf8RangeSpec xs m Q X → Func.wp Γ cbor_utf8_range_body xs m Q X := by
  rintro ⟨bufPtr, off, len, ⟨⟩⟩ mem Q X ⟨bs, R, hlen, hfit, hm, hQ⟩
  unfold Func.wp cbor_utf8_range_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i64, i64]) (fun (st, i, ()) m => m = mem ∧ i.toNat ≤ len.toNat ∧
        st.toNat < 9 ∧ st.toNat = utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + i.toNat)))
        (fun (_, i, ()) _ => len.toNat - i.toNat)
        (fun _ _ => by sym => fsteps; tactic =>
          exact ⟨rfl, Nat.zero_le _, by decide, by simp [sliceRange_self_empty, utf8DfaRun]⟩)
        (fun _ ⟨st, i, ⟨⟩⟩ m hi _ => by
          rcases hi with ⟨rfl, hiLe, hst, hrun⟩; dsimp only
          sym =>
            fsteps_nogrp
            · tactic =>
                have hiLt : i.toNat < len.toNat := hc
                have hidx : off.toNat + i.toNat < bs.length := by omega
                have hofi : (off + i).toNat = off.toNat + i.toNat := bv64_add_mod_lt (by omega)
                have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
                  bv64_add_mod_lt (by have := len.isLt; change i.toNat + 1 < 2 ^ 64; omega)
                have hb : ∀ ld : BitVec 8, (BitVec.setWidth 64 ld).toNat < 256 :=
                  bv64_setWidth8_lt256
                have hu : UInt8.ofNat (BitVec.setWidth 64 bs[(off + i).toNat].toBitVec).toNat =
                    bs[off.toNat + i.toNat]'hidx := by rw [u8_ofNat_bv64_setWidth]; simp [hofi]
                have hlt9 := utf8DfaStep_lt hst (utf8ByteClass_lt (bs[off.toNat + i.toNat]'hidx))
                have hstep9 : (BitVec.ofNat 64 (utf8DfaStep st.toNat
                    (utf8ByteClass (bs[off.toNat + i.toNat]'hidx)))).toNat =
                    utf8DfaStep st.toNat (utf8ByteClass (bs[off.toNat + i.toNat]'hidx)) :=
                  Nat.mod_eq_of_lt (Nat.lt_trans hlt9 (by decide))
                sym =>
                  fcall hStep; fsteps
                  · tactic =>
                      dsimp +zetaDelta only at hc
                      have h1 := FC.ofInt_ofBytes_take1 bs (off + i).toNat
                        (by rw [hofi]; exact hidx)
                      rw [h1] at hc
                      simpa [cborUtf8_sink_false hiLt hlen hofi hstep9 hrun hc] using hQ
                  · tactic => rw [hi1]; omega
                  · tactic =>
                      dsimp +zetaDelta only
                      rw [FC.ofInt_ofBytes_take1 bs (off + i).toNat (by rw [hofi]; exact hidx), hu]
                      refine ⟨rfl, by rw [hi1]; omega, by rw [hstep9]; exact hlt9, ?_⟩
                      rw [hi1, hstep9, sliceRange_succ bs off.toNat i.toNat hidx,
                        utf8DfaRun_append, ← hrun]; rfl
            · tactic =>
                have hiEq : i.toNat = len.toNat := by grind
                rw [hiEq] at hrun; rw [← validUtf8Dfa_eq_validUtf8, validUtf8Dfa] at hQ
                have h0 : utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + len.toNat)) = 0 := by
                  rw [← hrun, (by assumption : st = 0#64)]; rfl
                simpa [h0] using hQ
            · tactic =>
                have hiEq : i.toNat = len.toNat := by grind
                rw [hiEq] at hrun; rw [← validUtf8Dfa_eq_validUtf8, validUtf8Dfa] at hQ
                have hne0 : utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + len.toNat)) ≠ 0 := by
                  rw [← hrun]; intro h; apply (by assumption : st ≠ 0#64)
                  exact BitVec.eq_of_toNat_eq (by simp [h])
                simpa [hne0] using hQ)

theorem cborUtf8Ok_wp (Γ : Env) (hRange : Γ.Has "cbor_utf8_range" cborUtf8RangeSpec) :
    ∀ xs m Q X, cborUtf8OkSpec xs m Q X → Func.wp Γ cbor_utf8_ok_body xs m Q X := by
  rintro ⟨bufPtr, len, ⟨⟩⟩ mem Q X ⟨bs, R, hlen, hfit, hm, hQ⟩
  unfold Func.wp cbor_utf8_ok_body
  sym => fsteps_nogrp; fcall hRange; fsteps_nogrp; tactic => simpa [sliceRange] using hQ

theorem cborBytesCopy_wp (Γ : Env) (hUtf8 : Γ.Has "cbor_utf8_range" cborUtf8RangeSpec)
    (hCopy : Γ.Has "cbor_copy_range" cborCopyRangeSpec) :
    ∀ xs m Q X, cborBytesCopySpec xs m Q X → Func.wp Γ cbor_bytes_copy_body xs m Q X := by
  rintro ⟨srcPtr, hlen, val, dstPtr, expMt, ⟨⟩⟩ mem Q X ⟨src, dst, R, hsrc, hsfit, hdst, hdfit,
      hm, hQ⟩
  unfold Func.wp cbor_bytes_copy_body
  refine wp_join_group (ts := []) (fun () m => m = mem ∧
    (expMt = 3#64 → validUtf8 (sliceRange src hlen.toNat (hlen.toNat + val.toNat)) = true)) ?_ ?_
  · rintro _ ⟨⟩ m ⟨rfl, htok⟩; dsimp only [Blocks.get, Member.here]
    sym =>
      fsteps_nogrp; fcall hCopy; fsteps_nogrp
      tactic =>
        rename_i _hmPre dst' m' hdst'
        have hsl := sliceRange_len_add src hlen.toNat val.toNat hsrc
        have hlen' : dst'.length = dst.length := by rw [hdst']; simp [hsl]; omega
        have htake : dst'.take val.toNat = sliceRange src hlen.toNat (hlen.toNat + val.toNat) := by
          rw [hdst']; simp [List.take_left' (by rw [hsl])]
        refine hQ val dst' m' hlen' ?_ (by framecalc using hm)
        by_cases h3 : expMt = 3#64
        · simp [h3, htok h3, htake]
        · simp [h3, htake]
  · intro _ _
    sym =>
      fsteps_nogrp
      · fcall hUtf8; fsteps_nogrp
        · tactic =>
            have hu : validUtf8 (sliceRange src hlen.toNat (hlen.toNat + val.toNat)) = false := by
              by_cases hv : validUtf8 (sliceRange src hlen.toNat (hlen.toNat + val.toNat)) = true
              · exfalso
                have hc0 : (if validUtf8 _ = true then 1#64 else 0#64) = 0#64 := (by assumption)
                rw [hv] at hc0; simp at hc0
              · simp [hv]
            exact hQ 0xffffffffffffffff#64 dst mem rfl
              (by simp [(by assumption : expMt = 3#64), hu]) hm
        · tactic =>
            have hu : validUtf8 (sliceRange src hlen.toNat (hlen.toNat + val.toNat)) = true := by
              by_cases hv : validUtf8 (sliceRange src hlen.toNat (hlen.toNat + val.toNat)) = true
              · exact hv
              · exfalso; apply (by assumption : _ ≠ 0#64); simp [hv]
            exact ⟨rfl, fun _ => hu⟩
      · tactic => exact ⟨rfl, fun h3 => False.elim ((by assumption : expMt ≠ 3#64) h3)⟩

private theorem cborHeadLen_le9 (n : Nat) : cborHeadLen n ≤ 9 := by
  unfold cborHeadLen
  by_cases h1 : n < 24; · simp [h1]
  · by_cases h2 : n < 256; · simp [h1, h2]
    · by_cases h3 : n < 65536; · simp [h1, h2, h3]
      · by_cases h4 : n < 4294967296 <;> simp [h1, h2, h3, h4]

private theorem list_set5_take_get {α : Type _} (ws w : List α) (k : Nat) (v0 v1 v2 v3 v4 : α)
    (hk : k + 4 < ws.length)
    (hw : w = ((((ws.set (k + 0) v0).set (k + 1) v1).set (k + 2) v2).set (k + 3) v3).set
      (k + 4) v4) :
    w.length = ws.length ∧ w.take k = ws.take k ∧
    w[k + 0]'(by rw [hw]; simp; omega) = v0 ∧ w[k + 1]'(by rw [hw]; simp; omega) = v1 ∧
    w[k + 2]'(by rw [hw]; simp; omega) = v2 ∧ w[k + 3]'(by rw [hw]; simp; omega) = v3 ∧
    w[k + 4]'(by rw [hw]; simp; omega) = v4 := by
  subst w; refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · iterate 5 rw [list_set_take_lt _ _ _ k (by omega)]
  all_goals simp (discharger := (try simp only [List.length_set]); omega) only
    [List.getElem_set_self, List.getElem_set_ne]

private theorem cborEncodeBytes_fail_none {isText : Bool} {src dst : List UInt8}
    {srcLen dstCap : BitVec 64} (hlen : srcLen.toNat ≤ src.length)
    (hfit : ¬ (cborHeadLen srcLen.toNat ≤ dstCap.toNat ∧
      srcLen.toNat ≤ dstCap.toNat - cborHeadLen srcLen.toNat)) :
    (match cborEncodeBytes isText (src.take srcLen.toNat) with
     | some enc => if enc.length ≤ dstCap.toNat then
           0xffffffffffffffff#64 = BitVec.ofNat 64 enc.length ∧ dst.take enc.length = enc
         else 0xffffffffffffffff#64 = 0xffffffffffffffff#64 ∧ dst = dst
     | none => 0xffffffffffffffff#64 = 0xffffffffffffffff#64 ∧ dst = dst) := by
  unfold cborEncodeBytes
  by_cases hu : isText && !validUtf8 (src.take srcLen.toNat)
  · simp [hu]
  · simp [hu, List.length_take_of_le hlen, srcLen.isLt, cborHeadBytes_length,
      ite_eq_right (by omega : ¬ cborHeadLen srcLen.toNat + srcLen.toNat ≤ dstCap.toNat)]

private theorem cborEncodeBytes_ok_match {isText : Bool} {src dst dst1 dst2 : List UInt8}
    {srcLen dstCap : BitVec 64} (hlen : srcLen.toNat ≤ src.length)
    (hdCap : dstCap.toNat ≤ dst.length)
    (hutf : isText = true → validUtf8 (src.take srcLen.toNat) = true)
    (hcap : cborHeadLen srcLen.toNat ≤ dstCap.toNat)
    (htot : srcLen.toNat ≤ dstCap.toNat - cborHeadLen srcLen.toNat) (hd1 : dst1.length = dst.length)
    (hd1t : dst1.take (cborHeadLen srcLen.toNat) =
      cborHeadBytes (if isText then 3 else 2) srcLen.toNat)
    (hd2 : dst2 = dst1.take (cborHeadLen srcLen.toNat) ++ sliceRange src 0 srcLen.toNat ++
      dst1.drop (cborHeadLen srcLen.toNat + srcLen.toNat)) :
    dst2.length = dst.length ∧
    (match cborEncodeBytes isText (src.take srcLen.toNat) with
     | some enc =>
         if enc.length ≤ dstCap.toNat then
           BitVec.ofNat 64 (cborHeadLen srcLen.toNat) + srcLen = BitVec.ofNat 64 enc.length ∧
           dst2.take enc.length = enc
         else BitVec.ofNat 64 (cborHeadLen srcLen.toNat) + srcLen = 0xffffffffffffffff#64 ∧
           dst2 = dst
     | none => BitVec.ofNat 64 (cborHeadLen srcLen.toNat) + srcLen = 0xffffffffffffffff#64 ∧
         dst2 = dst) := by
  have hcnot : (isText && !validUtf8 (src.take srcLen.toNat)) = false := by
    cases isText with | false => rfl | true => simp [hutf rfl]
  have h1le : (dst1.take (cborHeadLen srcLen.toNat)).length = cborHeadLen srcLen.toNat := by
    rw [List.length_take]; omega
  have hsr : sliceRange src 0 srcLen.toNat = src.take srcLen.toNat := by unfold sliceRange; simp
  have hsl : (sliceRange src 0 srcLen.toNat).length = srcLen.toNat := by
    rw [hsr, List.length_take_of_le hlen]
  refine ⟨by rw [hd2, List.length_append, List.length_append, h1le, hsl, List.length_drop, hd1]
             omega, ?_⟩
  unfold cborEncodeBytes
  simp only [hcnot, Bool.false_eq_true, ↓reduceIte, List.length_take_of_le hlen,
    show srcLen.toNat < 0x10000000000000000 from srcLen.isLt, ↓reduceIte,
    List.length_append, cborHeadBytes_length]
  rw [ite_eq_left (by omega)]
  refine ⟨BitVec.eq_of_toNat_eq
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.mod_add_mod]), ?_⟩
  have hprelen : (cborHeadBytes (if isText then 3 else 2) srcLen.toNat ++
      src.take srcLen.toNat).length = cborHeadLen srcLen.toNat + srcLen.toNat := by
    simp [cborHeadBytes_length, List.length_take_of_le hlen]
  rw [hd2, hd1t, hsr, ← hprelen, List.take_left]

private theorem cborEncodeBytes_bad_head {mt : Nat} {srcLen : BitVec 64}
    (heq : BitVec.ofNat 64 (cborHeadBytes mt srcLen.toNat).length = 0xffffffffffffffff#64) :
    False := by
  have h9 := cborHeadLen_le9 srcLen.toNat; rw [cborHeadBytes_length] at heq
  have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega

private theorem cborEncBytes_bad_mt_cap (srcLen dstCap : BitVec 64) {isText : Bool}
    {src dst : List UInt8} (hsLen : srcLen.toNat ≤ src.length)
    (hfail : ¬ (cborHeadLen srcLen.toNat ≤ dstCap.toNat ∧
      srcLen.toNat ≤ dstCap.toNat - cborHeadLen srcLen.toNat))
    (Q : Post [i64]) (R : Mem 64 → Prop) (srcPtr dstPtr : BitVec 64) (m : Mem 64)
    (hm : (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
      (match cborEncodeBytes isText (src.take srcLen.toNat) with
       | some e => if e.length ≤ dstCap.toNat then rc = BitVec.ofNat 64 e.length ∧
           dst'.take e.length = e else rc = 0xffffffffffffffff#64 ∧ dst' = dst
       | none => rc = 0xffffffffffffffff#64 ∧ dst' = dst) →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m') :
    Q (0xffffffffffffffff#64, ()) m :=
  hQ 0xffffffffffffffff#64 dst m rfl (cborEncodeBytes_fail_none hsLen hfail) hm

private theorem cborEncBytes_head_ok {mtNat : Nat} {srcLen dstCap rc1 : BitVec 64} {dst dst1
  : List UInt8}
    (hml : cborHeadLen srcLen.toNat < 2 ^ 64)
    (harg : cborHeadArgValid mtNat srcLen.toNat = true)
    (hfc : ¬ dstCap.toNat < cborHeadLen srcLen.toNat % 2 ^ 64)
    (hc2 : ¬ (2 ^ 64 - cborHeadLen srcLen.toNat % 2 ^ 64 + dstCap.toNat) % 2 ^ 64 < srcLen.toNat)
    (hdCap : dstCap.toNat ≤ dst.length) (h1len : dst1.length = dst.length)
    (h1spec : match cborEncodeHead mtNat srcLen.toNat with
      | some h => if h.length ≤ dstCap.toNat then rc1 = BitVec.ofNat 64 h.length ∧
          dst1.take h.length = h else rc1 = 0xffffffffffffffff#64 ∧ dst1 = dst
      | none => rc1 = 0xffffffffffffffff#64 ∧ dst1 = dst) :
    cborHeadLen srcLen.toNat ≤ dstCap.toNat ∧
    srcLen.toNat ≤ dstCap.toNat - cborHeadLen srcLen.toNat ∧
    rc1 = BitVec.ofNat 64 (cborHeadLen srcLen.toNat) ∧
    dst1.take (cborHeadLen srcLen.toNat) = cborHeadBytes mtNat srcLen.toNat ∧
    rc1.toNat + srcLen.toNat ≤ dst1.length := by
  have hfit1 : cborHeadLen srcLen.toNat ≤ dstCap.toNat := by rw [Nat.mod_eq_of_lt hml] at hfc; omega
  have hdc := dstCap.isLt; have hsl := srcLen.isLt
  have hfit2 : srcLen.toNat ≤ dstCap.toNat - cborHeadLen srcLen.toNat := by
    rw [Nat.mod_eq_of_lt hml] at hc2
    have he : (2 ^ 64 - cborHeadLen srcLen.toNat + dstCap.toNat) % 2 ^ 64 =
        dstCap.toNat - cborHeadLen srcLen.toNat := by
      have : 2 ^ 64 - cborHeadLen srcLen.toNat + dstCap.toNat =
          2 ^ 64 + (dstCap.toNat - cborHeadLen srcLen.toNat) := by omega
      rw [this, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [he] at hc2; omega
  have hel : rc1 = BitVec.ofNat 64 (cborHeadLen srcLen.toNat) ∧
      dst1.take (cborHeadLen srcLen.toNat) = cborHeadBytes mtNat srcLen.toNat := by
    simpa [cborEncodeHead, harg, srcLen.isLt, cborHeadBytes_length, hfit1] using h1spec
  exact ⟨hfit1, hfit2, hel.1, hel.2,
    by rw [hel.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hml, h1len]; omega⟩

private theorem cborEncBytes_head_fail (mtNat : Nat) (srcLen dstCap : BitVec 64)
    {dst dst1 : List UInt8}
    (hml : cborHeadLen srcLen.toNat < 2 ^ 64)
    (harg : cborHeadArgValid mtNat srcLen.toNat = true)
    (hfc : ¬ dstCap.toNat < cborHeadLen srcLen.toNat % 2 ^ 64) {rc1 : BitVec 64}
    (h1spec : match cborEncodeHead mtNat srcLen.toNat with
      | some h => if h.length ≤ dstCap.toNat then rc1 = BitVec.ofNat 64 h.length ∧
          dst1.take h.length = h else rc1 = 0xffffffffffffffff#64 ∧ dst1 = dst
      | none => rc1 = 0xffffffffffffffff#64 ∧ dst1 = dst)
    (hc : rc1 = 0xffffffffffffffff#64) : False := by
  have hfit1 : cborHeadLen srcLen.toNat ≤ dstCap.toNat := by rw [Nat.mod_eq_of_lt hml] at hfc; omega
  have hel : rc1 = BitVec.ofNat 64 (cborHeadLen srcLen.toNat) :=
    (show rc1 = BitVec.ofNat 64 (cborHeadLen srcLen.toNat) ∧
        dst1.take (cborHeadLen srcLen.toNat) = cborHeadBytes mtNat srcLen.toNat by
      simpa [cborEncodeHead, harg, srcLen.isLt, cborHeadBytes_length, hfit1] using h1spec).1
  exact cborEncodeBytes_bad_head (mt := mtNat) (srcLen := srcLen)
    (by rw [cborHeadBytes_length, ← hel]; exact hc)

private theorem cborEncBytes_ok_arm {isText : Bool} {mtNat : Nat}
    {srcPtr srcLen dstPtr dstCap rc1 : BitVec 64} {src dst dst1 dst2 : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m2 : Mem 64}
    (hsLen : srcLen.toNat ≤ src.length) (hdCap : dstCap.toNat ≤ dst.length)
    (hml : cborHeadLen srcLen.toNat < 2 ^ 64) (hmt : mtNat = if isText then 3 else 2)
    (harg : cborHeadArgValid mtNat srcLen.toNat = true)
    (hcCap : ¬ dstCap.toNat < cborHeadLen srcLen.toNat % 2 ^ 64)
    (hc2 : ¬ (2 ^ 64 - cborHeadLen srcLen.toNat % 2 ^ 64 + dstCap.toNat) % 2 ^ 64 < srcLen.toNat)
    (hutf : isText = true → validUtf8 (src.take srcLen.toNat) = true)
    (h1len : dst1.length = dst.length)
    (h1spec : match cborEncodeHead mtNat srcLen.toNat with
      | some h => if h.length ≤ dstCap.toNat then rc1 = BitVec.ofNat 64 h.length ∧
          dst1.take h.length = h else rc1 = 0xffffffffffffffff#64 ∧ dst1 = dst
      | none => rc1 = 0xffffffffffffffff#64 ∧ dst1 = dst)
    (h2spec : dst2 = dst1.take rc1.toNat ++ sliceRange src 0 srcLen.toNat ++
      dst1.drop (rc1.toNat + srcLen.toNat))
    (hm2 : (bytes dstPtr dst2 ⋆ bytes srcPtr src ⋆ R) m2)
    (hQ : ∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
      (match cborEncodeBytes isText (src.take srcLen.toNat) with
       | some e => if e.length ≤ dstCap.toNat then rc = BitVec.ofNat 64 e.length ∧
           dst'.take e.length = e else rc = 0xffffffffffffffff#64 ∧ dst' = dst
       | none => rc = 0xffffffffffffffff#64 ∧ dst' = dst) →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R) m' → Q (rc, ()) m') :
    Q (rc1 + srcLen, ()) m2 := by
  subst hmt
  obtain ⟨hfit1, hfit2, hrc1, htk1, _⟩ :=
    cborEncBytes_head_ok hml harg hcCap hc2 hdCap h1len h1spec
  rw [hrc1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hml] at h2spec
  rcases cborEncodeBytes_ok_match (isText := isText) hsLen hdCap hutf hfit1 hfit2 h1len htk1
    (by simpa using h2spec) with ⟨hd2l, hmat⟩
  rw [hrc1]; exact hQ _ dst2 m2 hd2l hmat (by framecalc using hm2)

theorem cborEncodeBytes_wp (Γ : Env) (hUtf8 : Γ.Has "cbor_utf8_range" cborUtf8RangeSpec)
    (hHeadLen : Γ.Has "cbor_head_len" cborHeadLenSpec)
    (hEncHead : Γ.Has "cbor_encode_head" cborEncodeHeadSpec)
    (hCopy : Γ.Has "cbor_copy_range" cborCopyRangeSpec) :
    ∀ xs m Q X, cborEncodeBytesSpec xs m Q X → Func.wp Γ cbor_encode_bytes_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, dstPtr, dstCap, isText, ⟨⟩⟩ mem Q X
    ⟨src, dst, R, hsLen, hsFit, hdCap, hdFit, hm, hQ⟩
  unfold Func.wp cbor_encode_bytes_body
  have h9 := cborHeadLen_le9 srcLen.toNat; have hml : cborHeadLen srcLen.toNat < 2 ^ 64 := by omega
  have harg2 : cborHeadArgValid 2 srcLen.toNat = true := by unfold cborHeadArgValid; simp
  have harg3 : cborHeadArgValid 3 srcLen.toNat = true := by unfold cborHeadArgValid; simp
  sym =>
    fsteps_nogrp
    · fcall hUtf8; fsteps_nogrp
      · tactic =>
          have his : (isText != 0#64) = true := bne_iff_ne.mpr (by assumption)
          simp only [Nat.zero_mod, Nat.zero_add] at hc
          have husr : validUtf8 (src.take srcLen.toNat) = false := by
            by_cases h : validUtf8 (sliceRange src 0 srcLen.toNat) = true
            · exfalso; rw [h] at hc; simp at hc
            · simpa [sliceRange] using h
          exact hQ 0xffffffffffffffff#64 dst mem rfl (by simp [cborEncodeBytes, his, husr]) hm
      · fcall hHeadLen; fsteps_nogrp
        · tactic =>
            have his : (isText != 0#64) = true := bne_iff_ne.mpr (by assumption)
            rw [Nat.mod_eq_of_lt hml] at hc
            exact cborEncBytes_bad_mt_cap srcLen dstCap hsLen (fun h => Nat.not_le_of_lt hc h.1)
              Q R srcPtr dstPtr mem hm (by simpa [his] using hQ)
        · tactic =>
            have his : (isText != 0#64) = true := bne_iff_ne.mpr (by assumption)
            have hge : cborHeadLen srcLen.toNat ≤ dstCap.toNat := by
              rw [Nat.mod_eq_of_lt hml] at *; omega
            have hlt2 : ¬ srcLen.toNat ≤ dstCap.toNat - cborHeadLen srcLen.toNat := by
              rw [Nat.mod_eq_of_lt hml] at hc; omega
            exact cborEncBytes_bad_mt_cap srcLen dstCap hsLen (fun h => hlt2 h.2)
              Q R srcPtr dstPtr mem hm (by simpa [his] using hQ)
        · fcall hEncHead; fsteps_nogrp
          · tactic =>
              rename_i hcCap _hc2 rc1 dst1 m1 h1len h1spec
              exact False.elim
                (cborEncBytes_head_fail 3 srcLen dstCap hml harg3 hcCap h1spec hc)
          · tactic =>
              rename_i hcCap hc2 rc1 dst1 m1 h1len h1spec
              have his := bne_iff_ne.mpr (by assumption : isText ≠ 0#64)
              have hu : validUtf8 (src.take srcLen.toNat) = true := by
                simp only [Nat.zero_mod, Nat.zero_add] at *
                by_cases h : validUtf8 (sliceRange src 0 srcLen.toNat) = true
                · simpa [sliceRange] using h
                · exfalso; apply (by assumption : _ ≠ 0#64); simp [h]
              have hrcb :=
                (cborEncBytes_head_ok (mtNat := 3) hml harg3 hcCap hc2 hdCap h1len h1spec).2.2.2.2
              sym =>
                fcall hCopy; fsteps_nogrp
                tactic =>
                  rename_i dst2 m2 h2spec
                  exact cborEncBytes_ok_arm hsLen hdCap hml (isText := true) rfl harg3 hcCap hc2
                    (fun _ => hu) h1len (by simpa using h1spec) (by simpa using h2spec)
                    (by framecalc using hm) (by simpa [his] using hQ)
    · fcall hHeadLen; fsteps_nogrp
      · tactic =>
          have his : isText = 0#64 := by assumption
          rw [Nat.mod_eq_of_lt hml] at hc
          exact cborEncBytes_bad_mt_cap srcLen dstCap hsLen (fun h => Nat.not_le_of_lt hc h.1)
            Q R srcPtr dstPtr mem hm (by simpa [his] using hQ)
      · tactic =>
          have his : isText = 0#64 := by assumption
          have hge : cborHeadLen srcLen.toNat ≤ dstCap.toNat := by
            rw [Nat.mod_eq_of_lt hml] at *; omega
          have hlt2 : ¬ srcLen.toNat ≤ dstCap.toNat - cborHeadLen srcLen.toNat := by
            rw [Nat.mod_eq_of_lt hml] at hc; omega
          exact cborEncBytes_bad_mt_cap srcLen dstCap hsLen (fun h => hlt2 h.2)
            Q R srcPtr dstPtr mem hm (by simpa [his] using hQ)
      · fcall hEncHead; fsteps_nogrp
        · tactic =>
            rename_i hcCap _hc2 rc1 dst1 m1 h1len h1spec
            exact False.elim
              (cborEncBytes_head_fail 2 srcLen dstCap hml harg2 hcCap h1spec hc)
        · tactic =>
            rename_i hcCap hc2 rc1 dst1 m1 h1len h1spec
            have his : isText = 0#64 := by assumption
            have hrcb :=
              (cborEncBytes_head_ok (mtNat := 2) hml harg2 hcCap hc2 hdCap h1len h1spec).2.2.2.2
            sym =>
              fcall hCopy; fsteps_nogrp
              tactic =>
                rename_i dst2 m2 h2spec
                exact cborEncBytes_ok_arm hsLen hdCap hml (isText := false) rfl harg2 hcCap hc2
                  (fun h => by simp at h) h1len (by simpa using h1spec) (by simpa using h2spec)
                  (by framecalc using hm) (by simpa [his] using hQ)

theorem cborDetHeadP1_wp (Γ : Env) (hExtLen : Γ.Has "cbor_ext_len" cborExtLenSpec) :
    ∀ xs m Q X, cborDetHeadP1Spec xs m Q X → Func.wp Γ cbor_det_head_p1_body xs m Q X := by
  rintro ⟨srcPtr, pos, ⟨⟩⟩ mem Q X ⟨src, R, mt, val, nextPos, hlt, hfit, hdec, hm, hQ⟩
  obtain ⟨_, hnp, hsmall, hbig, _, _, _⟩ := cborDecodeDetHeadAt_spec hlt hdec
  unfold Func.wp cbor_det_head_p1_body
  have haiEq := bv64_and31_toNat src[pos.toNat]
  sym =>
    fsteps_nogrp
    fcall hExtLen
    fsteps_nogrp
    tactic =>
      dsimp +zetaDelta only
      simp only [FC.ofInt_ofBytes_take1 src pos.toNat hlt]
      by_cases h24 : src[pos.toNat].toNat % 32 < 24
      · rcases hsmall h24 with ⟨h0, _⟩
        have hsum : pos + 1#64 + 0#64 = BitVec.ofNat 64 nextPos := by
          apply BitVec.eq_of_toNat_eq; simp [hnp, h0, BitVec.toNat_add]
        simpa [haiEq, h24, show ¬ 24 ≤ src[pos.toNat].toNat % 32 by omega, hsum] using hQ
      · rcases hbig h24 with ⟨hge24, hle27, _, _, _⟩
        have hsum : pos + 1#64 + BitVec.ofNat 64 (cborArgBytes (src[pos.toNat].toNat % 32)) =
            BitVec.ofNat 64 nextPos := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
          simp [hnp, Nat.mod_add_mod]
        simpa [haiEq, hge24, hle27, hsum] using hQ

theorem cborDetHeadVal_wp (Γ : Env)
    (hExtLen : Γ.Has "cbor_ext_len" cborExtLenSpec)
    (hReadBe : Γ.Has "cbor_read_be" cborReadBeSpec) :
    ∀ xs m Q X, cborDetHeadValSpec xs m Q X → Func.wp Γ cbor_det_head_val_body xs m Q X := by
  rintro ⟨srcPtr, pos, ⟨⟩⟩ mem Q X ⟨src, R, mt, val, nextPos, hlt, hfit, hdec, hvlt, hm, hQ⟩
  obtain ⟨_, _, hsmall, hbig, _, _, _⟩ := cborDecodeDetHeadAt_spec hlt hdec
  unfold Func.wp cbor_det_head_val_body
  have haiEq := bv64_and31_toNat src[pos.toNat]
  sym =>
    fsteps_nogrp
    · tactic =>
        dsimp +zetaDelta only at hc ⊢
        simp only [FC.ofInt_ofBytes_take1 src pos.toNat hlt] at hc ⊢
        have hai : src[pos.toNat].toNat % 32 < 24 := by
          simp only [haiEq] at hc; exact hc
        have hbv : (BitVec.setWidth 64 src[pos.toNat].toBitVec &&& 31#64) = BitVec.ofNat 64 val :=
          BitVec.eq_of_toNat_eq (by
            rw [haiEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt, (hsmall hai).2])
        simpa [hbv] using hQ
    · fcall hExtLen
      fsteps_nogrp
      tactic =>
        dsimp +zetaDelta only at hc ⊢
        simp only [FC.ofInt_ofBytes_take1 src pos.toNat hlt] at hc ⊢
        have hai : ¬ src[pos.toNat].toNat % 32 < 24 := by
          have := (by assumption : ¬ _ < 24#64); rw [BitVec.lt_def, haiEq] at this; exact this
        rcases hbig hai with ⟨hge24, hle27, hbound, hk8, hvalEq⟩
        have hkpos := (cborArgBytes_pos_le8 hge24 hle27).1
        have hp1 : (pos + 1#64).toNat = pos.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fcall hReadBe
          fsteps_nogrp
          tactic =>
            simp only [haiEq, hge24, hle27, and_self, ↓reduceIte,
              BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : cborArgBytes (src[pos.toNat].toNat % 32) < 2 ^ 64),
              hp1, ← hvalEq]
            exact hQ

theorem cborPushFrame_wp (Γ : Env) :
    ∀ xs m Q X, cborPushFrameSpec xs m Q X → Func.wp Γ cbor_push_frame_body xs m Q X := by
  rintro ⟨workPtr, sp, kind, rem, cstart, ⟨⟩⟩ mem Q X
    ⟨ws, stk, maxDepth, srcLen, R, hsp, hlt, hmd, hkind, hcstart, hmStk, hm, hQ⟩
  unfold Func.wp cbor_push_frame_body
  have hws : ws.length = 5 * maxDepth := hmStk.2.1
  have hmul : sp.toNat * 5 < 2 ^ 64 := by omega
  have hb : ∀ k : Nat, k < 5 → sp.toNat * 5 + k < ws.length := fun k hk => by omega
  have hid (k : Nat) (hk : k < 5) :
      ((sp * 5#64 + BitVec.ofNat 64 k) * 8#64).toNat / 8 = 5 * stk.length + k := by
    have hk64 : k < 2 ^ 64 := by omega
    have hidx : (sp * 5#64 + BitVec.ofNat 64 k).toNat = 5 * stk.length + k := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, show (5#64).toNat = 5 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_mul, hidx, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.mul_div_cancel _ (by decide)]
  sym =>
    fsteps_nogrp
    tactic =>
      rename_i m0 w0 w0h hw0 _hm0 m1 w1 w1h hw1 _hm1 m2 w2 w2h hw2 _hm2
        m3 w3 w3h hw3 _hm3 m4 w4 w4h hw4 hm4
      have i0 := hid 0 (by decide); have i1 := hid 1 (by decide); have i2 := hid 2 (by decide)
      have i3 := hid 3 (by decide); have i4 := hid 4 (by decide)
      have hw4eq : w4 = ((((ws.set (5 * stk.length + 0) kind).set (5 * stk.length + 1) rem).set
          (5 * stk.length + 2) 0#64).set (5 * stk.length + 3) 0#64).set (5 * stk.length + 4)
              cstart := by
        rw [w4h, i4, w3h, i3, w2h, i2, w1h, i1, w0h, i0]
      obtain ⟨hwl, hpre, s0, s1, s2, s3, s4⟩ :=
        list_set5_take_get ws w4 (5 * stk.length) kind rem 0#64 0#64 cstart (by omega) hw4eq
      have hnew := CborStackMem_push (fr := ⟨kind.toNat, rem.toNat, 0, 0, cstart.toNat⟩)
        hmStk hlt (by rw [hwl, hws]) hpre (by rw [s0]; exact (bv64_ofNat_toNat kind).symm)
        (by rw [s1]; exact (bv64_ofNat_toNat rem).symm) s2 s3
        (by rw [s4]; exact (bv64_ofNat_toNat cstart).symm)
        ⟨hkind, rem.isLt, Nat.zero_le _, Nat.zero_le _, by change 0 < 2 ^ 64; decide,
          hcstart, cstart.isLt⟩
      exact hQ w4 m4 hnew (by framecalc using hm4)

private theorem cborLexLt_branch {src : List UInt8} {s1 e1 s2 e2 i n : BitVec 64}
    {Q : Post [i64]} {mem : Mem 64} (lt1 : Bool)
    (he1 : e1.toNat ≤ src.length) (he2 : e2.toNat ≤ src.length)
    (hnEq : n.toNat = min (e1.toNat - s1.toNat) (e2.toNat - s2.toNat))
    (hn1 : n.toNat ≤ e1.toNat - s1.toNat) (hn2 : n.toNat ≤ e2.toNat - s2.toNat)
    (hiLt : i.toNat < n.toNat)
    (hpre : ∀ (j : Nat) (_hj : j < i.toNat) (_hjn : j < n.toNat),
      src[s1.toNat + j]'(by omega) = src[s2.toNat + j]'(by omega))
    (hc :
      let b1 :=
        (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop (s1 + i).toNat src)))).toNat % 2 ^ 64
      let b2 :=
        (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop (s2 + i).toNat src)))).toNat % 2 ^ 64
      if lt1 then b1 < b2 else b2 < b1)
    (hQ : Q (if cborLexLt (sliceRange src s1.toNat e1.toNat) (sliceRange src s2.toNat e2.toNat)
      then 1#64 else 0#64, ()) mem) :
    Q (if lt1 then 1#64 else 0#64, ()) mem := by
  have hlt1 : (s1 + i).toNat = s1.toNat + i.toNat := bv64_add_mod_lt (by omega)
  have hlt2 : (s2 + i).toNat = s2.toNat + i.toNat := bv64_add_mod_lt (by omega)
  have hsx1 : (s1 + i).toNat < src.length := by omega
  have hsx2 : (s2 + i).toNat < src.length := by omega
  have hbm (p : BitVec 64) (hp : p.toNat < src.length) :
      (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop p.toNat src)))).toNat % 2 ^ 64 =
        src[p.toNat].toNat := by
    rw [FC.ofInt_ofBytes_take1 src p.toNat hp]
    have := src[p.toNat].toNat_lt; exact Nat.mod_eq_of_lt (by omega)
  have hstep := cborLexLt_sliceRange_step src s1.toNat e1.toNat s2.toNat e2.toNat
    i.toNat n.toNat (by omega) (by omega) he1 he2 hnEq hiLt (fun j hj => hpre j hj (by omega))
  dsimp only at hc
  simp only [hbm _ hsx1, hbm _ hsx2] at hc
  simp only [hlt1, hlt2] at hc
  cases lt1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
  · simpa [hstep.2 hc] using hQ
  · simpa [hstep.1 hc] using hQ

theorem cborLexLt_wp (Γ : Env) (hMin : Γ.Has "cbor_u64_min" cborU64MinSpec) :
    ∀ xs m Q X, cborLexLtSpec xs m Q X → Func.wp Γ cbor_lex_lt_body xs m Q X := by
  rintro ⟨srcPtr, s1, e1, s2, e2, ⟨⟩⟩ mem Q X ⟨src, R, h1, he1, h2, he2, hfit, hm, hQ⟩
  unfold Func.wp cbor_lex_lt_body
  sym =>
    fsteps_nogrp; fcall hMin
    tactic =>
      let n : BitVec 64 := if (e2 - s2).toNat < (e1 - s1).toNat then e2 - s2 else e1 - s1
      have hl1 : (e1 - s1).toNat = e1.toNat - s1.toNat := by rw [BitVec.toNat_sub]; omega
      have hl2 : (e2 - s2).toNat = e2.toNat - s2.toNat := by rw [BitVec.toNat_sub]; omega
      have hnEq : n.toNat = min (e1.toNat - s1.toNat) (e2.toNat - s2.toNat) := by
        dsimp only [n]
        by_cases hlt : (e2 - s2).toNat < (e1 - s1).toNat
        · rw [ite_eq_left hlt, hl2, Nat.min_def, ite_eq_right (by omega)]
        · rw [ite_eq_right hlt, hl1, Nat.min_def, ite_eq_left (by omega)]
      have hn1 : n.toNat ≤ e1.toNat - s1.toNat := by rw [hnEq]; exact Nat.min_le_left _ _
      have hn2 : n.toNat ≤ e2.toNat - s2.toNat := by rw [hnEq]; exact Nat.min_le_right _ _
      sym =>
        fsteps_nogrp
        tactic =>
          refine wp_loop_inv (ts := [i64]) (fun (i, ()) m => m = mem ∧ i.toNat ≤ n.toNat ∧
            ∀ (j : Nat) (_hj : j < i.toNat) (_hjn : j < n.toNat),
              src[s1.toNat + j]'(by omega) = src[s2.toNat + j]'(by omega))
            (fun (i, ()) _ => n.toNat - i.toNat)
            (fun _ _ => by sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ hj _ => by
              simp at hj⟩)
            (fun _ ⟨i, ⟨⟩⟩ m hi _ => by
              rcases hi with ⟨rfl, hiLe, hpre⟩; dsimp only
              have hbyteMod (p : BitVec 64) (hp : p.toNat < src.length) :
                  src[p.toNat].toBitVec.toNat % 2 ^ 64 = src[p.toNat].toNat := by
                have := src[p.toNat].toNat_lt
                simp [Nat.mod_eq_of_lt (by omega : src[p.toNat].toNat < 2 ^ 64)]
              sym =>
                fsteps_nogrp
                · tactic => dsimp +zetaDelta only at hc
                            exact cborLexLt_branch true he1 he2 hnEq hn1 hn2 (by grind) hpre hc hQ
                · tactic => dsimp +zetaDelta only at hc
                            exact cborLexLt_branch false he1 he2 hnEq hn1 hn2 (by grind) hpre hc hQ
                · tactic =>
                    have hiLt : i.toNat < n.toNat := by grind
                    rw [bv64_add1_toNat (by have := n.isLt; omega)]; omega
                · tactic =>
                    have hiLt : i.toNat < n.toNat := by grind
                    have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
                      bv64_add1_toNat (by have := n.isLt; omega)
                    have hlt1 : (s1 + i).toNat = s1.toNat + i.toNat := bv64_add_mod_lt (by omega)
                    have hlt2 : (s2 + i).toNat = s2.toNat + i.toNat := bv64_add_mod_lt (by omega)
                    have hsx1 : (s1 + i).toNat < src.length := by omega
                    have hsx2 : (s2 + i).toNat < src.length := by omega
                    dsimp +zetaDelta only at *
                    simp only [FC.ofInt_ofBytes_take1 src (s1 + i).toNat hsx1,
                      FC.ofInt_ofBytes_take1 src (s2 + i).toNat hsx2,
                      hbyteMod _ hsx1, hbyteMod _ hsx2] at *
                    have hEqNat
                      : src[s1.toNat + i.toNat]'(by omega) = src[s2.toNat + i.toNat]'(by omega) :=
                      UInt8.toNat_inj.mp (by grind)
                    exact ⟨trivial, by rw [hi1]; omega, fun j hj hjn =>
                      if hj' : j = i.toNat then by subst hj'; exact hEqNat
                      else hpre j (by rw [hi1] at hj; omega) hjn⟩
                · tactic =>
                    have hiEq : i.toNat = n.toNat := by grind
                    have hend := cborLexLt_sliceRange_end src s1.toNat e1.toNat s2.toNat e2.toNat
                      n.toNat h1 h2 he1 he2 hnEq (fun j hj => hpre j (by omega) hj)
                    simpa [hend, (by grind : e1.toNat - s1.toNat < e2.toNat - s2.toNat)] using hQ
                · tactic =>
                    have hiEq : i.toNat = n.toNat := by grind
                    have hend := cborLexLt_sliceRange_end src s1.toNat e1.toNat s2.toNat e2.toNat
                      n.toNat h1 h2 he1 he2 hnEq (fun j hj => hpre j (by omega) hj)
                    simpa [hend, (by grind : ¬ e1.toNat - s1.toNat < e2.toNat - s2.toNat)] using hQ)


theorem cborDecodeDetHeadAt_mt7_float (bs : List UInt8) (pos : Nat)
    (hlt : pos < bs.length) (hm7 : bs[pos].toNat / 32 = 7)
    (ha25 : bs[pos].toNat % 32 = 25 ∨ bs[pos].toNat % 32 = 26 ∨ bs[pos].toNat % 32 = 27)
    (hbound : pos + 1 + cborArgBytes (bs[pos].toNat % 32) ≤ bs.length) :
    (cborDecodeDetHeadAt bs pos).isSome =
      (if bs[pos].toNat % 32 == 25 then
        cborF16Canonical (UInt64.ofNat (decodeBeNat (sliceRange bs (pos + 1) (pos + 1 + 2))))
       else if bs[pos].toNat % 32 == 26 then
        cborF32Canonical (UInt64.ofNat (decodeBeNat (sliceRange bs (pos + 1) (pos + 1 + 4))))
       else
        cborF64Canonical (UInt64.ofNat (decodeBeNat (sliceRange bs (pos + 1) (pos + 1 + 8))))) := by
  rcases ha25 with ha | ha | ha <;>
    (have hb' := hbound; simp [ha, cborArgBytes] at hb'
     unfold cborDecodeDetHeadAt; rw [dite_eq_left hlt]
     simp [hm7, ha, cborArgBytes, hb']; split <;> simp_all)

theorem bv64_extLen_ofNat (b : UInt8) (h1 : 24 ≤ b.toNat % 32) (h2 : b.toNat % 32 ≤ 27) :
    (if 24 ≤ (BitVec.setWidth 64 b.toBitVec &&&
        BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31)).toNat ∧
        (BitVec.setWidth 64 b.toBitVec &&&
        BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31)).toNat ≤ 27 then
      BitVec.ofNat 64 (cborArgBytes (BitVec.setWidth 64 b.toBitVec &&&
        BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31)).toNat) else 0#64) =
    BitVec.ofNat 64 (cborArgBytes (b.toNat % 32)) := by
  change (if 24 ≤ (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ∧
      (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ≤ 27 then
    BitVec.ofNat 64 (cborArgBytes (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat)
    else 0#64) = _
  simp only [bv64_and31_toNat b, h1, h2, and_self, ↓reduceIte]

theorem bv64_extMin_ofNat (b : UInt8) (hmt7 : b.toNat / 32 ≠ 7)
    (h1 : 24 ≤ b.toNat % 32) (h2 : b.toNat % 32 ≤ 27) :
    (if BitVec.setWidth 64 b.toBitVec >>> OfNat.ofNat 5 = 7#64
      then if BitVec.setWidth 64 b.toBitVec &&&
          BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31) = 24#64
        then 32#64 else 18446744073709551615#64
     else if 24 ≤ (BitVec.setWidth 64 b.toBitVec &&&
        BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31)).toNat ∧
        (BitVec.setWidth 64 b.toBitVec &&&
        BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31)).toNat ≤ 27 then
      BitVec.ofNat 64 (cborArgMin (BitVec.setWidth 64 b.toBitVec &&&
        BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31)).toNat)
     else 18446744073709551615#64) = BitVec.ofNat 64 (cborArgMin (b.toNat % 32)) := by
  have hne : BitVec.setWidth 64 b.toBitVec >>> OfNat.ofNat 5 ≠ 7#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [show (OfNat.ofNat 5 : Nat) = 5 from rfl, u8_bv64_div32] at this
    exact hmt7 (by simpa using this)
  change (if BitVec.setWidth 64 b.toBitVec >>> OfNat.ofNat 5 = 7#64 then _
    else if 24 ≤ (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ∧
        (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat ≤ 27 then
      BitVec.ofNat 64 (cborArgMin (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat) else _) = _
  simp only [hne, bv64_and31_toNat b, h1, h2, and_self, ↓reduceIte]

theorem cborDetHeadAt_mt7_ai24_isSome (src : List UInt8) (pos srcLen : Nat)
    (hsLen : srcLen ≤ src.length) (hpos : pos < src.length) (hlt : pos < (src.take srcLen).length)
    (hb0 : (src.take srcLen)[pos]'hlt = src[pos]'hpos)
    (hmtEq : (BitVec.setWidth 64 src[pos].toBitVec >>> 5).toNat = src[pos].toNat / 32)
    (haiEq : (BitVec.setWidth 64 src[pos].toBitVec &&& 31#64).toNat = src[pos].toNat % 32)
    (hm7Bv : BitVec.setWidth 64 src[pos].toBitVec >>> 5 = 7#64)
    (ha24Bv : BitVec.setWidth 64 src[pos].toBitVec &&& 31#64 = 24#64)
    (hbound : pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ srcLen)
    (htake : sliceRange (src.take srcLen) (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32)) =
      sliceRange src (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32))) :
    src[pos].toNat % 32 = 24 ∧ (cborDecodeDetHeadAt (src.take srcLen) pos).isSome =
      !decide (decodeBeNat (sliceRange src (pos + 1) (pos + 1 + 1)) < 32) := by
  have hm7 : src[pos].toNat / 32 = 7 := by
    have := congrArg BitVec.toNat hm7Bv; simpa [hmtEq] using this
  have h24 : src[pos].toNat % 32 = 24 := by
    have := congrArg BitVec.toNat ha24Bv; simpa [haiEq] using this
  have htb
    : sliceRange (src.take srcLen) (pos + 1) (pos + 1 + 1) = sliceRange src (pos + 1) (pos + 1 +
        1) := by
    simpa [h24, cborArgBytes] using htake
  refine ⟨h24, ?_⟩; unfold cborDecodeDetHeadAt; rw [dite_eq_left hlt]
  have hb1 : pos + 1 + 1 ≤ srcLen := by simpa [h24, cborArgBytes] using hbound
  by_cases hv : decodeBeNat (sliceRange src (pos + 1) (pos + 1 + 1)) < 32 <;>
    simp [hb0, h24, cborArgBytes, List.length_take_of_le hsLen, hb1, htb, hm7, hv]

theorem cborDetHeadAt_ext_isSome (src : List UInt8) (pos srcLen : Nat)
    (hsLen : srcLen ≤ src.length) (hpos : pos < src.length) (hlt : pos < (src.take srcLen).length)
    (hb0 : (src.take srcLen)[pos]'hlt = src[pos]'hpos)
    (hmtEq : (BitVec.setWidth 64 src[pos].toBitVec >>> 5).toNat = src[pos].toNat / 32)
    (hmt7Bv : BitVec.setWidth 64 src[pos].toBitVec >>> 5 ≠ 7#64)
    (hai : ¬ src[pos].toNat % 32 < 24) (hle27 : src[pos].toNat % 32 ≤ 27)
    (hbound : pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ srcLen)
    (htake : sliceRange (src.take srcLen) (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32)) =
      sliceRange src (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32))) :
    (cborDecodeDetHeadAt (src.take srcLen) pos).isSome =
      !decide (decodeBeNat (sliceRange src (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat %
          32))) <
        cborArgMin (src[pos].toNat % 32)) := by
  have hm7 : src[pos].toNat / 32 ≠ 7 := fun h => hmt7Bv (BitVec.eq_of_toNat_eq (by simp [hmtEq, h]))
  have h7f : (src[pos].toNat / 32 == 7) = false := beq_false_of_ne hm7
  unfold cborDecodeDetHeadAt; rw [dite_eq_left hlt]
  by_cases hv
    : decodeBeNat (sliceRange src (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32))) <
      cborArgMin (src[pos].toNat % 32) <;>
    simp [hb0, hai, hle27, List.length_take_of_le hsLen, hbound, htake, h7f, hv]

end

end LeanQbe.T.Examples.Codecs
