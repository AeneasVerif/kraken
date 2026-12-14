/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Coalesced Specifications for `Header` (`Spec.Header`)

Defines all `6` per-function `Header` contracts matching `Src.Header.cec_hdr_fns` 1-to-1
(`0` `Proofs` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Read cone indices `cone[0 .. nCone - 1]` purely from `hints` bytes at offset `off`. -/
@[expose] public def readConeOk (bs : List UInt8) (off nPi newLen nCone : Nat)
    (cone : List (BitVec 32)) : Prop :=
  nCone ≤ newLen ∧
  off + 4 * nCone ≤ bs.length ∧
  ConeBufValid nPi newLen nCone cone ∧
  ∀ i, i < nCone → cone[i]? = some (rd32At bs (off + 4 * i)).toBitVec

/-- Exact little-endian `32`-bit read contract for `cec_rd32(p)`. -/
@[expose] public def cecRd32Spec : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      4 ≤ bs.length ∧
      (bytesMem p bs ⋆ R) m ∧
      Q ((rd32At bs 0).toBitVec, ()) m

/-- Bounded little-endian `u32` peek contract for `cec_rd32_at(pos, end)`. -/
@[expose] public def cecRd32AtSpec : Spec [i64, i64] [.bool, i32] :=
  fun (pos, endPtr, ()) m Q _ =>
    ∃ (bufBase : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop),
      bufBase.toNat ≤ pos.toNat ∧
      endPtr.toNat = bufBase.toNat + bs.length ∧
      (bytesMem bufBase bs ⋆ R) m ∧
      (if pos.toNat ≤ endPtr.toNat ∧ 4 ≤ endPtr.toNat - pos.toNat then
        Q (true, (rd32At bs (pos.toNat - bufBase.toNat)).toBitVec, ()) m
       else
        Q (false, 0#32, ()) m)

/-- Problem stream `u32` reader contract for `cec_next_u32(cx)`. -/
@[expose] public def cecNextU32Spec : Spec [i64] [.bool, i32] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (bs : List UInt8) (R : Mem 64 → Prop),
      s.prob_ptr.toNat ≤ s.pos_ptr.toNat ∧
      s.prob_end.toNat = s.prob_ptr.toNat + bs.length ∧
      (cecCtxMem cxPtr s ⋆ bytesMem s.prob_ptr bs ⋆ R) m ∧
      (if s.pos_ptr.toNat ≤ s.prob_end.toNat ∧ 4 ≤ s.prob_end.toNat - s.pos_ptr.toNat then
        let v := (rd32At bs (s.pos_ptr.toNat - s.prob_ptr.toNat)).toBitVec
        let s' := { s with pos_ptr := s.pos_ptr + 4#64 }
        ∀ m', (cecCtxMem cxPtr s' ⋆ bytesMem s.prob_ptr bs ⋆ R) m' → Q (true, v, ()) m'
       else
        Q (false, 0#32, ()) m)

/-- Hints stream `u32` reader contract for `cec_hint_u32(cx)`. -/
@[expose] public def cecHintU32Spec : Spec [i64] [.bool, i32] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (bs : List UInt8) (R : Mem 64 → Prop),
      s.hints_ptr.toNat ≤ s.hints_pos.toNat ∧
      s.hints_end.toNat = s.hints_ptr.toNat + bs.length ∧
      (cecCtxMem cxPtr s ⋆ bytesMem s.hints_ptr bs ⋆ R) m ∧
      (if s.hints_pos.toNat ≤ s.hints_end.toNat ∧ 4 ≤ s.hints_end.toNat - s.hints_pos.toNat then
        let v := (rd32At bs (s.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec
        let s' := { s with hints_pos := s.hints_pos + 4#64 }
        ∀ m', (cecCtxMem cxPtr s' ⋆ bytesMem s.hints_ptr bs ⋆ R) m' → Q (true, v, ()) m'
       else
        Q (false, 0#32, ()) m)

/-- Pure literal polarity substitution contract for `cec_subst_lit(subst, l)`. -/
@[expose] public def cecSubstLitSpec : Spec [i64, i32] [i32] :=
  fun (subPtr, l, ()) m Q _ =>
    ∃ (sub : List (BitVec 32)) (w : BitVec 32) (R : Mem 64 → Prop),
      (l >>> 1).toNat < sub.length ∧
      sub[(l >>> 1).toNat]? = some w ∧
      (array (t := i32) subPtr sub ⋆ R) m ∧
      Q (w ^^^ (l &&& 1#32), ()) m

/-- Hints cone parser and strict monotonicity validator contract for `cec_read_cone(cx, n_cone)`. -/
@[expose] public def cecReadConeSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, nCone, ()) m Q _ =>
    ∃ (s : CecCtxState) (bs : List UInt8) (cone : List (BitVec 32)) (R : Mem 64 → Prop),
      StreamReadable s.hints_ptr s.hints_pos s.hints_end bs ∧
      s.new_len.toNat ≤ cone.length ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.cone_buf cone ⋆
        bytesMem s.hints_ptr bs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (cone' : List (BitVec 32)) m',
        (cecCtxMem cxPtr s' ⋆ array (t := i32) s.cone_buf cone' ⋆
          bytesMem s.hints_ptr bs ⋆ R) m' →
        cone'.length = cone.length →
        (ok = true →
          s'.hints_pos = s.hints_pos + BitVec.ofNat 64 (4 * nCone.toNat) ∧
          { s with hints_pos := s'.hints_pos } = s' ∧
          readConeOk bs (s.hints_pos.toNat - s.hints_ptr.toNat)
            s.n_pi.toNat s.new_len.toNat nCone.toNat cone') →
        (ok = false →
          { s with hints_pos := s'.hints_pos } = s' ∧
          s.hints_ptr.toNat ≤ s'.hints_pos.toNat ∧
          s'.hints_pos.toNat ≤ s.hints_end.toNat) →
        Q (ok, ()) m'

/-- Canonical `6`-row `SpecEntry` table matching `Src.Header.cec_hdr_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_rd32", [i64], [i32], cecRd32Spec, true⟩
  , ⟨"cec_rd32_at", [i64, i64], [.bool, i32], cecRd32AtSpec, true⟩
  , ⟨"cec_next_u32", [i64], [.bool, i32], cecNextU32Spec, true⟩
  , ⟨"cec_hint_u32", [i64], [.bool, i32], cecHintU32Spec, true⟩
  , ⟨"cec_subst_lit", [i64, i32], [i32], cecSubstLitSpec, true⟩
  , ⟨"cec_read_cone", [i64, i32], [.bool], cecReadConeSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.Header
