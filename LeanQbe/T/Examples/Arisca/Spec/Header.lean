/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Core
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Specification Module for `Header` (`Arisca.Spec.Header`)

All `10` `Header` function contracts and the canonical `specs` table (`0` theorems, `0` `Src.*`
imports, `0` `Proof.*` imports, `P-Spec = 0`). Pure word-decoding / `coeff128` definitions live
in `Arisca.Spec.Core` under `Arisca.Spec.Header`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

/-! ## 1. Function Specifications -/

/-- WP specification for `ar_rd32(p)`. -/
@[expose] def arRd32Spec : Spec [i64] [i32] :=
  fun ⟨p, ⟨⟩⟩ m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (off : Nat) (R : Mem 64 → Prop),
      p = base + BitVec.ofNat 64 off ∧
      off + 4 ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes base bs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (u32LE (bs.getD off 0) (bs.getD (off + 1) 0)
        (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)), ⟨⟩) m

/-- WP specification for `ar_next_word(cx)`. -/
@[expose] def arNextWordSpec : Spec [i64] [.bool, i32] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (artBytes : List UInt8) (R : Mem 64 → Prop),
      s.art.toNat + artBytes.length < 2 ^ 64 ∧
      4 * s.nw.toNat ≤ artBytes.length ∧
      (arCtxMem cx s ⋆ bytes s.art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (v : BitVec 32) (s' : ArCtxState) (m' : Mem 64),
        (if s.pos.toNat < s.nw.toNat then
          ok = true ∧ v = BitVec.ofNat 32 (wordAt artBytes s.pos.toNat) ∧
          s' = { s with pos := s.pos + 1 }
        else
          ok = false ∧ v = 0#32 ∧ s' = s) →
        (arCtxMem cx s' ⋆ bytes s.art artBytes ⋆ R) m' →
        Q (ok, v, ⟨⟩) m')

/-- WP specification for `ar_aalloc(cx, nbytes)`. -/
@[expose] def arAallocSpec : Spec [i64, i64] [i64] :=
  fun ⟨cx, nbytes, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.top.toNat ≤ s.wlen.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      (arCtxMem cx s ⋆ region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m ∧
      (∀ (ret : BitVec 64) (s' : ArCtxState) (m' : Mem 64),
        let pad := (8 - s.top.toNat % 8) % 8
        let t := s.top.toNat + pad
        ((ret = 0#64 ∧ s' = s ∧
           (arCtxMem cx s ⋆ region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m') ∨
         (ret ≠ 0#64 ∧ t + nbytes.toNat ≤ s.wlen.toNat ∧
           ret = s.w + BitVec.ofNat 64 t ∧
           s' = { s with top := BitVec.ofNat 64 (t + nbytes.toNat) } ∧
           (arCtxMem cx s' ⋆
             region (s.w + s.top) pad ⋆
             region ret nbytes.toNat ⋆
             region (s.w + BitVec.ofNat 64 (t + nbytes.toNat))
               (s.wlen.toNat - (t + nbytes.toNat)) ⋆ R) m')) →
        Q (ret, ⟨⟩) m')

/-- WP specification for `u64_mul128(a, b)`. -/
@[expose] def u64Mul128Spec : Spec [i64, i64] [i64, i64] :=
  fun ⟨a, b, ⟨⟩⟩ m Q _ =>
    ∀ lo hi : BitVec 64,
      lo.toNat + 2 ^ 64 * hi.toNat = a.toNat * b.toNat →
      Q (lo, hi, ⟨⟩) m

/-- WP specification for `ar_cmul(cx, al, ah, bl, bh)`. -/
@[expose] def arCmulSpec : Spec [i64, i64, i64, i64, i64] [i64, i64] :=
  fun ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (R : Mem 64 → Prop),
      MasksOk s.modW s.mlo s.mhi ∧
      (arCtxMem cx s ⋆ R) m ∧
      (∀ lo hi : BitVec 64,
        coeff128 s.modW lo hi =
          coeff128 s.modW al ah * coeff128 s.modW bl bh →
        Q (lo, hi, ⟨⟩) m)

/-- WP specification for `ar_cadd(cx, al, ah, bl, bh)`. -/
@[expose] def arCaddSpec : Spec [i64, i64, i64, i64, i64] [i64, i64] :=
  fun ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (R : Mem 64 → Prop),
      MasksOk s.modW s.mlo s.mhi ∧
      (arCtxMem cx s ⋆ R) m ∧
      (∀ lo hi : BitVec 64,
        coeff128 s.modW lo hi =
          coeff128 s.modW al ah + coeff128 s.modW bl bh →
        Q (lo, hi, ⟨⟩) m)

/-- WP specification for `ar_csub(cx, al, ah, bl, bh)`. -/
@[expose] def arCsubSpec : Spec [i64, i64, i64, i64, i64] [i64, i64] :=
  fun ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (R : Mem 64 → Prop),
      MasksOk s.modW s.mlo s.mhi ∧
      (arCtxMem cx s ⋆ R) m ∧
      (∀ lo hi : BitVec 64,
        coeff128 s.modW lo hi =
          coeff128 s.modW al ah - coeff128 s.modW bl bh →
        Q (lo, hi, ⟨⟩) m)

/-- WP specification for `ar_cneg(cx, al, ah)`. -/
@[expose] def arCnegSpec : Spec [i64, i64, i64] [i64, i64] :=
  fun ⟨cx, al, ah, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (R : Mem 64 → Prop),
      MasksOk s.modW s.mlo s.mhi ∧
      (arCtxMem cx s ⋆ R) m ∧
      (∀ lo hi : BitVec 64,
        coeff128 s.modW lo hi = -coeff128 s.modW al ah →
        Q (lo, hi, ⟨⟩) m)

/-- WP specification for `ar_cfrom_small(cx, v)`. -/
@[expose] def arCfromSmallSpec : Spec [i64, i64] [i64, i64] :=
  fun ⟨cx, v, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (R : Mem 64 → Prop),
      MasksOk s.modW s.mlo s.mhi ∧
      (arCtxMem cx s ⋆ R) m ∧
      (∀ lo hi : BitVec 64,
        coeff128 s.modW lo hi = BitVec.ofInt s.modW v.toInt →
        Q (lo, hi, ⟨⟩) m)

/-- WP specification for `ar_cpow2(cx, e)`. -/
@[expose] def arCpow2Spec : Spec [i64, i32] [i64, i64] :=
  fun ⟨cx, e, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (R : Mem 64 → Prop),
      MasksOk s.modW s.mlo s.mhi ∧
      (arCtxMem cx s ⋆ R) m ∧
      (∀ lo hi : BitVec 64,
        coeff128 s.modW lo hi =
          (if e.toNat < 128 then BitVec.ofNat s.modW (2 ^ e.toNat) else 0#(s.modW)) →
        Q (lo, hi, ⟨⟩) m)

/-! ## 2. Canonical `SpecEntry` Table -/

/-- Canonical `10`-row `SpecEntry` table matching `Header` functions 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"ar_rd32", [i64], [i32], arRd32Spec, true⟩
  , ⟨"ar_next_word", [i64], [.bool, i32], arNextWordSpec, true⟩
  , ⟨"ar_aalloc", [i64, i64], [i64], arAallocSpec, true⟩
  , ⟨"u64_mul128", [i64, i64], [i64, i64], u64Mul128Spec, true⟩
  , ⟨"ar_cmul", [i64, i64, i64, i64, i64], [i64, i64], arCmulSpec, true⟩
  , ⟨"ar_cadd", [i64, i64, i64, i64, i64], [i64, i64], arCaddSpec, true⟩
  , ⟨"ar_csub", [i64, i64, i64, i64, i64], [i64, i64], arCsubSpec, true⟩
  , ⟨"ar_cneg", [i64, i64, i64], [i64, i64], arCnegSpec, true⟩
  , ⟨"ar_cfrom_small", [i64, i64], [i64, i64], arCfromSmallSpec, true⟩
  , ⟨"ar_cpow2", [i64, i32], [i64, i64], arCpow2Spec, true⟩ ]

end LeanQbe.T.Examples.Arisca.Spec.Header

end
