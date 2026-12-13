/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Ctx
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Specification Module for `Header` (`Arisca.Spec.Header`)

Shared pure word-decoding / `128`-bit modular coefficient definitions (`u32LE`, `wordAt`,
`maskVal64`, `MasksOk`, `coeff128`), all `10` `Header` function contracts, and the canonical
`specs` table (`specs_nodup`, `specs_noExit`, `specs_xfree`, `has_*`).
Zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

/-! ## 1. Pure Word-Decoding & 128-Bit Modular Coefficient Definitions -/

/-- Little-endian 32-bit unsigned value of `4` bytes. -/
@[expose] def u32LE (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat

/-- Little-endian `u32` word `idx` of byte list `bs`. -/
@[expose] def wordAt (bs : List UInt8) (idx : Nat) : Nat :=
  u32LE (bs.getD (4 * idx) 0) (bs.getD (4 * idx + 1) 0)
    (bs.getD (4 * idx + 2) 0) (bs.getD (4 * idx + 3) 0)

/-- Low `k` bits set in a `64`-bit word (`min k 64` ones). -/
@[expose] def maskVal64 (k : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (2 ^ min k 64 - 1)

/-- Canonical `mlo`/`mhi` bitmasks matching `1 ≤ n_out ≤ 128`. -/
@[expose] def MasksOk (n_out : Nat) (mlo mhi : BitVec 64) : Prop :=
  1 ≤ n_out ∧ n_out ≤ 128 ∧ mlo = maskVal64 n_out ∧ mhi = maskVal64 (n_out - 64)

/-- `(lo, hi)` interpreted modulo `2 ^ n_out` as `BitVec n_out`. -/
@[expose] def coeff128 (n_out : Nat) (lo hi : BitVec 64) : BitVec n_out :=
  BitVec.ofNat n_out (lo.toNat + 2 ^ 64 * hi.toNat)

/-! ## 2. Function Specifications -/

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

/-! ## 3. Canonical `SpecEntry` Table & `Env.Has` Projections -/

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

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  repeat (cases he <;> first | xfree | rename_i he)

theorem has_ar_rd32 {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_rd32" arRd32Spec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 0) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_next_word {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_next_word" arNextWordSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 1) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_aalloc {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_aalloc" arAallocSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 2) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_u64_mul128 {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "u64_mul128" u64Mul128Spec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 3) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_cmul {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_cmul" arCmulSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 4) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_cadd {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_cadd" arCaddSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 5) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_csub {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_csub" arCsubSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 6) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_cneg {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_cneg" arCnegSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 7) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_cfrom_small {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_cfrom_small" arCfromSmallSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 8) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_cpow2 {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_cpow2" arCpow2Spec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 9) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

end LeanQbe.T.Examples.Arisca.Spec.Header

end
