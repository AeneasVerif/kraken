/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdealHelpers
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly_q`: Core Constructors, Predicates & Copy WP Proofs (`32`–`35`, `37`)

Weakest-precondition proofs (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for:
* `32` `fmpz_mpoly_q_is_zero`
* `33` `fmpz_mpoly_q_zero`
* `34` `fmpz_mpoly_q_one`
* `35` `fmpz_mpoly_q_set`
* `37` `fmpz_mpoly_q_alloc_temp`
Also exports reusable `FmpzMpolyQ` domain-splitting and `nvars`-alignment helpers for
`q_canonicalise` and `q_addsub`/`q_mul`/`q_inv`/`q_div`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Reusable `FmpzMpolyQ` Domain & `nvars`-Alignment Helpers -/

theorem mpolyQIsCanonical_zero (nv : Nat) :
    mpolyQIsCanonical ⟨mpolyZero nv, mpolyOne nv⟩ :=
  ⟨rfl, mpolyZero_isCanonical nv, mpolyOne_isCanonical nv, by simp [mpolyOne],
   fun _ => rfl, by simp [mpolyOne]⟩

theorem mpolyQIsCanonical_one (nv : Nat) :
    mpolyQIsCanonical ⟨mpolyOne nv, mpolyOne nv⟩ :=
  ⟨rfl, mpolyOne_isCanonical nv, mpolyOne_isCanonical nv, by simp [mpolyOne],
   fun h => by simp [mpolyOne] at h, by simp [mpolyOne]⟩

theorem withDom_sep_split {P1 P2 : Mem 64 → Prop} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (P1 ⋆ P2) d ⋆ R) m) :
    ∃ (d1 d2 : BitVec 64 → Prop),
      (∀ k, d k ↔ d1 k ∨ d2 k) ∧
      (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m12, mR, hu, hd, ⟨h12, hdom⟩, hR⟩
  rcases sep_iff.mp h12 with ⟨m1, m2, hu12, hd12, h1, h2⟩
  have hA : ((WithDom P1 (fun k => k ∈ m1) ⋆ WithDom P2 (fun k => k ∈ m2)) ⋆ R) m :=
    sep_iff.mpr ⟨m12, mR, hu, hd,
      sep_iff.mpr ⟨m1, m2, hu12, hd12, ⟨h1, fun _ => Iff.rfl⟩, ⟨h2, fun _ => Iff.rfl⟩⟩, hR⟩
  refine ⟨fun k => k ∈ m1, fun k => k ∈ m2, fun k => ?_, by framecalc using hA⟩
  rw [← hdom k, ← hu12, union_eq, mem_union_iff]

theorem withDom_sep_merge {P1 P2 : Mem 64 → Prop} {d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ R) m) :
    (WithDom (P1 ⋆ P2) (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have h0 : ((WithDom P1 d1 ⋆ WithDom P2 d2) ⋆ R) m := by framecalc using hm
  rcases sep_iff.mp h0 with ⟨m12, mR, hu, hd, h12, hR⟩
  rcases sep_iff.mp h12 with ⟨m1, m2, hu12, hd12, ⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
  refine sep_iff.mpr ⟨m12, mR, hu, hd, ⟨sep_iff.mpr ⟨m1, m2, hu12, hd12, h1, h2⟩, fun k => ?_⟩, hR⟩
  rw [← hu12, union_eq, mem_union_iff, hd1 k, hd2 k]

theorem arena_conserves_pair_left {ar0 ar1 : ArenaState} {d1 d1' d2 : BitVec 64 → Prop}
    (hC : ar0.Conserves ar1 d1 d1') :
    ar0.Conserves ar1 (fun k => d1 k ∨ d2 k) (fun k => d1' k ∨ d2 k) := by
  intro k; have hc := hC k; grind

theorem arena_conserves_pair_right {ar0 ar1 : ArenaState} {d1 d2 d2' : BitVec 64 → Prop}
    (hC : ar0.Conserves ar1 d2 d2') :
    ar0.Conserves ar1 (fun k => d1 k ∨ d2 k) (fun k => d1 k ∨ d2' k) := by
  intro k; have hc := hC k; grind

theorem arena_conserves_trans_dom {ar0 ar1 ar2 : ArenaState} {d0 d1 d2 : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC01 : ar0.Conserves ar1 d0 d1) (hC12 : ar1.Conserves ar2 d1 d2) :
    ar0.Conserves ar2 d0 d2 := by
  intro k; have h1 := hC01 k; have h2 := hC12 k
  have hd := ArenaState.Delta.trans hExt01 hExt12 hwf2 k; grind

theorem arena_conserves_dom_iff {ar0 ar1 : ArenaState} {d0 d0' d1 d1' : BitVec 64 → Prop}
    (h0 : ∀ k, d0 k ↔ d0' k) (h1 : ∀ k, d1 k ↔ d1' k)
    (hC : ar0.Conserves ar1 d0 d1) : ar0.Conserves ar1 d0' d1' := by
  intro k; have hc := hC k; have e0 := h0 k; have e1 := h1 k; grind

theorem fmpzMpolyAt_withDom_to_cap {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hnv : P.nvars < 2 ^ 64)
    (hm : (WithDom (FmpzMpolyAt st p P) d ⋆ R) m) :
    ∃ al, (WithDom (FmpzMpolyAtCap st p P al) d ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAt, hdom⟩, hR⟩
  obtain ⟨al, hCap⟩ := fmpzMpolyAt_to_atCap hnv hAt
  exact ⟨al, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hCap, hdom⟩, hR⟩⟩

theorem fmpzMpolyAt_nonempty_nvars_lt {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : P.terms ≠ [])
    (hm : (FmpzMpolyAt st p P ⋆ R) m) : 4 * P.nvars < 2 ^ 64 ∧ P.nvars < 2 ^ 64 := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd,
        ⟨c, e, hs, cTail, eTail, hcan, _, hlen, _, het, _, hfl⟩, hR⟩
  have hflat := sep_iff.mpr ⟨m1, m2, hu, hd, hfl, hR⟩
  have hbytesLt := array32_sep_cell64_lt
    (by framecalc using hflat :
      (cell64 p c ⋆ array (t := i32) e (mpolyEncodeExps P.terms ++ eTail) ⋆ _) m)
  have hlenE : ∀ t ∈ P.terms, t.exp.length = P.nvars := fun t ht => (hcan.1 t ht).2
  have hpos : 0 < P.terms.length := by
    cases h : P.terms with | nil => exact absurd h hne | cons _ _ => simp
  have hesLen : (mpolyEncodeExps P.terms ++ eTail).length = (hs.length + cTail.length) * P.nvars :=
    by
    rw [List.length_append, mpolyEncodeExps_length hlenE, het, hlen, Nat.add_mul]
  rw [hesLen] at hbytesLt
  have halPos : 1 ≤ hs.length + cTail.length := by omega
  have hle : P.nvars ≤ (hs.length + cTail.length) * P.nvars := by
    calc P.nvars = 1 * P.nvars := (Nat.one_mul _).symm
      _ ≤ (hs.length + cTail.length) * P.nvars := Nat.mul_le_mul_right _ halPos
  exact ⟨by omega, by omega⟩

theorem fmpzMpolyQAt_nvars_lt {st : PoolState} {p : BitVec 64} {X : FmpzMpolyQ}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQAt st p X ⋆ R) m) : 4 * X.num.nvars < 2 ^ 64 ∧ X.num.nvars < 2 ^ 64 := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hcan, hND⟩, hR⟩
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hND, hR⟩
  have h := fmpzMpolyAt_nonempty_nvars_lt hcan.2.2.2.1
    (by framecalc using h0 : (FmpzMpolyAt st (p + 40#64) X.den ⋆ _) m)
  rwa [← hcan.1] at h

theorem fmpzMpolyQAt_withDom_nvars_lt {st : PoolState} {p : BitVec 64} {X : FmpzMpolyQ}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyQAt st p X) d ⋆
          R) m) : 4 * X.num.nvars < 2 ^ 64 ∧ X.num.nvars < 2 ^ 64 :=
  fmpzMpolyQAt_nvars_lt (sep_mono (P' := FmpzMpolyQAt st p X) (fun _ hw => hw.1) hm)

/-- Reusable helper for `if (p->nvars != nv) { p->nvars = nv; p->alloc = 0ULL; p->length = 0ULL; }`
retiring old buffers when `nvOld ≠ nvNew` and leaving `FmpzMpolySlotCapNv p nvNew alloc'` valid. -/
theorem fmpzMpolySlotCapNv_align_nvars {arena p : BitVec 64} {ar : ArenaState}
    {nvOld nvNew alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfAr : ar.Wf) (hnvNewLt : nvNew < 2 ^ 64)
    (hm : (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv p nvOld alloc) dP ⋆ R) m) :
    nvOld < 2 ^ 64 ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nvOld) ∧
    (nvOld = nvNew →
      (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv p nvNew alloc) dP ⋆ R) m) ∧
    (nvOld ≠ nvNew →
      let m1 := storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nvNew)
      let m2 := storeMem m1 i64 (p + 24#64) 0#64
      let m3 := storeMem m2 i64 (p + 16#64) 0#64
      storeOk m i64 (p + 32#64) ∧ storeOk m1 i64 (p + 24#64) ∧ storeOk m2 i64 (p + 16#64) ∧
      ∃ (ar' : ArenaState) (dP' : BitVec 64 → Prop),
        ar'.Wf ∧ ar.Extends ar' ∧ ar.Conserves ar' dP dP' ∧
        (FlintArenaAt arena ar' ⋆ WithDom (FmpzMpolySlotCapNv p nvNew 0) dP' ⋆ R) m3) := by
  have hBuf : ∃ n0 cs0 es0, cs0.length = alloc ∧
      (WithDom (FmpzMpolyBufAt p nvOld n0 cs0 es0) dP ⋆ (FlintArenaAt arena ar ⋆ R)) m := by
    rcases sep_iff.mp (by framecalc using hm :
        (WithDom (FmpzMpolySlotCapNv p nvOld alloc) dP ⋆ (FlintArenaAt arena ar ⋆ R)) m)
      with ⟨m1, m2, hu, hd, ⟨⟨n0, cs0, es0, hlen0, hb0⟩, hd0⟩, h2⟩
    exact ⟨n0, cs0, es0, hlen0, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hb0, hd0⟩, h2⟩⟩
  obtain ⟨n0, cs0, es0, hcs0Len, hmBuf⟩ := hBuf
  obtain ⟨c0, e0, _, hcs0Lt, hnvOldLt, hes0Len, hes0BytesLt, hD0, hflat⟩ :=
    fmpzMpolyBufAt_withDom_unpack hmBuf
  refine ⟨hnvOldLt, loadVal_cell64 (by framecalc using hflat), fun hEq => by subst hEq; exact hm,
        fun _ => ?_⟩
  obtain ⟨hs0, hm1⟩ := store_cell64 (m := m) (BitVec.ofNat 64 nvNew)
    (by framecalc using hflat : (cell64 (p + 32#64) (BitVec.ofNat 64 nvOld) ⋆ _) m)
  obtain ⟨hs1, hm2⟩ := store_cell64
    (m := storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nvNew)) 0#64
    (by framecalc using hm1 : (cell64 (p + 24#64) (BitVec.ofNat 64 cs0.length) ⋆ _) _)
  let m2 := storeMem (storeMem m i64 (p + 32#64) (BitVec.ofNat 64 nvNew)) i64 (p + 24#64) 0#64
  obtain ⟨hs2, hm3⟩ := store_cell64 (m := m2) 0#64
    (by dsimp only [m2]; framecalc using hm2 : (cell64 (p + 16#64) (BitVec.ofNat 64 n0) ⋆ _) m2)
  let m3 := storeMem m2 i64 (p + 16#64) 0#64
  have hm3' : (FlintArenaAt arena ar ⋆ array64 c0 cs0 ⋆ array (t := i32) e0 es0 ⋆
      cell64 p c0 ⋆ cell64 (p + 8#64) e0 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nvNew) ⋆ R) m3 := by
    dsimp only [m3]; framecalc using hm3
  have hAbs1 := arena_absorb_array64 (by omega : 8 * cs0.length ≤ 2 ^ 64)
    (by framecalc using hm3' : (FlintArenaAt arena ar ⋆ array64 c0 cs0 ⋆ _) m3)
  have hAbs2 := arena_absorb_array32 (Nat.le_of_lt hes0BytesLt)
    (by framecalc using hAbs1 : (FlintArenaAt arena _ ⋆ array (t := i32) e0 es0 ⋆ _) m3)
  let ar' := (ar.retire (inRange c0 (8 * cs0.length))).retire (inRange e0 (4 * es0.length))
  let dP' : BitVec 64 → Prop := inRange p 40
  have hcons : ar.Conserves ar' dP dP' := by
    intro k; have hd := hD0 k
    dsimp only [ar', dP', ArenaState.retire, ArenaState.Delta]
    simp only [Nat.sub_self, inRange_zero]; grind
  refine ⟨hs0, hs1, hs2, ar', dP',
    ArenaState.Wf.retire (ArenaState.Wf.retire hwfAr),
    ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _),
    hcons, ?_⟩
  have hBufNew : (WithDom (FmpzMpolyBufAt p nvNew 0 [] []) dP' ⋆ (FlintArenaAt arena ar' ⋆ R)) m3 :=
    fmpzMpolyBufAt_withDom_pack (p := p) (cPtr := c0) (ePtr := e0) (nv := nvNew) (n := 0)
      (cs := []) (es := []) (D := dP') (Nat.le_refl 0) (by decide) hnvNewLt (by simp)
      (fun k => by simp [dP', inRange_zero])
      (by rw [array64_nil, array_nil]; framecalc using hAbs2)
  have hSl : (WithDom (FmpzMpolySlotCapNv p nvNew 0) dP' ⋆ (FlintArenaAt arena ar' ⋆ R)) m3 :=
    sep_mono (P' := WithDom (FmpzMpolySlotCapNv p nvNew 0) dP')
      (fun _ hw => ⟨⟨0, [], [], rfl, hw.1⟩, hw.2⟩) hBufNew
  dsimp only [m3, m2] at hSl; framecalc using hSl

/-! ## 2. `fmpz_mpoly_q_is_zero` (`32`), `q_zero` (`33`), `q_one` (`34`), `q_set` (`35`),
  `q_alloc_temp` (`37`) -/

/-- `fmpz_mpoly_q_is_zero(x) -> 1` iff `X.num.terms = []`. -/
theorem fmpz_mpoly_q_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpzMpolyQIsZeroSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_is_zero.body xs m Q X := by
  rintro ⟨xPtr, ⟨⟩⟩ m Q X ⟨st, Xq, R, hwfSt, hm, hQ⟩
  have ⟨_, hnvLt⟩ := fmpzMpolyQAt_nvars_lt hm
  rcases sep_iff.mp hm with ⟨mX, mR, hu, hd, ⟨_, hND⟩, hR⟩
  have hN : (FmpzMpolyAt st xPtr Xq.num ⋆ (FmpzMpolyAt st (xPtr + 40#64) Xq.den ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mX, mR, hu, hd, hND, hR⟩; framecalc using h0
  obtain ⟨_, _, hCapN⟩ := fmpzMpolyAt_to_cap_withDom hnvLt hN
  obtain ⟨_, _, _, _, _, _, _, _, hlen, hal, hlt, _, _, _, _, hfl⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapN)
  have hldLen : loadVal m i64 (xPtr + 16#64) = some (BitVec.ofNat 64 Xq.num.terms.length) :=
    loadVal_cell64 (by framecalc using hfl)
  have hlenNat : (BitVec.ofNat 64 Xq.num.terms.length).toNat = Xq.num.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_mpoly_q_is_zero, fmpz_mpoly_q_is_zero_body]
  fjoin_vars (inv := fun r mr => mr = m ∧ r = if Xq.num.terms = [] then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; exact hQ
  · wp_unfold; refine ⟨BitVec.ofNat 64 Xq.num.terms.length, hldLen, ?_⟩
    fbranch h0 hnz
    · have hnil : Xq.num.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat h0; rw [hlenNat] at this; exact this)
      exact hJ 1#64 m ⟨rfl, by simp [hnil]⟩
    · have hne : Xq.num.terms ≠ [] := fun h => hnz (by rw [h]; rfl)
      exact hJ 0#64 m ⟨rfl, by simp [hne]⟩

/-- `fmpz_mpoly_q_zero(arena, x) -> {0, 1}`: sets `x = 0 / 1` (preserving `x->num.nvars`). -/
theorem fmpz_mpoly_q_zero_wp (Γ : Env)
    (hOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec) :
    ∀ xs m Q X, fmpzMpolyQZeroSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_zero.body xs m Q X := by
  rintro ⟨arena, xPtr, ⟨⟩⟩ m Q X ⟨st, ar, nv, dX, R, hwfSt, hwfAr, hm, hQ⟩
  obtain ⟨dN, dD, hdEq, hmSp⟩ := withDom_sep_split (by
    unfold FmpzMpolyQSlotNv at hm; framecalc using hm :
    (WithDom (FmpzMpolySlotNv xPtr nv ⋆ FmpzMpolySlot (xPtr + 40#64)) dX ⋆
      (FlintArenaAt arena ar ⋆ R)) m)
  obtain ⟨nN, csN, esN, hmNBuf⟩ : ∃ nN csN esN,
      (WithDom (FmpzMpolyBufAt xPtr nv nN csN esN) dN ⋆
       (WithDom (FmpzMpolySlot (xPtr + 40#64)) dD ⋆ FlintArenaAt arena ar ⋆ R)) m := by
    rcases sep_iff.mp (by framecalc using hmSp :
        (WithDom (FmpzMpolySlotNv xPtr nv) dN ⋆
         (WithDom (FmpzMpolySlot (xPtr + 40#64)) dD ⋆ FlintArenaAt arena ar ⋆ R)) m)
      with ⟨m1, m2, hu, hd, ⟨⟨_, nN, csN, esN, _, hb⟩, hdN⟩, h2⟩
    exact ⟨nN, csN, esN, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hb, hdN⟩, h2⟩⟩
  obtain ⟨cN, eN, _, hcsNLt, hnvLt, hesNLen, _, hDN, hflN⟩ := fmpzMpolyBufAt_withDom_unpack hmNBuf
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  obtain ⟨hstNum0, hm1⟩ := store_cell64 (m := m) 0#64
    (by framecalc using hflN : (cell64 (xPtr + 16#64) (BitVec.ofNat 64 nN) ⋆ _) m)
  let m1 := storeMem m i64 (xPtr + 16#64) 0#64
  have hNumZero : (WithDom (FmpzMpolyAtCap st xPtr (mpolyZero nv) csN.length) dN ⋆
      (WithDom (FmpzMpolySlot (xPtr + 40#64)) dD ⋆ FlintArenaAt arena ar ⋆ R)) m1 :=
    fmpzMpolyAtCap_withDom_pack (p := xPtr) (cPtr := cN) (ePtr := eN) (hs := []) (cTail := csN)
      (eTail := esN) ⟨(fun _ h => by cases h), trivial⟩ (fun _ h => by cases h) hnvLt rfl (by simp)
      hcsNLt (by rw [hesNLen]; rfl) trivial (by intro k; rw [hDN k, hesNLen]; rfl)
      (by simp only [mpolyZero, List.length_nil, List.nil_append, mpolyEncodeExps_nil];
          dsimp only [m1]; framecalc using hm1)
  have hldNvN : loadVal m1 i64 (xPtr + 32#64) = some (BitVec.ofNat 64 nv) :=
    loadVal_cell64 (by dsimp only [m1]; framecalc using hm1)
  obtain ⟨alD, hmDCap⟩ := fmpzMpolySlot_withDom_to_cap (by framecalc using hNumZero :
    (WithDom (FmpzMpolySlot (xPtr + 40#64)) dD ⋆ _) m1)
  obtain ⟨nvD, hmDNv⟩ := fmpzMpolySlotCap_withDom_to_nv (by framecalc using hmDCap :
    (WithDom (FmpzMpolySlotCap (xPtr + 40#64) alD) dD ⋆ _) m1)
  obtain ⟨hnvDLt, hldNvD, hSameD, hDiffD⟩ := fmpzMpolySlotCapNv_align_nvars (p := xPtr + 40#64)
    hwfAr hnvLt (by framecalc using hmDNv :
      (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv (xPtr + 40#64) nvD alD) dD ⋆ _) m1)
  have hnvDNat : (BitVec.ofNat 64 nvD).toNat = nvD := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvDLt]
  dsimp only [Func.wp, fmpz_mpoly_q_zero, fmpz_mpoly_q_zero_body]
  wp_unfold; refine ⟨hstNum0, ?_⟩
  refine wp_join0 (fun m2 =>
      ∃ (ar2 : ArenaState) (alD2 : Nat) (dD2 : BitVec 64 → Prop),
        ar2.Wf ∧ ar.Extends ar2 ∧ ar.Conserves ar2 dD dD2 ∧
        (FlintArenaAt arena ar2 ⋆
         WithDom (FmpzMpolySlotCapNv (xPtr + 40#64) nv alD2) dD2 ⋆
         WithDom (FmpzMpolyAtCap st xPtr (mpolyZero nv) csN.length) dN ⋆ R) m2)
    (fun _ m2 ⟨ar2, alD2, dD2, hwf2, hExt02, hCons02, hm2⟩ => ?_) (fun J0 hJ0 => ?_)
  · simp only [Blocks.get]; wp_unfold
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val, lift2]
    refine ⟨st, ar2, nv, alD2, dD2, _, hwfSt, hwf2, by framecalc using hm2, ?_⟩
    dsimp only; intro rc ar3 alD3 dD3 m3 hrc hwf3 hExt23 hCons23 _
    have hExt03 := ArenaState.Extends.trans hExt02 hExt23
    have hConsD := arena_conserves_trans_dom hExt02 hExt23 hwf3 hCons02 hCons23
    have hConsX : ar.Conserves ar3 dX (fun k => dN k ∨ dD3 k) :=
      arena_conserves_dom_iff (fun k => (hdEq k).symm) (fun _ => Iff.rfl)
        (arena_conserves_pair_right hConsD)
    refine ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩
    · subst h1
      have hN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
        (by framecalc using hm3 : (WithDom (FmpzMpolyAtCap st xPtr (mpolyZero nv) csN.length) dN ⋆
              _) m3)
      have hD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
        (by framecalc using hN1 : (WithDom (FmpzMpolyAtCap st (xPtr + 40#64)
              (mpolyOne nv) alD3) dD3 ⋆ _) m3)
      have hM := withDom_sep_merge (by framecalc using hD1 :
        (WithDom (FmpzMpolyAt st xPtr (mpolyZero nv)) dN ⋆
         WithDom (FmpzMpolyAt st (xPtr + 40#64) (mpolyOne nv)) dD3 ⋆ _) m3)
      have hQAt := withDom_mono_pred (P' := FmpzMpolyQAt st xPtr ⟨mpolyZero nv, mpolyOne nv⟩)
        (fun _ h => ⟨mpolyQIsCanonical_zero nv, h⟩) hM
      exact (hQ 1#64 ar3 (fun k => dN k ∨ dD3 k) m3 (Or.inr rfl) hwf3 hExt03 hConsX).1 rfl
        (by framecalc using hQAt)
    · subst h0
      have hN1 :=
        withDom_mono_pred (fun _ ha =>
              fmpzMpolySlotCap_to_slot
                (fmpzMpolySlotCapNv_to_slotCap (fmpzMpolyAtCap_to_slotCapNv ha)))
        (by framecalc using hm3 : (WithDom (FmpzMpolyAtCap st xPtr (mpolyZero nv) csN.length) dN ⋆
              _) m3)
      have hD1 :=
        withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hs))
        (by framecalc using hN1 : (WithDom (FmpzMpolySlotCapNv (xPtr + 40#64) nv alD3) dD3 ⋆ _) m3)
      have hM := withDom_sep_merge (by framecalc using hD1 :
        (WithDom (FmpzMpolySlot xPtr) dN ⋆ WithDom (FmpzMpolySlot (xPtr + 40#64)) dD3 ⋆ _) m3)
      exact (hQ 0#64 ar3 (fun k => dN k ∨ dD3 k) m3 (Or.inl rfl) hwf3 hExt03 hConsX).2 rfl
        (by unfold FmpzMpolyQSlot; framecalc using hM)
  · have hp72 : xPtr + 40#64 + 32#64 = xPtr + 72#64 := by rw [BitVec.add_assoc]; rfl
    have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
    have hp56 : xPtr + 40#64 + 16#64 = xPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [hp72] at hldNvD
    dsimp only [Arg.val, lift2]
    refine ⟨BitVec.ofNat 64 nvD, hldNvD, BitVec.ofNat 64 nv, hldNvN, ?_⟩
    fbranch hne heq
    · have hneNat : nvD ≠ nv := fun h => hne (by rw [h])
      have hldNvN2 : loadVal m1 i64 (xPtr + 32#64) = some (BitVec.ofNat 64 nv) := hldNvN
      obtain ⟨hs0, hs1, hs2, ar2, dD2, hwf2, hExt2, hCons2, hm2⟩ := hDiffD hneNat
      rw [hp72] at hs0 hs1 hs2 hm2; rw [hp64] at hs1 hs2 hm2; rw [hp56] at hs2 hm2
      dsimp only [m1] at hldNvN2 hs0 hs1 hs2 hm2
      exact ⟨BitVec.ofNat 64 nv, hldNvN2, hs0, hs1, hs2, by
        wp_unfold; exact hJ0 _ ⟨ar2, 0, dD2, hwf2, hExt2, hCons2, by framecalc using hm2⟩⟩
    · have heqNat : nvD = nv := by
        have := congrArg BitVec.toNat heq; rw [hnvDNat, hnvNat] at this; exact this
      have hS := hSameD heqNat; dsimp only [m1] at hS
      exact hJ0 _ ⟨ar, alD, dD, hwfAr, ArenaState.Extends.refl ar,
        ArenaState.Conserves.refl ar dD, by framecalc using hS⟩

/-- `fmpz_mpoly_q_one(arena, x) -> {0, 1}`: sets `x = 1 / 1` (preserving `x->num.nvars`). -/
theorem fmpz_mpoly_q_one_wp (Γ : Env)
    (hOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec) :
    ∀ xs m Q X, fmpzMpolyQOneSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_one.body xs m Q X := by
  rintro ⟨arena, xPtr, ⟨⟩⟩ m Q X ⟨st, ar, nv, dX, R, hwfSt, hwfAr, hm, hQ⟩
  obtain ⟨dN, dD, hdEq, hmSp⟩ := withDom_sep_split (by
    unfold FmpzMpolyQSlotNv at hm; framecalc using hm :
    (WithDom (FmpzMpolySlotNv xPtr nv ⋆ FmpzMpolySlot (xPtr + 40#64)) dX ⋆
      (FlintArenaAt arena ar ⋆ R)) m)
  obtain ⟨nN, csN, esN, hmNBuf⟩ : ∃ nN csN esN,
      (WithDom (FmpzMpolyBufAt xPtr nv nN csN esN) dN ⋆
       (WithDom (FmpzMpolySlot (xPtr + 40#64)) dD ⋆ FlintArenaAt arena ar ⋆ R)) m := by
    rcases sep_iff.mp (by framecalc using hmSp :
        (WithDom (FmpzMpolySlotNv xPtr nv) dN ⋆
         (WithDom (FmpzMpolySlot (xPtr + 40#64)) dD ⋆ FlintArenaAt arena ar ⋆ R)) m)
      with ⟨m1, m2, hu, hd, ⟨⟨_, nN, csN, esN, _, hb⟩, hdN⟩, h2⟩
    exact ⟨nN, csN, esN, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hb, hdN⟩, h2⟩⟩
  obtain ⟨_, _, _, _, hnvLt, _, _, _, hflN⟩ := fmpzMpolyBufAt_withDom_unpack hmNBuf
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hldNvN : loadVal m i64 (xPtr + 32#64) = some (BitVec.ofNat 64 nv) :=
    loadVal_cell64 (by framecalc using hflN)
  have hmNSl : (WithDom (FmpzMpolySlotCapNv xPtr nv csN.length) dN ⋆
      (WithDom (FmpzMpolySlot (xPtr + 40#64)) dD ⋆ FlintArenaAt arena ar ⋆ R)) m :=
    sep_mono (P' := WithDom (FmpzMpolySlotCapNv xPtr nv csN.length) dN)
      (fun _ hw => ⟨⟨nN, csN, esN, rfl, hw.1⟩, hw.2⟩) hmNBuf
  obtain ⟨alD, hmDCap⟩ := fmpzMpolySlot_withDom_to_cap (by framecalc using hmNSl :
    (WithDom (FmpzMpolySlot (xPtr + 40#64)) dD ⋆ _) m)
  obtain ⟨nvD, hmDNv⟩ := fmpzMpolySlotCap_withDom_to_nv (by framecalc using hmDCap :
    (WithDom (FmpzMpolySlotCap (xPtr + 40#64) alD) dD ⋆ _) m)
  obtain ⟨hnvDLt, hldNvD, hSameD, hDiffD⟩ := fmpzMpolySlotCapNv_align_nvars (p := xPtr + 40#64)
    hwfAr hnvLt (by framecalc using hmDNv :
      (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv (xPtr + 40#64) nvD alD) dD ⋆ _) m)
  have hnvDNat : (BitVec.ofNat 64 nvD).toNat = nvD := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvDLt]
  dsimp only [Func.wp, fmpz_mpoly_q_one, fmpz_mpoly_q_one_body]
  refine wp_join0 (fun m1 =>
      ∃ (ar1 : ArenaState) (alD1 : Nat) (dD1 : BitVec 64 → Prop),
        ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dD dD1 ∧
        (FlintArenaAt arena ar1 ⋆
         WithDom (FmpzMpolySlotCapNv (xPtr + 40#64) nv alD1) dD1 ⋆
         WithDom (FmpzMpolySlotCapNv xPtr nv csN.length) dN ⋆ R) m1)
    (fun _ m1 ⟨ar1, alD1, dD1, hwf1, hExt01, hCons01, hm1⟩ => ?_) (fun J0 hJ0 => ?_)
  · simp only [Blocks.get]
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar1, nv, csN.length, dN, _, hwfSt, hwf1, by framecalc using hm1, ?_⟩
    dsimp only; intro rcN ar2 alN2 dN2 m2 _ hwf2 hExt12 hCons12 _
    have hExt02 := ArenaState.Extends.trans hExt01 hExt12
    have hConsX2 : ar.Conserves ar2 dX (fun k => dN2 k ∨ dD1 k) :=
      arena_conserves_dom_iff (fun k => (hdEq k).symm) (fun _ => Iff.rfl)
        (arena_conserves_trans_dom hExt01 hExt12 hwf2
          (arena_conserves_pair_right hCons01) (arena_conserves_pair_left hCons12))
    refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar2, nv, alD1, dD1, _, hwfSt, hwf2, by framecalc using hm2, ?_⟩
      dsimp only; intro rcD ar3 alD3 dD3 m3 _ hwf3 hExt23 hCons23 _
      have hExt03 := ArenaState.Extends.trans hExt02 hExt23
      have hConsX3 : ar.Conserves ar3 dX (fun k => dN2 k ∨ dD3 k) :=
        arena_conserves_trans_dom hExt02 hExt23 hwf3 hConsX2 (arena_conserves_pair_right hCons23)
      refine ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩
      · subst h1
        have hN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm3 : (WithDom (FmpzMpolyAtCap st xPtr (mpolyOne nv) alN2) dN2 ⋆
                _) m3)
        have hD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hN1 : (WithDom (FmpzMpolyAtCap st (xPtr + 40#64)
                (mpolyOne nv) alD3) dD3 ⋆ _) m3)
        have hM := withDom_sep_merge (by framecalc using hD1 :
          (WithDom (FmpzMpolyAt st xPtr (mpolyOne nv)) dN2 ⋆
           WithDom (FmpzMpolyAt st (xPtr + 40#64) (mpolyOne nv)) dD3 ⋆ _) m3)
        have hQAt := withDom_mono_pred (P' := FmpzMpolyQAt st xPtr ⟨mpolyOne nv, mpolyOne nv⟩)
          (fun _ h => ⟨mpolyQIsCanonical_one nv, h⟩) hM
        exact (hQ 1#64 ar3 (fun k => dN2 k ∨ dD3 k) m3 (Or.inr rfl) hwf3 hExt03 hConsX3).1 rfl
          (by framecalc using hQAt)
      · subst h0
        have hN1 :=
          withDom_mono_pred (fun _ ha =>
                fmpzMpolySlotCap_to_slot
                  (fmpzMpolySlotCapNv_to_slotCap (fmpzMpolyAtCap_to_slotCapNv ha)))
          (by framecalc using hm3 : (WithDom (FmpzMpolyAtCap st xPtr (mpolyOne nv) alN2) dN2 ⋆
                _) m3)
        have hD1 :=
          withDom_mono_pred (fun _ hs =>
                fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hs))
          (by framecalc using hN1 : (WithDom (FmpzMpolySlotCapNv (xPtr + 40#64) nv alD3) dD3 ⋆
                _) m3)
        have hM := withDom_sep_merge (by framecalc using hD1 :
          (WithDom (FmpzMpolySlot xPtr) dN2 ⋆ WithDom (FmpzMpolySlot (xPtr + 40#64)) dD3 ⋆ _) m3)
        exact (hQ 0#64 ar3 (fun k => dN2 k ∨ dD3 k) m3 (Or.inl rfl) hwf3 hExt03 hConsX3).2 rfl
          (by unfold FmpzMpolyQSlot; framecalc using hM)
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      have hN1 :=
        withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hs))
        (by framecalc using hm2 : (WithDom (FmpzMpolySlotCapNv xPtr nv alN2) dN2 ⋆ _) m2)
      have hD1 :=
        withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hs))
        (by framecalc using hN1 : (WithDom (FmpzMpolySlotCapNv (xPtr + 40#64) nv alD1) dD1 ⋆ _) m2)
      have hM := withDom_sep_merge (by framecalc using hD1 :
        (WithDom (FmpzMpolySlot xPtr) dN2 ⋆ WithDom (FmpzMpolySlot (xPtr + 40#64)) dD1 ⋆ _) m2)
      exact (hQ 0#64 ar2 (fun k => dN2 k ∨ dD1 k) m2 (Or.inl rfl) hwf2 hExt02 hConsX2).2 rfl
        (by unfold FmpzMpolyQSlot; framecalc using hM)
  · have hp72 : xPtr + 40#64 + 32#64 = xPtr + 72#64 := by rw [BitVec.add_assoc]; rfl
    have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
    have hp56 : xPtr + 40#64 + 16#64 = xPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [hp72] at hldNvD
    wp_unfold
    refine ⟨BitVec.ofNat 64 nvD, hldNvD, BitVec.ofNat 64 nv, hldNvN, ?_⟩
    fbranch hne heq
    · have hneNat : nvD ≠ nv := fun h => hne (by rw [h])
      obtain ⟨hs0, hs1, hs2, ar1, dD1, hwf1, hExt1, hCons1, hm1⟩ := hDiffD hneNat
      rw [hp72] at hs0 hs1 hs2 hm1; rw [hp64] at hs1 hs2 hm1; rw [hp56] at hs2 hm1
      exact ⟨BitVec.ofNat 64 nv, hldNvN, hs0, hs1, hs2,
        hJ0 _ ⟨ar1, 0, dD1, hwf1, hExt1, hCons1, by framecalc using hm1⟩⟩
    · have heqNat : nvD = nv := by
        have := congrArg BitVec.toNat heq; rw [hnvDNat, hnvNat] at this; exact this
      have hS := hSameD heqNat
      exact hJ0 m ⟨ar, alD, dD, hwfAr, ArenaState.Extends.refl ar,
        ArenaState.Conserves.refl ar dD, by framecalc using hS⟩

/-- `fmpz_mpoly_q_set(arena, res, a) -> {0, 1}`: aliasing-safe copy `res = A`. -/
theorem fmpz_mpoly_q_set_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec) :
    ∀ xs m Q X, fmpzMpolyQSetSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_set.body xs m Q X := by
  rintro ⟨arena, resPtr, aPtr, ⟨⟩⟩ m Q X ⟨st, ar, A, dRes, dA, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_q_set, fmpz_mpoly_q_set_body]
  wp_unfold
  fbranch hEq hNe
  · subst hEq
    unfold FmpzMpolyQUnaryPre at hm; simp only [↓reduceIte] at hm
    have hPost : (FlintArenaAt arena ar ⋆ FmpzMpolyQUnaryPost st resPtr resPtr A A dRes dA ⋆ R) m :=
      by
      unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest; simp only [↓reduceIte]; framecalc using hm
    exact (hQ 1#64 ar dRes m (Or.inr rfl) hwfAr (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dRes)).1 rfl hPost
  · unfold FmpzMpolyQUnaryPre at hm; simp only [hNe, ↓reduceIte] at hm
    obtain ⟨dRN, dRD, hdREq, hmRSp⟩ := withDom_sep_split (by
      unfold FmpzMpolyQSlot at hm; framecalc using hm :
      (WithDom (FmpzMpolySlot resPtr ⋆ FmpzMpolySlot (resPtr + 40#64)) dRes ⋆
       (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyQAt st aPtr A) dA ⋆ R)) m)
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hmRSp : (WithDom (FmpzMpolyQAt st aPtr A) dA ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt
        (by framecalc using hmRSp : (WithDom (FmpzMpolyQAt st aPtr A) dA ⋆ _) m)
    obtain ⟨dAN, dAD, hdAEq, hmASp⟩ := withDom_sep_split (by
      have h0 :=
        withDom_mono_pred (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den)
        (fun _ ha => ha.2) (by framecalc using hmRSp : (WithDom (FmpzMpolyQAt st aPtr A) dA ⋆ _) m)
      exact h0)
    obtain ⟨alRN, hmRN1⟩ :=
      fmpzMpolySlot_withDom_to_cap (by framecalc using hmASp : (WithDom (FmpzMpolySlot resPtr) dRN ⋆
            _) m)
    obtain ⟨nvRN, hmRN2⟩ :=
      fmpzMpolySlotCap_withDom_to_nv
        (by framecalc using hmRN1 : (WithDom (FmpzMpolySlotCap resPtr alRN) dRN ⋆ _) m)
    obtain ⟨alRD, hmRD1⟩ :=
      fmpzMpolySlot_withDom_to_cap
        (by framecalc using hmRN2 : (WithDom (FmpzMpolySlot (resPtr + 40#64)) dRD ⋆ _) m)
    obtain ⟨nvRD, hmRD2⟩ :=
      fmpzMpolySlotCap_withDom_to_nv
        (by framecalc using hmRD1 : (WithDom (FmpzMpolySlotCap (resPtr + 40#64) alRD) dRD ⋆ _) m)
    obtain ⟨alAN, hmAN1⟩ :=
      fmpzMpolyAt_withDom_to_cap hnvA
        (by framecalc using hmRD2 : (WithDom (FmpzMpolyAt st aPtr A.num) dAN ⋆ _) m)
    obtain ⟨alAD, hmAD1⟩ :=
      fmpzMpolyAt_withDom_to_cap (by rw [← hcanA.1]; exact hnvA)
        (by framecalc using hmAN1 : (WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dAD ⋆ _) m)
    have hSetNPre := fmpzMpolyUnaryCapPre_disj_pub hNe
      (by framecalc using hmAD1 :
        (WithDom (FmpzMpolySlotCapNv resPtr nvRN alRN) dRN ⋆
         WithDom (FmpzMpolyAtCap st aPtr A.num alAN) dAN ⋆ _) m)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, A.num, nvRN, alRN, alAN, dRN, dAN, _, hwfSt, hwfAr,
      by framecalc using hSetNPre, ?_⟩
    dsimp only; intro rc1 ar1 alRN1 dRN1 m1 _ hwf1 hExt01 hCons01 _
    have hConsR1 : ar.Conserves ar1 dRes (fun k => dRN1 k ∨ dRD k) :=
      arena_conserves_dom_iff (fun k => (hdREq k).symm) (fun _ => Iff.rfl)
        (arena_conserves_pair_left hCons01)
    refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm1
      simp only [hNe, ↓reduceIte] at hm1
      have hNe40 : resPtr + 40 ≠ aPtr + 40 := fun h => hNe (by
        have := congrArg (· - 40) h; simpa using this)
      have hSetDPre := fmpzMpolyUnaryCapPre_disj_pub hNe40
        (by framecalc using hm1 :
          (WithDom (FmpzMpolySlotCapNv (resPtr + 40#64) nvRD alRD) dRD ⋆
           WithDom (FmpzMpolyAtCap st (aPtr + 40#64) A.den alAD) dAD ⋆ _) m1)
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨st, ar1, A.den, nvRD, alRD, alAD, dRD, dAD, _, hwfSt, hwf1,
        by framecalc using hSetDPre, ?_⟩
      dsimp only; intro rc2 ar2 alRD2 dRD2 m2 _ hwf2 hExt12 hCons12 _
      have hExt02 := ArenaState.Extends.trans hExt01 hExt12
      have hConsR2 : ar.Conserves ar2 dRes (fun k => dRN1 k ∨ dRD2 k) :=
        arena_conserves_trans_dom hExt01 hExt12 hwf2 hConsR1 (arena_conserves_pair_right hCons12)
      refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
      · subst h1
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm2
        simp only [hNe40, ↓reduceIte] at hm2
        have hRN := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm2 : (WithDom (FmpzMpolyAtCap st resPtr A.num alRN1) dRN1 ⋆ _) m2)
        have hRD := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hRN : (WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.den alRD2) dRD2 ⋆
                _) m2)
        have hAN := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hRD : (WithDom (FmpzMpolyAtCap st aPtr A.num alAN) dAN ⋆ _) m2)
        have hAD := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hAN : (WithDom (FmpzMpolyAtCap st (aPtr + 40#64) A.den alAD) dAD ⋆
                _) m2)
        have hRM := withDom_sep_merge (by framecalc using hAD :
          (WithDom (FmpzMpolyAt st resPtr A.num) dRN1 ⋆
            WithDom (FmpzMpolyAt st (resPtr + 40#64) A.den) dRD2 ⋆ _) m2)
        have hAM := withDom_sep_merge (by framecalc using hRM :
          (WithDom (FmpzMpolyAt st aPtr A.num) dAN ⋆
            WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dAD ⋆ _) m2)
        have hRQ := withDom_mono_pred (P' := FmpzMpolyQAt st resPtr A) (fun _ h => ⟨hcanA, h⟩)
          (by framecalc using hAM :
            (WithDom (FmpzMpolyAt st resPtr A.num ⋆
              FmpzMpolyAt st (resPtr + 40#64) A.den) _ ⋆ _) m2)
        have hAQ : (WithDom (FmpzMpolyQAt st aPtr A) dA ⋆ _) m2 :=
          sep_mono (P' := WithDom (FmpzMpolyQAt st aPtr A) dA)
            (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdAEq k).symm⟩)
            (by framecalc using hRQ :
              (WithDom (FmpzMpolyAt st aPtr A.num ⋆
                FmpzMpolyAt st (aPtr + 40#64) A.den) _ ⋆ _) m2)
        have hPost : (FlintArenaAt arena ar2 ⋆ FmpzMpolyQUnaryPost st resPtr aPtr A A (fun k =>
          dRN1 k ∨ dRD2 k) dA ⋆ R) m2 := by
          unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest; simp only [hNe, ↓reduceIte];
          framecalc using hAQ
        exact (hQ 1#64 ar2 (fun k =>
              dRN1 k ∨ dRD2 k) m2 (Or.inr rfl) hwf2 hExt02 hConsR2).1 rfl hPost
      · subst h0
        unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm2
        simp only [hNe40, ↓reduceIte] at hm2
        have hRN :=
          withDom_mono_pred (fun _ ha =>
                fmpzMpolySlotCap_to_slot
                  (fmpzMpolySlotCapNv_to_slotCap (fmpzMpolyAtCap_to_slotCapNv ha)))
          (by framecalc using hm2 : (WithDom (FmpzMpolyAtCap st resPtr A.num alRN1) dRN1 ⋆ _) m2)
        have hRD := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
          (by framecalc using hRN : (WithDom (FmpzMpolySlotCap (resPtr + 40#64) alRD2) dRD2 ⋆ _) m2)
        have hAN := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hRD : (WithDom (FmpzMpolyAtCap st aPtr A.num alAN) dAN ⋆ _) m2)
        have hAD := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hAN : (WithDom (FmpzMpolyAtCap st (aPtr + 40#64) A.den alAD) dAD ⋆
                _) m2)
        have hRM := withDom_sep_merge (by framecalc using hAD :
          (WithDom (FmpzMpolySlot resPtr) dRN1 ⋆ WithDom (FmpzMpolySlot (resPtr + 40#64)) dRD2 ⋆
            _) m2)
        have hAM := withDom_sep_merge (by framecalc using hRM :
          (WithDom (FmpzMpolyAt st aPtr A.num) dAN ⋆
            WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dAD ⋆ _) m2)
        have hAQ : (WithDom (FmpzMpolyQAt st aPtr A) dA ⋆ _) m2 :=
          sep_mono (P' := WithDom (FmpzMpolyQAt st aPtr A) dA)
            (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdAEq k).symm⟩)
            (by framecalc using hAM :
              (WithDom (FmpzMpolyAt st aPtr A.num ⋆
                FmpzMpolyAt st (aPtr + 40#64) A.den) _ ⋆ _) m2)
        have hFail : (FlintArenaAt arena ar2 ⋆ FmpzMpolyQUnaryFail st resPtr aPtr A (fun k =>
          dRN1 k ∨ dRD2 k) dA ⋆ R) m2 := by
          unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest FmpzMpolyQSlot;
          simp only [hNe, ↓reduceIte]; framecalc using hAQ
        exact (hQ 0#64 ar2 (fun k =>
              dRN1 k ∨ dRD2 k) m2 (Or.inl rfl) hwf2 hExt02 hConsR2).2 rfl hFail
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm1
      simp only [hNe, ↓reduceIte] at hm1
      have hRN := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
        (by framecalc using hm1 : (WithDom (FmpzMpolySlotCap resPtr alRN1) dRN1 ⋆ _) m1)
      have hRD :=
        withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hs))
        (by framecalc using hRN : (WithDom (FmpzMpolySlotCapNv (resPtr + 40#64) nvRD alRD) dRD ⋆
              _) m1)
      have hAN := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
        (by framecalc using hRD : (WithDom (FmpzMpolyAtCap st aPtr A.num alAN) dAN ⋆ _) m1)
      have hAD := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
        (by framecalc using hAN : (WithDom (FmpzMpolyAtCap st (aPtr + 40#64) A.den alAD) dAD ⋆
              _) m1)
      have hRM := withDom_sep_merge (by framecalc using hAD :
        (WithDom (FmpzMpolySlot resPtr) dRN1 ⋆ WithDom (FmpzMpolySlot (resPtr + 40#64)) dRD ⋆ _) m1)
      have hAM := withDom_sep_merge (by framecalc using hRM :
        (WithDom (FmpzMpolyAt st aPtr A.num) dAN ⋆
          WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dAD ⋆ _) m1)
      have hAQ : (WithDom (FmpzMpolyQAt st aPtr A) dA ⋆ _) m1 :=
        sep_mono (P' := WithDom (FmpzMpolyQAt st aPtr A) dA)
          (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdAEq k).symm⟩)
          (by framecalc using hAM :
            (WithDom (FmpzMpolyAt st aPtr A.num ⋆
              FmpzMpolyAt st (aPtr + 40#64) A.den) _ ⋆ _) m1)
      have hFail : (FlintArenaAt arena ar1 ⋆ FmpzMpolyQUnaryFail st resPtr aPtr A (fun k =>
        dRN1 k ∨ dRD k) dA ⋆ R) m1 := by
        unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest FmpzMpolyQSlot; simp only [hNe, ↓reduceIte];
        framecalc using hAQ
      exact (hQ 0#64 ar1 (fun k => dRN1 k ∨ dRD k) m1 (Or.inl rfl) hwf1 hExt01 hConsR1).2 rfl hFail

/-- `fmpz_mpoly_q_alloc_temp(arena, nvars) -> ptr`: allocates fresh empty `fmpz_mpoly_q_t`. -/
theorem fmpz_mpoly_q_alloc_temp_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs m Q X, fmpzMpolyQAllocTempSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_alloc_temp.body xs m Q X := by
  rintro ⟨arena, nvars, ⟨⟩⟩ m Q X ⟨ar, R, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_q_alloc_temp, fmpz_mpoly_q_alloc_temp_body]
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, R, hwfAr, hm, ?_⟩
  dsimp only; intro q m1 hAlloc1
  fbranch hq0 hqNz
  · rcases hAlloc1 with ⟨_, hm1⟩ | ⟨_, hne, _⟩
    · exact (hQ 0#64 ar (fun _ => False) m1 hwfAr (ArenaState.Extends.refl ar)).1 rfl rfl hm1
    · exact absurd hq0 hne
  · rcases hAlloc1 with ⟨h0, _⟩ | ⟨hqEq, _, _, hwf1, hExt01, hm1⟩
    · exact absurd h0 hqNz
    have hal80 :
      ((if BitVec.toNat (80 : BitVec 64) = 0 then 8 else BitVec.toNat (80 :
        BitVec 64)) + 7) / 8 * 8 = 80 := by decide
    rw [hal80] at hwf1 hExt01 hm1
    wp_unfold
    have hsp80 : region q 80 = region q 40 ⋆ region (q + 40#64) 40 := by
      simpa using region_split (a := q) (n1 := 40) (n2 := 40) (by decide)
    rw [hsp80] at hm1
    obtain ⟨a0, a1, a2, a3, a4,
          hmN⟩ := region_to_fmpzMpolyHdr_sep (by framecalc using hm1 : (region q 40 ⋆ _) m1)
    obtain ⟨b0, b1, b2, b3, b4,
          hmD⟩ := region_to_fmpzMpolyHdr_sep (by framecalc using hmN : (region (q + 40#64) 40 ⋆
            _) m1)
    obtain ⟨hs0, hm2⟩ := store_cell64 (m := m1) 0#64 (by framecalc using hmD : (cell64 q a0 ⋆ _) m1)
    obtain ⟨hs1, hm3⟩ :=
      store_cell64 (m :=
            storeMem m1 i64 q 0#64) 0#64 (by framecalc using hm2 : (cell64 (q + 8#64) a1 ⋆ _) _)
    obtain ⟨hs2, hm4⟩ :=
      store_cell64 (m := storeMem (storeMem m1 i64 q 0#64) i64 (q + 8#64) 0#64) 0#64
      (by framecalc using hm3 : (cell64 (q + 16#64) a2 ⋆ _) _)
    obtain ⟨hs3, hm5⟩ := store_cell64
      (m := storeMem (storeMem (storeMem m1 i64 q 0#64) i64 (q + 8#64) 0#64) i64 (q +
        16#64) 0#64) 0#64
      (by framecalc using hm4 : (cell64 (q + 24#64) a3 ⋆ _) _)
    obtain ⟨hs4, hm6⟩ := store_cell64
      (m := storeMem (storeMem (storeMem (storeMem m1 i64 q 0#64) i64 (q + 8#64) 0#64) i64 (q +
        16#64) 0#64)
        i64 (q + 24#64) 0#64) nvars (by framecalc using hm5 : (cell64 (q + 32#64) a4 ⋆ _) _)
    obtain ⟨hs5, hm7⟩ := store_cell64
      (m := storeMem (storeMem (storeMem (storeMem (storeMem m1 i64 q 0#64) i64 (q + 8#64) 0#64)
        i64 (q + 16#64) 0#64) i64 (q + 24#64) 0#64) i64 (q + 32#64) nvars) 0#64
      (by framecalc using hm6 : (cell64 (q + 40#64) b0 ⋆ _) _)
    obtain ⟨hs6, hm8⟩ := store_cell64
      (m := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m1 i64 q 0#64) i64 (q +
        8#64) 0#64)
        i64 (q + 16#64) 0#64) i64 (q + 24#64) 0#64) i64 (q + 32#64) nvars) i64 (q +
          40#64) 0#64) 0#64
      (by framecalc using hm7 : (cell64 (q + 48#64) b1 ⋆ _) _)
    obtain ⟨hs7, hm9⟩ := store_cell64
      (m := storeMem
        (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m1 i64 q 0#64) i64 (q +
          8#64) 0#64)
        i64 (q + 16#64) 0#64) i64 (q + 24#64) 0#64) i64 (q + 32#64) nvars) i64 (q + 40#64) 0#64)
        i64 (q + 48#64) 0#64) 0#64
      (by framecalc using hm8 : (cell64 (q + 56#64) b2 ⋆ _) _)
    obtain ⟨hs8, hm10⟩ := store_cell64
      (m := storeMem
        (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m1 i64 q 0#64)
        i64 (q + 8#64) 0#64) i64 (q + 16#64) 0#64) i64 (q + 24#64) 0#64) i64 (q + 32#64) nvars)
        i64 (q + 40#64) 0#64) i64 (q + 48#64) 0#64) i64 (q + 56#64) 0#64) 0#64
      (by framecalc using hm9 : (cell64 (q + 64#64) b3 ⋆ _) _)
    obtain ⟨hs9, hm11⟩ := store_cell64
      (m := storeMem
        (storeMem
          (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m1 i64 q 0#64)
        i64 (q + 8#64) 0#64) i64 (q + 16#64) 0#64) i64 (q + 24#64) 0#64) i64 (q + 32#64) nvars)
        i64 (q + 40#64) 0#64) i64 (q + 48#64) 0#64) i64 (q + 56#64) 0#64) i64 (q +
          64#64) 0#64) nvars
      (by framecalc using hm10 : (cell64 (q + 72#64) b4 ⋆ _) _)
    have hnvOf : BitVec.ofNat 64 nvars.toNat = nvars := by apply BitVec.eq_of_toNat_eq; simp
    have hCons : ar.Conserves (ar.bump 80) (fun _ => False) (inRange q 80) := by
      intro k; rw [hqEq]; simp [ArenaState.bump, ArenaState.Delta, or_comm]
    have hBufN :=
      fmpzMpolyBufAt_withDom_pack (p := q) (cPtr := 0#64) (ePtr := 0#64) (nv := nvars.toNat)
      (n := 0) (cs := []) (es := []) (D := inRange q 40)
      (m := storeMem
        (storeMem
          (storeMem
            (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m1 i64 q 0#64)
        i64 (q + 8#64) 0#64) i64 (q + 16#64) 0#64) i64 (q + 24#64) 0#64) i64 (q + 32#64) nvars)
        i64 (q + 40#64) 0#64) i64 (q + 48#64) 0#64) i64 (q + 56#64) 0#64) i64 (q +
          64#64) 0#64) i64 (q + 72#64) nvars)
      (Nat.le_refl 0) (by decide) nvars.isLt (by simp) (fun k => by simp [inRange_zero])
      (by rw [hnvOf, array64_nil, array_nil]; framecalc using hm11)
    have hBufD :=
      fmpzMpolyBufAt_withDom_pack (p := q + 40#64) (cPtr := 0#64) (ePtr := 0#64) (nv := nvars.toNat)
      (n := 0) (cs := []) (es := []) (D := inRange (q + 40#64) 40)
      (m := storeMem
        (storeMem
          (storeMem
            (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m1 i64 q 0#64)
        i64 (q + 8#64) 0#64) i64 (q + 16#64) 0#64) i64 (q + 24#64) 0#64) i64 (q + 32#64) nvars)
        i64 (q + 40#64) 0#64) i64 (q + 48#64) 0#64) i64 (q + 56#64) 0#64) i64 (q +
          64#64) 0#64) i64 (q + 72#64) nvars)
      (Nat.le_refl 0) (by decide) nvars.isLt (by simp) (fun k => by simp [inRange_zero])
      (by rw [hnvOf, array64_nil, array_nil]; framecalc using hBufN)
    have hM := withDom_sep_merge
      (m := storeMem
        (storeMem
          (storeMem
            (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m1 i64 q 0#64)
        i64 (q + 8#64) 0#64) i64 (q + 16#64) 0#64) i64 (q + 24#64) 0#64) i64 (q + 32#64) nvars)
        i64 (q + 40#64) 0#64) i64 (q + 48#64) 0#64) i64 (q + 56#64) 0#64) i64 (q +
          64#64) 0#64) i64 (q + 72#64) nvars)
      (by framecalc using hBufD :
        (WithDom (FmpzMpolyBufAt q nvars.toNat 0 [] []) (inRange q 40) ⋆
         WithDom (FmpzMpolyBufAt (q + 40#64) nvars.toNat 0 [] []) (inRange (q + 40#64) 40) ⋆ _) _)
    have hDom80 : ∀ k, (inRange q 40 k ∨ inRange (q + 40#64) 40 k) ↔ inRange q 80 k := by
      intro k;
      simpa using (inRange_add_iff (a := q) (k := k) (n1 := 40) (n2 := 40) (by decide)).symm
    have hQEmpty := sep_mono (P' := WithDom (FmpzMpolyQEmptySlotNv q nvars.toNat) (inRange q 80))
      (fun _ hw => ⟨⟨nvars.isLt, hw.1⟩, fun k => (hw.2 k).trans (hDom80 k)⟩) hM
    exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9,
      (hQ q (ar.bump 80) (inRange q 80) _ hwf1 hExt01).2 hqNz hCons (by framecalc using hQEmpty)⟩

end

end LeanQbe.T.Examples.Flint.Proofs
