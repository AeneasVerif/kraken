/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation

/-!
# FrameCalc WP Proofs for FLINT `fmpq_poly` Core (`Flint/Proofs/FmpqPolyCore.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/FmpqPoly.lean` core functions (`1`–`12`):
* Reusable 32-byte `FmpqPoly{BufAt,RawAtCap,AtCap,SlotCap,UnaryCap*}` exact-domain & monotonicity
  helpers.
* `fmpq_poly_arena_alloc`, `fmpq_poly_fit_length`, `fmpq_poly_pow_bi`, `fmpq_poly_normalise`,
  `fmpq_poly_canonicalise`, `fmpq_poly_zero`, `fmpq_poly_one`, `fmpq_poly_is_zero`,
  `fmpq_poly_equal`, `fmpq_poly_set`, `fmpq_poly_neg`, `fmpq_poly_make_monic`.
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
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem qp_lt64_58 {n : Nat} (h : n < 2 ^ 58) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem qp_mul8_le64 {n : Nat} (h : n < 2 ^ 58) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 8)) (by decide))
private theorem qp_mul8_lt64 {n : Nat} (h : n ≤ 0x0FFFFFFF) : 8 * n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 h) (by decide)
private theorem qp_ofNat_lt64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem qp_ofNat_58 {n cap : Nat} (h1 : n ≤ cap) (h2 : cap < 2 ^ 58) :
    (BitVec.ofNat 64 n).toNat = n := qp_ofNat_lt64 (Nat.lt_of_le_of_lt h1 (qp_lt64_58 h2))
private theorem qp_bv64_add1 {x : BitVec 64} {n cap : Nat} (hx : x.toNat < n)
    (h1 : n ≤ cap) (h2 : cap < 2 ^ 58) : (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx (Nat.lt_of_le_of_lt h1 (qp_lt64_58 h2)))]
private theorem qp_bv64_sub1 {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ x.toNat from h))]
  rfl
private theorem qp_sub_dec {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem qp_align8_lt64 {n : Nat} (h : n + 7 < 2 ^ 64) : align8 n < 2 ^ 64 := by
  unfold align8; exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self (n + 7) 8) h
private theorem qp_align8_mul8 {n : Nat} (hpos : 0 < n) :
    (((if 8 * n = 0 then 8 else 8 * n) + 7) / 8) * 8 = 8 * n := by
  have hne : 8 * n ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hpos)
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.mul_add_div (by decide),
    show 7 / 8 = 0 by decide, Nat.add_zero, Nat.mul_comm]
private theorem qp_mod2_one {n : Nat} (h : n % 2 ≠ 0) : n % 2 = 1 := by
  have hlt := Nat.mod_lt n (by decide : 0 < 2)
  cases h0 : n % 2 with
  | zero => exact absurd h0 h
  | succ k => cases k with
    | zero => rfl
    | succ k' =>
      rw [h0] at hlt
      exact absurd hlt (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
private theorem qp_int_toNat_eq_of_pos {z : Int} (h : 0 < z) : (z.toNat : Int) = z := by
  cases z with
  | ofNat _ => rfl
  | negSucc n => exact absurd h (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero n)))
private theorem qp_int_toNat_pos {z : Int} (h : 0 < z) : 0 < z.toNat := by
  have h1 : (0 : Int) < (z.toNat : Int) := by rwa [qp_int_toNat_eq_of_pos h]
  exact Int.ofNat_lt.mp h1
private theorem qp_int_neg_pos {z : Int} (h : z < 0) : 0 < -z := by
  have h1 := Int.neg_lt_neg h; rwa [Int.neg_zero] at h1
private theorem qp_int_pos_of_ne_not_lt {z : Int} (hne : z ≠ 0) (hnl : ¬ z < 0) : 0 < z := by
  cases z with
  | ofNat n => exact Int.ofNat_lt.mpr (Nat.pos_of_ne_zero fun h => hne (congrArg Int.ofNat h))
  | negSucc n => exact absurd (Int.negSucc_lt_zero n) hnl
private theorem qp_nat_cast_ne_zero {n : Nat} (h : 0 < n) : (n : Int) ≠ 0 :=
  fun h0 => Nat.ne_of_gt h (Int.ofNat.inj h0)
private theorem qp_lt_of_le_ne {k i : Nat} (h1 : k < i + 1) (h2 : k ≠ i) : k < i :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem qp_le_of_sub1_le_ne {a i : Nat} (hpos : 0 < a) (h1 : a - 1 ≤ i) (hne : i ≠ a - 1) :
    a ≤ i := by
  have hlt : a - 1 + 1 ≤ i := Nat.lt_of_le_of_ne h1 (Ne.symm hne)
  rwa [Nat.sub_add_cancel hpos] at hlt
private theorem qp_sub1_le {a b : Nat} (h : a ≤ b) : a - 1 ≤ b := Nat.le_trans (Nat.sub_le a 1) h
private theorem qp_sub1_lt_of_le {a b : Nat} (h1 : 0 < a) (h2 : a ≤ b) : a - 1 < b :=
  Nat.lt_of_lt_of_le (Nat.sub_lt h1 Nat.zero_lt_one) h2

public section

/-! ## 1. Reusable `array64`, `FlintPolyCtxPtrs`, & `FmpqPoly` Exact-Domain Helpers -/

theorem qp_array64_load_idx {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    loadVal m i64 (a + i * 8#64) = some (xs[i.toNat]'hi) := by
  rw [FC.Ext.bv64_ptr_add_mul8]; exact loadVal_array64 hi hm

theorem qp_array64_store_idx {a : BitVec 64} {xs : List (BitVec 64)} {i v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    storeOk m i64 (a + i * 8#64) ∧
    (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + i * 8#64) v) := by
  rw [FC.Ext.bv64_ptr_add_mul8]; exact store_array64 v hi hm

theorem qp_array_i64_to_array64 :
    ∀ {a : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64},
      array (t := i64) a xs m → array64 a xs m
  | _, [], _, hm => hm
  | a, v :: vs, m, hm => by
    simp only [array, array64] at hm ⊢
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, qp_array_i64_to_array64 h2⟩

theorem qp_region_to_array64 {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hfit : 8 * n ≤ 2 ^ 64) (hm : region a (8 * n) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ array64 a ws m := by
  obtain ⟨ws, hlen, hws⟩ := region_to_array_bits (b := 8) a n hfit hm
  exact ⟨ws, hlen, qp_array_i64_to_array64 hws⟩

theorem qp_region_to_array64_sep {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * n ≤ 2 ^ 64) (hm : (region a (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 a ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  obtain ⟨ws, hlen, hws⟩ := qp_region_to_array64 hfit h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hws, h2⟩⟩

theorem qp_region_to_hdr_sep {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 32 ⋆ R) m) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      (cell64 a w0 ⋆ cell64 (a + 8#64) w1 ⋆ cell64 (a + 16#64) w2 ⋆
       cell64 (a + 24#64) w3 ⋆ R) m := by
  obtain ⟨ws, hlen, hws⟩ := qp_region_to_array64_sep (n := 4) (by decide) hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, w3, ?_⟩
  simp only [array64] at hws
  fperm! hws

theorem qp_sep_mono2 {P P' Q Q' : Mem 64 → Prop} {m : Mem 64}
    (hp : ∀ m', P m' → P' m') (hq : ∀ m', Q m' → Q' m') (h : (P ⋆ Q) m) : (P' ⋆ Q') m := by
  have h1 : (P' ⋆ Q) m := sep_mono hp h
  rw [sep_comm] at h1 ⊢
  exact sep_mono hq h1

theorem qp_hdr_memDom {p w0 w1 w2 w3 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3) m) : MemDom (inRange p 32) m := by
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆
      (cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3)) m := fperm% hm
  have h1 : ((region p 8 ⋆ region (p + 8#64) 8) ⋆
      (region (p + 16#64) 8 ⋆ region (p + 24#64) 8)) m :=
    qp_sep_mono2
      (fun _ h =>
        qp_sep_mono2 (fun _ h0 => cell64_to_region h0) (fun _ h1 => cell64_to_region h1) h)
      (fun _ h =>
        qp_sep_mono2 (fun _ h2 => cell64_to_region h2) (fun _ h3 => cell64_to_region h3) h)
      h0
  have hm01 : (region p 8 ⋆ region (p + 8#64) 8) = region p 16 :=
    region_merge_eq rfl (by decide)
  have hm23 : (region (p + 16#64) 8 ⋆ region (p + 24#64) 8) = region (p + 16#64) 16 := by
    have ha : p + 16#64 + BitVec.ofNat 64 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [← ha]; exact region_merge_eq rfl (by decide)
  rw [hm01, hm23] at h1
  have hm03 : (region p 16 ⋆ region (p + 16#64) 16) = region p 32 :=
    region_merge_eq rfl (by decide)
  rw [hm03] at h1
  exact region_to_memDom (by decide) h1

theorem qp_bufCells_memDom {p cPtr hd v2 v3 : BitVec 64} {ws : List (BitVec 64)} {m : Mem 64}
    (hlt : ws.length < 2 ^ 58)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3 ⋆ array64 cPtr ws) m) :
    MemDom (fun k => inRange p 32 k ∨ inRange cPtr (8 * ws.length) k) m := by
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3) ⋆ array64 cPtr ws) m := fperm% hm
  have h2 : (MemDom (inRange p 32) ⋆ MemDom (inRange cPtr (8 * ws.length))) m :=
    qp_sep_mono2 (fun _ h => qp_hdr_memDom h)
      (fun _ h => region_to_memDom (qp_mul8_le64 hlt) (array64_to_region (qp_mul8_le64 hlt) h)) h1
  exact memDom_sep_merge h2

theorem qp_memDom_iff_of_both {D1 D2 : BitVec 64 → Prop} {m : Mem 64}
    (h1 : MemDom D1 m) (h2 : MemDom D2 m) (k : BitVec 64) : D1 k ↔ D2 k :=
  (h1 k).symm.trans (h2 k)

theorem qp_ctxPtrs_to_at {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxAt ctx st ar ⋆ R) m :=
  flintPolyCtx_repack (by unfold FlintPolyCtxPtrs at hm; fperm hm)

theorem qp_ctxAt_to_ptrs {ctx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxAt ctx st ar ⋆ R) m) :
    ∃ pool arena : BitVec 64, (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  obtain ⟨pool, arena, h⟩ := flintPolyCtx_unpack hm
  exact ⟨pool, arena, by unfold FlintPolyCtxPtrs; fperm h⟩

theorem qp_ctxPtrs_unpack {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
     FlintArenaAt arena ar ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm; fperm hm

theorem qp_ctxPtrs_pack {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ R) m) :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  unfold FlintPolyCtxPtrs; fperm hm

theorem FmpqPolyRawAtCap.mono {st st' : PoolState} {p : BitVec 64} {cs : FmpzPoly} {den : Int}
    {alloc : Nat} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpqPolyRawAtCap st p cs den alloc m) : FmpqPolyRawAtCap st' p cs den alloc m := by
  rcases hm with ⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd, hmem⟩
  exact ⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, BigIntListDenotes.mono hExt hden,
    BigInt.Denotes.mono hExt hdd, hmem⟩

theorem FmpqPolyAtCap.mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly} {alloc : Nat}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpqPolyAtCap st p P alloc m) :
    FmpqPolyAtCap st' p P alloc m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, hraw⟩
  exact ⟨cs, den, hd, hn, hz, hg, hP, FmpqPolyRawAtCap.mono hExt hraw⟩

theorem FmpqPolyUnaryCapRest.mono {st st' : PoolState} {resPtr aPtr : BitVec 64} {A : FmpqPoly}
    {allocA : Nat} {dA : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA m) :
    FmpqPolyUnaryCapRest st' resPtr aPtr A allocA dA m := by
  unfold FmpqPolyUnaryCapRest at hm ⊢
  by_cases h : resPtr = aPtr
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact ⟨FmpqPolyAtCap.mono hExt hm.1, hm.2⟩

theorem FmpqPolyOptAtCap.mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {d : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : FmpqPolyOptAtCap st p P alloc d m) : FmpqPolyOptAtCap st' p P alloc d m := by
  unfold FmpqPolyOptAtCap at hm ⊢
  by_cases h : p = 0#64
  · simp only [h, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact ⟨FmpqPolyAtCap.mono hExt hm.1, hm.2⟩

instance (p : BitVec 64) (P : FmpqPoly) (alloc : Nat) :
    MonoHeap (fun st : PoolState => FmpqPolyAtCap st p P alloc) where
  mono hExt h := FmpqPolyAtCap.mono hExt h

instance (resPtr aPtr : BitVec 64) (A : FmpqPoly) (allocA : Nat) (dA : BitVec 64 → Prop) :
    MonoHeap (fun st : PoolState => FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA) where
  mono hExt h := FmpqPolyUnaryCapRest.mono hExt h

instance (p : BitVec 64) (P : FmpqPoly) (alloc : Nat) (d : BitVec 64 → Prop) :
    MonoHeap (fun st : PoolState => FmpqPolyOptAtCap st p P alloc d) where
  mono hExt h := FmpqPolyOptAtCap.mono hExt h

theorem fmpqPolyRawAt_to_rawAtCap {st : PoolState} {p : BitVec 64} {cs : FmpzPoly} {den : Int}
    {m : Mem 64} (hm : FmpqPolyRawAt st p cs den m) :
    ∃ alloc, FmpqPolyRawAtCap st p cs den alloc m := by
  rcases hm with ⟨cPtr, hd, hs, tail, hdnz, hlen, hlt, hden, hdd, hmem⟩
  exact ⟨hs.length + tail.length, cPtr, hd, hs, tail, hdnz, hlen, rfl, hlt, hden, hdd, hmem⟩

theorem fmpqPolyAt_to_atCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {m : Mem 64}
    (hm : FmpqPolyAt st p P m) : ∃ alloc, FmpqPolyAtCap st p P alloc m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, hraw⟩
  obtain ⟨alloc, hrc⟩ := fmpqPolyRawAt_to_rawAtCap hraw
  exact ⟨alloc, cs, den, hd, hn, hz, hg, hP, hrc⟩

theorem fmpqPolyAtCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) : FmpqPolyAt st p P m := by
  rcases hm with ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal, hlt, hden,
    hdd, hmem⟩
  exact ⟨cs, den, hd, hn, hz, hg, hP, cPtr, hdH, hs, tail, hdnz, hlen, hal.symm ▸ hlt, hden, hdd,
    by simpa [hal] using hmem⟩

theorem fmpqPolySlotCap_to_slot {p : BitVec 64} {alloc : Nat} {m : Mem 64}
    (hm : FmpqPolySlotCap p alloc m) : FmpqPolySlot p m := ⟨alloc, hm⟩

theorem fmpqPolyBufAt_to_slotCap {p hd : BitVec 64} {n : Nat} {ws : List (BitVec 64)} {m : Mem 64}
    (hm : FmpqPolyBufAt p n hd ws m) : FmpqPolySlotCap p ws.length m := by
  rcases hm with ⟨cPtr, hle, hlt, hmem⟩
  exact ⟨cPtr, hd, n, ws, hle, rfl, hlt, hmem⟩

theorem fmpqPolyRawAtCap_to_slotCap {st : PoolState} {p : BitVec 64} {cs : FmpzPoly} {den : Int}
    {alloc : Nat} {m : Mem 64} (hm : FmpqPolyRawAtCap st p cs den alloc m) :
    FmpqPolySlotCap p alloc m := by
  rcases hm with ⟨cPtr, hd, hs, tail, _, hlen, hal, hlt, _, _, hmem⟩
  exact ⟨cPtr, hd, cs.length, hs ++ tail,
    by rw [List.length_append, hlen]; exact Nat.le_add_right _ _, by simp [hal], hlt, hmem⟩

theorem fmpqPolyAtCap_to_slotCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {alloc : Nat}
    {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) : FmpqPolySlotCap p alloc m := by
  rcases hm with ⟨_, _, _, _, _, _, _, hraw⟩
  exact fmpqPolyRawAtCap_to_slotCap hraw

theorem fmpqPolyBufAt_withDom_unpack {p hd : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyBufAt p n hd ws) D ⋆ R) m) :
    ∃ cPtr : BitVec 64,
      n ≤ ws.length ∧ ws.length < 2 ^ 58 ∧
      (∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * ws.length) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd0, ⟨⟨cPtr, hle, hlt, hm1⟩, hdom⟩, hm2⟩
  have hdom2 := qp_bufCells_memDom hlt hm1
  refine ⟨cPtr, hle, hlt, qp_memDom_iff_of_both hdom hdom2, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd0, hm1, hm2⟩
  fperm h12

theorem fmpqPolyBufAt_withDom_pack {p cPtr hd : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ ws.length) (hlt : ws.length < 2 ^ 58)
    (hD : ∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * ws.length) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpqPolyBufAt p n hd ws) D ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m := fperm% hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd0, hm1, hm2⟩
  have hdom := qp_bufCells_memDom hlt hm1
  exact sep_iff.mpr ⟨m1, m2, hu, hd0,
    ⟨⟨cPtr, hle, hlt, hm1⟩, fun k => (hdom k).trans (hD k).symm⟩, hm2⟩

theorem fmpqPolySlotCap_withDom_unpack {p : BitVec 64} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m) :
    ∃ (cPtr hd : BitVec 64) (n : Nat) (ws : List (BitVec 64)),
      n ≤ alloc ∧ ws.length = alloc ∧ alloc < 2 ^ 58 ∧
      (∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd0, ⟨⟨cPtr, hd, n, ws, hle, hlen, hlt, hm1⟩, hdom⟩, hm2⟩
  have hdom2 := qp_bufCells_memDom (hlen.symm ▸ hlt) hm1
  refine ⟨cPtr, hd, n, ws, hlen ▸ hle, hlen, hlt,
    by simpa [hlen] using qp_memDom_iff_of_both hdom hdom2, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd0, hm1, hm2⟩
  fperm h12

theorem fmpqPolySlotCap_withDom_pack {p cPtr hd : BitVec 64} {n alloc : Nat}
    {ws : List (BitVec 64)} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ alloc) (hlen : ws.length = alloc) (hlt : alloc < 2 ^ 58)
    (hD : ∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpqPolySlotCap p alloc) D ⋆ R) m := by
  have hb := fmpqPolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (hd := hd) (n := n) (ws := ws)
    (D := D) (hlen.symm ▸ hle) (hlen.symm ▸ hlt) (by simpa [hlen] using hD)
    (by simpa [hlen] using hm)
  exact withDom_mono_pred (fun _ h => by rw [← hlen]; exact fmpqPolyBufAt_to_slotCap h) hb

theorem fmpqPolyRawAtCap_withDom_unpack {st : PoolState} {p : BitVec 64} {cs : FmpzPoly}
    {den : Int} {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyRawAtCap st p cs den alloc) D ⋆ R) m) :
    ∃ (cPtr hd : BitVec 64) (hs tail : List (BitVec 64)),
      den ≠ 0 ∧ hs.length = cs.length ∧ hs.length + tail.length = alloc ∧ alloc < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧ BigInt.Denotes st hd den ∧
      (∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd0,
    ⟨⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd, hm1⟩, hdom⟩, hm2⟩
  have hdom2 := qp_bufCells_memDom (ws := hs ++ tail) (by simp [hal, hlt]) hm1
  refine ⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd,
    by simpa [hal] using qp_memDom_iff_of_both hdom hdom2, ?_⟩
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd0, hm1, hm2⟩
  fperm h12

theorem fmpqPolyRawAtCap_withDom_pack {st : PoolState} {p cPtr hd : BitVec 64} {cs : FmpzPoly}
    {den : Int} {hs tail : List (BitVec 64)} {alloc : Nat} {D : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdnz : den ≠ 0) (hlen : hs.length = cs.length) (hal : hs.length + tail.length = alloc)
    (hlt : alloc < 2 ^ 58) (hden : BigIntListDenotes st hs cs) (hdd : BigInt.Denotes st hd den)
    (hD : ∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m) :
    (WithDom (FmpqPolyRawAtCap st p cs den alloc) D ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m := fperm% hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd0, hm1, hm2⟩
  have hdom := qp_bufCells_memDom (ws := hs ++ tail) (by simp [hal, hlt]) hm1
  have hdom' : MemDom D m1 := fun k => (hdom k).trans (by simpa [hal] using (hD k).symm)
  exact sep_iff.mpr ⟨m1, m2, hu, hd0,
    ⟨⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd, hm1⟩, hdom'⟩, hm2⟩

theorem fmpqPolyAtCap_withDom_unpack {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr hd : BitVec 64) (hs tail : List (BitVec 64)),
      0 < den ∧ zPolyIsNormal cs ∧ (cs = [] → den = 1) ∧
      (cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) ∧ P = qPolyOfZPoly cs den ∧
      P.length = cs.length ∧
      hs.length = cs.length ∧ hs.length + tail.length = alloc ∧ alloc < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧ BigInt.Denotes st hd (den : Int) ∧
      (∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd0, ⟨⟨cs, den, hdp, hn, hz, hg, hP, hraw⟩, hdom⟩, hm2⟩
  have h1 : (WithDom (FmpqPolyRawAtCap st p cs (den : Int) alloc) D ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd0, ⟨hraw, hdom⟩, hm2⟩
  obtain ⟨cPtr, hd, hs, tail, _, hlen, hal, hlt, hden, hdd, hD, hflat⟩ :=
    fmpqPolyRawAtCap_withDom_unpack h1
  refine ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, hz, hg, hP, ?_, hlen, hal, hlt,
    hden, hdd, hD, hflat⟩
  rw [hP, qPolyOfZPoly_length hn hdp]

theorem fmpqPolyAtCap_withDom_pack {st : PoolState} {p cPtr hd : BitVec 64} {cs : FmpzPoly}
    {den : Nat} {P : FmpqPoly} {hs tail : List (BitVec 64)} {alloc : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hdp : 0 < den) (hn : zPolyIsNormal cs) (hz : cs = [] → den = 1)
    (hg : cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) (hP : P = qPolyOfZPoly cs den)
    (hlen : hs.length = cs.length) (hal : hs.length + tail.length = alloc) (hlt : alloc < 2 ^ 58)
    (hden : BigIntListDenotes st hs cs) (hdd : BigInt.Denotes st hd (den : Int))
    (hD : ∀ k, D k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m) :
    (WithDom (FmpqPolyAtCap st p P alloc) D ⋆ R) m :=
  withDom_mono_pred (fun _ hraw => ⟨cs, den, hdp, hn, hz, hg, hP, hraw⟩)
    (fmpqPolyRawAtCap_withDom_pack (qp_nat_cast_ne_zero hdp) hlen hal hlt hden hdd hD hm)

theorem fmpqPolyAt_unpack {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpqPolyAt st p P ⋆ R) m) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr hd : BitVec 64) (hs tail : List (BitVec 64)),
      0 < den ∧ zPolyIsNormal cs ∧ (cs = [] → den = 1) ∧
      (cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1) ∧ P = qPolyOfZPoly cs den ∧
      P.length = cs.length ∧
      hs.length = cs.length ∧ hs.length + tail.length < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧ BigInt.Denotes st hd (den : Int) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
       array64 cPtr (hs ++ tail) ⋆ R) m := by
  obtain ⟨dP, hdom⟩ := withDom_intro hm
  rcases sep_iff.mp hdom with ⟨m1, m2, hu, hd0, ⟨hat, hd1⟩, hm2⟩
  obtain ⟨alloc, hcap⟩ := fmpqPolyAt_to_atCap hat
  obtain ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, hz, hg, hP, hPl, hlen, hal, hlt,
      hden, hdd, _, hflat⟩ :=
    fmpqPolyAtCap_withDom_unpack (sep_iff.mpr ⟨m1, m2, hu, hd0, ⟨hcap, hd1⟩, hm2⟩)
  exact ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, hz, hg, hP, hPl, hlen, hal.symm ▸ hlt, hden, hdd,
    by simpa [hal] using hflat⟩

theorem fmpqPolyUnaryCapPre_to_buf {st : PoolState} {resPtr aPtr : BitVec 64} {A : FmpqPoly}
    {alloc allocA : Nat} {dRes dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpqPolyUnaryCapPre st resPtr aPtr A alloc allocA dRes dA ⋆ R) m) :
    ∃ (csA : FmpzPoly) (denA : Nat) (n0 : Nat) (hd0 hdA : BitVec 64)
      (ws0 hsA : List (BitVec 64)),
      0 < denA ∧ zPolyIsNormal csA ∧ (csA = [] → denA = 1) ∧
      (csA ≠ [] → Nat.gcd (zPolyContent csA) denA = 1) ∧ A = qPolyOfZPoly csA denA ∧
      A.length = csA.length ∧ ws0.length = alloc ∧ hsA.length = csA.length ∧
      BigIntListDenotes st hsA csA ∧ BigInt.Denotes st hdA (denA : Int) ∧
      (resPtr = aPtr → n0 = csA.length ∧ hd0 = hdA ∧ ws0.take n0 = hsA) ∧
      (WithDom (FmpqPolyBufAt resPtr n0 hd0 ws0) dRes ⋆
       FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆ R) m := by
  unfold FmpqPolyUnaryCapPre at hm; unfold FmpqPolyUnaryCapRest
  by_cases h : resPtr = aPtr
  · subst h; simp only [↓reduceIte] at hm ⊢
    obtain ⟨csA, denA, cPtr, hdA, hsA, tailA, hdp, hn, hz, hg, hP, hPl, hlen, hal, hlt,
      hden, hdd, hD, hflat⟩ := fmpqPolyAtCap_withDom_unpack hm
    refine ⟨csA, denA, csA.length, hdA, hdA, hsA ++ tailA, hsA, hdp, hn, hz, hg, hP, hPl,
      by simp [hal], hlen, hden, hdd,
      fun _ => ⟨rfl, rfl, by rw [← hlen, List.take_left]⟩, ?_⟩
    have hb := fmpqPolyBufAt_withDom_pack (p := resPtr) (cPtr := cPtr) (hd := hdA)
      (n := csA.length) (ws := hsA ++ tailA) (D := dRes) (by simp [hlen]) (by simp [hal, hlt])
      (by simpa [hal] using hD) (by simpa [List.length_append, hal] using hflat)
    fperm hb
  · simp only [h, ↓reduceIte] at hm ⊢
    obtain ⟨csA, denA, _, hdA, hsA, _, hdp, hn, hz, hg, hP, hPl, hlenA, _, _, hdenA, hddA, _, _⟩ :=
      fmpqPolyAtCap_withDom_unpack
        (fperm% hm : (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆ _) m)
    obtain ⟨cPtr, hd0, n0, ws0, hle0, hlen0, hlt0, hD0, hflat0⟩ :=
      fmpqPolySlotCap_withDom_unpack
        (fperm% hm : (WithDom (FmpqPolySlotCap resPtr alloc) dRes ⋆ _) m)
    refine ⟨csA, denA, n0, hd0, hdA, ws0, hsA, hdp, hn, hz, hg, hP, hPl, hlen0, hlenA,
      hdenA, hddA, fun heq => False.elim heq, ?_⟩
    have hb := fmpqPolyBufAt_withDom_pack (p := resPtr) (cPtr := cPtr) (hd := hd0)
      (n := n0) (ws := ws0) (D := dRes) (hlen0.symm ▸ hle0) (hlen0.symm ▸ hlt0)
      (by simpa [hlen0] using hD0) (by simpa [hlen0] using hflat0)
    fperm hb

theorem qp_unary_load_a_len {st : PoolState} {resPtr aPtr cRes hdRes : BitVec 64} {A : FmpqPoly}
    {csA : FmpzPoly} {denA n0 allocA : Nat} {dA : BitVec 64 → Prop} {wsL : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hP : A = qPolyOfZPoly csA denA) (hn : zPolyIsNormal csA) (hdp : 0 < denA)
    (hAlias : resPtr = aPtr → n0 = csA.length)
    (hm : (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆
      FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆ R) m) :
    loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 csA.length) := by
  by_cases hEq : resPtr = aPtr
  · subst hEq; rw [← hAlias rfl]; exact loadVal_cell64 (fperm% hm)
  · have hRest : (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
         cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
      have hm' : (FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆
          (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
           cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m :=
        fperm% hm
      unfold FmpqPolyUnaryCapRest at hm'; simp only [hEq, ↓reduceIte] at hm'; exact hm'
    obtain ⟨csA', denA', _, _, _, _, hdp', hn', _, _, hP', hPl', _, _, _, _, _, _, hflatA⟩ :=
      fmpqPolyAtCap_withDom_unpack hRest
    have hlenEq : csA'.length = csA.length := by
      rw [← hPl', hP, qPolyOfZPoly_length hn hdp]
    rw [← hlenEq]
    exact loadVal_cell64 (fperm% hflatA)

theorem qp_unary_load_a_den {st : PoolState} {resPtr aPtr cRes hdRes hdA : BitVec 64} {A : FmpqPoly}
    {csA : FmpzPoly} {denA n0 allocA : Nat} {dA : BitVec 64 → Prop} {wsL : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdp : 0 < denA) (hn : zPolyIsNormal csA) (hz : csA = [] → denA = 1)
    (hg : csA ≠ [] → Nat.gcd (zPolyContent csA) denA = 1) (hP : A = qPolyOfZPoly csA denA)
    (hddA : BigInt.Denotes st hdA (denA : Int))
    (hAlias : resPtr = aPtr → hdRes = hdA)
    (hm : (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆
      FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆ R) m) :
    ∃ hdA' : BitVec 64, loadVal m i64 (aPtr + 8#64) = some hdA' ∧
      BigInt.Denotes st hdA' (denA : Int) := by
  by_cases hEq : resPtr = aPtr
  · subst hEq; rw [hAlias rfl] at hm
    exact ⟨hdA, loadVal_cell64 (fperm% hm), hddA⟩
  · have hRest : (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
         cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
      have hm' : (FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆
          (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
           cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m :=
        fperm% hm
      unfold FmpqPolyUnaryCapRest at hm'; simp only [hEq, ↓reduceIte] at hm'; exact hm'
    obtain ⟨csA', denA', _, hdA', _, _, hdp', hn', hz', hg', hP', _, _, _, _, _,
        hddA', _, hflatA⟩ :=
      fmpqPolyAtCap_withDom_unpack hRest
    have hU := fmpq_poly_canon_unique hdp hdp' hn hn' hz hz' hg hg' (hP.symm.trans hP')
    exact ⟨hdA', loadVal_cell64 (fperm% hflatA), by rw [hU.2]; exact hddA'⟩

theorem qp_unary_load_a_coeff {st : PoolState} {resPtr aPtr cRes hdRes : BitVec 64} {A : FmpqPoly}
    {csA : FmpzPoly} {denA n0 allocA : Nat} {dA : BitVec 64 → Prop} {wsL hsA : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {i : BitVec 64}
    (hi : i.toNat < csA.length) (hdp : 0 < denA) (hn : zPolyIsNormal csA)
    (hz : csA = [] → denA = 1) (hg : csA ≠ [] → Nat.gcd (zPolyContent csA) denA = 1)
    (hP : A = qPolyOfZPoly csA denA) (hlenA : hsA.length = csA.length)
    (hwsLen : csA.length ≤ wsL.length) (hdenA : BigIntListDenotes st hsA csA)
    (hAlias : resPtr = aPtr →
      wsL[i.toNat]'(Nat.lt_of_lt_of_le hi hwsLen) = hsA[i.toNat]'(hlenA.symm ▸ hi))
    (hm : (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆
      FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆ R) m) :
    ∃ cA hAi : BitVec 64,
      loadVal m i64 aPtr = some cA ∧
      loadVal m i64 (cA + i * 8#64) = some hAi ∧
      BigInt.Denotes st hAi (csA[i.toNat]'hi) := by
  by_cases hEq : resPtr = aPtr
  · subst hEq
    have hiW : i.toNat < wsL.length := Nat.lt_of_lt_of_le hi hwsLen
    refine ⟨cRes, wsL[i.toNat]'hiW,
      loadVal_cell64 (fperm% hm),
      qp_array64_load_idx hiW (fperm% hm), ?_⟩
    rw [hAlias rfl]
    exact BigIntListDenotes.getElem hdenA i.toNat (hlenA.symm ▸ hi) hi
  · have hRest : (WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
        (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
         cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m := by
      have hm' : (FmpqPolyUnaryCapRest st resPtr aPtr A allocA dA ⋆
          (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) hdRes ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 n0) ⋆
           cell64 (resPtr + 24#64) (BitVec.ofNat 64 wsL.length) ⋆ array64 cRes wsL ⋆ R)) m :=
        fperm% hm
      unfold FmpqPolyUnaryCapRest at hm'; simp only [hEq, ↓reduceIte] at hm'; exact hm'
    obtain ⟨csA', denA', cA', _, hsA', tailA', hdp', hn', hz', hg', hP', _, hlen', _, _,
      hden', _, _, hflatA⟩ := fmpqPolyAtCap_withDom_unpack hRest
    have hU := fmpq_poly_canon_unique hdp hdp' hn hn' hz hz' hg hg' (hP.symm.trans hP')
    have hi' : i.toNat < csA'.length := by rw [← hU.1]; exact hi
    have hiHs : i.toNat < hsA'.length := hlen'.symm ▸ hi'
    have hltArr : i.toNat < (hsA' ++ tailA').length :=
      List.length_append ▸ Nat.lt_of_lt_of_le hiHs (Nat.le_add_right _ _)
    refine ⟨cA', (hsA' ++ tailA')[i.toNat]'hltArr,
      loadVal_cell64 (fperm% hflatA),
      qp_array64_load_idx hltArr (fperm% hflatA), ?_⟩
    rw [List.getElem_append_left hiHs]
    have hd := BigIntListDenotes.getElem hden' i.toNat hiHs hi'
    simpa [hU.1] using hd

/-! ## 2. Arena Allocator, `fit_length`, & `pow_bi` (`1`–`3`) -/

/-- `fmpq_poly_arena_alloc(arena, bytes) -> ptr`: 8-byte aligned bump alloc from `FlintArena`. -/
theorem fmpq_poly_arena_alloc_wp (Γ : Env) :
    ∀ xs m Q X, fmpqPolyArenaAllocSpec xs m Q X →
      Func.wp Γ fmpq_poly_arena_alloc.body xs m Q X := by
  rintro ⟨arena, bytes, ⟨⟩⟩ m Q X ⟨ar, R, hwf, hm, hQ⟩
  have ⟨htop, hcap, hmod, hpos, hfit⟩ := hwf
  have hcap64 : ar.cap < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left ar.cap ar.bufPtr.toNat) hfit
  have htop64 : ar.top < 2 ^ 64 := Nat.lt_of_le_of_lt htop hcap64
  have htopNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := qp_ofNat_lt64 htop64
  have hcapNat : (BitVec.ofNat 64 ar.cap).toNat = ar.cap := qp_ofNat_lt64 hcap64
  have hldBuf : loadVal m i64 arena = some ar.bufPtr :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; fperm hm)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; fperm hm)
  have hldCap : loadVal m i64 (arena + 16#64) = some (BitVec.ofNat 64 ar.cap) :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; fperm hm)
  let req := if bytes.toNat = 0 then 8 else bytes.toNat
  let al := ((req + 7) / 8) * 8
  dsimp only [Func.wp, fmpq_poly_arena_alloc, fmpq_poly_arena_alloc_body]
  fjoin_vars (inv := fun b m0 => m0 = m ∧ b.toNat = req)
  · rintro ⟨rfl, hbEq⟩
    fsteps_straight; refine wp_ld hldCap ?_; fsteps_straight; refine wp_ld hldTop ?_
    fsteps_straight
    have hremNat : (BitVec.ofNat 64 ar.cap - BitVec.ofNat 64 ar.top).toNat = ar.cap - ar.top := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htopNat, hcapNat]; exact htop),
        hcapNat, htopNat]
    fbranch hgt hle
    · fsteps_straight; exact hQ 0#64 m0 (Or.inl ⟨rfl, hm⟩)
    · have hbLeRem : req ≤ ar.cap - ar.top := by rw [← hbEq, ← hremNat]; exact hle
      have hmask : (0xFFFFFFFFFFFFFFF8#64 : BitVec 64) = ~~~7#64 := by decide
      have hb7 : b.toNat + 7 < 2 ^ 64 := by
        have h1 : b.toNat ≤ ar.cap := Nat.le_trans (hbEq.symm ▸ hbLeRem) (Nat.sub_le ar.cap ar.top)
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 7)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt hcap) 7) (by decide))
      have halToNat : ((b + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = al := by
        change ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat = al
        rw [hmask, bv64_align8_toNat b (qp_align8_lt64 hb7), hbEq]; rfl
      fbranch hwrap hnowrap
      · fsteps_straight; exact hQ 0#64 m0 (Or.inl ⟨rfl, hm⟩)
      · fbranch hgt2 hle2
        · fsteps_straight; exact hQ 0#64 m0 (Or.inl ⟨rfl, hm⟩)
        · have halLeRem : al ≤ ar.cap - ar.top := by
            have : ((b + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat ≤
                (BitVec.ofNat 64 ar.cap - BitVec.ofNat 64 ar.top).toNat := hle2
            rwa [halToNat, hremNat] at this
          have htopAlLe : ar.top + al ≤ ar.cap := by
            have h1 := Nat.add_le_add_left halLeRem ar.top; rwa [Nat.add_sub_of_le htop] at h1
          have htopAdd : BitVec.ofNat 64 ar.top + ((b + 7) &&& 0xFFFFFFFFFFFFFFF8) =
              BitVec.ofNat 64 (ar.top + al) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, htopNat, halToNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt htopAlLe hcap64)]
          obtain ⟨hstOk, hm1⟩ := arena_alloc_step (al := al) hwf halLeRem hm
          have hptrNe : ar.bufPtr + BitVec.ofNat 64 ar.top ≠ 0#64 := by
            intro h0; have := congrArg BitVec.toNat h0
            have hltFit : ar.bufPtr.toNat + ar.top < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.add_le_add_left htop ar.bufPtr.toNat) hfit
            rw [BitVec.toNat_add, htopNat, Nat.mod_eq_of_lt hltFit] at this
            exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)) this
          fsteps_straight; refine wp_ld hldBuf ?_; fsteps_straight; refine wp_ld hldTop ?_
          fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight; refine wp_st hstOk ?_
          fsteps_straight; rw [htopAdd]
          exact hQ (ar.bufPtr + BitVec.ofNat 64 ar.top) _ (Or.inr ⟨rfl, hptrNe, halLeRem,
            ArenaState.Wf.bump hwf halLeRem (Nat.mul_mod_left _ 8),
            ArenaState.Extends.bump ar al, hm1⟩)
  · fbranch h0 hnz
    · have hb0 : bytes.toNat = 0 := bv64_eq_zero_toNat h0
      fsteps_straight; exact hJ 8#64 m ⟨rfl, by simp [req, hb0]⟩
    · have hbnz : bytes.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
      fsteps_straight; exact hJ bytes m ⟨rfl, by simp [req, hbnz]⟩

/-- `fmpq_poly_fit_length(arena, p, len) -> {0, 1}`: ensures `p->alloc ≥ len`, preserving
`den` and `ws.take n`, retiring old `coeffs` into `ar'.retired`, and conserving domain. -/
theorem fmpq_poly_fit_length_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec) :
    ∀ xs m Q X, fmpqPolyFitLengthSpec xs m Q X →
      Func.wp Γ fmpq_poly_fit_length.body xs m Q X := by
  rintro ⟨arena, p, len, ⟨⟩⟩ m Q X ⟨ar, n, hd, ws, dOld, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, hnle, hlt, hdOld, hflat⟩ := fmpqPolyBufAt_withDom_unpack (fperm% hm :
    (WithDom (FmpqPolyBufAt p n hd ws) dOld ⋆ (FlintArenaAt arena ar ⋆ R)) m)
  have hwsNat : (BitVec.ofNat 64 ws.length).toNat = ws.length := qp_ofNat_58 (Nat.le_refl _) hlt
  have hnNat : (BitVec.ofNat 64 n).toNat = n := qp_ofNat_58 hnle hlt
  have hldAlloc : loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 ws.length) :=
    loadVal_cell64 (fperm% hflat)
  dsimp only [Func.wp, fmpq_poly_fit_length, fmpq_poly_fit_length_body]
  fsteps_straight; refine wp_ld hldAlloc ?_; fsteps_straight
  fbranch hge hltLen
  · fsteps_straight
    exact (hQ 1#64 ar ws dOld m (Or.inr rfl) hwf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dOld) (fun _ => ⟨rfl, rfl, rfl⟩)).1
      rfl (Nat.le_refl _) (by rw [← hwsNat]; exact hge) rfl hm
  · have hltNat : ws.length < len.toNat := by rw [← hwsNat]; exact hltLen
    fbranch hbig hsmall
    · fsteps_straight
      exact (hQ 0#64 ar ws dOld m (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dOld) (fun h => absurd hltNat (Nat.not_lt.mpr h))).2
        rfl rfl rfl hm
    · have hlenLe : len.toNat ≤ 0x0FFFFFFF := hsmall
      have hlenPos : 0 < len.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hltNat
      have hlen58 : len.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hlenLe (by decide)
      have hbytesNat : (len * 8).toNat = 8 * len.toNat := by
        rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.mul_comm len.toNat 8, Nat.mod_eq_of_lt (qp_mul8_lt64 hlenLe)]
      have halEq : (((if (len * 8).toNat = 0 then 8 else (len * 8).toNat) + 7) / 8) * 8 =
          8 * len.toNat := by rw [hbytesNat]; exact qp_align8_mul8 hlenPos
      fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, WithDom (FmpqPolyBufAt p n hd ws) dOld ⋆ R, hwf, fperm% hm, ?_⟩
      dsimp only; intro nbuf m1 hAllocRes
      fbranch hnull hnn
      · rcases hAllocRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
        · fsteps_straight
          exact (hQ 0#64 ar ws dOld m1 (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
            (ArenaState.Conserves.refl ar dOld) (fun h => absurd hltNat (Nat.not_lt.mpr h))).2
            rfl rfl rfl (fperm% hm1)
        · exact absurd hnull hne
      · rcases hAllocRes with ⟨h0, _⟩ | ⟨hnbufEq, _, halLe, hwf1, hExt1, hm1⟩
        · exact absurd h0 hnn
        rw [halEq] at halLe hwf1 hExt1 hm1
        obtain ⟨wsInit, hwsInitLen, hm1Arr⟩ :=
          qp_region_to_array64_sep (n := len.toNat) (Nat.le_of_lt (qp_mul8_lt64 hlenLe))
            (fperm% hm1 : (region nbuf (8 * len.toNat) ⋆ _) m1)
        obtain ⟨cPtr', _, _, hdOld', hflat1⟩ := fmpqPolyBufAt_withDom_unpack
          (fperm% hm1Arr : (WithDom (FmpqPolyBufAt p n hd ws) dOld ⋆ _) m1)
        fwhile_vars (μ := fun i => n - i.toNat)
          (inv := fun i ml =>
            ∃ wsL : List (BitVec 64),
              i.toNat ≤ n ∧ wsL.length = len.toNat ∧
              wsL.take i.toNat = ws.take i.toNat ∧
              (FlintArenaAt arena (ar.bump (8 * len.toNat)) ⋆ array64 nbuf wsL ⋆
               cell64 p cPtr' ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
               cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr' ws ⋆ R) ml)
        · rintro ⟨wsL, hile, hwsLLen, htake, hml⟩
          have hldL : loadVal ml i64 (p + 16#64) = some (BitVec.ofNat 64 n) :=
            loadVal_cell64 (fperm% hml)
          fsteps_straight; refine wp_ld hldL ?_; fsteps_straight
          fbranch hilt hige
          · rw [hnNat] at hilt
            have hiWs : i.toNat < ws.length := Nat.lt_of_lt_of_le hilt hnle
            have hiWsL : i.toNat < wsL.length := hwsLLen.symm ▸ Nat.lt_trans hiWs hltNat
            have hldP : loadVal ml i64 p = some cPtr' := loadVal_cell64 (fperm% hml)
            have hldCi : loadVal ml i64 (cPtr' + i * 8#64) = some (ws[i.toNat]'hiWs) :=
              qp_array64_load_idx hiWs (fperm% hml)
            obtain ⟨hstOk, hml1⟩ := qp_array64_store_idx (i := i) (v := ws[i.toNat]'hiWs)
              hiWsL (fperm% hml : (array64 nbuf wsL ⋆ _) ml)
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := qp_bv64_add1 hilt hnle hlt
            fsteps_straight; refine wp_ld hldP ?_; fsteps_straight; refine wp_ld hldCi ?_
            fsteps_straight; refine wp_st hstOk ?_; fsteps_straight
            refine hBack (i + 1#64) _ (by rw [hi1]; exact qp_sub_dec hilt)
              ⟨wsL.set i.toNat (ws[i.toNat]'hiWs),
              by rw [hi1]; exact hilt, by simp [hwsLLen], ?_, fperm% hml1⟩
            rw [hi1, List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hiWsL),
              List.take_succ_eq_append_getElem hiWs, List.getElem_set_self,
              List.take_set_of_le (Nat.le_refl _), htake]
          · rw [hnNat] at hige
            have hiEq : i.toNat = n := Nat.le_antisymm hile hige
            rw [hiEq] at htake
            obtain ⟨hst1, hml1⟩ := store_cell64 nbuf (fperm% hml : (cell64 p cPtr' ⋆ _) ml)
            obtain ⟨hst2, hml2⟩ := store_cell64 len
              (fperm% hml1 :
                (cell64 (p + 24#64) (BitVec.ofNat 64 ws.length) ⋆ _) (storeMem ml i64 p nbuf))
            have hlenBv : len = BitVec.ofNat 64 wsL.length := BitVec.eq_of_toNat_eq
              (by rw [BitVec.toNat_ofNat, hwsLLen, Nat.mod_eq_of_lt (BitVec.isLt _)])
            have hAbs := arena_absorb_array64 (qp_mul8_le64 hlt)
              (fperm% hml2 : (FlintArenaAt arena (ar.bump (8 * len.toNat)) ⋆ array64 cPtr' ws ⋆ _)
                (storeMem (storeMem ml i64 p nbuf) i64 (p + 24#64) len))
            let ar' := (ar.bump (8 * len.toNat)).retire (inRange cPtr' (8 * ws.length))
            let dNew : BitVec 64 → Prop :=
              fun k => inRange p 32 k ∨ inRange nbuf (8 * wsL.length) k
            have hpack : (WithDom (FmpqPolyBufAt p n hd wsL) dNew ⋆ (FlintArenaAt arena ar' ⋆ R))
                (storeMem (storeMem ml i64 p nbuf) i64 (p + 24#64) len) :=
              fmpqPolyBufAt_withDom_pack (p := p) (cPtr := nbuf) (hd := hd) (n := n) (ws := wsL)
                (D := dNew) (hwsLLen.symm ▸ Nat.le_trans hnle (Nat.le_of_lt hltNat))
                (hwsLLen.symm ▸ hlen58) (fun _ => Iff.rfl)
                (by rw [← hlenBv]; fperm hAbs)
            have hcons : ar.Conserves ar' dOld dNew := by
              intro k
              have hd1 := hdOld' k
              have hdlt : ar.Delta ar' k ↔ inRange nbuf (8 * len.toNat) k := by
                rw [hnbufEq]; simp [ar', ArenaState.Delta, ArenaState.retire, ArenaState.bump]
              dsimp only [ar', dNew, ArenaState.retire, ArenaState.bump] at hdlt ⊢
              rw [hwsLLen]
              constructor
              · rintro ((hp | hnb) | (hr | hc'))
                · exact Or.inl (hd1.mpr (Or.inl hp))
                · exact Or.inr (Or.inr (hdlt.mpr hnb))
                · exact Or.inr (Or.inl hr)
                · exact Or.inl (hd1.mpr (Or.inr hc'))
              · rintro (ho | hr | hd)
                · rcases hd1.mp ho with hp | hc'
                  · exact Or.inl (Or.inl hp)
                  · exact Or.inr (Or.inr hc')
                · exact Or.inr (Or.inl hr)
                · exact Or.inl (Or.inr (hdlt.mp hd))
            fsteps_straight; refine wp_st hst1 ?_; fsteps_straight; refine wp_st hst2 ?_
            fsteps_straight
            exact (hQ 1#64 ar' wsL dNew _ (Or.inr rfl) (ArenaState.Wf.retire hwf1)
              (ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire _ _))
              hcons (fun h => absurd hltNat (Nat.not_lt.mpr h))).1 rfl
              (hwsLLen.symm ▸ Nat.le_of_lt hltNat) (Nat.le_of_eq hwsLLen.symm) htake (fperm% hpack)
        · fsteps_straight
          exact hJ 0#64 m1 ⟨wsInit, Nat.zero_le _, hwsInitLen, by simp, fperm% hflat1⟩

/-- `fmpq_poly_pow_bi(pool, base, exp) -> h`: exact binary exponentiation `zb ^ exp.toNat`. -/
theorem fmpq_poly_pow_bi_wp (Γ : Env)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec) :
    ∀ xs m Q X, fmpqPolyPowBiSpec xs m Q X → Func.wp Γ fmpq_poly_pow_bi.body xs m Q X := by
  rintro ⟨pool, base, exp, ⟨⟩⟩ m Q X ⟨st, zb, R, hwf, hdb, hm, hQ⟩
  dsimp only [Func.wp, fmpq_poly_pow_bi, fmpq_poly_pow_bi_body]
  fbranch hexp0 hexpNz
  · have h0 : exp.toNat = 0 := bv64_eq_zero_toNat hexp0
    exact hQ 3#64 st m hwf (PoolState.Extends.refl st)
      (Or.inr (by rw [h0, polyIntPow]; exact BigInt.Denotes.one st)) hm
  have hexpPos : 0 < exp.toNat := bv64_ne_zero_toNat_pos hexpNz
  fbranch hb0 hbNe0
  · have hzb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hb0
    have hp0 : polyIntPow zb exp.toNat = 0 := by
      rw [hzb0, polyIntPow_eq_pow]; cases h : exp.toNat with
      | zero => exact absurd h (Nat.ne_of_gt hexpPos)
      | succ k => simp [Int.pow_succ]
    exact hQ 1#64 st m hwf (PoolState.Extends.refl st)
      (Or.inr (by rw [hp0]; exact BigInt.Denotes.zero st)) hm
  fbranch hb1 hbNe1
  · have hzb1 : zb = 1 := (BigInt.Denotes.eq_three_iff hdb).mp hb1
    have hp1 : polyIntPow zb exp.toNat = 1 := by
      rw [hzb1, polyIntPow_eq_pow]; exact Int.one_pow
    exact hQ 3#64 st m hwf (PoolState.Extends.refl st)
      (Or.inr (by rw [hp1]; exact BigInt.Denotes.one st)) hm
  fwhile_vars (μ := fun _ _ e => e.toNat)
    (inv := fun acc b e ml =>
      ∃ (stl : PoolState) (zacc zbl : Int),
        stl.Wf ∧ st.Extends stl ∧
        BigInt.Denotes stl acc zacc ∧ BigInt.Denotes stl b zbl ∧
        zacc * zbl ^ e.toNat = zb ^ exp.toNat ∧ (BiPool.At pool stl ⋆ R) ml)
  · rintro ⟨stl, zacc, zbl, hwfL, hExtL, hdacc, hdbL, hInv, hml⟩
    fbranch heNz he0
    · have hePos : 0 < e.toNat := bv64_ne_zero_toNat_pos heNz
      have heShr : (e >>> 1).toNat = e.toNat / 2 := by
        change (e >>> 1#64).toNat = e.toNat / 2
        rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      fjoin_vars (inv := fun acc2 m2 =>
        ∃ (st2 : PoolState) (zacc2 : Int),
          st2.Wf ∧ st.Extends st2 ∧
          BigInt.Denotes st2 acc2 zacc2 ∧ BigInt.Denotes st2 b zbl ∧
          zacc2 * (zbl * zbl) ^ (e.toNat / 2) = zb ^ exp.toNat ∧ (BiPool.At pool st2 ⋆ R) m2)
      · rintro ⟨st2, zacc2, hwf2, hExt2, hdacc2, hdb2, hInv2, hm2⟩
        fsteps_straight
        fjoin_vars (inv := fun b3 m3 =>
          ∃ (st3 : PoolState) (zb3 : Int),
            st3.Wf ∧ st.Extends st3 ∧
            BigInt.Denotes st3 acc2 zacc2 ∧ BigInt.Denotes st3 b3 zb3 ∧
            zacc2 * zb3 ^ (e >>> 1).toNat = zb ^ exp.toNat ∧ (BiPool.At pool st3 ⋆ R) m3)
        · rintro ⟨st3, zb3, hwf3, hExt3, hdacc3, hdb3, hInv3, hm3⟩
          fsteps_straight
          exact hBack acc2 b3 (e >>> 1) m3 (by rw [heShr]; exact Nat.div_lt_self hePos (by decide))
            ⟨st3, zacc2, zb3, hwf3, hExt3, hdacc3, hdb3, hInv3, hm3⟩
        · fbranch hne0 heq0
          · refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, zbl, zbl, R, hwf2, hdb2, hdb2, hm2, ?_⟩
            dsimp only; intro b3 st3 m3 hwf3 hExt23 hb3Res hm3
            have hExt03 := PoolState.Extends.trans hExt2 hExt23
            fbranch hb30 hb3Ne
            · exact hQ 0#64 st3 m3 hwf3 hExt03 (Or.inl rfl) hm3
            · have hb3D : BigInt.Denotes st3 b3 (zbl * zbl) := hb3Res.resolve_left hb3Ne
              exact hJ b3 m3 ⟨st3, zbl * zbl, hwf3, hExt03, BigInt.Denotes.mono hExt23 hdacc2,
                hb3D, by rw [heShr]; exact hInv2, hm3⟩
          · have hdiv0 : e.toNat / 2 = 0 := by
              have := congrArg BitVec.toNat heq0; rw [heShr] at this; exact this
            refine hJ b m2 ⟨st2, zbl, hwf2, hExt2, hdacc2, hdb2, ?_, hm2⟩
            rw [heShr, hdiv0]; rw [hdiv0] at hInv2; simpa using hInv2
      · have hbit : (e &&& 1#64).toNat = e.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
        have hsq : zbl * zbl = zbl ^ 2 := by simp [Int.pow_succ]
        fbranch hodd heven
        · have hmod1 : e.toNat % 2 = 1 := qp_mod2_one fun h0 =>
            hodd (BitVec.eq_of_toNat_eq (by change (e &&& 1#64).toNat = 0; rw [hbit]; exact h0))
          refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
          refine ⟨stl, zacc, zbl, R, hwfL, hdacc, hdbL, hml, ?_⟩
          dsimp only; intro acc2 st2 m2 hwf2 hExtL2 hacc2Res hm2
          have hExt02 := PoolState.Extends.trans hExtL hExtL2
          fbranch hacc0 haccNe
          · exact hQ 0#64 st2 m2 hwf2 hExt02 (Or.inl rfl) hm2
          · have hacc2D : BigInt.Denotes st2 acc2 (zacc * zbl) := hacc2Res.resolve_left haccNe
            refine hJ acc2 m2 ⟨st2, zacc * zbl, hwf2, hExt02, hacc2D,
              BigInt.Denotes.mono hExtL2 hdbL, ?_, hm2⟩
            have hpow : (zbl * zbl) ^ (e.toNat / 2) = zbl ^ (2 * (e.toNat / 2)) := by
              rw [hsq, ← Int.pow_mul]
            have hde : 2 * (e.toNat / 2) + 1 = e.toNat := by
              have hd := Nat.div_add_mod e.toNat 2; rwa [hmod1] at hd
            rw [hpow, Int.mul_assoc, ← Int.pow_succ', hde]
            exact hInv
        · have hmod0 : e.toNat % 2 = 0 := by
            have := congrArg BitVec.toNat heven; simpa [hbit] using this
          refine hJ acc ml ⟨stl, zacc, hwfL, hExtL, hdacc, hdbL, ?_, hml⟩
          have hpow : (zbl * zbl) ^ (e.toNat / 2) = zbl ^ (2 * (e.toNat / 2)) := by
            rw [hsq, ← Int.pow_mul]
          have hde : 2 * (e.toNat / 2) = e.toNat := by
            have hd := Nat.div_add_mod e.toNat 2; rwa [hmod0, Nat.add_zero] at hd
          rw [hpow, hde]; exact hInv
    · have he0N : e.toNat = 0 := bv64_eq_zero_toNat he0
      rw [he0N, Int.pow_zero, Int.mul_one] at hInv
      exact hQ acc stl ml hwfL hExtL (Or.inr (by rw [polyIntPow_eq_pow, ← hInv]; exact hdacc)) hml
  · fsteps_straight
    exact hJ 3#64 base exp m ⟨st, 1, zb, hwf, PoolState.Extends.refl st,
      BigInt.Denotes.one st, hdb, Int.one_mul _, hm⟩

/-! ## 3. Normalization & Canonicalisation (`4`–`5`) -/

/-- `fmpq_poly_normalise(p)`: strips trailing `BI_ZERO` handles and resets `den = 1` if zero. -/
theorem fmpq_poly_normalise_wp (Γ : Env) :
    ∀ xs m Q X, fmpqPolyNormaliseSpec xs m Q X →
      Func.wp Γ fmpq_poly_normalise.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, cs, den, alloc, dP, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, hd, hs, tail, hdnz, hlen, hal, hlt, hden, hdd, hdP, hflat⟩ :=
    fmpqPolyRawAtCap_withDom_unpack hm
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (fperm% hflat)
  have hldPtr : loadVal m i64 p = some cPtr := loadVal_cell64 (fperm% hflat)
  dsimp only [Func.wp, fmpq_poly_normalise, fmpq_poly_normalise_body]
  fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
  fwhile_vars (μ := fun len => len.toNat)
    (inv := fun len ml =>
      ml = m ∧ len.toNat ≤ cs.length ∧
      ∀ i, len.toNat ≤ i → i < cs.length → cs.getD i 0 = 0)
  · rintro ⟨rfl, hle, hzeros⟩
    refine wp_join_state0 (α := Unit) (fun _ ml' =>
      ml' = ml ∧ zPolyNormalise cs = cs.take len.toNat) (fun _ _ ml' hExit => ?_) (fun J hJ => ?_)
    · rcases hExit with ⟨rfl, hnormEq⟩
      obtain ⟨hok1, hm1⟩ := store_cell64 len
        (fperm% hflat : (cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆ _) ml')
      fsteps_straight; refine wp_st hok1 ?_; fsteps_straight
      refine wp_join_state0 (α := Unit) (fun _ m2 =>
        (WithDom (FmpqPolyRawAtCap st p (zPolyNormalise cs)
          (if zPolyNormalise cs = [] then 1 else den) alloc) dP ⋆ R) m2)
        (fun _ _ m2 hm2 => by fsteps_straight; exact hQ _ hm2) (fun J2 hJ2 => ?_)
      fbranch hlen0 hlenNz
      · have h0 : len.toNat = 0 := bv64_eq_zero_toNat hlen0
        have hnormNil : zPolyNormalise cs = [] := by rw [hnormEq, h0]; rfl
        obtain ⟨hok2, hm2⟩ := store_cell64 3#64
          (fperm% hm1 : (cell64 (p + 8#64) hd ⋆ _) (storeMem ml' i64 (p + 16#64) len))
        fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight; refine hJ2 () _ ?_
        simp only [hnormNil, ↓reduceIte]
        have hm2' : (cell64 p cPtr ⋆ cell64 (p + 8#64) 3#64 ⋆
            cell64 (p + 16#64) (BitVec.ofNat 64 ([] : FmpzPoly).length) ⋆
            cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R)
              (storeMem (storeMem ml' i64 (p + 16#64) len) i64 (p + 8#64) 3#64) := by
          have hlenZero : len = 0#64 := hlen0
          have hm2a := hm2; rw [hlenZero] at hm2a; rw [hlenZero]; fperm hm2a
        exact fmpqPolyRawAtCap_withDom_pack (hs := []) (tail := hs ++ tail) (by decide) rfl
          (by simp [hal]) hlt trivial (BigInt.Denotes.one st) hdP hm2'
      · have hpos : 0 < len.toNat := bv64_ne_zero_toNat_pos hlenNz
        have hnormNe : zPolyNormalise cs ≠ [] := by
          intro h; rw [hnormEq, List.take_eq_nil_iff] at h
          rcases h with h1 | h2
          · exact Nat.ne_of_gt hpos h1
          · subst h2; exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hpos hle)
        have hlenBv : len = BitVec.ofNat 64 (zPolyNormalise cs).length := by
          rw [hnormEq, List.length_take_of_le hle]; simp
        have hsplit : hs ++ tail = hs.take len.toNat ++ (hs.drop len.toNat ++ tail) := by
          rw [← List.append_assoc, List.take_append_drop]
        fsteps_straight; refine hJ2 () _ ?_
        simp only [hnormNe, ↓reduceIte]
        have hlenHs : len.toNat ≤ hs.length := hlen.symm ▸ hle
        refine fmpqPolyRawAtCap_withDom_pack (hs := hs.take len.toNat)
          (tail := hs.drop len.toNat ++ tail) hdnz
          (by rw [hnormEq, List.length_take_of_le hlenHs, List.length_take_of_le hle])
          (by rw [List.length_take_of_le hlenHs, List.length_append, List.length_drop,
            ← Nat.add_assoc, Nat.add_sub_of_le hlenHs, hal]) hlt
          (by rw [hnormEq]; exact BigIntListDenotes.take len.toNat hden) hdd hdP ?_
        rw [← hsplit]; rw [hlenBv] at hm1 ⊢; fperm hm1
    · fbranch hgt h0
      · have hpos : 0 < len.toNat := by simp at hgt; exact hgt
        have hidx : (len - 1#64).toNat = len.toNat - 1 := qp_bv64_sub1 hpos
        have hsubCs : len.toNat - 1 < cs.length := qp_sub1_lt_of_le hpos hle
        have hsubHs : len.toNat - 1 < hs.length := hlen.symm ▸ hsubCs
        have hltArr : (len - 1#64).toNat < (hs ++ tail).length :=
          hidx.symm ▸ List.length_append ▸ Nat.lt_of_lt_of_le hsubHs (Nat.le_add_right _ _)
        have hldElem : loadVal ml i64 (cPtr + (len - 1#64) * 8#64) =
            some ((hs ++ tail)[(len - 1#64).toNat]'hltArr) :=
          qp_array64_load_idx hltArr (fperm% hflat)
        have hgetHs : (hs ++ tail)[(len - 1#64).toNat]'hltArr = hs[len.toNat - 1]'hsubHs := by
          rw [List.getElem_append_left (hidx.symm ▸ hsubHs)]; congr 1
        have hdenLast : BigInt.Denotes st (hs[len.toNat - 1]'hsubHs) (cs[len.toNat - 1]'hsubCs) :=
          BigIntListDenotes.getElem hden (len.toNat - 1) hsubHs hsubCs
        fsteps_straight; refine wp_ld hldPtr ?_; fsteps_straight; refine wp_ld hldElem ?_
        fsteps_straight
        fbranch hzero hnz
        · rw [hgetHs] at hzero
          have hcs0 : cs[len.toNat - 1]'hsubCs = 0 :=
            (BigInt.Denotes.eq_one_iff hdenLast).mp hzero
          fsteps_straight
          refine hBack (len - 1#64) ml (by rw [hidx]; exact Nat.sub_lt hpos Nat.zero_lt_one)
            ⟨rfl, by rw [hidx]; exact qp_sub1_le hle, fun i hi1 hi2 => ?_⟩
          rw [hidx] at hi1
          by_cases he : i = len.toNat - 1
          · subst he; rw [list_getD_lt hsubCs]; exact hcs0
          · exact hzeros i (qp_le_of_sub1_le_ne hpos hi1 he) hi2
        · rw [hgetHs] at hnz
          have hcsNz : cs.getD (len.toNat - 1) 0 ≠ 0 := by
            rw [list_getD_lt hsubCs]
            exact fun h0 => hnz ((BigInt.Denotes.eq_one_iff hdenLast).mpr h0)
          fsteps_straight; exact hJ () ml ⟨rfl, zPolyNormalise_eq_take hle hzeros (Or.inr hcsNz)⟩
      · have hlen0 : len.toNat = 0 := by simp at h0; exact h0
        fsteps_straight; exact hJ () ml ⟨rfl, zPolyNormalise_eq_take hle hzeros (Or.inl hlen0)⟩
  · fsteps_straight
    have hcsToNat : (BitVec.ofNat 64 cs.length).toNat = cs.length :=
      qp_ofNat_58 (hlen ▸ hal ▸ Nat.le_add_right hs.length tail.length) hlt
    exact hJ (BitVec.ofNat 64 cs.length) m
      ⟨rfl, by rw [hcsToNat]; exact Nat.le_refl _,
        fun i h1 h2 => absurd h2 (Nat.not_lt.mpr (hcsToNat ▸ h1))⟩

private theorem qp_can_set_den_drop {st st' : PoolState} {hsI hs0 : List (BitVec 64)}
    {csDst : FmpzPoly} {idx : Nat} {vH : BitVec 64}
    (hExt : st.Extends st') (hidx : idx < hsI.length) (hcs : idx < csDst.length)
    (_hlen0 : hs0.length = hsI.length)
    (hden : BigIntListDenotes st (hsI.take idx) (csDst.take idx))
    (hdrop : hsI.drop idx = hs0.drop idx)
    (hv : BigInt.Denotes st' vH (csDst[idx]'hcs)) :
    BigIntListDenotes st' ((hsI.set idx vH).take (idx + 1)) (csDst.take (idx + 1)) ∧
    (hsI.set idx vH).drop (idx + 1) = hs0.drop (idx + 1) := by
  constructor
  · rw [List.take_succ_eq_append_getElem (by simp; exact hidx),
        List.take_succ_eq_append_getElem hcs, List.getElem_set_self,
        List.take_set_of_le (Nat.le_refl _)]
    exact BigIntListDenotes.append (BigIntListDenotes.mono hExt hden) ⟨hv, trivial⟩
  · rw [List.drop_set_of_lt (Nat.lt_succ_self idx),
      show hsI.drop (idx + 1) = (hsI.drop idx).drop 1 by rw [List.drop_drop],
      show hs0.drop (idx + 1) = (hs0.drop idx).drop 1 by rw [List.drop_drop], hdrop]

private theorem qp_can_load_drop {st st' : PoolState} {p cPtr : BitVec 64}
    {hsI hs0 tail : List (BitVec 64)} {cs : FmpzPoly} {idx : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hilt : idx.toNat < cs.length) (hhsI : hsI.length = cs.length)
    (hhs0 : hs0.length = cs.length) (hden0 : BigIntListDenotes st hs0 cs)
    (hdrop : hsI.drop idx.toNat = hs0.drop idx.toNat)
    (hm : (cell64 p cPtr ⋆ array64 cPtr (hsI ++ tail) ⋆ R) m) :
    loadVal m i64 p = some cPtr ∧
    loadVal m i64 (cPtr + idx * 8#64) = some (hs0[idx.toNat]'(hhs0.symm ▸ hilt)) ∧
    BigInt.Denotes st' (hs0[idx.toNat]'(hhs0.symm ▸ hilt)) (cs[idx.toNat]'hilt) := by
  have hiI : idx.toNat < hsI.length := hhsI.symm ▸ hilt
  have hi0 : idx.toNat < hs0.length := hhs0.symm ▸ hilt
  have hltArr : idx.toNat < (hsI ++ tail).length :=
    List.length_append ▸ Nat.lt_of_lt_of_le hiI (Nat.le_add_right _ _)
  have hget : (hsI ++ tail)[idx.toNat]'hltArr = hs0[idx.toNat]'hi0 := by
    rw [List.getElem_append_left hiI]
    have h1 : (hsI.drop idx.toNat)[0]'(by rw [List.length_drop]; exact Nat.sub_pos_of_lt hiI) =
        (hs0.drop idx.toNat)[0]'(by rw [List.length_drop]; exact Nat.sub_pos_of_lt hi0) := by
      simp [hdrop]
    simpa using h1
  refine ⟨loadVal_cell64 (fperm% hm),
    by rw [← hget]; exact qp_array64_load_idx hltArr (fperm% hm),
    BigIntListDenotes.getElem (BigIntListDenotes.mono hExt hden0) idx.toNat hi0 hilt⟩

private theorem qp_can_fail_slot {pool p cPtr hd : BitVec 64} {st : PoolState}
    {n alloc : Nat} {ws : List (BitVec 64)} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n ≤ alloc) (hws : ws.length = alloc) (hlt : alloc < 2 ^ 58)
    (hdP : ∀ k, dP k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (BiPool.At pool st ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      array64 cPtr ws ⋆ R) m) :
    (BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap p alloc) dP ⋆ R) m := by
  have h := fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := hd)
    (n := n) (alloc := alloc) (ws := ws) (D := dP) (m := m) hn hws hlt hdP (fperm% hm)
  fperm h

/-- `fmpq_poly_canonicalise(pool, p) -> {0, 1}` preserving exact `alloc` and domain `dP`. -/
theorem fmpq_poly_canonicalise_cap_wp (Γ : Env)
    (hNorm : Γ.Has "fmpq_poly_normalise" fmpqPolyNormaliseSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpqPolyCanonicaliseCapSpec xs m Q X →
      Func.wp Γ fmpq_poly_canonicalise.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, cs, den, alloc, dP, R, hwf, hm, hQ⟩
  let P : FmpqPoly := qPolyNormalise (cs.map fun (c : Int) => (c : Rat) / (den : Rat))
  dsimp only [Func.wp, fmpq_poly_canonicalise, fmpq_poly_canonicalise_body]
  refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st, cs, den, alloc, dP, BiPool.At pool st ⋆ R, hwf, fperm% hm, ?_⟩
  dsimp only; intro m1 hm1
  let cs0 := zPolyNormalise cs
  let den0 : Int := if cs0 = [] then 1 else den
  have hP0 : P = qPolyNormalise (cs0.map fun (c : Int) => (c : Rat) / (den0 : Rat)) := by
    by_cases h0 : cs0 = []
    · simp only [P, cs0, den0, h0, ↓reduceIte, List.map_nil, qPolyNormalise]
      apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) qPolyIsNormal_nil
      intro i
      rw [qPolyNormalise_getD, qPolyDivMap_getD]
      have hci : cs.getD i 0 = 0 := by
        dsimp only [cs0] at h0; rw [← zPolyNormalise_getD, h0]; rfl
      rw [hci]; change (0 : Rat) / (den : Rat) = 0; rw [Rat.div_def, Rat.zero_mul]
    · simp only [P, cs0, den0, h0, ↓reduceIte]
      apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_normalise _)
      intro i
      rw [qPolyNormalise_getD, qPolyNormalise_getD, qPolyDivMap_getD, qPolyDivMap_getD,
          zPolyNormalise_getD]
  obtain ⟨cPtr, hd0, hs0, tail0, hdnz0, hlen0, hal0, hlt0, hden0, hdd0, hdP0, hflat1⟩ :=
    fmpqPolyRawAtCap_withDom_unpack hm1
  have hlen0' : hs0.length = cs0.length := hlen0
  have hldDen0 : loadVal m1 i64 (p + 8#64) = some hd0 := loadVal_cell64 (fperm% hflat1)
  fsteps_straight; refine wp_ld hldDen0 ?_; fsteps_straight
  fbranch hdenZero hdenNz
  · exact absurd ((BigInt.Denotes.eq_one_iff hdd0).mp hdenZero) hdnz0
  have hldLen0 : loadVal m1 i64 (p + 16#64) = some (BitVec.ofNat 64 cs0.length) :=
    loadVal_cell64 (fperm% hflat1)
  fsteps_straight; refine wp_ld hldLen0 ?_; fsteps_straight
  fbranch hlenZero hlenNz
  · have hcs0LeAl : cs0.length ≤ alloc := hlen0 ▸ hal0 ▸ Nat.le_add_right hs0.length tail0.length
    have hcs0Nil : cs0 = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hlenZero
      rwa [qp_ofNat_58 hcs0LeAl hlt0] at this)
    obtain ⟨hok, hm2⟩ := store_cell64 3#64 (fperm% hflat1 : (cell64 (p + 8#64) hd0 ⋆ _) m1)
    fsteps_straight; refine wp_st_imm hok ?_; fsteps_straight
    have hPnil : P = qPolyOfZPoly [] 1 := by rw [hP0, hcs0Nil]; rfl
    have hpack : (WithDom (FmpqPolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R))
        (storeMem m1 i64 (p + 8#64) 3#64) :=
      fmpqPolyAtCap_withDom_pack (st := st) (p := p) (cPtr := cPtr) (hd := 3#64)
        (cs := []) (den := 1) (P := P) (hs := []) (tail := hs0 ++ tail0) (alloc := alloc) (D := dP)
        (by decide) rfl (fun _ => rfl) (fun h => absurd rfl h) hPnil rfl (by simp [hal0]) hlt0
        trivial (BigInt.Denotes.one st) hdP0
        (by have hm2' := hm2; rw [show cs0.length = 0 by rw [hcs0Nil]; rfl] at hm2'; fperm hm2')
    exact (hQ 1#64 st _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl (fperm% hpack)
  -- cs0 ≠ []
  have hcs0LeAl : cs0.length ≤ alloc := hlen0 ▸ hal0 ▸ Nat.le_add_right hs0.length tail0.length
  have hcs0Ne : cs0 ≠ [] := fun h => hlenNz (by rw [h]; rfl)
  have hcs0Nat : (BitVec.ofNat 64 cs0.length).toNat = cs0.length := qp_ofNat_58 hcs0LeAl hlt0
  -- Join point after optional sign flip (now den > 0)
  refine wp_join_state0 (α := Unit) (fun _ m2 =>
    ∃ (st2 : PoolState) (cs1 : FmpzPoly) (den1 : Nat) (hd1 : BitVec 64) (hs1 : List (BitVec 64)),
      st2.Wf ∧ st.Extends st2 ∧
      0 < den1 ∧ zPolyIsNormal cs1 ∧ cs1 ≠ [] ∧ cs1.length = cs0.length ∧
      P = qPolyOfZPoly cs1 den1 ∧
      hs1.length = cs1.length ∧ hs1.length + tail0.length = alloc ∧
      BigIntListDenotes st2 hs1 cs1 ∧ BigInt.Denotes st2 hd1 (den1 : Int) ∧
      (BiPool.At pool st2 ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd1 ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs1 ++ tail0) ⋆ R) m2)
    (fun _ _ m2 hm2 => ?_) (fun J hJ => ?_)
  · rcases hm2 with ⟨st2, cs1, den1, hd1, hs1, hwf2, hExt2, hdp1, hn1, hne1, hcs1Len, hP1,
      hlen1, hal1, hden1, hdd1, hflat2⟩
    have hcs1LeAl : cs1.length ≤ alloc := hlen1 ▸ hal1 ▸ Nat.le_add_right hs1.length tail0.length
    have hcs1Nat : (BitVec.ofNat 64 cs1.length).toNat = cs1.length := qp_ofNat_58 hcs1LeAl hlt0
    have hldDen1 : loadVal m2 i64 (p + 8#64) = some hd1 := loadVal_cell64 (fperm% hflat2)
    fsteps_straight; refine wp_ld hldDen1 ?_; fsteps_straight
    fbranch hdenOne hdenNeOne
    · have hd1Eq : den1 = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdd1).mp hdenOne)
      have hpack : (WithDom (FmpqPolyAtCap st2 p P alloc) dP ⋆ (BiPool.At pool st2 ⋆ R)) m2 :=
        fmpqPolyAtCap_withDom_pack (st := st2) (p := p) (cPtr := cPtr) (hd := hd1)
          (cs := cs1) (den := den1) (P := P) (hs := hs1) (tail := tail0) (alloc := alloc) (D := dP)
          hdp1 hn1 (fun h => absurd h hne1) (fun _ => by rw [hd1Eq]; exact Nat.gcd_one_right _)
          hP1 hlen1 hal1 hlt0 hden1 hdd1 hdP0 (fperm% hflat2)
      fsteps_straight; exact (hQ 1#64 st2 m2 (Or.inr rfl) hwf2 hExt2).1 rfl (fperm% hpack)
    -- Loop to compute g = gcd(den1, content(cs1))
    fsteps_straight; refine wp_ld hldDen1 ?_; fsteps_straight
    fwhile_vars (μ := fun _ i => cs1.length - i.toNat)
      (inv := fun gH i ml =>
        ∃ (stl : PoolState) (g : Nat),
          stl.Wf ∧ st2.Extends stl ∧ i.toNat ≤ cs1.length ∧ 0 < g ∧
          g = (cs1.take i.toNat).foldl (fun acc c => Nat.gcd acc c.natAbs) den1 ∧
          BigInt.Denotes stl gH (g : Int) ∧
          (BiPool.At pool stl ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd1 ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs1 ++ tail0) ⋆ R) ml)
    · rintro ⟨stl, g, hwfL, hExtL, hile, hgPos, hgEq, hdg, hml⟩
      have hExt0L := PoolState.Extends.trans hExt2 hExtL
      have hldLen1 : loadVal ml i64 (p + 16#64) = some (BitVec.ofNat 64 cs1.length) :=
        loadVal_cell64 (fperm% hml)
      fsteps_straight; refine wp_ld hldLen1 ?_; fsteps_straight
      fbranch hilt hige
      · rw [hcs1Nat] at hilt
        have hiHs1 : i.toNat < hs1.length := hlen1.symm ▸ hilt
        have hldP : loadVal ml i64 p = some cPtr := loadVal_cell64 (fperm% hml)
        have hltArr : i.toNat < (hs1 ++ tail0).length :=
          List.length_append ▸ Nat.lt_of_lt_of_le hiHs1 (Nat.le_add_right _ _)
        have hldCi : loadVal ml i64 (cPtr + i * 8#64) = some ((hs1 ++ tail0)[i.toNat]'hltArr) :=
          qp_array64_load_idx hltArr (fperm% hml)
        have hgetHs : (hs1 ++ tail0)[i.toNat]'hltArr = hs1[i.toNat]'hiHs1 :=
          List.getElem_append_left hiHs1
        have hciDen : BigInt.Denotes stl (hs1[i.toNat]'hiHs1) (cs1[i.toNat]'hilt) :=
          BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hden1) i.toNat hiHs1 hilt
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := qp_bv64_add1 hilt hcs1LeAl hlt0
        have hfoldNext : (cs1.take (i.toNat + 1)).foldl (fun acc c => Nat.gcd acc c.natAbs) den1 =
            Nat.gcd g (cs1[i.toNat]'hilt).natAbs := by
          rw [List.take_succ_eq_append_getElem hilt, List.foldl_append, ← hgEq]; rfl
        fsteps_straight; refine wp_ld hldP ?_; fsteps_straight; refine wp_ld hldCi ?_
        fsteps_straight
        fjoin_vars (inv := fun gNext mNext =>
          ∃ (stN : PoolState) (gN : Nat),
            stN.Wf ∧ st2.Extends stN ∧ 0 < gN ∧
            gN = (cs1.take (i.toNat + 1)).foldl (fun acc c => Nat.gcd acc c.natAbs) den1 ∧
            BigInt.Denotes stN gNext (gN : Int) ∧
            (BiPool.At pool stN ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) hd1 ⋆
             cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
             cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs1 ++ tail0) ⋆ R) mNext)
        · rintro ⟨stN, gN, hwfN, hExtN, hgNPos, hgNEq, hdgN, hmN⟩
          fsteps_straight
          exact hBack gNext (i + 1#64) mNext (by rw [hi1]; exact qp_sub_dec hilt)
            ⟨stN, gN, hwfN, hExtN, by rw [hi1]; exact hilt, hgNPos,
              by rw [hi1]; exact hgNEq, hdgN, hmN⟩
        · fbranch hciNz hciZero
          · rw [hgetHs] at hciNz ⊢
            refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
            refine ⟨stl, (g : Int), cs1[i.toNat]'hilt, _, hwfL, hdg, hciDen, fperm% hml, ?_⟩
            dsimp only; intro g2 st3 m3 hwf3 hExtL3 hg2Res hm3
            have hExt23 := PoolState.Extends.trans hExtL hExtL3
            have hExt03 := PoolState.Extends.trans hExt2 hExt23
            fbranch hgOom hgOk
            · have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st3 ⋆ R)) m3 :=
                fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := hd1)
                  (n := cs1.length) (alloc := alloc) (ws := hs1 ++ tail0) (D := dP)
                  hcs1LeAl (by simp [hal1]) hlt0 hdP0 (fperm% hm3)
              exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl (fperm% hslot)
            · have hg2Den : BigInt.Denotes st3 g2 (Nat.gcd g (cs1[i.toNat]'hilt).natAbs : Int) := by
                have h := hg2Res.resolve_left hgOk
                simpa [Int.natAbs_natCast] using h
              fbranch hgOne hgNeOne
              · have hg1 : Nat.gcd g (cs1[i.toNat]'hilt).natAbs = 1 :=
                  Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hg2Den).mp hgOne)
                have hgcdAll : Nat.gcd (zPolyContent cs1) den1 = 1 := by
                  have hdvd : Nat.gcd (zPolyContent cs1) den1 ∣
                      (cs1.take (i.toNat + 1)).foldl (fun acc c => Nat.gcd acc c.natAbs) den1 := by
                    rw [zPolyContent_foldl_gcd]
                    have hdvdTake : zPolyContent cs1 ∣ zPolyContent (cs1.take (i.toNat + 1)) :=
                      dvd_zPolyContent_of_forall fun c hc =>
                        zPolyContent_dvd_mem (List.mem_of_mem_take hc)
                    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hdvdTake)
                      (Nat.gcd_dvd_right _ _)
                  rw [hfoldNext, hg1] at hdvd
                  exact Nat.eq_one_of_dvd_one hdvd
                have hpack :
                    (WithDom (FmpqPolyAtCap st3 p P alloc) dP ⋆ (BiPool.At pool st3 ⋆ R)) m3 :=
                  fmpqPolyAtCap_withDom_pack (st := st3) (p := p) (cPtr := cPtr)
                    (hd := hd1) (cs := cs1) (den := den1) (P := P) (hs := hs1) (tail := tail0)
                    (alloc := alloc) (D := dP) hdp1 hn1 (fun h => absurd h hne1) (fun _ => hgcdAll)
                    hP1 hlen1 hal1 hlt0 (BigIntListDenotes.mono hExt23 hden1)
                    (BigInt.Denotes.mono hExt23 hdd1) hdP0 (fperm% hm3)
                exact (hQ 1#64 st3 m3 (Or.inr rfl) hwf3 hExt03).1 rfl (fperm% hpack)
              · have hg2Pos : 0 < Nat.gcd g (cs1[i.toNat]'hilt).natAbs :=
                  Nat.pos_of_ne_zero fun h => (Nat.ne_of_gt hgPos) (Nat.gcd_eq_zero_iff.mp h).1
                exact hJ g2 m3 ⟨st3, Nat.gcd g (cs1[i.toNat]'hilt).natAbs, hwf3, hExt23, hg2Pos,
                  hfoldNext.symm, hg2Den, fperm% hm3⟩
          · rw [hgetHs] at hciZero
            have hci0 : cs1[i.toNat]'hilt = 0 := (BigInt.Denotes.eq_one_iff hciDen).mp hciZero
            refine hJ gH ml ⟨stl, g, hwfL, hExtL, hgPos, ?_, hdg, hml⟩
            rw [hfoldNext, hci0]; simp
      · rw [hcs1Nat] at hige
        have hiEq : i.toNat = cs1.length := Nat.le_antisymm hile hige
        rw [hiEq, List.take_length, zPolyContent_foldl_gcd] at hgEq
        -- g = Nat.gcd (zPolyContent cs1) den1; now divide p->den and coeffs by g
        have hcan := fmpq_poly_canonicalise_div hdp1 hn1 hne1
        dsimp only at hcan
        obtain ⟨_, hden'Pos, hcs'Norm, hcs'Ne, hgcd1', hP'⟩ := hcan
        have hldD : loadVal ml i64 (p + 8#64) = some hd1 := loadVal_cell64 (fperm% hml)
        fsteps_straight; refine wp_ld hldD ?_; fsteps_straight
        refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (den1 : Int), (g : Int), 0#64, _, hwfL, BigInt.Denotes.mono hExtL hdd1, hdg,
          by simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte]
             fperm hml, ?_⟩
        dsimp only; intro ndH _ st3 m3 hwf3 hExtL3 hdivRes hm3
        simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm3
        have hExt23 := PoolState.Extends.trans hExtL hExtL3
        have hExt03 := PoolState.Extends.trans hExt2 hExt23
        fbranch hndOom hndOk
        · have hslot : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st3 ⋆ R)) m3 :=
            fmpqPolySlotCap_withDom_pack (p := p) (cPtr := cPtr) (hd := hd1)
              (n := cs1.length) (alloc := alloc) (ws := hs1 ++ tail0) (D := dP)
              hcs1LeAl (by simp [hal1]) hlt0 hdP0 (fperm% hm3)
          exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl (fperm% hslot)
        · have hndDen : BigInt.Denotes st3 ndH ((den1 / g : Nat) : Int) := by
            rcases hdivRes with h | ⟨_, hqd, _⟩
            · exact absurd h hndOk
            · have heq : (den1 : Int).ediv (g : Int) = ((den1 / g : Nat) : Int) := rfl
              rwa [heq] at hqd
          obtain ⟨hstD, hm4⟩ := store_cell64 ndH (fperm% hm3 : (cell64 (p + 8#64) hd1 ⋆ _) m3)
          fsteps_straight; refine wp_st hstD ?_; fsteps_straight
          let cs' := cs1.map fun c => c.ediv (g : Int)
          fwhile_vars (μ := fun j => cs1.length - j.toNat)
            (inv := fun j mj =>
              ∃ (stj : PoolState) (hsJ : List (BitVec 64)),
                stj.Wf ∧ st3.Extends stj ∧ j.toNat ≤ cs1.length ∧ hsJ.length = cs1.length ∧
                BigIntListDenotes stj (hsJ.take j.toNat) (cs'.take j.toNat) ∧
                hsJ.drop j.toNat = hs1.drop j.toNat ∧
                (BiPool.At pool stj ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ndH ⋆
                 cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
                 cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                 array64 cPtr (hsJ ++ tail0) ⋆ R) mj)
          · rintro ⟨stj, hsJ, hwfJ, hExt3J, hjle, hhsJLen, hdenJ, hdropJ, hmj⟩
            have hExt0J := PoolState.Extends.trans hExt03 hExt3J
            have hldL : loadVal mj i64 (p + 16#64) = some (BitVec.ofNat 64 cs1.length) :=
              loadVal_cell64 (fperm% hmj)
            fsteps_straight; refine wp_ld hldL ?_; fsteps_straight
            fbranch hjlt hjge
            · rw [hcs1Nat] at hjlt
              have hjHsJ : j.toNat < hsJ.length := hhsJLen.symm ▸ hjlt
              have hjHs1 : j.toNat < hs1.length := hlen1.symm ▸ hjlt
              have hhalJ : hsJ.length + tail0.length = alloc := hhsJLen ▸ hlen1 ▸ hal1
              obtain ⟨hldP, hldCi, hciDen⟩ := qp_can_load_drop (m := mj)
                (PoolState.Extends.trans hExt23 hExt3J) hjlt hhsJLen hlen1 hden1 hdropJ
                (fperm% hmj)
              have hj1 : (j + 1#64).toNat = j.toNat + 1 := qp_bv64_add1 hjlt hcs1LeAl hlt0
              fsteps_straight; refine wp_ld hldP ?_; fsteps_straight; refine wp_ld hldCi ?_
              fsteps_straight
              refine wp_join_state0 (α := Unit) (fun _ mN =>
                ∃ (stN : PoolState) (hsN : List (BitVec 64)),
                  stN.Wf ∧ st3.Extends stN ∧ hsN.length = cs1.length ∧
                  BigIntListDenotes stN (hsN.take (j.toNat + 1)) (cs'.take (j.toNat + 1)) ∧
                  hsN.drop (j.toNat + 1) = hs1.drop (j.toNat + 1) ∧
                  (BiPool.At pool stN ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ndH ⋆
                   cell64 (p + 16#64) (BitVec.ofNat 64 cs1.length) ⋆
                   cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                   array64 cPtr (hsN ++ tail0) ⋆ R) mN)
                (fun _ _ mN hmN => by
                  rcases hmN with ⟨stN, hsN, hwfN, hExtN, hhsNLen, hdenN, hdropN, hmN'⟩
                  fsteps_straight
                  exact hBack (j + 1#64) mN (by rw [hj1]; exact qp_sub_dec hjlt)
                    ⟨stN, hsN, hwfN, hExtN, by rw [hj1]; exact hjlt, hhsNLen,
                     by rw [hj1]; exact hdenN, by rw [hj1]; exact hdropN, hmN'⟩)
                (fun J2 hJ2 => ?_)
              fbranch hciNz hciZero
              · refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
                refine ⟨stj, cs1[j.toNat]'hjlt, (g : Int), 0#64, _, hwfJ, hciDen,
                  BigInt.Denotes.mono (PoolState.Extends.trans hExtL3 hExt3J) hdg,
                  by simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte];
                     fperm hmj, ?_⟩
                dsimp only; intro qH _ st4 m4 hwf4 hExtJ4 hdivQ hm4
                simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm4
                have hExt34 := PoolState.Extends.trans hExt3J hExtJ4
                have hExt04 := PoolState.Extends.trans hExt03 hExt34
                fbranch hqOom hqOk
                · exact (hQ 0#64 st4 m4 (Or.inl rfl) hwf4 hExt04).2 rfl
                    (qp_can_fail_slot (n := cs1.length) (ws := hsJ ++ tail0) (m := m4)
                      hcs1LeAl (by simp [hhalJ]) hlt0 hdP0 (fperm% hm4))
                · have hqDen : BigInt.Denotes st4 qH ((cs1[j.toNat]'hjlt).ediv (g : Int)) := by
                    rcases hdivQ with h | ⟨_, hqd, _⟩
                    · exact absurd h hqOk
                    · exact hqd
                  have hltArr : j.toNat < (hsJ ++ tail0).length :=
                    List.length_append ▸ Nat.lt_of_lt_of_le hjHsJ (Nat.le_add_right _ _)
                  have hldP4 : loadVal m4 i64 p = some cPtr := loadVal_cell64 (fperm% hm4)
                  obtain ⟨hstQ, hm5⟩ := qp_array64_store_idx (i := j) (v := qH) hltArr
                    (fperm% hm4 : (array64 cPtr (hsJ ++ tail0) ⋆ _) m4)
                  rw [List.set_append_left j.toNat qH hjHsJ] at hm5
                  obtain ⟨hdenN, hdropN⟩ := qp_can_set_den_drop
                    hExtJ4 hjHsJ (by rw [List.length_map]; exact hjlt)
                    (hlen1.trans hhsJLen.symm) hdenJ hdropJ (by simpa [cs'] using hqDen)
                  fsteps_straight; refine wp_ld hldP4 ?_; fsteps_straight; refine wp_st hstQ ?_
                  fsteps_straight
                  exact hJ2 () _ ⟨st4, hsJ.set j.toNat qH, hwf4, hExt34, by simp [hhsJLen],
                    hdenN, hdropN, fperm% hm5⟩
              · have hci0 : cs1[j.toNat]'hjlt = 0 := (BigInt.Denotes.eq_one_iff hciDen).mp hciZero
                refine hJ2 () mj ⟨stj, hsJ, hwfJ, hExt3J, hhsJLen, ?_, ?_, hmj⟩
                · rw [List.take_succ_eq_append_getElem hjHsJ,
                      List.take_succ_eq_append_getElem (by rw [List.length_map]; exact hjlt)]
                  have hgetJ' : hsJ[j.toNat]'hjHsJ = 1#64 := by
                    have h1 : (hsJ.drop j.toNat)[0]'(by
                        rw [List.length_drop]; exact Nat.sub_pos_of_lt hjHsJ) =
                        (hs1.drop j.toNat)[0]'(by
                          rw [List.length_drop]; exact Nat.sub_pos_of_lt hjHs1) := by
                      simp [hdropJ]
                    simpa [hciZero] using h1
                  rw [hgetJ']
                  refine BigIntListDenotes.append hdenJ ⟨?_, trivial⟩
                  simp only [cs', List.getElem_map, hci0]
                  rw [show (0 : Int).ediv (g : Int) = 0 from Int.zero_ediv _]
                  exact BigInt.Denotes.zero stj
                · have := congrArg (List.drop 1) hdropJ
                  simpa [List.drop_drop, Nat.add_comm] using this
            · rw [hcs1Nat] at hjge
              have hjEq : j.toNat = cs1.length := Nat.le_antisymm hjle hjge
              rw [hjEq, List.take_of_length_le (Nat.le_of_eq hhsJLen),
                  List.take_of_length_le (by simp [cs'])] at hdenJ
              have hpack :
                  (WithDom (FmpqPolyAtCap stj p P alloc) dP ⋆ (BiPool.At pool stj ⋆ R)) mj :=
                fmpqPolyAtCap_withDom_pack (st := stj) (p := p) (cPtr := cPtr)
                  (hd := ndH) (cs := cs') (den := den1 / g) (P := P) (hs := hsJ) (tail := tail0)
                  (alloc := alloc) (D := dP)
                  (by rw [hgEq]; exact hden'Pos) (by dsimp only [cs']; rw [hgEq]; exact hcs'Norm)
                  (fun h => absurd h (by dsimp only [cs']; rw [hgEq]; exact hcs'Ne))
                  (fun _ => by dsimp only [cs']; rw [hgEq]; exact hgcd1')
                  (by dsimp only [cs']; rw [hP1, hgEq]; exact hP'.symm)
                  (by simp [cs', hhsJLen]) (hhsJLen ▸ hlen1 ▸ hal1) hlt0 hdenJ
                  (BigInt.Denotes.mono hExt3J hndDen) hdP0
                  (by simp only [cs', List.length_map]; fperm hmj)
              fsteps_straight
              exact (hQ 1#64 stj mj (Or.inr rfl) hwfJ hExt0J).1 rfl (fperm% hpack)
          · fsteps_straight
            exact hJ 0#64 _ ⟨st3, hs1, hwf3, PoolState.Extends.refl st3, Nat.zero_le _, hlen1,
              by simp [BigIntListDenotes], by simp, fperm% hm4⟩
    · fsteps_straight
      exact hJ hd1 0#64 m2 ⟨st2, den1, hwf2, PoolState.Extends.refl st2, Nat.zero_le _, hdp1,
        by simp, hdd1, hflat2⟩
  · -- Optional sign flip when den0 < 0
    fsteps_straight; refine wp_ld hldDen0 ?_; fsteps_straight
    refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st, den0, _, hwf, hdd0, fperm% hflat1, ?_⟩
    dsimp only
    fbranch hnegTrue hnegFalse
    · have hdenNeg : den0 < 0 := by
        by_cases hlt : den0 < 0
        · exact hlt
        · simp [hlt] at hnegTrue
      have hldD : loadVal m1 i64 (p + 8#64) = some hd0 := loadVal_cell64 (fperm% hflat1)
      fsteps_straight; refine wp_ld hldD ?_; fsteps_straight
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, den0, _, hwf, hdd0, fperm% hflat1, ?_⟩
      dsimp only; intro ndH st2 m2 hwf2 hExt02 hndRes hm2
      fbranch hndOom hndOk
      · exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl
          (qp_can_fail_slot (n := cs0.length) (ws := hs0 ++ tail0) (m := m2)
            hcs0LeAl (by simp [hal0]) hlt0 hdP0 (fperm% hm2))
      · have hndDen : BigInt.Denotes st2 ndH (-den0) := hndRes.resolve_left hndOk
        obtain ⟨hstD, hm3⟩ := store_cell64 ndH (fperm% hm2 : (cell64 (p + 8#64) hd0 ⋆ _) m2)
        fsteps_straight; refine wp_st hstD ?_; fsteps_straight
        let csNeg := cs0.map (- ·)
        fwhile_vars (μ := fun i => cs0.length - i.toNat)
          (inv := fun i mi =>
            ∃ (sti : PoolState) (hsI : List (BitVec 64)),
              sti.Wf ∧ st2.Extends sti ∧ i.toNat ≤ cs0.length ∧ hsI.length = cs0.length ∧
              BigIntListDenotes sti (hsI.take i.toNat) (csNeg.take i.toNat) ∧
              hsI.drop i.toNat = hs0.drop i.toNat ∧
              (BiPool.At pool sti ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ndH ⋆
               cell64 (p + 16#64) (BitVec.ofNat 64 cs0.length) ⋆
               cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
               array64 cPtr (hsI ++ tail0) ⋆ R) mi)
        · rintro ⟨sti, hsI, hwfI, hExt2I, hile, hhsILen, hdenI, hdropI, hmi⟩
          have hExt0I := PoolState.Extends.trans hExt02 hExt2I
          have hldL : loadVal mi i64 (p + 16#64) = some (BitVec.ofNat 64 cs0.length) :=
            loadVal_cell64 (fperm% hmi)
          fsteps_straight; refine wp_ld hldL ?_; fsteps_straight
          fbranch hilt hige
          · rw [hcs0Nat] at hilt
            have hiHsI : i.toNat < hsI.length := hhsILen.symm ▸ hilt
            have hhalI : hsI.length + tail0.length = alloc := hhsILen ▸ hlen0' ▸ hal0
            obtain ⟨hldP, hldCi, hciDen⟩ := qp_can_load_drop (m := mi) hExt0I hilt hhsILen hlen0'
              hden0 hdropI (fperm% hmi)
            fsteps_straight; refine wp_ld hldP ?_; fsteps_straight; refine wp_ld hldCi ?_
            fsteps_straight
            refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨sti, cs0[i.toNat]'hilt, _, hwfI, hciDen, fperm% hmi, ?_⟩
            dsimp only; intro ciH st3 m3 hwf3 hExtI3 hciRes hm3'
            have hExt23 := PoolState.Extends.trans hExt2I hExtI3
            have hExt03 := PoolState.Extends.trans hExt02 hExt23
            fbranch hciOom hciOk
            · exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl
                (qp_can_fail_slot (n := cs0.length) (ws := hsI ++ tail0) (m := m3)
                  hcs0LeAl (by simp [hhalI]) hlt0 hdP0 (fperm% hm3'))
            · have hciNegDen : BigInt.Denotes st3 ciH (-(cs0[i.toNat]'hilt)) :=
                hciRes.resolve_left hciOk
              have hltArr : i.toNat < (hsI ++ tail0).length :=
                List.length_append ▸ Nat.lt_of_lt_of_le hiHsI (Nat.le_add_right _ _)
              have hldP3 : loadVal m3 i64 p = some cPtr := loadVal_cell64 (fperm% hm3')
              obtain ⟨hstC, hm4⟩ := qp_array64_store_idx (i := i) (v := ciH) hltArr
                (fperm% hm3' : (array64 cPtr (hsI ++ tail0) ⋆ _) m3)
              rw [List.set_append_left i.toNat ciH hiHsI] at hm4
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := qp_bv64_add1 hilt hcs0LeAl hlt0
              obtain ⟨hdenN, hdropN⟩ := qp_can_set_den_drop
                hExtI3 hiHsI (by rw [List.length_map]; exact hilt)
                (hlen0'.trans hhsILen.symm) hdenI hdropI (by simpa [csNeg] using hciNegDen)
              fsteps_straight; refine wp_ld hldP3 ?_; fsteps_straight; refine wp_st hstC ?_
              fsteps_straight
              exact hBack (i + 1#64) _ (by rw [hi1]; exact qp_sub_dec hilt)
                ⟨st3, hsI.set i.toNat ciH, hwf3, hExt23,
                by rw [hi1]; exact hilt, by simp [hhsILen], by rw [hi1]; exact hdenN,
                by rw [hi1]; exact hdropN, fperm% hm4⟩
          · rw [hcs0Nat] at hige
            have hiEq : i.toNat = cs0.length := Nat.le_antisymm hile hige
            rw [hiEq, List.take_of_length_le (Nat.le_of_eq hhsILen),
                List.take_of_length_le (by simp [csNeg])] at hdenI
            let den1 : Nat := (-den0).toNat
            have hnegPos : 0 < -den0 := qp_int_neg_pos hdenNeg
            have hden1Eq : (den1 : Int) = -den0 := qp_int_toNat_eq_of_pos hnegPos
            have hden1Pos : 0 < den1 := qp_int_toNat_pos hnegPos
            have hnormNeg : zPolyIsNormal csNeg := by
              have h := fmpq_poly_neg_canon (den := 1) (by decide) (zPolyIsNormal_normalise cs)
                (fun _ => rfl) (fun _ => Nat.gcd_one_right _)
              exact h.1
            have hPneg : P = qPolyOfZPoly csNeg den1 := by
              rw [hP0, ← fmpq_poly_neg_both_raw cs0 den0]
              unfold qPolyOfZPoly csNeg
              have hfn : (fun c : Int => (c : Rat) / ((-den0 : Int) : Rat)) =
                  (fun c : Int => (c : Rat) / ((den1 : Nat) : Rat)) := by
                funext c; rw [← hden1Eq]; rfl
              rw [hfn]
            fsteps_straight
            refine hJ () mi ⟨sti, csNeg, den1, ndH, hsI, hwfI, hExt0I, hden1Pos, hnormNeg,
              by intro h; exact hcs0Ne (List.map_eq_nil_iff.mp h), by simp [csNeg], hPneg,
              by simp [csNeg, hhsILen], hhsILen ▸ hlen0' ▸ hal0, hdenI,
              by rw [hden1Eq]; exact BigInt.Denotes.mono hExt2I hndDen,
              by simpa [csNeg] using hmi⟩
        · fsteps_straight
          exact hJ 0#64 _ ⟨st2, hs0, hwf2, PoolState.Extends.refl st2, Nat.zero_le _, hlen0',
            by simp [BigIntListDenotes], by simp, fperm% hm3⟩
    · have hdenPosI : 0 < den0 := by
        by_cases hlt : den0 < 0
        · simp only [hlt, ↓reduceIte] at hnegFalse; exact absurd hnegFalse (by decide)
        · exact qp_int_pos_of_ne_not_lt hdnz0 hlt
      let den1 : Nat := den0.toNat
      have hden1Eq : (den1 : Int) = den0 := qp_int_toNat_eq_of_pos hdenPosI
      have hden1Pos : 0 < den1 := qp_int_toNat_pos hdenPosI
      have hP1 : P = qPolyOfZPoly cs0 den1 := by
        rw [hP0]; unfold qPolyOfZPoly
        have hfn : (fun c : Int => (c : Rat) / (den0 : Rat)) =
            (fun c : Int => (c : Rat) / ((den1 : Nat) : Rat)) := by
          funext c; rw [← hden1Eq]; rfl
        rw [hfn]
      exact hJ () m1 ⟨st, cs0, den1, hd0, hs0, hwf, PoolState.Extends.refl st, hden1Pos,
        zPolyIsNormal_normalise cs, hcs0Ne, rfl, hP1, hlen0', hal0, hden0,
        by rw [hden1Eq]; exact hdd0, fperm% hflat1⟩

/-- `fmpq_poly_canonicalise(pool, p) -> {0, 1}`: `Spec/Poly.lean` corollary. -/
theorem fmpq_poly_canonicalise_wp (Γ : Env)
    (hNorm : Γ.Has "fmpq_poly_normalise" fmpqPolyNormaliseSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpqPolyCanonicaliseSpec xs m Q X →
      Func.wp Γ fmpq_poly_canonicalise.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, cs, den, R, hwf, hm, hQ⟩
  have h1 : (FmpqPolyRawAt st p cs den ⋆ (BiPool.At pool st ⋆ R)) m := fperm% hm
  rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, hraw, hr⟩
  obtain ⟨alloc, hcap⟩ := fmpqPolyRawAt_to_rawAtCap hraw
  obtain ⟨dP, hdom⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hr⟩)
  exact fmpq_poly_canonicalise_cap_wp Γ hNorm hIsNeg hNeg hGcd hDiv (pool, p, ()) m Q X
    ⟨st, cs, den, alloc, dP, R, hwf, fperm% hdom, fun rc st' m' hrc hwf' hExt =>
      ⟨fun h1 hm' => (hQ rc st' m' hrc hwf' hExt).1 h1
        (by
          have h2 := withDom_elim (fperm% hm' :
            (WithDom (FmpqPolyAtCap st' p _ alloc) dP ⋆ (BiPool.At pool st' ⋆ R)) m')
          have h3 :
              (FmpqPolyAt st' p (qPolyNormalise (cs.map fun c : Int => (c : Rat) / (den : Rat))) ⋆
               (BiPool.At pool st' ⋆ R)) m' := sep_mono (fun _ h => fmpqPolyAtCap_to_at h) h2
          fperm h3),
       fun h0 hm' => (hQ rc st' m' hrc hwf' hExt).2 h0
        (by
          have h2 := withDom_elim (fperm% hm' :
            (WithDom (FmpqPolySlotCap p alloc) dP ⋆ (BiPool.At pool st' ⋆ R)) m')
          have h3 : (FmpqPolySlot p ⋆ (BiPool.At pool st' ⋆ R)) m' :=
            sep_mono (fun _ h => fmpqPolySlotCap_to_slot h) h2
          fperm h3)⟩⟩

theorem fmpq_poly_canonicalise_full_wp (Γ : Env)
    (hNorm : Γ.Has "fmpq_poly_normalise" fmpqPolyNormaliseSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDiv : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpqPolyCanonicaliseFullSpec xs m Q X →
      Func.wp Γ fmpq_poly_canonicalise.body xs m Q X :=
  Spec.impl_or (fmpq_poly_canonicalise_wp Γ hNorm hIsNeg hNeg hGcd hDiv)
    (fmpq_poly_canonicalise_cap_wp Γ hNorm hIsNeg hNeg hGcd hDiv)

/-! ## 4. Constants, Predicates, Copy, Negation, & Make Monic (`6`–`12`) -/

/-- `fmpq_poly_zero(p)`: sets `p->length = 0` and `p->den = 1`. -/
theorem fmpq_poly_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpqPolyZeroSpec xs m Q X → Func.wp Γ fmpq_poly_zero.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, alloc, dP, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, hd, n, ws, _, hlen, hlt, hdP, hflat⟩ := fmpqPolySlotCap_withDom_unpack hm
  obtain ⟨hok1, hm1⟩ := store_cell64 0#64
    (fperm% hflat : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _) m)
  obtain ⟨hok2, hm2⟩ := store_cell64 3#64
    (fperm% hm1 : (cell64 (p + 8#64) hd ⋆ _) (storeMem m i64 (p + 16#64) 0#64))
  dsimp only [Func.wp, fmpq_poly_zero, fmpq_poly_zero_body]
  fsteps_straight; refine wp_st_imm hok1 ?_; fsteps_straight; refine wp_st_imm hok2 ?_
  fsteps_straight; refine hQ _ ?_
  refine fmpqPolyAtCap_withDom_pack (st := st) (p := p) (cPtr := cPtr) (hd := 3#64)
    (cs := []) (den := 1) (P := qPolyZero) (hs := []) (tail := ws) (alloc := alloc) (D := dP)
    (by decide) rfl (fun _ => rfl) (fun h => absurd rfl h) rfl rfl (by simpa using hlen) hlt
    trivial (BigInt.Denotes.one st) hdP ?_
  simpa using (fperm% hm2 :
    (cell64 p cPtr ⋆ cell64 (p + 8#64) 3#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) _)

/-- `fmpq_poly_one(arena, p) -> {0, 1}`: sets `p = 1`, zero-realloc when `1 ≤ alloc`. -/
theorem fmpq_poly_one_wp (Γ : Env)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec) :
    ∀ xs m Q X, fmpqPolyOneSpec xs m Q X → Func.wp Γ fmpq_poly_one.body xs m Q X := by
  rintro ⟨arena, p, ⟨⟩⟩ m Q X ⟨st, ar, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨cPtr, hd, n, ws, hnle, hlen, hlt, hdRes, hflat⟩ := fmpqPolySlotCap_withDom_unpack
    (fperm% hm : (WithDom (FmpqPolySlotCap p alloc) dRes ⋆ _) m)
  have hbuf : (FlintArenaAt arena ar ⋆ WithDom (FmpqPolyBufAt p n hd ws) dRes ⋆ R) m := by
    have hb := fmpqPolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (hd := hd) (n := n) (ws := ws)
      (D := dRes) (hlen.symm ▸ hnle) (hlen.symm ▸ hlt) (by simpa [hlen] using hdRes)
      (by simpa [hlen] using hflat)
    fperm hb
  dsimp only [Func.wp, fmpq_poly_one, fmpq_poly_one_body]
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, n, hd, ws, dRes, R, harWf, hbuf, ?_⟩
  dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExt1 hCons1 hNoRealloc
  constructor
  · intro _ hgeOld hge1 _ hm1
    fbranch h0 hnz
    · exact absurd h0 (by decide)
    · obtain ⟨cPtr1, _, hlt1, hdNew, hflat1⟩ := fmpqPolyBufAt_withDom_unpack
        (fperm% hm1 : (WithDom (FmpqPolyBufAt p n hd ws1) dNew ⋆ _) m1)
      have hldPtr : loadVal m1 i64 p = some cPtr1 := loadVal_cell64 (fperm% hflat1)
      have hwsPos : 0 < ws1.length := hge1
      obtain ⟨hst1, hm2⟩ := qp_array64_store_idx (i := 0#64) (v := 3#64) hwsPos
        (fperm% hflat1 : (array64 cPtr1 ws1 ⋆ _) m1)
      obtain ⟨hst2, hm3⟩ := store_cell64 3#64 (fperm% hm2 :
        (cell64 (p + 8#64) hd ⋆ _) (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64))
      obtain ⟨hst3, hm4⟩ := store_cell64 1#64
        (fperm% hm3 : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _)
          (storeMem (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64) i64 (p + 8#64) 3#64))
      have hwsSplit : ws1.set 0 3#64 = [3#64] ++ ws1.drop 1 := by
        cases ws1 with | nil => simp at hwsPos | cons _ t => rfl
      have hpack : (WithDom (FmpqPolyAtCap st p qPolyOne ws1.length) dNew ⋆
          (FlintArenaAt arena ar1 ⋆ R))
            (storeMem (storeMem (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64) i64 (p + 8#64) 3#64)
              i64 (p + 16#64) 1#64) :=
        fmpqPolyAtCap_withDom_pack (cs := [1]) (den := 1) (hs := [3#64]) (tail := ws1.drop 1)
          (by decide) (by simp [zPolyIsNormal, zPolyNormalise]) (fun h => by simp at h)
          (fun _ => Nat.gcd_one_right _)
          qPolyOfZPoly_one.symm rfl
          (by rw [List.length_singleton, List.length_drop, Nat.add_sub_of_le hwsPos]) hlt1
          ⟨BigInt.Denotes.one st, trivial⟩
          (BigInt.Denotes.one st) hdNew (by rw [← hwsSplit]; fperm hm4)
      fsteps_straight; refine wp_ld hldPtr ?_; fsteps_straight; refine wp_st_imm hst1 ?_
      fsteps_straight; refine wp_st_imm hst2 ?_; fsteps_straight; refine wp_st_imm hst3 ?_
      fsteps_straight
      exact (hQ 1#64 ar1 ws1.length dNew _ (Or.inr rfl) har1 hExt1 hCons1
        (fun h1 => by
          obtain ⟨rfl, rfl, hwsEq⟩ := hNoRealloc (hlen.symm ▸ h1)
          exact ⟨rfl, rfl, by rw [hwsEq, hlen]⟩)).1 rfl (fperm% hpack)
  · intro _ harEq hdEq hm1
    subst harEq; subst hdEq
    fbranch h0 hnz
    · exact (hQ 0#64 ar1 alloc dNew m1 (Or.inl rfl) harWf (ArenaState.Extends.refl ar1)
        (ArenaState.Conserves.refl ar1 dNew) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
        (by
          have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
            (fperm% hm1 : (WithDom (FmpqPolyBufAt p n hd ws) dNew ⋆ _) m1)
          rw [hlen] at hsp; fperm hsp)
    · exact absurd rfl hnz

/-- `fmpq_poly_is_zero(p) -> 1` iff `P = []`. -/
theorem fmpq_poly_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpqPolyIsZeroSpec xs m Q X → Func.wp Γ fmpq_poly_is_zero.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, P, R, hwf, hm, hQ⟩
  obtain ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, _, _, hP, hPl, hlen, hlt, _, _, hflat⟩ :=
    fmpqPolyAt_unpack hm
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (fperm% hflat)
  have hcsNat : (BitVec.ofNat 64 cs.length).toNat = cs.length :=
    qp_ofNat_58 (Nat.le_trans (Nat.le_of_eq hlen.symm) (Nat.le_add_right hs.length tail.length)) hlt
  dsimp only [Func.wp, fmpq_poly_is_zero, fmpq_poly_is_zero_body]
  fjoin_vars (inv := fun v m0 => m0 = m ∧ v = if P = [] then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
    fbranch h0 hnz
    · have hP0 : P = [] := List.eq_nil_of_length_eq_zero (by
        have := bv64_eq_zero_toNat h0; rw [hcsNat] at this; exact hPl.trans this)
      fsteps_straight; exact hJ 1#64 m ⟨rfl, by simp only [hP0, ↓reduceIte]⟩
    · have hPne : P ≠ [] := by
        intro h; apply hnz; rw [h] at hPl; simp at hPl; rw [← hPl]; rfl
      fsteps_straight; exact hJ 0#64 m ⟨rfl, by simp only [hPne, ↓reduceIte]⟩

private theorem int_eq_of_cmpInt64_eq_zero {a b : Int}
    (h : cmpInt64 a b = 0#64) : a = b := by
  unfold cmpInt64 at h
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte] at h; exact absurd h (by decide)
  · simp only [hlt, ↓reduceIte] at h
    by_cases hgt : b < a
    · simp only [hgt, ↓reduceIte] at h; exact absurd h (by decide)
    · exact Int.le_antisymm (Int.not_lt.mp hgt) (Int.not_lt.mp hlt)

private theorem cmpInt64_self (a : Int) : cmpInt64 a a = 0#64 := by
  unfold cmpInt64
  simp only [Int.lt_irrefl a, ↓reduceIte]

/-- `fmpq_poly_equal(pool, a, b) -> 1` iff `A = B`. -/
theorem fmpq_poly_equal_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, fmpqPolyEqualSpec xs m Q X → Func.wp Γ fmpq_poly_equal.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, A, B, R, hwf, hm, hQ⟩
  obtain ⟨csA, denA, cA, hdA, hsA, tailA, hdpA, hnA, hzA, hgA, hPA, hPlA, hlenA, hltA,
    hdenA, hddA, hflatA⟩ := fmpqPolyAt_unpack (fperm% hm : (FmpqPolyAt st a A ⋆ _) m)
  obtain ⟨csB, denB, cB, hdB, hsB, tailB, hdpB, hnB, hzB, hgB, hPB, hPlB, hlenB, hltB,
    hdenB, hddB, hflat⟩ := fmpqPolyAt_unpack (fperm% hflatA : (FmpqPolyAt st b B ⋆ _) m)
  have hldLenA : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    loadVal_cell64 (fperm% hflat)
  have hldLenB : loadVal m i64 (b + 16#64) = some (BitVec.ofNat 64 csB.length) :=
    loadVal_cell64 (fperm% hflat)
  have hcsALe : csA.length ≤ hsA.length + tailA.length :=
    Nat.le_trans (Nat.le_of_eq hlenA.symm) (Nat.le_add_right hsA.length tailA.length)
  have hcsBLe : csB.length ≤ hsB.length + tailB.length :=
    Nat.le_trans (Nat.le_of_eq hlenB.symm) (Nat.le_add_right hsB.length tailB.length)
  have hlenANat : (BitVec.ofNat 64 csA.length).toNat = csA.length := qp_ofNat_58 hcsALe hltA
  have hlenBNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := qp_ofNat_58 hcsBLe hltB
  dsimp only [Func.wp, fmpq_poly_equal, fmpq_poly_equal_body]
  fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight; refine wp_ld hldLenB ?_
  fsteps_straight
  fbranch hneLen heqLen
  · have hABne : A ≠ B := fun h => by
      apply hneLen; have := congrArg List.length h; rw [hPlA, hPlB] at this; rw [this]
    simp only [hABne, ↓reduceIte] at hQ; fsteps_straight; exact hQ
  have hlenEq : csA.length = csB.length := by
    have := congrArg BitVec.toNat heqLen; rwa [hlenANat, hlenBNat] at this
  fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight
  fbranch hlen0 hlenNz
  · have hcsA0 : csA.length = 0 := by have := bv64_eq_zero_toNat hlen0; rwa [hlenANat] at this
    have hA0 : A = [] := List.eq_nil_of_length_eq_zero (hPlA.trans hcsA0)
    have hB0 : B = [] := List.eq_nil_of_length_eq_zero (hPlB.trans (hlenEq.symm.trans hcsA0))
    simp only [hA0, hB0, ↓reduceIte] at hQ; fsteps_straight; exact hQ
  have hldDA : loadVal m i64 (a + 8#64) = some hdA := loadVal_cell64 (fperm% hflat)
  have hldDB : loadVal m i64 (b + 8#64) = some hdB := loadVal_cell64 (fperm% hflat)
  fsteps_straight; refine wp_ld hldDA ?_; fsteps_straight; refine wp_ld hldDB ?_; fsteps_straight
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, (denA : Int), (denB : Int), _, hwf, hddA, hddB, fperm% hflat, ?_⟩
  dsimp only
  fbranch hdNe hdEq
  · have hABne : A ≠ B := by
      intro h; subst h
      have hU := fmpq_poly_canon_unique hdpA hdpB hnA hnB hzA hzB hgA hgB (hPA.symm.trans hPB)
      exact hdNe (by rw [hU.2]; exact cmpInt64_self _)
    simp only [hABne, ↓reduceIte] at hQ; fsteps_straight; exact hQ
  have hdenEq : denA = denB := Int.ofNat.inj (int_eq_of_cmpInt64_eq_zero hdEq)
  fwhile_vars (μ := fun i => csA.length - i.toNat)
    (inv := fun i mi =>
      mi = m ∧ i.toNat ≤ csA.length ∧
      ∀ k, k < i.toNat → csA.getD k 0 = csB.getD k 0)
  · rintro ⟨rfl, hile, hpref⟩
    have hldL : loadVal mi i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
      loadVal_cell64 (fperm% hflat)
    fsteps_straight; refine wp_ld hldL ?_; fsteps_straight
    fbranch hilt hige
    · rw [hlenANat] at hilt
      have hiB : i.toNat < csB.length := hlenEq ▸ hilt
      have hiHsA : i.toNat < hsA.length := hlenA.symm ▸ hilt
      have hiHsB : i.toNat < hsB.length := hlenB.symm ▸ hiB
      have hldPA : loadVal mi i64 a = some cA := loadVal_cell64 (fperm% hflat)
      have hldPB : loadVal mi i64 b = some cB := loadVal_cell64 (fperm% hflat)
      have hltA' : i.toNat < (hsA ++ tailA).length :=
        List.length_append ▸ Nat.lt_of_lt_of_le hiHsA (Nat.le_add_right _ _)
      have hltB' : i.toNat < (hsB ++ tailB).length :=
        List.length_append ▸ Nat.lt_of_lt_of_le hiHsB (Nat.le_add_right _ _)
      have hldAi : loadVal mi i64 (cA + i * 8#64) = some ((hsA ++ tailA)[i.toNat]'hltA') :=
        qp_array64_load_idx hltA' (fperm% hflat)
      have hldBi : loadVal mi i64 (cB + i * 8#64) = some ((hsB ++ tailB)[i.toNat]'hltB') :=
        qp_array64_load_idx hltB' (fperm% hflat)
      have hgetA : (hsA ++ tailA)[i.toNat]'hltA' = hsA[i.toNat]'hiHsA :=
        List.getElem_append_left hiHsA
      have hgetB : (hsB ++ tailB)[i.toNat]'hltB' = hsB[i.toNat]'hiHsB :=
        List.getElem_append_left hiHsB
      have hAiDen := BigIntListDenotes.getElem hdenA i.toNat hiHsA hilt
      have hBiDen := BigIntListDenotes.getElem hdenB i.toNat hiHsB hiB
      fsteps_straight; refine wp_ld hldPA ?_; fsteps_straight; refine wp_ld hldAi ?_
      fsteps_straight; refine wp_ld hldPB ?_; fsteps_straight; refine wp_ld hldBi ?_
      fsteps_straight
      rw [hgetA, hgetB]
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st, csA[i.toNat]'hilt, csB[i.toNat]'hiB, _, hwf, hAiDen, hBiDen,
        fperm% hflat, ?_⟩
      dsimp only
      fbranch hciNe hciEq
      · have hABne : A ≠ B := by
          intro h; subst h
          have hU := fmpq_poly_canon_unique hdpA hdpB hnA hnB hzA hzB hgA hgB (hPA.symm.trans hPB)
          have heqC : csA[i.toNat]'hilt = csB[i.toNat]'hiB := by simp [hU.1]
          exact hciNe (by rw [heqC]; exact cmpInt64_self _)
        simp only [hABne, ↓reduceIte] at hQ; fsteps_straight; exact hQ
      · have heqC : csA[i.toNat]'hilt = csB[i.toNat]'hiB :=
          int_eq_of_cmpInt64_eq_zero hciEq
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := qp_bv64_add1 hilt hcsALe hltA
        fsteps_straight
        refine hBack (i + 1#64) mi (by rw [hi1]; exact qp_sub_dec hilt)
          ⟨rfl, by rw [hi1]; exact hilt, fun k hk => ?_⟩
        by_cases hki : k = i.toNat
        · subst hki; rw [list_getD_lt hilt, list_getD_lt hiB]; exact heqC
        · exact hpref k (qp_lt_of_le_ne (hi1 ▸ hk) hki)
    · rw [hlenANat] at hige
      have hiEq : i.toNat = csA.length := Nat.le_antisymm hile hige
      have hcsEq : csA = csB := by
        apply List.ext_getElem hlenEq
        intro k hk1 hk2
        have := hpref k (hiEq.symm ▸ hk1)
        rwa [list_getD_lt hk1, list_getD_lt hk2] at this
      have hABeq : A = B := by rw [hPA, hPB, hcsEq, hdenEq]
      simp only [hABeq, ↓reduceIte] at hQ; fsteps_straight; exact hQ
  · fsteps_straight; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => by simp at hk⟩

/-- `fmpq_poly_set(arena, res, a) -> {0, 1}`: aliasing-safe copy preserving capacity/domain. -/
theorem fmpq_poly_set_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec) :
    ∀ xs m Q X, fmpqPolySetSpec xs m Q X → Func.wp Γ fmpq_poly_set.body xs m Q X := by
  rintro ⟨arena, res, a, ⟨⟩⟩ m Q X ⟨st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hm, hQ⟩
  dsimp only [Func.wp, fmpq_poly_set, fmpq_poly_set_body]
  fbranch hEq hNe
  · subst hEq
    unfold FmpqPolyUnaryCapPre at hm; simp only [↓reduceIte] at hm
    fsteps_straight
    refine (hQ 1#64 ar alloc dRes m (Or.inr rfl) harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl ?_
    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest; simp only [↓reduceIte]; fperm hm
  -- res ≠ a
  unfold FmpqPolyUnaryCapPre at hm; simp only [hNe, ↓reduceIte] at hm
  obtain ⟨csA, denA, cA, hdA, hsA, tailA, hdpA, hnA, hzA, hgA, hPA, hPlA, hlenA, halA, hltA,
    hdenA, hddA, hdA', hflatA⟩ := fmpqPolyAtCap_withDom_unpack
      (fperm% hm : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  have hldLenA : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    loadVal_cell64 (fperm% hflatA)
  have hcsALe : csA.length ≤ allocA :=
    Nat.le_trans (Nat.le_of_eq hlenA.symm) (halA ▸ Nat.le_add_right hsA.length tailA.length)
  have hcsANat : (BitVec.ofNat 64 csA.length).toNat = csA.length := qp_ofNat_58 hcsALe hltA
  fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight
  fbranch hlen0 hlenNz
  · have hA0 : A = qPolyZero := by
      have h0 : csA.length = 0 := by have := bv64_eq_zero_toNat hlen0; rwa [hcsANat] at this
      have hnil : csA = [] := List.eq_nil_of_length_eq_zero h0
      rw [hPA, hnil]; rfl
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, alloc, dRes, FlintArenaAt arena ar ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R,
      hwf, fperm% hm, ?_⟩
    dsimp only; intro m1 hm1
    fsteps_straight
    refine (hQ 1#64 ar alloc dRes m1 (Or.inr rfl) harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl ?_
    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest; simp only [hNe, ↓reduceIte]
    rw [hA0] at hm1 ⊢; fperm hm1
  -- len > 0
  obtain ⟨cRes0, hdRes0, n0, ws0, hn0le, hws0Len, hltRes0, hdomRes0, hflatRes⟩ :=
    fmpqPolySlotCap_withDom_unpack
      (fperm% hm : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ _) m)
  have hbuf : (FlintArenaAt arena ar ⋆ WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dRes ⋆
      (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R)) m := by
    have hb := fmpqPolyBufAt_withDom_pack (p := res) (cPtr := cRes0) (hd := hdRes0) (n := n0)
      (ws := ws0) (D := dRes) (hws0Len.symm ▸ hn0le) (hws0Len.symm ▸ hltRes0)
      (by simpa [hws0Len] using hdomRes0) (by simpa [hws0Len] using hflatRes)
    fperm hb
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, n0, hdRes0, ws0, dRes, WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R, harWf, hbuf, ?_⟩
  dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExt1 hCons1 hNoRealloc
  constructor
  · intro _ hgeOld hgeLen _ hm1
    fbranch hfit0 hfitNz
    · exact absurd hfit0 (by decide)
    · rw [hcsANat] at hgeLen
      obtain ⟨cRes1, _, hltRes1, hdNew, hflat1⟩ := fmpqPolyBufAt_withDom_unpack
        (fperm% hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws1) dNew ⋆ _) m1)
      fwhile_vars (μ := fun i => csA.length - i.toNat)
        (inv := fun i mi =>
          ∃ wsI : List (BitVec 64),
            i.toNat ≤ csA.length ∧ wsI.length = ws1.length ∧
            BigIntListDenotes st (wsI.take i.toNat) (csA.take i.toNat) ∧
            (FlintArenaAt arena ar1 ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hdRes0 ⋆
             cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
             cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
             WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R) mi)
      · rintro ⟨wsI, hile, hwsILen, hdenI, hmi⟩
        fbranch hilt hige
        · rw [hcsANat] at hilt
          obtain ⟨csA', denA', cA', _, hsA', tailA', hdpA', hnA', hzA', hgA', hPA', _, hlenA',
            _, _, hdenA', _, _, hflatA'⟩ := fmpqPolyAtCap_withDom_unpack
              (fperm% hmi : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mi)
          have hU := fmpq_poly_canon_unique hdpA hdpA' hnA hnA' hzA hzA' hgA hgA'
            (hPA.symm.trans hPA')
          have hiHsA' : i.toNat < hsA'.length := by rw [hlenA', ← hU.1]; exact hilt
          have hltA' : i.toNat < (hsA' ++ tailA').length :=
            List.length_append ▸ Nat.lt_of_lt_of_le hiHsA' (Nat.le_add_right _ _)
          have hiWsI : i.toNat < wsI.length := hwsILen.symm ▸ Nat.lt_of_lt_of_le hilt hgeLen
          have hldPA : loadVal mi i64 a = some cA' := loadVal_cell64 (fperm% hflatA')
          have hldAi : loadVal mi i64 (cA' + i * 8#64) = some ((hsA' ++ tailA')[i.toNat]'hltA') :=
            qp_array64_load_idx hltA' (fperm% hflatA')
          have hldPRes : loadVal mi i64 res = some cRes1 := loadVal_cell64 (fperm% hmi)
          obtain ⟨hstI, hmi1⟩ := qp_array64_store_idx (i := i)
            (v := (hsA' ++ tailA')[i.toNat]'hltA') hiWsI
            (fperm% hmi : (array64 cRes1 wsI ⋆ _) mi)
          have hAiDen :
              BigInt.Denotes st ((hsA' ++ tailA')[i.toNat]'hltA') (csA[i.toNat]'hilt) := by
            rw [List.getElem_append_left hiHsA']
            have hd := BigIntListDenotes.getElem hdenA' i.toNat hiHsA' (by rw [← hU.1]; exact hilt)
            simpa [hU.1] using hd
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := qp_bv64_add1 hilt hgeLen hltRes1
          fsteps_straight; refine wp_ld hldPRes ?_; fsteps_straight; refine wp_ld hldPA ?_
          fsteps_straight; refine wp_ld hldAi ?_; fsteps_straight; refine wp_st hstI ?_
          fsteps_straight
          refine hBack (i + 1#64) _ (by rw [hi1]; exact qp_sub_dec hilt)
            ⟨wsI.set i.toNat ((hsA' ++ tailA')[i.toNat]'hltA'),
            by rw [hi1]; exact hilt, by simp [hwsILen], ?_, fperm% hmi1⟩
          rw [hi1, List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hiWsI),
              List.take_succ_eq_append_getElem hilt, List.getElem_set_self,
              List.take_set_of_le (Nat.le_refl _)]
          exact BigIntListDenotes.append hdenI ⟨hAiDen, trivial⟩
        · rw [hcsANat] at hige
          have hiEq : i.toNat = csA.length := Nat.le_antisymm hile hige
          rw [hiEq, List.take_length] at hdenI
          obtain ⟨csA', denA', _, hdA', _, _, hdpA', hnA', hzA', hgA', hPA', _, _, _, _, _,
            hddA', _, hflatA'⟩ := fmpqPolyAtCap_withDom_unpack
              (fperm% hmi : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mi)
          have hU := fmpq_poly_canon_unique hdpA hdpA' hnA hnA' hzA hzA' hgA hgA'
            (hPA.symm.trans hPA')
          have hldDA : loadVal mi i64 (a + 8#64) = some hdA' :=
            loadVal_cell64 (fperm% hflatA')
          obtain ⟨hstD, hmi1⟩ := store_cell64 hdA'
            (fperm% hmi : (cell64 (res + 8#64) hdRes0 ⋆ _) mi)
          obtain ⟨hstL, hmi2⟩ := store_cell64 (BitVec.ofNat 64 csA.length)
            (fperm% hmi1 :
              (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _) (storeMem mi i64 (res + 8#64) hdA'))
          have hsplit : wsI = wsI.take csA.length ++ wsI.drop csA.length :=
            (List.take_append_drop csA.length wsI).symm
          have hcsLeWsI : csA.length ≤ wsI.length := hwsILen.symm ▸ hgeLen
          have hpack : (WithDom (FmpqPolyAtCap st res A ws1.length) dNew ⋆
              (FlintArenaAt arena ar1 ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R))
                (storeMem (storeMem mi i64 (res + 8#64) hdA') i64 (res + 16#64)
                  (BitVec.ofNat 64 csA.length)) :=
            fmpqPolyAtCap_withDom_pack (st := st) (p := res) (cPtr := cRes1) (hd := hdA')
              (cs := csA) (den := denA) (P := A) (hs := wsI.take csA.length)
              (tail := wsI.drop csA.length) (alloc := ws1.length) (D := dNew)
              hdpA hnA hzA hgA hPA (List.length_take_of_le hcsLeWsI)
              (by rw [List.length_take_of_le hcsLeWsI, List.length_drop,
                Nat.add_sub_of_le hcsLeWsI, hwsILen])
              hltRes1 hdenI (by rw [hU.2]; exact hddA') hdNew
              (by rw [← hsplit]; fperm hmi2)
          fsteps_straight; refine wp_ld hldDA ?_; fsteps_straight; refine wp_st hstD ?_
          fsteps_straight; refine wp_st hstL ?_; fsteps_straight
          refine (hQ 1#64 ar1 ws1.length dNew _ (Or.inr rfl) har1 hExt1 hCons1
            (fun hle => by
              obtain ⟨rfl, rfl, hwsEq⟩ := hNoRealloc (by rw [hcsANat, hws0Len, ← hPlA]; exact hle)
              exact ⟨rfl, rfl, by rw [hwsEq, hws0Len]⟩)).1 rfl ?_
          unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest; simp only [hNe, ↓reduceIte]
          fperm hpack
      · fsteps_straight
        exact hJ 0#64 m1 ⟨ws1, Nat.zero_le _, rfl, by simp [BigIntListDenotes], fperm% hflat1⟩
  · intro _ harEq hdEq hm1
    subst harEq; subst hdEq
    fbranch hfit0 hfitNz
    · refine (hQ 0#64 ar1 alloc dNew m1 (Or.inl rfl) harWf (ArenaState.Extends.refl ar1)
        (ArenaState.Conserves.refl ar1 dNew) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl ?_
      unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest; simp only [hNe, ↓reduceIte]
      have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (fperm% hm1 : (WithDom (FmpqPolyBufAt res n0 hdRes0 ws0) dNew ⋆ _) m1)
      rw [hws0Len] at hsp; fperm hsp
    · exact absurd rfl hfitNz

private theorem qp_unary_csA_nat {st : PoolState} {res a cRes0 hd0 : BitVec 64} {A : FmpqPoly}
    {csA : FmpzPoly} {denA n0 allocA : Nat} {dA : BitVec 64 → Prop} {ws0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdpA : 0 < denA) (hnA : zPolyIsNormal csA) (hPA : A = qPolyOfZPoly csA denA)
    (hn0le : n0 ≤ ws0.length) (hltRes0 : ws0.length < 2 ^ 58)
    (hAlias : res = a → n0 = csA.length)
    (hflat0 : (cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (res + 24#64) (BitVec.ofNat 64 ws0.length) ⋆ array64 cRes0 ws0 ⋆
      FmpqPolyUnaryCapRest st res a A allocA dA ⋆ R) m) :
    (BitVec.ofNat 64 csA.length).toNat = csA.length := by
  have hltA : csA.length < 2 ^ 58 := by
    by_cases hEq : res = a
    · exact Nat.lt_of_le_of_lt (hAlias hEq ▸ hn0le) hltRes0
    · have hRest : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
          (cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆
           cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
           cell64 (res + 24#64) (BitVec.ofNat 64 ws0.length) ⋆ array64 cRes0 ws0 ⋆ R)) m := by
        have hm' : (FmpqPolyUnaryCapRest st res a A allocA dA ⋆
            (cell64 res cRes0 ⋆ cell64 (res + 8#64) hd0 ⋆
             cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
             cell64 (res + 24#64) (BitVec.ofNat 64 ws0.length) ⋆ array64 cRes0 ws0 ⋆ R)) m :=
          fperm% hflat0
        unfold FmpqPolyUnaryCapRest at hm'; simp only [hEq, ↓reduceIte] at hm'; exact hm'
      obtain ⟨csA', _, _, _, hs', tail', _, _, _, _, _, hPl', hlen', hal', hlt', _, _, _, _⟩ :=
        fmpqPolyAtCap_withDom_unpack hRest
      have hlenEq : csA'.length = csA.length := by rw [← hPl', hPA, qPolyOfZPoly_length hnA hdpA]
      exact hlenEq ▸ Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_of_eq hlen'.symm) (hal' ▸ Nat.le_add_right hs'.length tail'.length))
        hlt'
  exact qp_ofNat_lt64 (qp_lt64_58 hltA)

/-- `fmpq_poly_neg(ctx, res, a) -> {0, 1}`: aliasing-safe `res = -A`. -/
theorem fmpq_poly_neg_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, fmpqPolyNegSpec xs m Q X → Func.wp Γ fmpq_poly_neg.body xs m Q X := by
  rintro ⟨ctx, res, a, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hm, hQ⟩
  obtain ⟨csA, denA, n0, hd0, hdA, ws0, hsA, hdpA, hnA, hzA, hgA, hPA, hPlA, hws0Len, hlenA,
    hdenA, hddA, hAlias0, hpre⟩ := fmpqPolyUnaryCapPre_to_buf
      (fperm% hm : (FmpqPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
  obtain ⟨cRes0, hn0le, hltRes0, hdRes0, hflat0⟩ := fmpqPolyBufAt_withDom_unpack
    (fperm% hpre : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dRes ⋆ _) m)
  have hldLenA : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    qp_unary_load_a_len hPA hnA hdpA (fun h => (hAlias0 h).1) (fperm% hflat0)
  have hcsANat : (BitVec.ofNat 64 csA.length).toNat = csA.length :=
    qp_unary_csA_nat hdpA hnA hPA hn0le hltRes0 (fun h => (hAlias0 h).1) (fperm% hflat0)
  dsimp only [Func.wp, fmpq_poly_neg, fmpq_poly_neg_body]
  fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight
  fbranch hlen0 hlenNz
  · have hcsNil : csA = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hlen0; rwa [hcsANat] at this)
    have hNeg0 : qPolyNeg A = qPolyZero := by rw [hPA, hcsNil]; rfl
    have hslot0 : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆
        (FlintPolyCtxPtrs ctx pool arena st ar ⋆
         FmpqPolyUnaryCapRest st res a A allocA dA ⋆ R)) m := by
      have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (fperm% hpre : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dRes ⋆ _) m)
      rw [hws0Len] at hsp; fperm hsp
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, alloc, dRes, _, hwf, hslot0, ?_⟩
    dsimp only; intro m1 hm1
    fsteps_straight
    refine (hQ 1#64 st ar alloc dRes m1 (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl ?_
    unfold FmpqPolyUnaryCapPost; rw [hNeg0]; fperm hm1
  -- len > 0
  have hctxFlat := qp_ctxPtrs_unpack (fperm% hpre : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldArena : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hctxFlat)
  fsteps_straight; refine wp_ld hldArena ?_; fsteps_straight
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, n0, hd0, ws0, dRes, _, harWf, fperm% hctxFlat, ?_⟩
  dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExt1 hCons1 hNoRealloc
  constructor
  · intro _ hgeOld hgeLen htake1 hm1
    fbranch hfit0 hfitNz
    · exact absurd hfit0 (by decide)
    · rw [hcsANat] at hgeLen
      have hldPool : loadVal m1 i64 ctx = some pool := loadVal_cell64 (fperm% hm1)
      obtain ⟨cRes1, _, hltRes1, hdNew, hflat1⟩ := fmpqPolyBufAt_withDom_unpack
        (fperm% hm1 : (WithDom (FmpqPolyBufAt res n0 hd0 ws1) dNew ⋆ _) m1)
      fsteps_straight; refine wp_ld hldPool ?_; fsteps_straight
      let csNeg := csA.map (- ·)
      have hcanNeg := fmpq_poly_neg_canon hdpA hnA hzA hgA
      fwhile_vars (μ := fun i => csA.length - i.toNat)
        (inv := fun i mi =>
          ∃ (sti : PoolState) (wsI : List (BitVec 64)),
            sti.Wf ∧ st.Extends sti ∧ i.toNat ≤ csA.length ∧ wsI.length = ws1.length ∧
            BigIntListDenotes sti (wsI.take i.toNat) (csNeg.take i.toNat) ∧
            (res = a → ∀ k (hk : k < csA.length) (hkw : k < wsI.length), i.toNat ≤ k →
              wsI[k]'hkw = hsA[k]'(hlenA.symm ▸ hk)) ∧
            (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
             cell64 (ctx + 8#64) arena ⋆ cell64 res cRes1 ⋆ cell64 (res + 8#64) hd0 ⋆
             cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
             cell64 (res + 24#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes1 wsI ⋆
             FmpqPolyUnaryCapRest sti res a A allocA dA ⋆ R) mi)
      · rintro ⟨sti, wsI, hwfI, hExtI, hile, hwsILen, hdenI, hAliasI, hmi⟩
        fbranch hilt hige
        · rw [hcsANat] at hilt
          have hcsLeWsI : csA.length ≤ wsI.length := hwsILen.symm ▸ hgeLen
          have hiWsI : i.toNat < wsI.length := Nat.lt_of_lt_of_le hilt hcsLeWsI
          obtain ⟨cA', hAi, hldPA, hldAi, hAiDen⟩ := qp_unary_load_a_coeff (i := i) hilt hdpA hnA
            hzA hgA hPA hlenA hcsLeWsI (BigIntListDenotes.mono hExtI hdenA)
            (fun h => hAliasI h i.toNat hilt hiWsI (Nat.le_refl _))
            (by rw [← hwsILen] at hmi; fperm hmi :
              (cell64 res cRes1 ⋆ cell64 (res + 8#64) hd0 ⋆
               cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
               cell64 (res + 24#64) (BitVec.ofNat 64 wsI.length) ⋆ array64 cRes1 wsI ⋆
               FmpqPolyUnaryCapRest sti res a A allocA dA ⋆
               (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                cell64 (ctx + 8#64) arena ⋆ R)) mi)
          fsteps_straight; refine wp_ld hldPA ?_; fsteps_straight; refine wp_ld hldAi ?_
          fsteps_straight
          refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨sti, csA[i.toNat]'hilt, _, hwfI, hAiDen, fperm% hmi, ?_⟩
          dsimp only; intro ciH st2 m2 hwf2 hExtI2 hciRes hm2
          have hExt02 := PoolState.Extends.trans hExtI hExtI2
          fbranch hciOom hciOk
          · have hslot : (WithDom (FmpqPolySlotCap res ws1.length) dNew ⋆
                (BiPool.At pool st2 ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                 cell64 (ctx + 8#64) arena ⋆ FmpqPolyUnaryCapRest sti res a A allocA dA ⋆ R)) m2 :=
              fmpqPolySlotCap_withDom_pack (p := res) (cPtr := cRes1) (hd := hd0)
                (n := n0) (alloc := ws1.length) (ws := wsI) (D := dNew)
                (Nat.le_trans hn0le hgeOld) hwsILen hltRes1 hdNew (fperm% hm2)
            have hrest : (FmpqPolyUnaryCapRest st2 res a A allocA dA ⋆ _) m2 :=
              sep_mono (P' := FmpqPolyUnaryCapRest st2 res a A allocA dA)
                (fun _ h => FmpqPolyUnaryCapRest.mono hExtI2 h)
                (fperm% hslot : (FmpqPolyUnaryCapRest sti res a A allocA dA ⋆ _) m2)
            have hctx2 := qp_ctxPtrs_pack (fperm% hrest :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
               FlintArenaAt arena ar1 ⋆ _) m2)
            refine (hQ 0#64 st2 ar1 ws1.length dNew m2 (Or.inl rfl) hwf2 hExt02 har1 hExt1 hCons1
              (fun hle => by
                obtain ⟨rfl, rfl, hwsEq⟩ := hNoRealloc (by rw [hcsANat, hws0Len, ← hPlA]; exact hle)
                exact ⟨rfl, rfl, by rw [hwsEq, hws0Len]⟩)).2 rfl ?_
            unfold FmpqPolyUnaryCapFail; fperm hctx2
          · have hciDen : BigInt.Denotes st2 ciH (-(csA[i.toNat]'hilt)) :=
              hciRes.resolve_left hciOk
            have hldPRes : loadVal m2 i64 res = some cRes1 := loadVal_cell64 (fperm% hm2)
            obtain ⟨hstI, hm3⟩ := qp_array64_store_idx (i := i) (v := ciH) hiWsI
              (fperm% hm2 : (array64 cRes1 wsI ⋆ _) m2)
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := qp_bv64_add1 hilt hgeLen hltRes1
            have hrest : (FmpqPolyUnaryCapRest st2 res a A allocA dA ⋆ _)
                (storeMem m2 i64 (cRes1 + i * 8#64) ciH) :=
              sep_mono (P' := FmpqPolyUnaryCapRest st2 res a A allocA dA)
                (fun _ h => FmpqPolyUnaryCapRest.mono hExtI2 h)
                (fperm% hm3 : (FmpqPolyUnaryCapRest sti res a A allocA dA ⋆ _)
                  (storeMem m2 i64 (cRes1 + i * 8#64) ciH))
            fsteps_straight; refine wp_ld hldPRes ?_; fsteps_straight; refine wp_st hstI ?_
            fsteps_straight
            refine hBack (i + 1#64) _ (by rw [hi1]; exact qp_sub_dec hilt)
              ⟨st2, wsI.set i.toNat ciH, hwf2, hExt02,
              by rw [hi1]; exact hilt, by simp [hwsILen], ?_, ?_, fperm% hrest⟩
            · rw [hi1, List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hiWsI),
                  List.take_succ_eq_append_getElem (by rw [List.length_map]; exact hilt),
                  List.getElem_set_self, List.take_set_of_le (Nat.le_refl _)]
              exact BigIntListDenotes.append (BigIntListDenotes.mono hExtI2 hdenI)
                ⟨by simpa [csNeg] using hciDen, trivial⟩
            · intro hEq k hk hkw hgeK
              rw [hi1] at hgeK
              rw [List.getElem_set_ne (Nat.ne_of_lt hgeK)]
              exact hAliasI hEq k hk (by rw [List.length_set] at hkw; exact hkw)
                (Nat.le_of_lt hgeK)
        · rw [hcsANat] at hige
          have hiEq : i.toNat = csA.length := Nat.le_antisymm hile hige
          rw [hiEq, show csNeg.take csA.length = csNeg from
            List.take_of_length_le (by simp [csNeg])] at hdenI
          obtain ⟨hdA', hldDA, hddA'⟩ := qp_unary_load_a_den hdpA hnA hzA hgA hPA
            (BigInt.Denotes.mono hExtI hddA) (fun h => (hAlias0 h).2.1)
            (by rw [← hwsILen] at hmi; fperm hmi :
              (cell64 res cRes1 ⋆ cell64 (res + 8#64) hd0 ⋆
               cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
               cell64 (res + 24#64) (BitVec.ofNat 64 wsI.length) ⋆ array64 cRes1 wsI ⋆
               FmpqPolyUnaryCapRest sti res a A allocA dA ⋆
               (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
                cell64 (ctx + 8#64) arena ⋆ R)) mi)
          obtain ⟨hstD, hm2⟩ := store_cell64 hdA'
            (fperm% hmi : (cell64 (res + 8#64) hd0 ⋆ _) mi)
          obtain ⟨hstL, hm3⟩ := store_cell64 (BitVec.ofNat 64 csA.length)
            (fperm% hm2 :
              (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _) (storeMem mi i64 (res + 8#64) hdA'))
          have hsplit : wsI = wsI.take csA.length ++ wsI.drop csA.length :=
            (List.take_append_drop csA.length wsI).symm
          have hcsLeWsI : csA.length ≤ wsI.length := hwsILen.symm ▸ hgeLen
          have hpack : (WithDom (FmpqPolyAtCap sti res (qPolyNeg A) ws1.length) dNew ⋆
              (BiPool.At pool sti ⋆ FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆
               cell64 (ctx + 8#64) arena ⋆ FmpqPolyUnaryCapRest sti res a A allocA dA ⋆ R))
                (storeMem (storeMem mi i64 (res + 8#64) hdA') i64 (res + 16#64)
                  (BitVec.ofNat 64 csA.length)) :=
            fmpqPolyAtCap_withDom_pack (st := sti) (p := res) (cPtr := cRes1) (hd := hdA')
              (cs := csNeg) (den := denA) (P := qPolyNeg A) (hs := wsI.take csA.length)
              (tail := wsI.drop csA.length) (alloc := ws1.length) (D := dNew)
              hdpA hcanNeg.1 hcanNeg.2.1 hcanNeg.2.2.1 (by rw [hPA]; exact hcanNeg.2.2.2.symm)
              (by rw [List.length_take_of_le hcsLeWsI]; simp [csNeg])
              (by rw [List.length_take_of_le hcsLeWsI, List.length_drop,
                Nat.add_sub_of_le hcsLeWsI, hwsILen])
              hltRes1 hdenI hddA' hdNew
              (by rw [← hsplit]; simp only [csNeg, List.length_map]; fperm hm3)
          have hctx2 := qp_ctxPtrs_pack (fperm% hpack :
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool sti ⋆
             FlintArenaAt arena ar1 ⋆ _)
              (storeMem (storeMem mi i64 (res + 8#64) hdA') i64 (res + 16#64)
                (BitVec.ofNat 64 csA.length)))
          fsteps_straight; refine wp_ld hldDA ?_; fsteps_straight; refine wp_st hstD ?_
          fsteps_straight; refine wp_st hstL ?_; fsteps_straight
          refine (hQ 1#64 sti ar1 ws1.length dNew _ (Or.inr rfl) hwfI hExtI har1 hExt1 hCons1
            (fun hle => by
              obtain ⟨rfl, rfl, hwsEq⟩ := hNoRealloc (by rw [hcsANat, hws0Len, ← hPlA]; exact hle)
              exact ⟨rfl, rfl, by rw [hwsEq, hws0Len]⟩)).1 rfl ?_
          unfold FmpqPolyUnaryCapPost; fperm hctx2
      · fsteps_straight
        refine hJ 0#64 m1 ⟨st, ws1, hwf, PoolState.Extends.refl st, Nat.zero_le _, rfl,
          by simp [BigIntListDenotes], ?_, fperm% hflat1⟩
        intro hEq k hk _ _
        obtain ⟨hn0Eq, _, htk0⟩ := hAlias0 hEq
        have htk : ws1.take csA.length = hsA := by rw [← hn0Eq, htake1, htk0]
        have h1 : (ws1.take csA.length)[k]'(by rw [htk, hlenA]; exact hk) =
            hsA[k]'(hlenA.symm ▸ hk) := by simp [htk]
        simpa [List.getElem_take] using h1
  · intro _ harEq hdEq hm1
    subst harEq; subst hdEq
    fbranch hfit0 hfitNz
    · refine (hQ 0#64 st ar1 alloc dNew m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
        (ArenaState.Extends.refl ar1) (ArenaState.Conserves.refl ar1 dNew)
        (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl ?_
      have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (fperm% hm1 : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dNew ⋆ _) m1)
      rw [hws0Len] at hsp
      have hctx1 := qp_ctxPtrs_pack (fperm% hsp :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar1 ⋆ _) m1)
      unfold FmpqPolyUnaryCapFail; fperm hctx1
    · exact absurd rfl hfitNz

/-- `fmpq_poly_make_monic(ctx, res, a) -> {0, 1}`: aliasing-safe `res = qPolyMakeMonic A`. -/
theorem fmpq_poly_make_monic_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolyMakeMonicSpec xs m Q X →
      Func.wp Γ fmpq_poly_make_monic.body xs m Q X := by
  rintro ⟨ctx, res, a, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, alloc, allocA, dRes, dA, R, hwf, harWf, hm, hQ⟩
  obtain ⟨csA, denA, n0, hd0, _, ws0, _, hdpA, hnA, _, _, hPA, hPlA, hws0Len, _, _, _, hAlias0,
    hpre⟩ := fmpqPolyUnaryCapPre_to_buf
      (fperm% hm : (FmpqPolyUnaryCapPre st res a A alloc allocA dRes dA ⋆ _) m)
  obtain ⟨cRes0, hn0le, hltRes0, hdRes0, hflat0⟩ := fmpqPolyBufAt_withDom_unpack
    (fperm% hpre : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dRes ⋆ _) m)
  have hldLenA : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    qp_unary_load_a_len hPA hnA hdpA (fun h => (hAlias0 h).1) (fperm% hflat0)
  have hcsANat : (BitVec.ofNat 64 csA.length).toNat = csA.length :=
    qp_unary_csA_nat hdpA hnA hPA hn0le hltRes0 (fun h => (hAlias0 h).1) (fperm% hflat0)
  dsimp only [Func.wp, fmpq_poly_make_monic, fmpq_poly_make_monic_body]
  fsteps_straight; refine wp_ld hldLenA ?_; fsteps_straight
  fbranch hlen0 hlenNz
  · have hcsNil : csA = [] := List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat hlen0; rwa [hcsANat] at this)
    have hM0 : qPolyMakeMonic A = qPolyZero := by rw [hPA, hcsNil]; rfl
    have hslot0 : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆
        (FlintPolyCtxPtrs ctx pool arena st ar ⋆
         FmpqPolyUnaryCapRest st res a A allocA dA ⋆ R)) m := by
      have hsp := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (fperm% hpre : (WithDom (FmpqPolyBufAt res n0 hd0 ws0) dRes ⋆ _) m)
      rw [hws0Len] at hsp; fperm hsp
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, alloc, dRes, _, hwf, hslot0, ?_⟩
    dsimp only; intro m1 hm1
    fsteps_straight
    refine (hQ 1#64 st ar alloc dRes m1 (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl ?_
    unfold FmpqPolyUnaryCapPost; rw [hM0]; fperm hm1
  -- a->length > 0
  have hctxFlat := qp_ctxPtrs_unpack (fperm% hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldArena : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hctxFlat)
  fsteps_straight; refine wp_ld hldArena ?_; fsteps_straight
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, alloc, allocA, dRes, dA, _, hwf, harWf, fperm% hctxFlat, ?_⟩
  dsimp only; intro rc1 ar1 alloc1 dRes1 m1 hrc1 har1 hExt1 hCons1 hNoRealloc1
  constructor
  · intro _ hm1
    fbranch hset0 hsetNz
    · exact absurd hset0 (by decide)
    · unfold FmpqPolyUnaryCapPost at hm1
      obtain ⟨csR, denR, cR, hdR, hsR, tailR, hdpR, hnR, hzR, hgR, hPR, hPlR, hlenR, halR, hltR,
        hdenR, hddR, hdRes1, hflat1⟩ := fmpqPolyAtCap_withDom_unpack
          (fperm% hm1 : (WithDom (FmpqPolyAtCap st res A alloc1) dRes1 ⋆ _) m1)
      have hcsRNe : csR ≠ [] := by
        intro h; apply hlenNz
        have : csA.length = 0 := by rw [← hPlA, hPlR, h]; rfl
        rw [this]; rfl
      have hcsRPos : 0 < csR.length := by
        cases csR with | nil => exact absurd rfl hcsRNe | cons _ _ => simp
      have hcsRLe : csR.length ≤ alloc1 :=
        Nat.le_trans (Nat.le_of_eq hlenR.symm) (halR ▸ Nat.le_add_right hsR.length tailR.length)
      have hcsRNat : (BitVec.ofNat 64 csR.length).toNat = csR.length := qp_ofNat_58 hcsRLe hltR
      have hidxNat : (BitVec.ofNat 64 csR.length - 1#64).toNat = csR.length - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcsRNat]; exact hcsRPos), hcsRNat]; rfl
      have hsubCsR : csR.length - 1 < csR.length := Nat.sub_lt hcsRPos Nat.zero_lt_one
      have hsubHsR : csR.length - 1 < hsR.length := hlenR.symm ▸ hsubCsR
      have hldPR : loadVal m1 i64 res = some cR := loadVal_cell64 (fperm% hflat1)
      have hldLR : loadVal m1 i64 (res + 16#64) = some (BitVec.ofNat 64 csR.length) :=
        loadVal_cell64 (fperm% hflat1)
      have hltArr : (BitVec.ofNat 64 csR.length - 1#64).toNat < (hsR ++ tailR).length :=
        hidxNat.symm ▸ List.length_append ▸ Nat.lt_of_lt_of_le hsubHsR (Nat.le_add_right _ _)
      have hldLc : loadVal m1 i64 (cR + (BitVec.ofNat 64 csR.length - 1#64) * 8#64) =
          some ((hsR ++ tailR)[(BitVec.ofNat 64 csR.length - 1#64).toNat]'hltArr) :=
        qp_array64_load_idx hltArr (fperm% hflat1)
      have hgetLc : (hsR ++ tailR)[(BitVec.ofNat 64 csR.length - 1#64).toNat]'hltArr =
          hsR[csR.length - 1]'hsubHsR := by
        rw [List.getElem_append_left (hidxNat.symm ▸ hsubHsR)]; congr 1
      have hlcDen : BigInt.Denotes st (hsR[csR.length - 1]'hsubHsR)
          (csR.getD (csR.length - 1) 0) := by
        rw [list_getD_lt hsubCsR]
        exact BigIntListDenotes.getElem hdenR (csR.length - 1) hsubHsR hsubCsR
      have hmonic := fmpq_poly_make_monic_raw hdpR hnR hcsRNe
      obtain ⟨hstD, hm2⟩ :=
        store_cell64 ((hsR ++ tailR)[(BitVec.ofNat 64 csR.length - 1#64).toNat]'hltArr)
          (fperm% hflat1 : (cell64 (res + 8#64) hdR ⋆ _) m1)
      have hldPool : loadVal (storeMem m1 i64 (res + 8#64)
          ((hsR ++ tailR)[(BitVec.ofNat 64 csR.length - 1#64).toNat]'hltArr)) i64 ctx = some pool :=
        loadVal_cell64 (fperm% hm2)
      have hraw2 :
          (WithDom (FmpqPolyRawAtCap st res csR (csR.getD (csR.length - 1) 0) alloc1) dRes1 ⋆
           (FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
            BiPool.At pool st ⋆ FmpqPolyUnaryCapRest st res a A allocA dA ⋆ R))
            (storeMem m1 i64 (res + 8#64)
              ((hsR ++ tailR)[(BitVec.ofNat 64 csR.length - 1#64).toNat]'hltArr)) :=
        fmpqPolyRawAtCap_withDom_pack (st := st) (p := res) (cPtr := cR)
          (hd := hsR[csR.length - 1]'hsubHsR) (cs := csR) (den := csR.getD (csR.length - 1) 0)
          (hs := hsR) (tail := tailR) (alloc := alloc1) (D := dRes1)
          hmonic.1 hlenR halR hltR hdenR hlcDen hdRes1
          (by rw [← hgetLc]; fperm hm2)
      fsteps_straight; refine wp_ld hldPR ?_; fsteps_straight; refine wp_ld hldLR ?_
      fsteps_straight; refine wp_ld hldLc ?_; fsteps_straight; refine wp_st hstD ?_
      fsteps_straight; refine wp_ld hldPool ?_; fsteps_straight
      refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
      refine ⟨st, csR, csR.getD (csR.length - 1) 0, alloc1, dRes1, _, hwf, fperm% hraw2, ?_⟩
      dsimp only; intro rc2 st2 m3 hrc2 hwf2 hExt02
      constructor
      · intro _ hm3
        rw [hmonic.2, ← hPR] at hm3
        have hrest3 : (FmpqPolyUnaryCapRest st2 res a A allocA dA ⋆ _) m3 :=
          sep_mono (P' := FmpqPolyUnaryCapRest st2 res a A allocA dA)
            (fun _ h => FmpqPolyUnaryCapRest.mono hExt02 h)
            (fperm% hm3 : (FmpqPolyUnaryCapRest st res a A allocA dA ⋆ _) m3)
        have hctx3 := qp_ctxPtrs_pack (fperm% hrest3 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
           FlintArenaAt arena ar1 ⋆ _) m3)
        refine (hQ 1#64 st2 ar1 alloc1 dRes1 m3 (Or.inr rfl) hwf2 hExt02 har1 hExt1 hCons1
          hNoRealloc1).1 rfl ?_
        unfold FmpqPolyUnaryCapPost; fperm hctx3
      · intro _ hm3
        have hrest3 : (FmpqPolyUnaryCapRest st2 res a A allocA dA ⋆ _) m3 :=
          sep_mono (P' := FmpqPolyUnaryCapRest st2 res a A allocA dA)
            (fun _ h => FmpqPolyUnaryCapRest.mono hExt02 h)
            (fperm% hm3 : (FmpqPolyUnaryCapRest st res a A allocA dA ⋆ _) m3)
        have hctx3 := qp_ctxPtrs_pack (fperm% hrest3 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
           FlintArenaAt arena ar1 ⋆ _) m3)
        refine (hQ 0#64 st2 ar1 alloc1 dRes1 m3 (Or.inl rfl) hwf2 hExt02 har1 hExt1 hCons1
          hNoRealloc1).2 rfl ?_
        unfold FmpqPolyUnaryCapFail; fperm hctx3
  · intro _ hm1
    fbranch hset0 hsetNz
    · have hctx1 := qp_ctxPtrs_pack (fperm% hm1 :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar1 ⋆ _) m1)
      exact (hQ 0#64 st ar1 alloc1 dRes1 m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) har1 hExt1
        hCons1 hNoRealloc1).2 rfl (fperm% hctx1)
    · exact absurd rfl hsetNz

end

end LeanQbe.T.Examples.Flint.Proofs
