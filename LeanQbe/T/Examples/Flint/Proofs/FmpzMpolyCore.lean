/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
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
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT `fmpz_mpoly` Core (`Flint/Proofs/FmpzMpolyCore.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/FmpzMpoly.lean` core functions (`1`–`20`):
* Arena bump allocator & monomial exponent primitives (`1`–`8`): `fmpz_mpoly_arena_alloc`,
  `mpoly_exp_cmp`, `mpoly_exp_copy`, `mpoly_exp_zero`, `mpoly_exp_is_zero`, `mpoly_exp_divides`,
  `mpoly_exp_add`, `mpoly_exp_sub`.
* Buffer & constructor primitives (`9`–`15`): `fmpz_mpoly_fit_length`, `fmpz_mpoly_alloc_temp`,
  `fmpz_mpoly_push_term`, `fmpz_mpoly_zero`, `fmpz_mpoly_one`, `fmpz_mpoly_set_si`,
  `fmpz_mpoly_set`.
* Predicates, content, & exact scalar division (`16`–`20`): `fmpz_mpoly_is_zero`,
  `fmpz_mpoly_is_one`, `fmpz_mpoly_equal`, `fmpz_mpoly_content`, `fmpz_mpoly_scalar_divexact_fmpz`.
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

/-! ## 1. Pure Exponent-Loop Helpers -/

private theorem mpolyExpCmp_drop_step {ea eb : List (BitVec 32)} {v : Nat}
    (hla : ea.length = eb.length) (hv : v < ea.length)
    (heq : ∀ k, (hk : k < v) → ea[k]'(by omega) = eb[k]'(by omega)) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) =
      mpolyExpCmp ((ea.drop v).map BitVec.toNat) ((eb.drop v).map BitVec.toNat) := by
  induction v generalizing ea eb with
  | zero => simp
  | succ k ih =>
    cases ea with
    | nil => simp at hv
    | cons a as =>
      cases eb with
      | nil => simp at hla
      | cons b bs =>
        have h0 : a = b := heq 0 (Nat.zero_lt_succ _)
        subst h0
        simp only [List.map_cons, mpolyExpCmp, List.drop_succ_cons]
        have hnot : ¬ a.toNat < a.toNat := Nat.lt_irrefl _
        simp only [hnot, ↓reduceIte]
        exact ih (Nat.succ.inj hla) (Nat.lt_of_succ_lt_succ hv)
          (fun j hj => heq (j + 1) (Nat.succ_lt_succ hj))

private theorem mpolyExpCmp_eq_of_forall_eq {ea eb : List (BitVec 32)}
    (hla : ea.length = eb.length)
    (heq : ∀ k, (hk : k < ea.length) → ea[k]'hk = eb[k]'(by omega)) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) = .eq := by
  have h : ea = eb := List.ext_getElem hla (fun i h1 h2 => heq i h1)
  rw [h, mpolyExpCmp_refl]

private theorem mpolyExpCmp_lt_of_prefix {ea eb : List (BitVec 32)} {v : Nat}
    (hla : ea.length = eb.length) (hv : v < ea.length)
    (heq : ∀ k, (hk : k < v) → ea[k]'(by omega) = eb[k]'(by omega))
    (hlt : (ea[v]'hv).toNat < (eb[v]'(by omega)).toNat) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) = .lt := by
  rw [mpolyExpCmp_drop_step hla hv heq,
    List.drop_eq_getElem_cons hv, List.drop_eq_getElem_cons (by omega : v < eb.length)]
  simp only [List.map_cons, mpolyExpCmp, hlt, ↓reduceIte]

private theorem mpolyExpCmp_gt_of_prefix {ea eb : List (BitVec 32)} {v : Nat}
    (hla : ea.length = eb.length) (hv : v < ea.length)
    (heq : ∀ k, (hk : k < v) → ea[k]'(by omega) = eb[k]'(by omega))
    (hgt : (eb[v]'(by omega)).toNat < (ea[v]'hv).toNat) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) = .gt := by
  rw [mpolyExpCmp_drop_step hla hv heq,
    List.drop_eq_getElem_cons hv, List.drop_eq_getElem_cons (by omega : v < eb.length)]
  have hnot : ¬ (ea[v]'hv).toNat < (eb[v]'(by omega)).toNat := by omega
  simp only [List.map_cons, mpolyExpCmp, hnot, hgt, ↓reduceIte]

private theorem mpolyExpAdd_getElem : ∀ {ea eb : List Nat} (hla : ea.length = eb.length)
    (k : Nat) (hk : k < ea.length),
    (mpolyExpAdd ea eb)[k]'(by rw [mpolyExpAdd_length ea eb hla]; exact hk) =
      ea[k]'hk + eb[k]'(by omega)
  | [], [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _ :: _, _, 0, _ => rfl
  | _ :: _, _ :: _, hla, k + 1, hk =>
    mpolyExpAdd_getElem (Nat.succ.inj hla) k (Nat.lt_of_succ_lt_succ hk)

private theorem mpolyExpSub_getElem : ∀ {ea eb : List Nat} (hla : ea.length = eb.length)
    (k : Nat) (hk : k < ea.length),
    (mpolyExpSub ea eb)[k]'(by rw [mpolyExpSub_length ea eb hla]; exact hk) =
      ea[k]'hk - eb[k]'(by omega)
  | [], [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _ :: _, _, 0, _ => rfl
  | _ :: _, _ :: _, hla, k + 1, hk =>
    mpolyExpSub_getElem (Nat.succ.inj hla) k (Nat.lt_of_succ_lt_succ hk)

/-! ## 2. Arena Allocator & Monomial Exponent Primitives (`1`–`8`) -/

public section

/-- `fmpz_mpoly_arena_alloc(arena, bytes) -> ptr`: 8-byte aligned bump alloc from `FlintArena`. -/
theorem fmpz_mpoly_arena_alloc_wp (Γ : Env) :
    ∀ xs m Q X, fmpzPolyArenaAllocSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_arena_alloc.body xs m Q X := by
  rintro ⟨arena, bytes, ⟨⟩⟩ m Q X ⟨ar, R, hwf, hm, hQ⟩
  obtain ⟨htop, hcap, htm, hpos, hfit⟩ := hwf
  have htopNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcapNat : (BitVec.ofNat 64 ar.cap).toNat = ar.cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldBuf : loadVal m i64 arena = some ar.bufPtr :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; framecalc using hm)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; framecalc using hm)
  have hldCap : loadVal m i64 (arena + 16#64) = some (BitVec.ofNat 64 ar.cap) :=
    loadVal_cell64 (by unfold FlintArenaAt at hm; framecalc using hm)
  let req := if bytes.toNat = 0 then 8 else bytes.toNat
  let al := ((req + 7) / 8) * 8
  dsimp only [Func.wp, fmpz_mpoly_arena_alloc, fmpz_mpoly_arena_alloc_body]
  fjoin_vars (inv := fun b m0 => m0 = m ∧ b.toNat = req)
  · rintro ⟨rfl, hbEq⟩
    wp_unfold; refine ⟨BitVec.ofNat 64 ar.cap, hldCap, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
    have hremNat : (BitVec.ofNat 64 ar.cap - BitVec.ofNat 64 ar.top).toNat = ar.cap - ar.top := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htopNat, hcapNat]; exact htop),
        hcapNat, htopNat]
    fbranch hgt hle
    · exact hQ 0#64 m0 (Or.inl ⟨rfl, hm⟩)
    · have hbLeRem : req ≤ ar.cap - ar.top := by rw [← hbEq, ← hremNat]; omega
      have hmask : (0xFFFFFFFFFFFFFFF8#64 : BitVec 64) = ~~~7#64 := by decide
      have halToNat : ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat = al := by
        rw [hmask, bv64_align8_toNat b (by unfold align8; omega), hbEq]; rfl
      have hwf0 : ar.Wf := ⟨htop, hcap, htm, hpos, hfit⟩
      fbranch hbad1 hok1
      · exact hQ 0#64 m0 (Or.inl ⟨rfl, hm⟩)
      · fbranch hbad2 hok2
        · exact hQ 0#64 m0 (Or.inl ⟨rfl, hm⟩)
        · have halLeRem : al ≤ ar.cap - ar.top := by
            rw [← halToNat, ← hremNat]; exact hok2
          have htopAdd : BitVec.ofNat 64 ar.top + ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
              BitVec.ofNat 64 (ar.top + al) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, htopNat, halToNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
          obtain ⟨hstOk, hm1⟩ := arena_alloc_step (al := al) hwf0 halLeRem hm
          have hptrNe : ar.bufPtr + BitVec.ofNat 64 ar.top ≠ 0#64 := by
            intro h0; have := congrArg BitVec.toNat h0
            rw [BitVec.toNat_add, htopNat, Nat.mod_eq_of_lt (by omega)] at this
            simp at this; omega
          refine ⟨ar.bufPtr, hldBuf, BitVec.ofNat 64 ar.top, hldTop,
            BitVec.ofNat 64 ar.top, hldTop, hstOk, ?_⟩
          change Q (ar.bufPtr + BitVec.ofNat 64 ar.top, ())
            (storeMem m0 i64 (arena + 8#64)
              (BitVec.ofNat 64 ar.top + (b + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64)))
          rw [htopAdd]
          exact hQ (ar.bufPtr + BitVec.ofNat 64 ar.top) _ (Or.inr ⟨rfl, hptrNe, halLeRem,
            ArenaState.Wf.bump hwf0 halLeRem (by omega),
            ArenaState.Extends.bump ar al, hm1⟩)
  · fbranch h0 hnz
    · have hb0 : bytes.toNat = 0 := bv64_eq_zero_toNat h0
      wp_unfold; exact hJ 8#64 m ⟨rfl, by simp [req, hb0]⟩
    · have hbnz : bytes.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
      wp_unfold; exact hJ bytes m ⟨rfl, by simp [req, hbnz]⟩

private theorem mpoly_exp_cmp_disj_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpCmpSpec xs m Q X → Func.wp Γ mpoly_exp_cmp.body xs m Q X := by
  rintro ⟨aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ea, eb, R, hla, hlb, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_cmp, mpoly_exp_cmp_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ml = m ∧ ∃ hvle : v.toNat ≤ nvars.toNat,
      ∀ k, (hk : k < v.toNat) → ea[k]'(by omega) = eb[k]'(by omega))
  · rintro ⟨rfl, hvle, hpref⟩
    fbranch hvlt hvge
    · have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hm)
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hm)
      wp_unfold; refine ⟨ea[v.toNat]'(by omega), hlda, eb[v.toNat]'(by omega), hldb, ?_⟩
      fbranch hlt hge1
      · have hcmp := mpolyExpCmp_lt_of_prefix (by omega) (by omega) hpref hlt
        rw [hcmp] at hQ; exact hQ
      · refine ⟨ea[v.toNat]'(by omega), hlda, eb[v.toNat]'(by omega), hldb, ?_⟩
        fbranch hgt hle1
        · have hcmp := mpolyExpCmp_gt_of_prefix (by omega) (by omega) hpref hgt
          rw [hcmp] at hQ; exact hQ
        · have hvEq : ea[v.toNat]'(by omega) = eb[v.toNat]'(by omega) :=
            BitVec.eq_of_toNat_eq (by omega)
          have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
          refine hBack (v + 1#64) ml (by omega) ⟨rfl, by omega, fun k hk => ?_⟩
          by_cases hkv : k < v.toNat
          · exact hpref k hkv
          · have hkeq : k = v.toNat := by omega
            subst hkeq; exact hvEq
    · have hvEq : v.toNat = nvars.toNat := by omega
      have hcmp := mpolyExpCmp_eq_of_forall_eq (by omega) (fun k hk => hpref k (by omega))
      rw [hcmp] at hQ; wp_unfold; exact hQ
  · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private theorem mpoly_exp_cmp_self_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpCmpSelfSpec xs m Q X → Func.wp Γ mpoly_exp_cmp.body xs m Q X := by
  rintro ⟨aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ea, R, rfl, hla, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_cmp, mpoly_exp_cmp_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml => ml = m ∧ v.toNat ≤ nvars.toNat)
  · rintro ⟨rfl, hvle⟩
    fbranch hvlt hvge
    · have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hm)
      wp_unfold; refine ⟨ea[v.toNat]'(by omega), hlda, ea[v.toNat]'(by omega), hlda, ?_⟩
      fbranch hlt hge1
      · omega
      · refine ⟨ea[v.toNat]'(by omega), hlda, ea[v.toNat]'(by omega), hlda, ?_⟩
        fbranch hgt hle1
        · omega
        · have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
          exact hBack (v + 1#64) ml (by omega) ⟨rfl, by omega⟩
    · wp_unfold; exact hQ
  · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _⟩

/-- `mpoly_exp_cmp(a, b, nvars)` (dual-mode disjoint ∨ aliased `a = b`). -/
theorem mpoly_exp_cmp_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpCmpFullSpec xs m Q X → Func.wp Γ mpoly_exp_cmp.body xs m Q X :=
  Spec.impl_or (mpoly_exp_cmp_disj_wp Γ) (mpoly_exp_cmp_self_wp Γ)

private theorem mpoly_exp_copy_disj_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpCopyDisjSpec xs m Q X → Func.wp Γ mpoly_exp_copy.body xs m Q X := by
  rintro ⟨dstPtr, srcPtr, nvars, ⟨⟩⟩ m Q X ⟨ds, ss, R, hld, hls, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_copy, mpoly_exp_copy_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ∃ dsL : List (BitVec 32),
        v.toNat ≤ nvars.toNat ∧ dsL.length = nvars.toNat ∧
        dsL.take v.toNat = ss.take v.toNat ∧
        (array (t := i32) dstPtr dsL ⋆ array (t := i32) srcPtr ss ⋆ R) ml)
  · rintro ⟨dsL, hvle, hdsLen, htake, hml⟩
    fbranch hvlt hvge
    · have hlds : loadVal ml i32 (srcPtr + v * 4#64) = some (ss[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hml)
      obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := ss[v.toNat]'(by omega))
        (by omega) (by framecalc using hml : (array (t := i32) dstPtr dsL ⋆ _) ml)
      have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
      wp_unfold; refine ⟨ss[v.toNat]'(by omega), hlds, hst, ?_⟩
      refine hBack (v + 1#64) _ (by omega) ⟨dsL.set v.toNat (ss[v.toNat]'(by omega)),
        by omega, by simp [hdsLen], ?_, by framecalc using hml1⟩
      rw [hv1, List.take_succ_eq_append_getElem (by simp [hdsLen]; omega),
        List.take_succ_eq_append_getElem (by omega), List.getElem_set_self]
      have htk : (dsL.set v.toNat (ss[v.toNat]'(by omega))).take v.toNat = dsL.take v.toNat := by
        apply List.ext_getElem (by simp [hdsLen])
        intro k hk1 hk2
        have hkv : k < v.toNat := by
          simp [List.length_take_of_le (by omega : v.toNat ≤ dsL.length)] at hk2; exact hk2
        simp [List.getElem_set_ne (by omega : v.toNat ≠ k)]
      rw [htk, htake]
    · have hvEq : v.toNat = nvars.toNat := by omega
      have hEq : dsL = ss := by
        have := htake; rw [hvEq, List.take_of_length_le (by omega),
          List.take_of_length_le (by omega)] at this; exact this
      subst hEq; wp_unfold; exact hQ ml hml
  · wp_unfold; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld, by simp, hm⟩

private theorem mpoly_exp_copy_self_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpCopySelfSpec xs m Q X → Func.wp Γ mpoly_exp_copy.body xs m Q X := by
  rintro ⟨dstPtr, srcPtr, nvars, ⟨⟩⟩ m Q X ⟨ss, R, rfl, hls, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_copy, mpoly_exp_copy_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml => v.toNat ≤ nvars.toNat ∧ (array (t := i32) dstPtr ss ⋆ R) ml)
  · rintro ⟨hvle, hml⟩
    fbranch hvlt hvge
    · have hlds : loadVal ml i32 (dstPtr + v * 4#64) = some (ss[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hml)
      obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := ss[v.toNat]'(by omega))
        (by omega) hml
      have hset : ss.set v.toNat (ss[v.toNat]'(by omega)) = ss := List.set_getElem_self ..
      rw [hset] at hml1
      have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
      wp_unfold; refine ⟨ss[v.toNat]'(by omega), hlds, hst, ?_⟩
      exact hBack (v + 1#64) _ (by omega) ⟨by omega, hml1⟩
    · wp_unfold; exact hQ ml hml
  · wp_unfold; exact hJ 0#64 m ⟨Nat.zero_le _, hm⟩

/-- `mpoly_exp_copy(dst, src, nvars)` (dual-mode disjoint ∨ self-copy). -/
theorem mpoly_exp_copy_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpCopySpec xs m Q X → Func.wp Γ mpoly_exp_copy.body xs m Q X :=
  Spec.impl_or (mpoly_exp_copy_disj_wp Γ) (mpoly_exp_copy_self_wp Γ)

/-- `mpoly_exp_zero(dst, nvars)`: zeroes `dst[0..nvars)`. -/
theorem mpoly_exp_zero_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpZeroSpec xs m Q X → Func.wp Γ mpoly_exp_zero.body xs m Q X := by
  rintro ⟨dstPtr, nvars, ⟨⟩⟩ m Q X ⟨ds, R, hld, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_zero, mpoly_exp_zero_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ∃ dsL : List (BitVec 32),
        v.toNat ≤ nvars.toNat ∧ dsL.length = nvars.toNat ∧
        dsL.take v.toNat = List.replicate v.toNat 0#32 ∧
        (array (t := i32) dstPtr dsL ⋆ R) ml)
  · rintro ⟨dsL, hvle, hdsLen, htake, hml⟩
    fbranch hvlt hvge
    · obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := 0#32) (by omega) hml
      have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
      wp_unfold; refine ⟨hst, ?_⟩
      refine hBack (v + 1#64) _ (by omega) ⟨dsL.set v.toNat 0#32, by omega, by simp [hdsLen], ?_,
        hml1⟩
      rw [hv1, List.take_succ_eq_append_getElem (by simp [hdsLen]; omega), List.getElem_set_self]
      have htk : (dsL.set v.toNat 0#32).take v.toNat = dsL.take v.toNat := by
        apply List.ext_getElem (by simp [hdsLen])
        intro k hk1 hk2
        have hkv : k < v.toNat := by
          simp [List.length_take_of_le (by omega : v.toNat ≤ dsL.length)] at hk2; exact hk2
        simp [List.getElem_set_ne (by omega : v.toNat ≠ k)]
      rw [htk, htake, List.replicate_succ']
    · have hvEq : v.toNat = nvars.toNat := by omega
      have hEq : dsL = List.replicate nvars.toNat 0#32 := by
        have := htake; rw [hvEq, List.take_of_length_le (by omega)] at this; exact this
      subst hEq; wp_unfold; exact hQ ml hml
  · wp_unfold; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld, by simp, hm⟩

/-- `mpoly_exp_is_zero(e, nvars) -> 1` iff all `e[0..nvars)` equal `0`. -/
theorem mpoly_exp_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpIsZeroSpec xs m Q X → Func.wp Γ mpoly_exp_is_zero.body xs m Q X := by
  rintro ⟨ePtr, nvars, ⟨⟩⟩ m Q X ⟨es, R, hle, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_is_zero, mpoly_exp_is_zero_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ml = m ∧ ∃ hvle : v.toNat ≤ nvars.toNat,
      ∀ k, (hk : k < v.toNat) → es[k]'(by omega) = 0#32)
  · rintro ⟨rfl, hvle, hpref⟩
    fbranch hvlt hvge
    · have hlde : loadVal ml i32 (ePtr + v * 4#64) = some (es[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) hm
      wp_unfold; refine ⟨es[v.toNat]'(by omega), hlde, ?_⟩
      fbranch hnz hz
      · have hnot : ¬ ∀ x ∈ es, x = 0#32 := fun hall => hnz (hall _ (List.getElem_mem (by omega)))
        simp only [hnot, ↓reduceIte] at hQ
        exact hQ
      · have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
        refine hBack (v + 1#64) ml (by omega) ⟨rfl, by omega, fun k hk => ?_⟩
        by_cases hkv : k < v.toNat
        · exact hpref k hkv
        · have hkeq : k = v.toNat := by omega
          subst hkeq; exact hz
    · have hall : ∀ x ∈ es, x = 0#32 := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact hpref k (by omega)
      have hite : (if ∀ x ∈ es, x = 0#32 then (1#64 : BitVec 64) else 0#64) = 1#64 :=
        ite_eq_left_iff.mpr (fun h => absurd hall h)
      rw [hite] at hQ
      exact hQ
  · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- `mpoly_exp_divides(a, b, nvars) -> 1` iff `b[v] ≤ a[v]` for all `v < nvars`. -/
theorem mpoly_exp_divides_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpDividesSpec xs m Q X → Func.wp Γ mpoly_exp_divides.body xs m Q X := by
  rintro ⟨aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ea, eb, R, hla, hlb, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_divides, mpoly_exp_divides_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ml = m ∧ ∃ hvle : v.toNat ≤ nvars.toNat,
      ∀ k, (hk : k < v.toNat) → (eb[k]'(by omega)).toNat ≤ (ea[k]'(by omega)).toNat)
  · rintro ⟨rfl, hvle, hpref⟩
    fbranch hvlt hvge
    · have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hm)
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hm)
      wp_unfold; refine ⟨eb[v.toNat]'(by omega), hldb, ea[v.toNat]'(by omega), hlda, ?_⟩
      fbranch hgt hle1
      · have hfalse : mpolyExpDivides (ea.map BitVec.toNat) (eb.map BitVec.toNat) = false := by
          cases hdiv : mpolyExpDivides (ea.map BitVec.toNat) (eb.map BitVec.toNat) with
          | false => rfl
          | true =>
            have ⟨_, hall⟩ := (mpolyExpDivides_iff _ _).mp hdiv
            have hle' := hall v.toNat (by simp [hla]; omega) (by simp [hlb]; omega)
            simp only [List.getElem_map] at hle'
            omega
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ
        exact hQ
      · have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
        refine hBack (v + 1#64) ml (by omega) ⟨rfl, by omega, fun k hk => ?_⟩
        by_cases hkv : k < v.toNat
        · exact hpref k hkv
        · have hkeq : k = v.toNat := by omega
          subst hkeq; omega
    · have htrue : mpolyExpDivides (ea.map BitVec.toNat) (eb.map BitVec.toNat) = true := by
        rw [mpolyExpDivides_iff]
        refine ⟨by simp [hla, hlb], fun k h1 h2 => ?_⟩
        simp only [List.getElem_map]
        exact hpref k (by simp [hla] at h1; omega)
      simp only [htrue, ↓reduceIte] at hQ
      exact hQ
  · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private theorem mpoly_exp_add_disj_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpAddDisjSpec xs m Q X → Func.wp Γ mpoly_exp_add.body xs m Q X := by
  rintro ⟨dstPtr, aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ds, ea, eb, R, hld, hla, hlb, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_add, mpoly_exp_add_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ∃ (dsL : List (BitVec 32)) (hvle : v.toNat ≤ nvars.toNat) (hdsLen : dsL.length = nvars.toNat),
        (∀ k, (hk : k < v.toNat) →
          (ea[k]'(by omega)).toNat + (eb[k]'(by omega)).toNat < 2 ^ 32 ∧
          (dsL[k]'(by omega)).toNat = (ea[k]'(by omega)).toNat + (eb[k]'(by omega)).toNat) ∧
        (array (t := i32) dstPtr dsL ⋆ array (t := i32) aPtr ea ⋆
         array (t := i32) bPtr eb ⋆ R) ml)
  · rintro ⟨dsL, hvle, hdsLen, hpref, hml⟩
    fbranch hvlt hvge
    · have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hml)
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hml)
      wp_unfold; refine ⟨ea[v.toNat]'(by omega), hlda, eb[v.toNat]'(by omega), hldb, ?_⟩
      let sa : BitVec 64 := (ea[v.toNat]'(by omega)).zeroExtend 64
      let sb : BitVec 64 := (eb[v.toNat]'(by omega)).zeroExtend 64
      have hsaNat : sa.toNat = (ea[v.toNat]'(by omega)).toNat := by
        have := BitVec.isLt (ea[v.toNat]'(by omega))
        simp [sa]; omega
      have hsbNat : sb.toNat = (eb[v.toNat]'(by omega)).toNat := by
        have := BitVec.isLt (eb[v.toNat]'(by omega))
        simp [sb]; omega
      have hsumNat : (sa + sb).toNat = (ea[v.toNat]'(by omega)).toNat +
          (eb[v.toNat]'(by omega)).toNat := by
        have h1 := BitVec.isLt (ea[v.toNat]'(by omega))
        have h2 := BitVec.isLt (eb[v.toNat]'(by omega))
        rw [BitVec.toNat_add, hsaNat, hsbNat, Nat.mod_eq_of_lt (by omega)]
      fbranch hovf hok
      · exact (hQ 0#64 dsL ml (Or.inl rfl) hdsLen).2 rfl hml
      · have hfit32 : (ea[v.toNat]'(by omega)).toNat + (eb[v.toNat]'(by omega)).toNat < 2 ^ 32 := by
          have : (sa + sb).toNat ≤ 0xFFFFFFFF := hok
          rw [hsumNat] at this; omega
        let s32 : BitVec 32 := (sa + sb).truncate 32
        have hs32Nat : s32.toNat = (ea[v.toNat]'(by omega)).toNat +
            (eb[v.toNat]'(by omega)).toNat := by
          rw [show s32.toNat = (sa + sb).toNat % 2 ^ 32 by simp [s32], hsumNat,
            Nat.mod_eq_of_lt hfit32]
        obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := s32) (by omega)
          (by framecalc using hml : (array (t := i32) dstPtr dsL ⋆ _) ml)
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
        refine ⟨hst, ?_⟩
        refine hBack (v + 1#64) _ (by omega) ⟨dsL.set v.toNat s32, by omega, by simp [hdsLen],
          fun k hk => ?_, by framecalc using hml1⟩
        by_cases hkv : k < v.toNat
        · have hne : v.toNat ≠ k := by omega
          simpa [List.getElem_set_ne hne] using hpref k hkv
        · have hkeq : k = v.toNat := by omega
          subst hkeq
          simp [List.getElem_set_self, hfit32, hs32Nat]
    · have hvEq : v.toNat = nvars.toNat := by omega
      have hmap : dsL.map BitVec.toNat =
          mpolyExpAdd (ea.map BitVec.toNat) (eb.map BitVec.toNat) := by
        apply List.ext_getElem
        · rw [List.length_map, mpolyExpAdd_length _ _ (by simp [hla, hlb]), List.length_map,
            hdsLen, hla]
        · intro k h1 h2
          have hkN : k < nvars.toNat := by simp [hdsLen] at h1; exact h1
          rw [List.getElem_map, mpolyExpAdd_getElem (by simp [hla, hlb]) k (by simp [hla]; omega),
            List.getElem_map, List.getElem_map]
          exact (hpref k (by omega)).2
      exact (hQ 1#64 dsL ml (Or.inr rfl) hdsLen).1 rfl
        (fun i h1 h2 => (hpref i (by omega)).1) hmap hml
  · wp_unfold; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld,
      fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩

private theorem mpoly_exp_add_same_ab_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpAddSameABSpec xs m Q X → Func.wp Γ mpoly_exp_add.body xs m Q X := by
  rintro ⟨dstPtr, aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ds, ea, R, rfl, hld, hla, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_add, mpoly_exp_add_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ∃ (dsL : List (BitVec 32)) (hvle : v.toNat ≤ nvars.toNat) (hdsLen : dsL.length = nvars.toNat),
        (∀ k, (hk : k < v.toNat) →
          (ea[k]'(by omega)).toNat + (ea[k]'(by omega)).toNat < 2 ^ 32 ∧
          (dsL[k]'(by omega)).toNat = (ea[k]'(by omega)).toNat + (ea[k]'(by omega)).toNat) ∧
        (array (t := i32) dstPtr dsL ⋆ array (t := i32) aPtr ea ⋆ R) ml)
  · rintro ⟨dsL, hvle, hdsLen, hpref, hml⟩
    fbranch hvlt hvge
    · have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hml)
      wp_unfold; refine ⟨ea[v.toNat]'(by omega), hlda, ea[v.toNat]'(by omega), hlda, ?_⟩
      let sa : BitVec 64 := (ea[v.toNat]'(by omega)).zeroExtend 64
      have hsaNat : sa.toNat = (ea[v.toNat]'(by omega)).toNat := by
        have := BitVec.isLt (ea[v.toNat]'(by omega))
        simp [sa]; omega
      have hsumNat : (sa + sa).toNat = (ea[v.toNat]'(by omega)).toNat +
          (ea[v.toNat]'(by omega)).toNat := by
        have h1 := BitVec.isLt (ea[v.toNat]'(by omega))
        rw [BitVec.toNat_add, hsaNat, Nat.mod_eq_of_lt (by omega)]
      fbranch hovf hok
      · exact (hQ 0#64 dsL ml (Or.inl rfl) hdsLen).2 rfl hml
      · have hfit32 : (ea[v.toNat]'(by omega)).toNat + (ea[v.toNat]'(by omega)).toNat < 2 ^ 32 := by
          have : (sa + sa).toNat ≤ 0xFFFFFFFF := hok
          rw [hsumNat] at this; omega
        let s32 : BitVec 32 := (sa + sa).truncate 32
        have hs32Nat : s32.toNat = (ea[v.toNat]'(by omega)).toNat +
            (ea[v.toNat]'(by omega)).toNat := by
          rw [show s32.toNat = (sa + sa).toNat % 2 ^ 32 by simp [s32], hsumNat,
            Nat.mod_eq_of_lt hfit32]
        obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := s32) (by omega)
          (by framecalc using hml : (array (t := i32) dstPtr dsL ⋆ _) ml)
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
        refine ⟨hst, ?_⟩
        refine hBack (v + 1#64) _ (by omega) ⟨dsL.set v.toNat s32, by omega, by simp [hdsLen],
          fun k hk => ?_, by framecalc using hml1⟩
        by_cases hkv : k < v.toNat
        · have hne : v.toNat ≠ k := by omega
          simpa [List.getElem_set_ne hne] using hpref k hkv
        · have hkeq : k = v.toNat := by omega
          subst hkeq
          simp [List.getElem_set_self, hfit32, hs32Nat]
    · have hvEq : v.toNat = nvars.toNat := by omega
      have hmap : dsL.map BitVec.toNat =
          mpolyExpAdd (ea.map BitVec.toNat) (ea.map BitVec.toNat) := by
        apply List.ext_getElem
        · rw [List.length_map, mpolyExpAdd_length _ _ rfl, List.length_map, hdsLen, hla]
        · intro k h1 h2
          have hkN : k < nvars.toNat := by simp [hdsLen] at h1; exact h1
          rw [List.getElem_map, mpolyExpAdd_getElem rfl k (by simp [hla]; omega), List.getElem_map]
          exact (hpref k (by omega)).2
      exact (hQ 1#64 dsL ml (Or.inr rfl) hdsLen).1 rfl
        (fun i h1 => (hpref i (by omega)).1) hmap hml
  · wp_unfold; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld,
      fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩

/-- `mpoly_exp_add(dst, a, b, nvars) -> {0, 1}` (dual-mode `a ≠ b` ∨ `a = b`, disjoint `dst`). -/
theorem mpoly_exp_add_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpAddSpec xs m Q X → Func.wp Γ mpoly_exp_add.body xs m Q X :=
  Spec.impl_or (mpoly_exp_add_disj_wp Γ) (mpoly_exp_add_same_ab_wp Γ)

/-- `mpoly_exp_sub(dst, a, b, nvars)`: exact componentwise subtraction (`b ∣ a`). -/
theorem mpoly_exp_sub_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpSubSpec xs m Q X → Func.wp Γ mpoly_exp_sub.body xs m Q X := by
  rintro ⟨dstPtr, aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ds, ea, eb, R, hld, hla, hlb, hdiv, hm, hQ⟩
  have hleAll : ∀ (k : Nat) (h1 : k < ea.length) (h2 : k < eb.length),
      (eb[k]'h2).toNat ≤ (ea[k]'h1).toNat := by
    have ⟨_, hall⟩ := (mpolyExpDivides_iff _ _).mp hdiv
    intro k h1 h2
    have hk := hall k (by simp [h1]) (by simp [h2])
    simpa [List.getElem_map] using hk
  dsimp only [Func.wp, mpoly_exp_sub, mpoly_exp_sub_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ∃ (dsL : List (BitVec 32)) (hvle : v.toNat ≤ nvars.toNat) (hdsLen : dsL.length = nvars.toNat),
        (∀ k, (hk : k < v.toNat) →
          (dsL[k]'(by omega)).toNat = (ea[k]'(by omega)).toNat - (eb[k]'(by omega)).toNat) ∧
        (array (t := i32) dstPtr dsL ⋆ array (t := i32) aPtr ea ⋆
         array (t := i32) bPtr eb ⋆ R) ml)
  · rintro ⟨dsL, hvle, hdsLen, hpref, hml⟩
    fbranch hvlt hvge
    · have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hml)
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'(by omega)) :=
        array32_load_idx (by omega) (by framecalc using hml)
      let d32 : BitVec 32 := ea[v.toNat]'(by omega) - eb[v.toNat]'(by omega)
      have hd32Nat : d32.toNat = (ea[v.toNat]'(by omega)).toNat - (eb[v.toNat]'(by omega)).toNat :=
        by
        exact BitVec.toNat_sub_of_le
          (BitVec.le_def.mpr (hleAll v.toNat (by omega) (by omega)))
      obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := d32) (by omega)
        (by framecalc using hml : (array (t := i32) dstPtr dsL ⋆ _) ml)
      have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := BitVec.isLt nvars; omega)]
      wp_unfold; refine ⟨ea[v.toNat]'(by omega), hlda, eb[v.toNat]'(by omega), hldb, hst, ?_⟩
      refine hBack (v + 1#64) _ (by omega) ⟨dsL.set v.toNat d32, by omega, by simp [hdsLen],
        fun k hk => ?_, by framecalc using hml1⟩
      by_cases hkv : k < v.toNat
      · have hne : v.toNat ≠ k := by omega
        simpa [List.getElem_set_ne hne] using hpref k hkv
      · have hkeq : k = v.toNat := by omega
        subst hkeq
        simp [List.getElem_set_self, hd32Nat]
    · have hvEq : v.toNat = nvars.toNat := by omega
      have hmap : dsL.map BitVec.toNat =
          mpolyExpSub (ea.map BitVec.toNat) (eb.map BitVec.toNat) := by
        apply List.ext_getElem
        · rw [List.length_map, mpolyExpSub_length _ _ (by simp [hla, hlb]), List.length_map,
            hdsLen, hla]
        · intro k h1 h2
          have hkN : k < nvars.toNat := by simp [hdsLen] at h1; exact h1
          rw [List.getElem_map, mpolyExpSub_getElem (by simp [hla, hlb]) k (by simp [hla]; omega),
            List.getElem_map, List.getElem_map]
          exact hpref k (by omega)
      wp_unfold
      exact hQ dsL ml hdsLen hmap hml
  · wp_unfold; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld,
      fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩

/-! ## 3. Buffer Growth, Temp Alloc, Push Term, & Zero (`9`–`12`) -/

/-- `fmpz_mpoly_fit_length(arena, p, len) -> {0, 1}`: ensures `p->alloc ≥ len`, preserving
`cs.take n` and `es.take (n * nv)`, retiring old buffers & alignment padding. -/
theorem fmpz_mpoly_fit_length_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec) :
    ∀ xs m Q X, fmpzMpolyFitLengthSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_fit_length.body xs m Q X := by
  rintro ⟨arena, p, len, ⟨⟩⟩ m Q X ⟨ar, nv, n, cs, es, dOld, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, ePtr, hnle, hcsLt, hnvLt, hesLen, hesBytesLt, hdOld, hflat⟩ :=
    fmpzMpolyBufAt_withDom_unpack (by framecalc using hm :
      (WithDom (FmpzMpolyBufAt p nv n cs es) dOld ⋆ (FlintArenaAt arena ar ⋆ R)) m)
  have hcsNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hldAlloc : loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldNv : loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nv) :=
    loadVal_cell64 (by framecalc using hflat)
  dsimp only [Func.wp, fmpz_mpoly_fit_length, fmpz_mpoly_fit_length_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 cs.length, hldAlloc, ?_⟩
  fbranch hge hltLen
  · exact (hQ 1#64 ar cs es dOld m (Or.inr rfl) hwf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dOld) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)).1
      rfl (Nat.le_refl _) (by rw [← hcsNat]; exact hge) rfl rfl hm
  · have hltNat : cs.length < len.toNat := by rw [← hcsNat]; exact hltLen
    fbranch hbig hsmall
    · exact (hQ 0#64 ar cs es dOld m (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dOld) (fun h => by omega)).2 rfl rfl hm
    · have hlenLe : len.toNat ≤ 0x0FFFFFFF := hsmall
      refine ⟨BitVec.ofNat 64 nv, hldNv, ?_⟩
      refine wp_join0_same (len.toNat * nv ≤ 0x0FFFFFFF) (fun _ hProdLe => ?_) (fun J hJ => ?_)
      · simp only [Blocks.get]; wp_unfold
        have hncBytes : (len * 8#64).toNat = 8 * len.toNat := by
          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        have hncAl : ((if (len * 8 : BitVec 64).toNat = 0 then 8 else (len * 8 : BitVec 64).toNat) +
            7) / 8 * 8 = 8 * len.toNat := by
          change ((if (len * 8#64).toNat = 0 then 8 else (len * 8#64).toNat) + 7) / 8 * 8 = _
          rw [hncBytes]; split <;> omega
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar, WithDom (FmpzMpolyBufAt p nv n cs es) dOld ⋆ R, hwf,
          by framecalc using hm, ?_⟩
        dsimp only; intro nc m1 hAlloc1
        fbranch hncNull hncNn
        · rcases hAlloc1 with ⟨_, hm1⟩ | ⟨_, hne, _⟩
          · exact (hQ 0#64 ar cs es dOld m1 (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
              (ArenaState.Conserves.refl ar dOld) (fun h => by omega)).2 rfl rfl
              (by framecalc using hm1)
          · exact absurd hncNull hne
        · rcases hAlloc1 with ⟨h0, _⟩ | ⟨hncEq, _, hncLe, hwf1, hExt1, hm1⟩
          · exact absurd h0 hncNn
          rw [hncAl] at hncLe hwf1 hExt1 hm1
          obtain ⟨csInit, hcsInitLen, hm1Arr⟩ :=
            region_to_array64_sep_mp (n := len.toNat) (by omega)
              (by framecalc using hm1 : (region nc (8 * len.toNat) ⋆ _) m1)
          let ar1 := ar.bump (8 * len.toNat)
          fjoin_vars (inv := fun ne m2 =>
            ∃ (ar2 : ArenaState) (esInit : List (BitVec 32)),
              ar2.Wf ∧ ar1.Extends ar2 ∧ esInit.length = len.toNat * nv ∧
              (∀ k, (inRange ne (4 * (len.toNat * nv)) k ∨ ar2.retired k) ↔
                (ar1.retired k ∨ ar1.Delta ar2 k)) ∧
              (FlintArenaAt arena ar2 ⋆ array64 nc csInit ⋆ array (t := i32) ne esInit ⋆
               WithDom (FmpzMpolyBufAt p nv n cs es) dOld ⋆ R) m2)
          · rintro ⟨ar2, esInit, hwf2, hExt12, hesInitLen, hDomNe, hm2⟩
            obtain ⟨cPtr', ePtr', _, _, _, _, _, hdOld', hflat2⟩ :=
              fmpzMpolyBufAt_withDom_unpack (by framecalc using hm2 :
                (WithDom (FmpzMpolyBufAt p nv n cs es) dOld ⋆ _) m2)
            have hExt02 := ArenaState.Extends.trans hExt1 hExt12
            fwhile_vars (μ := fun i => n - i.toNat)
              (inv := fun i ml =>
                ∃ (csL : List (BitVec 64)) (esL : List (BitVec 32)),
                  i.toNat ≤ n ∧ csL.length = len.toNat ∧ esL.length = len.toNat * nv ∧
                  csL.take i.toNat = cs.take i.toNat ∧
                  esL.take (i.toNat * nv) = es.take (i.toNat * nv) ∧
                  (FlintArenaAt arena ar2 ⋆ array64 nc csL ⋆ array (t := i32) ne esL ⋆
                   cell64 p cPtr' ⋆ cell64 (p + 8#64) ePtr' ⋆
                   cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
                   cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
                   cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                   array64 cPtr' cs ⋆ array (t := i32) ePtr' es ⋆ R) ml)
            · rintro ⟨csL, esL, hile, hcsLLen, hesLLen, htkC, htkE, hml⟩
              have hldL : loadVal ml i64 (p + 16#64) = some (BitVec.ofNat 64 n) :=
                loadVal_cell64 (by framecalc using hml)
              wp_unfold; refine ⟨BitVec.ofNat 64 n, hldL, ?_⟩
              fbranch hilt hige
              · rw [hnNat] at hilt
                have hldC : loadVal ml i64 p = some cPtr' :=
                  loadVal_cell64 (by framecalc using hml)
                have hldCi : loadVal ml i64 (cPtr' + i * 8#64) = some (cs[i.toNat]'(by omega)) :=
                  array64_load_idx_mp (by omega) (by framecalc using hml)
                obtain ⟨hstC, hml1⟩ := array64_store_idx_mp (i := i) (v := cs[i.toNat]'(by omega))
                  (by omega) (by framecalc using hml : (array64 nc csL ⋆ _) ml)
                have hcsL'Len : (csL.set i.toNat (cs[i.toNat]'(by omega))).length = len.toNat := by
                  simp [hcsLLen]
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have htkC' : (csL.set i.toNat (cs[i.toNat]'(by omega))).take (i + 1#64).toNat =
                    cs.take (i + 1#64).toNat := by
                  rw [hi1, List.take_succ_eq_append_getElem (by omega),
                    List.take_succ_eq_append_getElem (by omega), List.getElem_set_self]
                  have htk : (csL.set i.toNat (cs[i.toNat]'(by omega))).take i.toNat =
                      csL.take i.toNat := by
                    apply List.ext_getElem (by simp [hcsLLen])
                    intro k hk1 hk2
                    have hki : k < i.toNat := by
                      simp [List.length_take_of_le (by omega : i.toNat ≤ csL.length)] at hk2
                      exact hk2
                    simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                  rw [htk, htkC]
                refine ⟨cPtr', hldC, cs[i.toNat]'(by omega), hldCi, hstC, ?_⟩
                refine wp_join0 (fun ml2 =>
                  ∃ esL' : List (BitVec 32),
                    esL'.length = len.toNat * nv ∧
                    esL'.take ((i.toNat + 1) * nv) = es.take ((i.toNat + 1) * nv) ∧
                    (FlintArenaAt arena ar2 ⋆
                     array64 nc (csL.set i.toNat (cs[i.toNat]'(by omega))) ⋆
                     array (t := i32) ne esL' ⋆
                     cell64 p cPtr' ⋆ cell64 (p + 8#64) ePtr' ⋆
                     cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
                     cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
                     cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                     array64 cPtr' cs ⋆ array (t := i32) ePtr' es ⋆ R) ml2)
                  (fun _ ml2 hInv2 => ?_) (fun J hJ => ?_)
                · rcases hInv2 with ⟨esL', hesL'Len, htkE', hml2⟩
                  simp only [Blocks.get]; wp_unfold
                  exact hBack (i + 1#64) ml2 (by omega)
                    ⟨csL.set i.toNat (cs[i.toNat]'(by omega)), esL', by omega, hcsL'Len, hesL'Len,
                      htkC', by rw [hi1]; exact htkE', hml2⟩
                · fbranch hnvPos hnvZero
                  · have hnvGt0 : 0 < nv := by rw [← hnvNat]; exact hnvPos
                    have hldE : loadVal (storeMem ml i64 (nc + i * 8#64) (cs[i.toNat]'(by omega)))
                        i64 (p + 8#64) = some ePtr' :=
                      loadVal_cell64 (by framecalc using hml1)
                    have hsumNv : i.toNat * nv + nv = (i.toNat + 1) * nv := by
                      rw [Nat.add_mul, Nat.one_mul]
                    have hmulBound : (i.toNat + 1) * nv ≤ len.toNat * nv :=
                      Nat.mul_le_mul_right nv (by omega)
                    have hmulBoundOld : (i.toNat + 1) * nv ≤ cs.length * nv :=
                      Nat.mul_le_mul_right nv (by omega)
                    have hiNvLe : i.toNat * nv ≤ len.toNat * nv := by omega
                    have hptrNe : ne + i * BitVec.ofNat 64 nv * (4 : BitVec 64) =
                        ne + BitVec.ofNat 64 (4 * (i.toNat * nv)) := by
                      congr 1; apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat,
                        show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : i.toNat * nv < 2 ^ 64), Nat.mul_comm]
                    have hptrE : ePtr' + i * BitVec.ofNat 64 nv * (4 : BitVec 64) =
                        ePtr' + BitVec.ofNat 64 (4 * (i.toNat * nv)) := by
                      congr 1; apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat,
                        show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : i.toNat * nv < 2 ^ 64), Nat.mul_comm]
                    have hFocNe := array32_slice_focus (a := ne) (xs := esL)
                      (off := i.toNat * nv) (len := nv) (by rw [hesLLen]; omega)
                    have hFocE := array32_slice_focus (a := ePtr') (xs := es)
                      (off := i.toNat * nv) (len := nv) (by rw [hesLen]; omega)
                    have hmFoc := hml1
                    rw [hFocNe, hFocE] at hmFoc
                    refine ⟨ePtr', hldE, ?_⟩
                    wp_unfold; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
                    rw [hptrNe, hptrE]
                    refine ⟨(esL.drop (i.toNat * nv)).take nv, (es.drop (i.toNat * nv)).take nv,
                      _, by rw [List.length_take_of_le (by simp [hesLLen]; omega), hnvNat],
                      by rw [List.length_take_of_le (by simp [hesLen]; omega), hnvNat],
                      by framecalc using hmFoc, ?_⟩
                    intro ml2 hml2
                    let row := (es.drop (i.toNat * nv)).take nv
                    have hrowLen : row.length = nv :=
                      List.length_take_of_le (by simp [hesLen]; omega)
                    have hRepE := array32_slice_repack (a := ne) (xs := esL) (ys := row)
                      (off := i.toNat * nv) (len := nv) (by rw [hesLLen]; omega) hrowLen
                    have hml2' : ((array (t :=
                          i32) (ne + BitVec.ofNat 64 (4 * (i.toNat * nv))) row ⋆
                        (array (t := i32) ne (esL.take (i.toNat * nv)) ⋆
                         array (t := i32) (ne + BitVec.ofNat 64 (4 * (i.toNat * nv + nv)))
                           (esL.drop (i.toNat * nv + nv)))) ⋆
                        ((array (t := i32) (ePtr' + BitVec.ofNat 64 (4 * (i.toNat * nv))) row ⋆
                          (array (t := i32) ePtr' (es.take (i.toNat * nv)) ⋆
                           array (t := i32) (ePtr' + BitVec.ofNat 64 (4 * (i.toNat * nv + nv)))
                             (es.drop (i.toNat * nv + nv)))) ⋆
                         (FlintArenaAt arena ar2 ⋆
                          array64 nc (csL.set i.toNat (cs[i.toNat]'(by omega))) ⋆
                          cell64 p cPtr' ⋆ cell64 (p + 8#64) ePtr' ⋆
                          cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
                          cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
                          cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                          array64 cPtr' cs ⋆ R))) ml2 := by framecalc using hml2
                    rw [hRepE, ← hFocE] at hml2'
                    let esL' := esL.take (i.toNat * nv) ++ row ++ esL.drop (i.toNat * nv + nv)
                    have hesL'Len : esL'.length = len.toNat * nv := by
                      dsimp only [esL']
                      rw [List.length_append, List.length_append,
                        List.length_take_of_le (by omega), List.length_drop, hesLLen, hrowLen]
                      omega
                    have htkE' : esL'.take ((i.toNat + 1) * nv) = es.take ((i.toNat + 1) * nv) := by
                      have hsum : (i.toNat + 1) * nv = i.toNat * nv + nv := by
                        rw [Nat.add_mul, Nat.one_mul]
                      have hprefLen : (esL.take (i.toNat * nv) ++ row).length = i.toNat * nv + nv :=
                        by
                        rw [List.length_append, List.length_take_of_le (by omega), hrowLen]
                      rw [hsum, show esL' = (esL.take (i.toNat * nv) ++ row) ++
                          esL.drop (i.toNat * nv + nv) from rfl, List.take_left' hprefLen, htkE]
                      have hEsSplit : es.take (i.toNat * nv + nv) =
                          es.take (i.toNat * nv) ++ (es.drop (i.toNat * nv)).take nv := by
                        rw [List.take_add]
                      exact hEsSplit.symm
                    wp_unfold
                    exact hJ _ ⟨esL', hesL'Len, htkE', by framecalc using hml2'⟩
                  · have hnvEq0 : nv = 0 := by
                      have : (BitVec.ofNat 64 nv).toNat = 0 := by simpa using hnvZero
                      rw [hnvNat] at this; exact this
                    exact hJ _ ⟨esL, hesLLen, by simp [hnvEq0], by framecalc using hml1⟩
              · rw [hnNat] at hige
                have hiEq : i.toNat = n := by omega
                rw [hiEq] at htkC htkE
                obtain ⟨hst1, hml1⟩ := store_cell64 (m := ml)
                  (R := FlintArenaAt arena ar2 ⋆ array64 nc csL ⋆ array (t := i32) ne esL ⋆
                    cell64 (p + 8#64) ePtr' ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
                    cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
                    cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                    array64 cPtr' cs ⋆ array (t := i32) ePtr' es ⋆ R)
                  nc (by framecalc using hml)
                obtain ⟨hst2, hml2⟩ := store_cell64 (m := storeMem ml i64 p nc)
                  (R := FlintArenaAt arena ar2 ⋆ array64 nc csL ⋆ array (t := i32) ne esL ⋆
                    cell64 p nc ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
                    cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
                    cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                    array64 cPtr' cs ⋆ array (t := i32) ePtr' es ⋆ R)
                  ne (by framecalc using hml1)
                obtain ⟨hst3, hml3⟩ := store_cell64
                  (m := storeMem (storeMem ml i64 p nc) i64 (p + 8#64) ne)
                  (R := FlintArenaAt arena ar2 ⋆ array64 nc csL ⋆ array (t := i32) ne esL ⋆
                    cell64 p nc ⋆ cell64 (p + 8#64) ne ⋆
                    cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
                    cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                    array64 cPtr' cs ⋆ array (t := i32) ePtr' es ⋆ R)
                  len (by framecalc using hml2)
                have hlenBv : len = BitVec.ofNat 64 csL.length := by
                  rw [hcsLLen]
                  exact BitVec.eq_of_toNat_eq
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
                have hAbs1 := arena_absorb_array64 (by omega : 8 * cs.length ≤ 2 ^ 64)
                  (by framecalc using hml3 : (FlintArenaAt arena ar2 ⋆ array64 cPtr' cs ⋆ _)
                    (storeMem (storeMem (storeMem ml i64 p nc) i64 (p + 8#64) ne)
                      i64 (p + 24#64) len))
                have hAbs2 := arena_absorb_array32 (Nat.le_of_lt hesBytesLt)
                  (by framecalc using hAbs1 :
                    (FlintArenaAt arena _ ⋆ array (t := i32) ePtr' es ⋆ _)
                      (storeMem (storeMem (storeMem ml i64 p nc) i64 (p + 8#64) ne)
                        i64 (p + 24#64) len))
                let ar' := (ar2.retire (inRange cPtr' (8 * cs.length))).retire
                  (inRange ePtr' (4 * es.length))
                let dNew : BitVec 64 → Prop := fun k =>
                  inRange p 40 k ∨ inRange nc (8 * csL.length) k ∨ inRange ne (4 * esL.length) k
                have hpack : (WithDom (FmpzMpolyBufAt p nv n csL esL) dNew ⋆
                    (FlintArenaAt arena ar' ⋆ R))
                    (storeMem (storeMem (storeMem ml i64 p nc) i64 (p + 8#64) ne)
                      i64 (p + 24#64) len) :=
                  fmpzMpolyBufAt_withDom_pack (p := p) (cPtr := nc) (ePtr := ne) (nv := nv)
                    (n := n) (cs := csL) (es := esL) (D := dNew)
                    (by omega) (by omega) hnvLt (by rw [hcsLLen, hesLLen]) (fun _ => Iff.rfl)
                    (by rw [← hlenBv]; framecalc using hAbs2)
                have hcons : ar.Conserves ar' dOld dNew := by
                  intro k
                  have hd1 := hdOld' k
                  have hd2 := hDomNe k
                  have hdlt1 : ar.Delta ar1 k ↔ inRange nc (8 * len.toNat) k := by
                    rw [hncEq]; simp [ar1, ArenaState.Delta, ArenaState.bump]
                  have hdlt02 : ar.Delta ar2 k ↔ ar.Delta ar1 k ∨ ar1.Delta ar2 k :=
                    ArenaState.Delta.trans hExt1 hExt12 hwf2 k
                  have hdltEq : ar.Delta ar' k ↔ ar.Delta ar2 k := by
                    simp [ar', ArenaState.Delta, ArenaState.retire]
                  dsimp only [ar', ar1, dNew, ArenaState.retire,
                        ArenaState.bump] at hd2 hdlt1 hdlt02 hdltEq ⊢
                  rw [hcsLLen, hesLLen]
                  grind
                refine ⟨hst1, hst2, hst3, ?_⟩
                exact (hQ 1#64 ar' csL esL dNew _ (Or.inr rfl)
                  (ArenaState.Wf.retire (ArenaState.Wf.retire hwf2))
                  (ArenaState.Extends.trans hExt02
                    (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                      (ArenaState.Extends.retire _ _)))
                  hcons (fun h => by omega)).1
                  rfl (by omega) (by omega) htkC htkE (by framecalc using hpack)
            · wp_unfold
              exact hJ 0#64 m2 ⟨csInit, esInit, Nat.zero_le _, hcsInitLen, hesInitLen,
                by simp, by simp, by framecalc using hflat2⟩
          · fbranch hnvPos hnvZero
            · have hnvGt0 : 0 < nv := by rw [← hnvNat]; exact hnvPos
              have hneBytes : (len * BitVec.ofNat 64 nv * 4#64).toNat = 4 * (len.toNat * nv) := by
                rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat,
                  show (4#64 : BitVec 64).toNat = 4 from rfl]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              let neReq := 4 * (len.toNat * nv)
              let neAl := ((neReq + 7) / 8) * 8
              have hneReqPos : 0 < neReq := by
                have h1 : 1 * 1 ≤ len.toNat * nv := Nat.mul_le_mul (by omega) (by omega)
                dsimp [neReq]; omega
              have hneAlEq : ((if (len * BitVec.ofNat 64 nv * (4 : BitVec 64)).toNat = 0 then 8
                  else (len * BitVec.ofNat 64 nv * (4 : BitVec 64)).toNat) + 7) / 8 * 8 = neAl := by
                change ((if (len * BitVec.ofNat 64 nv * 4#64).toNat = 0 then 8
                  else (len * BitVec.ofNat 64 nv * 4#64).toNat) + 7) / 8 * 8 = neAl
                rw [hneBytes]; split <;> omega
              wp_unfold; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar1, array64 nc csInit ⋆ WithDom (FmpzMpolyBufAt p nv n cs es) dOld ⋆ R,
                hwf1, by framecalc using hm1Arr, ?_⟩
              dsimp only; intro ne m2 hAlloc2
              fbranch hneNull hneNn
              · rcases hAlloc2 with ⟨_, hm2⟩ | ⟨_, hne, _⟩
                · have hAbsNc := arena_absorb_array64 (by omega : 8 * csInit.length ≤ 2 ^ 64)
                    (by framecalc using hm2 : (FlintArenaAt arena ar1 ⋆ array64 nc csInit ⋆ _) m2)
                  let arFail := ar1.retire (inRange nc (8 * csInit.length))
                  have hconsFail : ar.Conserves arFail dOld dOld := by
                    intro k
                    have hdlt : ar.Delta arFail k ↔ inRange nc (8 * len.toNat) k := by
                      rw [hncEq]; simp [arFail, ar1, ArenaState.Delta, ArenaState.retire,
                        ArenaState.bump]
                    dsimp only [arFail, ar1, ArenaState.retire, ArenaState.bump] at hdlt ⊢
                    rw [hcsInitLen]; grind
                  wp_unfold
                  exact (hQ 0#64 arFail cs es dOld m2 (Or.inl rfl) (ArenaState.Wf.retire hwf1)
                    (ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire _ _))
                    hconsFail (fun h => by omega)).2 rfl rfl (by framecalc using hAbsNc)
                · exact absurd hneNull hne
              · rcases hAlloc2 with ⟨h0, _⟩ | ⟨hneEq, _, hneLe, hwf2, hExt12, hm2⟩
                · exact absurd h0 hneNn
                rw [hneAlEq] at hneLe hwf2 hExt12 hm2
                have hpadSum : neReq + (neAl - neReq) = neAl := by dsimp [neAl]; omega
                have hsp : region ne neAl =
                    (region ne neReq ⋆ region (ne + BitVec.ofNat 64 neReq) (neAl - neReq)) := by
                  simpa [hpadSum] using region_split (a := ne) (n1 := neReq) (n2 := neAl - neReq)
                    (by dsimp [neAl, neReq]; omega)
                rw [hsp] at hm2
                obtain ⟨esInit, hesInitLen, hm2Arr⟩ :=
                  region_to_array32_sep (n := len.toNat * nv) (by dsimp [neReq]; omega)
                    (by framecalc using hm2 : (region ne (4 * (len.toNat * nv)) ⋆ _) m2)
                have hm2Pad := arena_absorb_region (by dsimp [neAl, neReq]; omega :
                    neAl - neReq ≤ 2 ^ 64)
                  (by framecalc using hm2Arr :
                    (FlintArenaAt arena (ar1.bump neAl) ⋆
                     region (ne + BitVec.ofNat 64 neReq) (neAl - neReq) ⋆ _) m2)
                let ar2 := (ar1.bump neAl).retire
                  (inRange (ne + BitVec.ofNat 64 neReq) (neAl - neReq))
                have hDomNe : ∀ k, (inRange ne (4 * (len.toNat * nv)) k ∨ ar2.retired k) ↔
                    (ar1.retired k ∨ ar1.Delta ar2 k) := by
                  intro k
                  have hadd := inRange_add_iff (a := ne) (k := k) (n1 := neReq)
                    (n2 := neAl - neReq) (by dsimp [neAl, neReq]; omega)
                  rw [hpadSum] at hadd
                  have hdlt : ar1.Delta ar2 k ↔ inRange ne neAl k := by
                    rw [hneEq]; simp [ar2, ArenaState.Delta, ArenaState.retire, ArenaState.bump]
                  dsimp only [ar2, ArenaState.retire, ArenaState.bump] at hdlt ⊢
                  change (inRange ne neReq k ∨ ar1.retired k ∨
                    inRange (ne + BitVec.ofNat 64 neReq) (neAl - neReq) k) ↔ _
                  grind
                wp_unfold
                exact hJ ne m2 ⟨ar2, esInit, ArenaState.Wf.retire hwf2,
                  ArenaState.Extends.trans hExt12 (ArenaState.Extends.retire _ _),
                  hesInitLen, hDomNe, by framecalc using hm2Pad⟩
            · have hnvEq0 : nv = 0 := by
                have : (BitVec.ofNat 64 nv).toNat = 0 := by simpa using hnvZero
                rw [hnvNat] at this; exact this
              refine hJ 0#64 m1 ⟨ar1, [], hwf1, ArenaState.Extends.refl ar1, by simp [hnvEq0],
                fun k => by simp [hnvEq0, inRange_zero, ArenaState.Delta.self], ?_⟩
              rw [array_nil]; framecalc using hm1Arr
      · fbranch hnvGt0 hnvEq0
        · fbranch hlenTooBig hlenDivOk
          · exact (hQ 0#64 ar cs es dOld m (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
              (ArenaState.Conserves.refl ar dOld) (fun h => by omega)).2 rfl rfl hm
          · have hdivNat : (0x0FFFFFFF#64 / BitVec.ofNat 64 nv).toNat = 0x0FFFFFFF / nv := by
              rw [BitVec.toNat_udiv, hnvNat]; rfl
            have hleDiv : len.toNat ≤ 0x0FFFFFFF / nv := by rw [← hdivNat]; exact hlenDivOk
            have hProdLe : len.toNat * nv ≤ 0x0FFFFFFF :=
              Nat.le_trans (Nat.mul_le_mul_right nv hleDiv) (Nat.div_mul_le_self 0x0FFFFFFF nv)
            exact hJ hProdLe
        · have hnv0 : nv = 0 := by
            have hnvLe0 : (BitVec.ofNat 64 nv).toNat ≤ 0 := by
              simpa using hnvEq0
            rw [hnvNat] at hnvLe0; omega
          exact hJ (by simp [hnv0])

/-- `fmpz_mpoly_alloc_temp(arena, cap, nvars) -> ptr`: allocates fresh zero-length temp. -/
theorem fmpz_mpoly_alloc_temp_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec) :
    ∀ xs m Q X, fmpzMpolyAllocTempSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_alloc_temp.body xs m Q X := by
  rintro ⟨arena, cap, nvars, ⟨⟩⟩ m Q X ⟨ar, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_alloc_temp, fmpz_mpoly_alloc_temp_body]
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, R, hwf, hm, ?_⟩
  dsimp only; intro p m1 hAllocRes
  have hal40 : ((if BitVec.toNat (40 : BitVec 64) = 0 then 8
      else BitVec.toNat (40 : BitVec 64)) + 7) / 8 * 8 = 40 := by decide
  fbranch hnull hnn
  · rcases hAllocRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
    · wp_unfold
      exact (hQ 0#64 ar (fun _ => False) [] [] m1 hwf (ArenaState.Extends.refl ar)).1
        rfl (ArenaState.Conserves.refl ar _) hm1
    · exact absurd hnull hne
  · rcases hAllocRes with ⟨h0, _⟩ | ⟨hpEq, _, h40Le, hwf1, hExt1, hm1⟩
    · exact absurd h0 hnn
    rw [hal40] at h40Le hwf1 hExt1 hm1
    obtain ⟨w0, w1, w2, w3, w4, hm1Hdr⟩ := region_to_fmpzMpolyHdr_sep
      (by framecalc using hm1 : (region p 40 ⋆ _) m1)
    let ar1 := ar.bump 40
    obtain ⟨hs0, hm2⟩ := store_cell64 (m := m1)
      (R := cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ FlintArenaAt arena ar1 ⋆ R)
      0#64 (by framecalc using hm1Hdr)
    obtain ⟨hs1, hm3⟩ := store_cell64 (m := storeMem m1 i64 p 0#64)
      (R := cell64 p 0#64 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ FlintArenaAt arena ar1 ⋆ R)
      0#64 (by framecalc using hm2)
    obtain ⟨hs2, hm4⟩ := store_cell64 (m := storeMem (storeMem m1 i64 p 0#64) i64 (p + 8#64) 0#64)
      (R := cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ FlintArenaAt arena ar1 ⋆ R)
      0#64 (by framecalc using hm3)
    obtain ⟨hs3, hm5⟩ := store_cell64
      (m := storeMem (storeMem (storeMem m1 i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64)
      (R := cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆
        cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 32#64) w4 ⋆ FlintArenaAt arena ar1 ⋆ R)
      0#64 (by framecalc using hm4)
    obtain ⟨hs4, hm6⟩ := store_cell64
      (m := storeMem (storeMem (storeMem (storeMem m1 i64 p 0#64) i64 (p + 8#64) 0#64)
        i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64)
      (R := cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆
        cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) 0#64 ⋆ FlintArenaAt arena ar1 ⋆ R)
      nvars (by framecalc using hm5)
    have hnvSelf : BitVec.ofNat 64 nvars.toNat = nvars :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    let d0 : BitVec 64 → Prop := inRange p 40
    have hpack0 : (WithDom (FmpzMpolyBufAt p nvars.toNat 0 [] []) d0 ⋆
        (FlintArenaAt arena ar1 ⋆ R))
        (storeMem (storeMem (storeMem (storeMem (storeMem m1 i64 p 0#64) i64 (p + 8#64) 0#64)
          i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64) i64 (p + 32#64) nvars) := by
      refine fmpzMpolyBufAt_withDom_pack (p := p) (cPtr := 0#64) (ePtr := 0#64)
        (nv := nvars.toNat) (n := 0) (cs := []) (es := []) (D := d0)
        (Nat.le_refl 0) (by decide) (BitVec.isLt _) (by simp)
        (fun k => by simp [d0, inRange_zero]) ?_
      rw [hnvSelf, array64_nil, array_nil]
      framecalc using hm6
    have hcons0 : ar.Conserves ar1 (fun _ => False) d0 := by
      intro k
      have hdlt : ar.Delta ar1 k ↔ inRange p 40 k := by
        rw [hpEq]; simp [ar1, ArenaState.Delta, ArenaState.bump]
      dsimp only [ar1, d0, ArenaState.bump] at hdlt ⊢
      grind
    wp_unfold; refine ⟨hs0, hs1, hs2, hs3, hs4, ?_⟩
    refine wp_join0 (fun mOut =>
      ∃ (arOut : ArenaState) (dP : BitVec 64 → Prop)
        (cs : List (BitVec 64)) (es : List (BitVec 32)),
        arOut.Wf ∧ ar.Extends arOut ∧
        cap.toNat ≤ cs.length ∧ es.length = cs.length * nvars.toNat ∧
        ar.Conserves arOut (fun _ => False) dP ∧
        (FlintArenaAt arena arOut ⋆
         WithDom (FmpzMpolyBufAt p nvars.toNat 0 cs es) dP ⋆ R) mOut)
      (fun _ mOut hOut => ?_) (fun J hJ => ?_)
    · rcases hOut with ⟨arOut, dP, cs, es, hwfO, hExtO, hcapO, hesO, hConsO, hmO⟩
      simp only [Blocks.get]; wp_unfold
      exact (hQ p arOut dP cs es mOut hwfO hExtO).2 hnn hcapO hesO hConsO hmO
    · fbranch hcapPos hcapZero
      · refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar1, nvars.toNat, 0, [], [], d0, R, hwf1, by framecalc using hpack0, ?_⟩
        dsimp only; intro rc ar2 cs' es' dNew m' hrc hwf2 hExt12 hCons12 _
        have hExt02 := ArenaState.Extends.trans hExt1 hExt12
        have hCons02 := ArenaState.Conserves.trans hExt1 hExt12 hwf2 hcons0 hCons12
        refine ⟨fun h1 hle1 hlenLe _ _ hm' => ?_, fun h0 hdEq hm' => ?_⟩
        · subst h1
          have hes'Len : es'.length = cs'.length * nvars.toNat := by
            obtain ⟨_, _, _, _, _, hlen', _, _, _⟩ := fmpzMpolyBufAt_withDom_unpack
              (by framecalc using hm' : (WithDom (FmpzMpolyBufAt p nvars.toNat 0 cs' es') dNew ⋆
                    _) m')
            exact hlen'
          wp_unfold
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          exact hJ m' ⟨ar2, dNew, cs', es', hwf2, hExt02, hlenLe, hes'Len, hCons02, hm'⟩
        · subst h0; subst hdEq
          have hMem := withDom_toMemDom (by framecalc using hm' : (WithDom _ d0 ⋆ _) m')
          have hAbs := arena_absorb_memDom (by framecalc using hMem :
            (FlintArenaAt arena ar2 ⋆ MemDom d0 ⋆ R) m')
          let arFail := ar2.retire d0
          have hconsFail : ar.Conserves arFail (fun _ => False) (fun _ => False) := by
            intro k
            have hc := hCons02 k
            have hd : ar.Delta arFail k ↔ ar.Delta ar2 k := by
              simp [arFail, ArenaState.Delta, ArenaState.retire]
            dsimp only [arFail, ArenaState.retire] at hd ⊢
            grind
          wp_unfold
          refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          exact (hQ 0#64 arFail (fun _ => False) [] [] m' (ArenaState.Wf.retire hwf2)
            (ArenaState.Extends.trans hExt02 (ArenaState.Extends.retire _ _))).1
            rfl hconsFail hAbs
      · have hcap0 : cap.toNat = 0 := by simpa using hcapZero
        exact hJ _ ⟨ar1, d0, [], [], hwf1, hExt1, by simp [hcap0], by simp, hcons0,
          by framecalc using hpack0⟩

/-- `fmpz_mpoly_zero(p)`: sets `p->length = 0`, preserving `nvars`, `alloc`, and domain. -/
theorem fmpz_mpoly_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpzMpolyZeroSpec xs m Q X → Func.wp Γ fmpz_mpoly_zero.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, nv, alloc, dP, R, _, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨n, cs, es, hlen, hbuf⟩, hdom⟩, hr⟩
  have h0 : (WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hr⟩
  obtain ⟨cPtr, ePtr, _, hcsLt, hnvLt, hesLen, _, hD, hflat⟩ := fmpzMpolyBufAt_withDom_unpack h0
  obtain ⟨hst, hm1⟩ := store_cell64 0#64
    (by framecalc using hflat : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _) m)
  have hpack : (WithDom (FmpzMpolyAtCap st p (mpolyZero nv) alloc) dP ⋆ R)
      (storeMem m i64 (p + 16#64) 0#64) :=
    fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
      (hs := []) (cTail := cs) (eTail := es)
      (mpolyZero_isCanonical nv) (fun _ h => nomatch h) hnvLt rfl (by simpa using hlen)
      (by omega) hesLen trivial
      (by intro k; rw [hD k, hlen, hesLen, hlen]; rfl)
      (by simp only [mpolyZero, List.length_nil, List.nil_append, mpolyEncodeExps_nil];
          rw [← hlen]; framecalc using hm1)
  dsimp only [Func.wp, fmpz_mpoly_zero, fmpz_mpoly_zero_body]
  wp_unfold; exact ⟨hst, hQ _ hpack⟩

/-- `fmpz_mpoly_push_term(arena, p, coeff, exp) -> {0, 1}`: appends `(coeff, exp)` to raw `p`. -/
theorem fmpz_mpoly_push_term_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec) :
    ∀ xs m Q X, fmpzMpolyPushTermSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_push_term.body xs m Q X := by
  rintro ⟨arena, p, coeffH, expPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, P, c, alloc, expWs, dP, R, hwfSt, hwfAr, hdc, hexpLen, hm, hQ⟩
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, hal, hlt, het, _, hden,
      hD, hflat⟩ := fmpzMpolyRawAtCap_withDom_unpack (by framecalc using hm :
        (WithDom (FmpzMpolyRawAtCap st p P alloc) dP ⋆
         (FlintArenaAt arena ar ⋆ optExpArrayAt expPtr P.nvars expWs ⋆ R)) m)
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have halNat : (BitVec.ofNat 64 alloc).toNat = alloc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldAlloc : loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 alloc) :=
    loadVal_cell64 (by framecalc using hflat)
  have hRawBuf : (WithDom (FmpzMpolyBufAt p P.nvars P.terms.length (hs ++ cTail)
      (mpolyEncodeExps P.terms ++ eTail)) dP ⋆
      (FlintArenaAt arena ar ⋆ optExpArrayAt expPtr P.nvars expWs ⋆ R)) m := by
    refine fmpzMpolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
      (nv := P.nvars) (n := P.terms.length) (cs := hs ++ cTail)
      (es := mpolyEncodeExps P.terms ++ eTail) (D := dP)
      (by simp [hlen]) (by simp [hal, hlt]) hnvLt
      (by rw [List.length_append, mpolyEncodeExps_length hlenE, het, List.length_append,
            ← hlen, Nat.add_mul])
      (by intro k; rw [hD k]; simp only [List.length_append, hal,
            mpolyEncodeExps_length hlenE, het, ← hlen, ← Nat.add_mul])
      (by simp only [List.length_append, hal]; framecalc using hflat)
  dsimp only [Func.wp, fmpz_mpoly_push_term, fmpz_mpoly_push_term_body]
  refine wp_join0 (fun m1 =>
    ∃ (ar1 : ArenaState) (cs1 : List (BitVec 64)) (es1 : List (BitVec 32))
      (dP1 : BitVec 64 → Prop),
      ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dP dP1 ∧
      P.terms.length < cs1.length ∧
      cs1.take P.terms.length = hs ∧
      es1.take (P.terms.length * P.nvars) = mpolyEncodeExps P.terms ∧
      (FlintArenaAt arena ar1 ⋆
       WithDom (FmpzMpolyBufAt p P.nvars P.terms.length cs1 es1) dP1 ⋆
       optExpArrayAt expPtr P.nvars expWs ⋆ R) m1)
    (fun _ m1 hInv => ?_) (fun J hJ => ?_)
  · rcases hInv with ⟨ar1, cs1, es1, dP1, hwf1, hExt1, hCons1, hlt1, htkC1, htkE1, hm1⟩
    simp only [Blocks.get]; wp_unfold
    obtain ⟨cPtr1, ePtr1, _, hcs1Lt, _, hes1Len, hes1BytesLt, hD1, hflat1⟩ :=
      fmpzMpolyBufAt_withDom_unpack (by framecalc using hm1 :
        (WithDom (FmpzMpolyBufAt p P.nvars P.terms.length cs1 es1) dP1 ⋆ _) m1)
    have hldL1 : loadVal m1 i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
      loadVal_cell64 (by framecalc using hflat1)
    have hldC1 : loadVal m1 i64 p = some cPtr1 := loadVal_cell64 (by framecalc using hflat1)
    have hldNv1 : loadVal m1 i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) :=
      loadVal_cell64 (by framecalc using hflat1)
    obtain ⟨hstC, hm2⟩ := array64_store_idx_mp (a := cPtr1) (xs := cs1)
      (i := BitVec.ofNat 64 P.terms.length) (v := coeffH) (by rw [hlenNat]; omega)
      (by framecalc using hflat1 : (array64 cPtr1 cs1 ⋆ _) m1)
    let cs2 := cs1.set P.terms.length coeffH
    have hcs2Eq : cs1.set (BitVec.ofNat 64 P.terms.length).toNat coeffH = cs2 := by
      rw [hlenNat]
    rw [hcs2Eq] at hm2
    have hcs2Split : cs2 = (hs ++ [coeffH]) ++ cs1.drop (P.terms.length + 1) := by
      have h1 : cs1 = cs1.take P.terms.length ++
          (cs1[P.terms.length]'hlt1 :: cs1.drop (P.terms.length + 1)) := by
        rw [← List.drop_eq_getElem_cons hlt1, List.take_append_drop]
      have h2 : cs2.take P.terms.length = hs := by
        rw [← htkC1]
        apply List.ext_getElem (by simp [cs2])
        intro k hk1 hk2
        have hkp : k < P.terms.length := by
          simp [List.length_take_of_le (by omega : P.terms.length ≤ cs1.length)] at hk2; exact hk2
        simp [cs2, List.getElem_set_ne (by omega : P.terms.length ≠ k)]
      have h3 : cs2.take (P.terms.length + 1) = hs ++ [coeffH] := by
        rw [List.take_succ_eq_append_getElem (by simp [cs2]; omega), h2]
        simp [cs2]
      have h4 : cs2.drop (P.terms.length + 1) = cs1.drop (P.terms.length + 1) := by
        apply List.ext_getElem (by simp [cs2])
        intro k hk1 hk2
        simp [cs2, List.getElem_set_ne (by omega : P.terms.length ≠ P.terms.length + 1 + k)]
      rw [← h3, ← h4, List.take_append_drop]
    have hldNv2 : loadVal (storeMem m1 i64 (cPtr1 + BitVec.ofNat 64 P.terms.length * 8#64) coeffH)
        i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) :=
      loadVal_cell64 (by framecalc using hm2)
    refine ⟨BitVec.ofNat 64 P.terms.length, hldL1, cPtr1, hldC1, hstC, ?_⟩
    let P' : FmpzMpoly := ⟨P.nvars, P.terms ++ [⟨c, expWs.map BitVec.toNat⟩]⟩
    refine wp_join0 (fun m3 =>
      ∃ eTail' : List (BitVec 32),
        eTail'.length = (cs1.drop (P.terms.length + 1)).length * P.nvars ∧
        (FlintArenaAt arena ar1 ⋆
         cell64 p cPtr1 ⋆ cell64 (p + 8#64) ePtr1 ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
         cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
         array64 cPtr1 ((hs ++ [coeffH]) ++ cs1.drop (P.terms.length + 1)) ⋆
         array (t := i32) ePtr1 (mpolyEncodeExps P'.terms ++ eTail') ⋆
         optExpArrayAt expPtr P.nvars expWs ⋆ R) m3)
      (fun _ m3 hInv3 => ?_) (fun J2 hJ2 => ?_)
    · rcases hInv3 with ⟨eTail', het', hm3⟩
      simp only [Blocks.get]; wp_unfold
      have hlen1Bv : BitVec.ofNat 64 P.terms.length + 1#64 =
          BitVec.ofNat 64 P'.terms.length := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hlenNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by simp [P']; omega)]
        simp [P']
      obtain ⟨hstL, hm4⟩ := store_cell64 (m := m3) (BitVec.ofNat 64 P'.terms.length)
        (by framecalc using hm3 : (cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆ _) m3)
      have hlenE' : ∀ t ∈ P'.terms, t.exp.length = P'.nvars := by
        intro t ht; simp only [P', List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact hlenE t ht
        · simp [P', hexpLen]
      have hu32' : mpolyExpsU32 P'.terms := by
        intro t ht x hx; simp only [P', List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact hu32 t ht x hx
        · simp only [List.mem_map] at hx
          rcases hx with ⟨w, _, rfl⟩; exact BitVec.isLt w
      have hden' : BigIntListDenotes st (hs ++ [coeffH]) (P'.terms.map fun t => t.coeff) := by
        simp only [P', List.map_append, List.map_cons, List.map_nil]
        exact BigIntListDenotes.append hden ⟨hdc, trivial⟩
      have hhal' : (hs ++ [coeffH]).length + (cs1.drop (P.terms.length + 1)).length = cs1.length :=
        by
        simp [hlen]; omega
      have hpack : (WithDom (FmpzMpolyRawAtCap st p P' cs1.length) dP1 ⋆
          (FlintArenaAt arena ar1 ⋆ optExpArrayAt expPtr P.nvars expWs ⋆ R))
          (storeMem m3 i64 (p + 16#64) (BitVec.ofNat 64 P'.terms.length)) :=
        fmpzMpolyRawAtCap_withDom_pack (p := p) (cPtr := cPtr1) (ePtr := ePtr1)
          (hs := hs ++ [coeffH]) (cTail := cs1.drop (P.terms.length + 1)) (eTail := eTail')
          hlenE' hu32' hnvLt (by simp [P', hlen]) hhal' hcs1Lt het' hden'
          (by intro k; rw [hD1 k, hes1Len]) (by framecalc using hm4)
      refine ⟨hstL, ?_⟩
      change Q (1#64, ()) (storeMem m3 i64 (p + 16#64) (BitVec.ofNat 64 P.terms.length + 1#64))
      rw [hlen1Bv]
      exact (hQ 1#64 ar1 cs1.length dP1 _ (Or.inr rfl) hwf1 hExt1 hCons1).1 rfl
        (by framecalc using hpack)
    · wp_unfold; refine ⟨BitVec.ofNat 64 P.nvars, hldNv2, ?_⟩
      fbranch hnvPos hnvZero
      · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
        have hnvNe0 : P.nvars ≠ 0 := by omega
        have hldE1 :
          loadVal (storeMem m1 i64 (cPtr1 + BitVec.ofNat 64 P.terms.length * 8#64) coeffH)
            i64 (p + 8#64) = some ePtr1 := loadVal_cell64 (by framecalc using hm2)
        have hldNv3 :
          loadVal (storeMem m1 i64 (cPtr1 + BitVec.ofNat 64 P.terms.length * 8#64) coeffH)
            i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) :=
          loadVal_cell64 (by framecalc using hm2)
        have hsumNv : P.terms.length * P.nvars + P.nvars = (P.terms.length + 1) * P.nvars := by
          rw [Nat.add_mul, Nat.one_mul]
        have hbound : (P.terms.length + 1) * P.nvars ≤ cs1.length * P.nvars :=
          Nat.mul_le_mul_right P.nvars (by omega)
        have hptrE : ePtr1 + BitVec.ofNat 64 P.terms.length * BitVec.ofNat 64 P.nvars *
            (4 : BitVec 64) = ePtr1 + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars)) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_mul, hlenNat, hnvNat,
            show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : P.terms.length * P.nvars < 2 ^ 64), Nat.mul_comm]
        have hFoc := array32_slice_focus (a := ePtr1) (xs := es1)
          (off := P.terms.length * P.nvars) (len := P.nvars) (by rw [hes1Len]; omega)
        have hmFoc := hm2
        rw [hFoc] at hmFoc
        unfold optExpArrayAt at hmFoc
        simp only [hnvNe0, ↓reduceIte] at hmFoc
        refine ⟨ePtr1, hldE1, BitVec.ofNat 64 P.nvars, hldNv3, BitVec.ofNat 64 P.nvars, hldNv3, ?_⟩
        refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
        rw [hptrE]
        refine ⟨(es1.drop (P.terms.length * P.nvars)).take P.nvars, expWs, _,
          by rw [List.length_take_of_le (by simp [hes1Len]; omega), hnvNat],
          by rw [hexpLen, hnvNat], by framecalc using hmFoc, ?_⟩
        intro m3 hm3
        have hRep := array32_slice_repack (a := ePtr1) (xs := es1) (ys := expWs)
          (off := P.terms.length * P.nvars) (len := P.nvars) (by rw [hes1Len]; omega) hexpLen
        have hm3' : ((array (t :=
              i32) (ePtr1 + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) expWs ⋆
            (array (t := i32) ePtr1 (es1.take (P.terms.length * P.nvars)) ⋆
             array (t := i32) (ePtr1 + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars + P.nvars)))
               (es1.drop (P.terms.length * P.nvars + P.nvars)))) ⋆
            (FlintArenaAt arena ar1 ⋆ cell64 p cPtr1 ⋆ cell64 (p + 8#64) ePtr1 ⋆
             cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
             cell64 (p + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
             cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
             array64 cPtr1 cs2 ⋆ array (t := i32) expPtr expWs ⋆ R)) m3 := by framecalc using hm3
        rw [hRep, htkE1, hcs2Split] at hm3'
        have henc' : mpolyEncodeExps P'.terms = mpolyEncodeExps P.terms ++ expWs := by
          simp only [P', mpolyEncodeExps_append, mpolyEncodeExps_cons, mpolyEncodeExps_nil,
            List.append_nil, bv32_map_toNat_ofNat]
        rw [← henc'] at hm3'
        have hdropLen : (es1.drop (P.terms.length * P.nvars + P.nvars)).length =
            (cs1.drop (P.terms.length + 1)).length * P.nvars := by
          rw [List.length_drop, List.length_drop, hes1Len, hsumNv, Nat.sub_mul]
        wp_unfold
        refine hJ2 m3 ⟨es1.drop (P.terms.length * P.nvars + P.nvars), hdropLen, ?_⟩
        unfold optExpArrayAt; simp only [hnvNe0, ↓reduceIte]
        framecalc using hm3'
      · have hnvEq0 : P.nvars = 0 := by
          have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by simpa using hnvZero
          rw [hnvNat] at this; exact this
        have hes1Nil : es1 = [] := List.eq_nil_of_length_eq_zero (by rw [hes1Len, hnvEq0]; simp)
        have hencNil : mpolyEncodeExps P'.terms = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [mpolyEncodeExps_length (nv := 0)]
          · simp
          · intro t ht; simp only [P', List.mem_append, List.mem_singleton] at ht
            rcases ht with ht | rfl
            · rw [hlenE t ht, hnvEq0]
            · simp [hexpLen, hnvEq0]
        rw [hcs2Split, hes1Nil] at hm2
        refine hJ2 _ ⟨[], by simp [hnvEq0], ?_⟩
        rw [hencNil, List.nil_append]
        framecalc using hm2
  · wp_unfold; refine ⟨BitVec.ofNat 64 P.terms.length, hldLen, BitVec.ofNat 64 alloc, hldAlloc, ?_⟩
    fbranch hge hltAlloc
    · rw [hlenNat, halNat] at hge
      have hldAlloc2 : loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 alloc) := hldAlloc
      fjoin_vars (inv := fun ncap m0 => m0 = m ∧ alloc < ncap.toNat)
      · rintro ⟨rfl, hncapGt⟩
        wp_unfold; refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar, P.nvars, P.terms.length, hs ++ cTail, mpolyEncodeExps P.terms ++ eTail,
          dP, optExpArrayAt expPtr P.nvars expWs ⋆ R, hwfAr, by framecalc using hRawBuf, ?_⟩
        dsimp only; intro rc ar1 cs1 es1 dP1 m1 hrc hwf1 hExt1 hCons1 _
        refine ⟨fun h1 hle1 hlenLe htkC1 htkE1 hm1 => ?_, fun h0 hdEq hm1 => ?_⟩
        · subst h1
          have htkHs : cs1.take P.terms.length = hs := by
            rw [htkC1, ← hlen, List.take_left]
          have htkEs : es1.take (P.terms.length * P.nvars) = mpolyEncodeExps P.terms := by
            rw [htkE1, ← mpolyEncodeExps_length hlenE, List.take_left]
          wp_unfold
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          exact hJ m1 ⟨ar1, cs1, es1, dP1, hwf1, hExt1, hCons1, by omega, htkHs, htkEs,
            by framecalc using hm1⟩
        · subst h0; subst hdEq
          obtain ⟨cPtr1, ePtr1, _, _, _, _, _, hD1, hflat1⟩ := fmpzMpolyBufAt_withDom_unpack
            (by framecalc using hm1 : (WithDom (FmpzMpolyBufAt p P.nvars P.terms.length
              (hs ++ cTail) (mpolyEncodeExps P.terms ++ eTail)) dP1 ⋆ _) m1)
          have hraw1 : (WithDom (FmpzMpolyRawAtCap st p P alloc) dP1 ⋆
              (FlintArenaAt arena ar1 ⋆ optExpArrayAt expPtr P.nvars expWs ⋆ R)) m1 :=
            fmpzMpolyRawAtCap_withDom_pack (p := p) (cPtr := cPtr1) (ePtr := ePtr1)
              (hs := hs) (cTail := cTail) (eTail := eTail) hlenE hu32 hnvLt hlen hal hlt het hden
              (by intro k; rw [hD1 k]; simp only [List.length_append, hal,
                mpolyEncodeExps_length hlenE, het, ← hlen, ← Nat.add_mul])
              (by simp only [List.length_append, hal] at hflat1; framecalc using hflat1)
          wp_unfold
          refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          exact (hQ 0#64 ar1 alloc dP1 m1 (Or.inl rfl) hwf1 hExt1 hCons1).2 rfl rfl
            (by framecalc using hraw1)
      · wp_unfold; refine ⟨BitVec.ofNat 64 alloc, hldAlloc2, ?_⟩
        fbranch hlt8 hge8
        · rw [halNat, show (8 : BitVec 64).toNat = 8 from rfl] at hlt8
          exact hJ 8#64 m ⟨rfl, by simp; omega⟩
        · rw [halNat, show (8 : BitVec 64).toNat = 8 from rfl] at hge8
          refine ⟨BitVec.ofNat 64 alloc, hldAlloc2, ?_⟩
          have hmul2 : (BitVec.ofNat 64 alloc * (2 : BitVec 64)).toNat = 2 * alloc := by
            rw [BitVec.toNat_mul, halNat, show (2 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
          exact hJ (BitVec.ofNat 64 alloc * 2#64) m ⟨rfl, by
            change alloc < (BitVec.ofNat 64 alloc * (2 : BitVec 64)).toNat; omega⟩
    · rw [hlenNat, halNat] at hltAlloc
      refine hJ m ⟨ar, hs ++ cTail, mpolyEncodeExps P.terms ++ eTail, dP, hwfAr,
        ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar dP, by simp [hal, hltAlloc],
        by rw [← hlen, List.take_left],
        by rw [← mpolyEncodeExps_length hlenE, List.take_left], by framecalc using hRawBuf⟩

/-- `fmpz_mpoly_one(arena, p) -> {0, 1}`: sets `p = 1`, zero-realloc when `1 ≤ alloc`. -/
theorem fmpz_mpoly_one_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec) :
    ∀ xs m Q X, fmpzMpolyOneSpec xs m Q X → Func.wp Γ fmpz_mpoly_one.body xs m Q X := by
  rintro ⟨arena, p, ⟨⟩⟩ m Q X ⟨st, ar, nv, alloc, dP, R, hwfSt, hwfAr, hm, hQ⟩
  have hBuf : ∃ n cs es, cs.length = alloc ∧
      (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ R) m := by
    have h0 : (WithDom (FmpzMpolySlotCapNv p nv alloc) dP ⋆ (FlintArenaAt arena ar ⋆ R)) m := by
      framecalc using hm
    rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, ⟨⟨n, cs, es, hlen, hbuf⟩, hdom⟩, hr⟩
    have hm' : (WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ (FlintArenaAt arena ar ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hr⟩
    exact ⟨n, cs, es, hlen, by framecalc using hm'⟩
  obtain ⟨n, cs, es, hcsLen, hmBuf⟩ := hBuf
  dsimp only [Func.wp, fmpz_mpoly_one, fmpz_mpoly_one_body]
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, nv, n, cs, es, dP, R, hwfAr, hmBuf, ?_⟩
  dsimp only; intro rc ar1 cs1 es1 dP1 m1 hrc hwf1 hExt1 hCons1 hNoRealloc
  refine ⟨fun h1 hle1 h1le _ _ hm1 => ?_, fun h0 hdEq hm1 => ?_⟩
  · subst h1
    have h1le' : 1 ≤ cs1.length := by simpa using h1le
    obtain ⟨cPtr1, ePtr1, _, hcs1Lt, hnvLt, hes1Len, _, hD1, hflat1⟩ :=
      fmpzMpolyBufAt_withDom_unpack (by framecalc using hm1 :
        (WithDom (FmpzMpolyBufAt p nv n cs1 es1) dP1 ⋆ _) m1)
    have hldC1 : loadVal m1 i64 p = some cPtr1 := loadVal_cell64 (by framecalc using hflat1)
    obtain ⟨hstC, hm2⟩ := array64_store_idx_mp (a := cPtr1) (xs := cs1) (i := 0#64) (v := 3#64)
      (by simp; omega) (by framecalc using hflat1 : (array64 cPtr1 cs1 ⋆ _) m1)
    have hldNv2 : loadVal (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64) i64 (p + 32#64) =
        some (BitVec.ofNat 64 nv) := loadVal_cell64 (by framecalc using hm2)
    have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
    have hcs2Split : cs1.set 0 3#64 = [3#64] ++ cs1.drop 1 := by
      cases cs1 with
      | nil => simp at h1le'
      | cons _ tl => simp
    wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine ⟨cPtr1, hldC1, hstC, ?_⟩
    refine wp_join0 (fun m3 =>
      ∃ eTail' : List (BitVec 32),
        eTail'.length = (cs1.drop 1).length * nv ∧
        (FlintArenaAt arena ar1 ⋆ cell64 p cPtr1 ⋆ cell64 (p + 8#64) ePtr1 ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
         cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
         array64 cPtr1 ([3#64] ++ cs1.drop 1) ⋆
         array (t := i32) ePtr1 (mpolyEncodeExps (mpolyOne nv).terms ++ eTail') ⋆ R) m3)
      (fun _ m3 hInv3 => ?_) (fun J hJ => ?_)
    · rcases hInv3 with ⟨eTail', het', hm3⟩
      simp only [Blocks.get]; wp_unfold
      obtain ⟨hstL, hm4⟩ := store_cell64 (m := m3) 1#64
        (by framecalc using hm3 : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _) m3)
      have hu32 : mpolyExpsU32 (mpolyOne nv).terms := by
        intro t ht x hx; simp only [mpolyOne, List.mem_singleton] at ht; subst ht
        have := List.eq_of_mem_replicate hx; subst this; decide
      have hden1 : BigIntListDenotes st [3#64] ((mpolyOne nv).terms.map fun t => t.coeff) :=
        ⟨BigInt.Denotes.one st, trivial⟩
      have hhal1 : ([3#64] : List (BitVec 64)).length + (cs1.drop 1).length = cs1.length := by
        simp; omega
      have hpack : (WithDom (FmpzMpolyAtCap st p (mpolyOne nv) cs1.length) dP1 ⋆
          (FlintArenaAt arena ar1 ⋆ R)) (storeMem m3 i64 (p + 16#64) 1#64) :=
        fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr1) (ePtr := ePtr1)
          (hs := [3#64]) (cTail := cs1.drop 1) (eTail := eTail')
          (mpolyOne_isCanonical nv) hu32 hnvLt rfl hhal1 hcs1Lt het' hden1
          (by intro k; rw [hD1 k, hes1Len]; rfl)
          (by have hlen1 : (mpolyOne nv).terms.length = 1 := rfl
              rw [hlen1, mpolyOne_nvars]; framecalc using hm4)
      refine ⟨hstL, ?_⟩
      exact (hQ 1#64 ar1 cs1.length dP1 _ (Or.inr rfl) hwf1 hExt1 hCons1
        (fun h1al => by
          have ⟨_, hA, hD, hC, _⟩ := hNoRealloc (by simp [hcsLen]; exact h1al)
          exact ⟨rfl, hA, hD, by rw [hC, hcsLen]⟩)).1 rfl (by framecalc using hpack)
    · wp_unfold; refine ⟨BitVec.ofNat 64 nv, hldNv2, ?_⟩
      fbranch hnvPos hnvZero
      · have hnvGt0 : 0 < nv := by rw [← hnvNat]; exact hnvPos
        have hldE2 : loadVal (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64) i64 (p + 8#64) =
            some ePtr1 := loadVal_cell64 (by framecalc using hm2)
        have hnvLe : nv ≤ cs1.length * nv := by
          have h1 := Nat.mul_le_mul_right nv h1le'; simpa using h1
        have hFoc := array32_slice_focus (a := ePtr1) (xs := es1) (off := 0) (len := nv)
          (by rw [hes1Len, Nat.zero_add]; exact hnvLe)
        have hm2' : (array64 cPtr1 ([3#64] ++ cs1.drop 1) ⋆
            (FlintArenaAt arena ar1 ⋆ array (t := i32) ePtr1 es1 ⋆
             cell64 p cPtr1 ⋆ cell64 (p + 8#64) ePtr1 ⋆
             cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
             cell64 (p + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
             cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ R))
            (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64) := by
          have h := hm2; simp only [show (0#64 : BitVec 64).toNat = 0 from rfl] at h
          rw [hcs2Split] at h; framecalc using h
        rw [hFoc] at hm2'
        refine ⟨ePtr1, hldE2, BitVec.ofNat 64 nv, hldNv2, ?_⟩
        refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
        have ha0 : ePtr1 + BitVec.ofNat 64 (4 * 0) = ePtr1 := by simp
        rw [ha0] at hm2'
        refine ⟨(es1.drop 0).take nv, _,
          by rw [List.length_take_of_le (by simp [hes1Len]; exact hnvLe), hnvNat],
          by framecalc using hm2', ?_⟩
        intro m3 hm3
        have hRep := array32_slice_repack (a := ePtr1) (xs := es1)
          (ys := List.replicate nv 0#32) (off := 0) (len := nv)
          (by rw [hes1Len, Nat.zero_add]; exact hnvLe) (by simp)
        rw [ha0] at hRep
        have hm3' : ((array (t := i32) ePtr1 (List.replicate nv 0#32) ⋆
            (array (t := i32) ePtr1 (es1.take 0) ⋆
             array (t := i32) (ePtr1 + BitVec.ofNat 64 (4 * (0 + nv))) (es1.drop (0 + nv)))) ⋆
            (FlintArenaAt arena ar1 ⋆ cell64 p cPtr1 ⋆ cell64 (p + 8#64) ePtr1 ⋆
             cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
             cell64 (p + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
             cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
             array64 cPtr1 ([3#64] ++ cs1.drop 1) ⋆ R)) m3 := by
          rw [hnvNat] at hm3; framecalc using hm3
        rw [hRep] at hm3'
        have henc : mpolyEncodeExps (mpolyOne nv).terms = List.replicate nv 0#32 := by
          simp [mpolyOne, mpolyEncodeExps]
        have hdropLen : (es1.drop nv).length = (cs1.drop 1).length * nv := by
          rw [List.length_drop, List.length_drop, hes1Len, Nat.sub_mul, Nat.one_mul]
        refine hJ m3 ⟨es1.drop nv, hdropLen, ?_⟩
        rw [henc]; simp only [List.take_zero, List.nil_append, Nat.zero_add] at hm3'
        framecalc using hm3'
      · have hnvEq0 : nv = 0 := by
          have : (BitVec.ofNat 64 nv).toNat = 0 := by simpa using hnvZero
          rw [hnvNat] at this; exact this
        have hes1Nil : es1 = [] := List.eq_nil_of_length_eq_zero (by rw [hes1Len, hnvEq0]; simp)
        have henc : mpolyEncodeExps (mpolyOne nv).terms = [] := by
          simp [mpolyOne, hnvEq0, mpolyEncodeExps]
        have h := hm2; simp only [show (0#64 : BitVec 64).toNat = 0 from rfl] at h
        rw [hcs2Split, hes1Nil] at h
        refine hJ _ ⟨[], by simp [hnvEq0], ?_⟩
        rw [henc, List.nil_append]; framecalc using h
  · subst h0; subst hdEq
    wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hslot : (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolySlotCapNv p nv alloc) dP1 ⋆ R) m1 := by
      have hm' : (WithDom (FmpzMpolyBufAt p nv n cs es) dP1 ⋆ (FlintArenaAt arena ar1 ⋆ R)) m1 := by
        framecalc using hm1
      have h1 := withDom_mono_pred (P' := FmpzMpolySlotCapNv p nv alloc)
        (fun _ hb => ⟨n, cs, es, hcsLen, hb⟩) hm'
      framecalc using h1
    exact (hQ 0#64 ar1 alloc dP1 m1 (Or.inl rfl) hwf1 hExt1 hCons1
      (fun h1al => by
        have ⟨hrc, _⟩ := hNoRealloc (by simp [hcsLen]; exact h1al)
        exact absurd hrc (by decide))).2 rfl hslot

/-- `fmpz_mpoly_set_si(ctx, p, v) -> {0, 1}`: sets `p = v` (constant polynomial). -/
theorem fmpz_mpoly_set_si_wp (Γ : Env)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec) :
    ∀ xs m Q X, fmpzMpolySetSiSpec xs m Q X → Func.wp Γ fmpz_mpoly_set_si.body xs m Q X := by
  rintro ⟨ctx, p, v, ⟨⟩⟩ m Q X ⟨st, ar, nv, alloc, dP, R, hwfSt, hwfAr, hm, hQ⟩
  obtain ⟨pool, arena, hmCtx⟩ := mpolyCtxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆
      (WithDom (FmpzMpolySlotCapNv p nv alloc) dP ⋆ R)) m)
  have hBuf : ∃ n cs es, cs.length = alloc ∧
      (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ R) m := by
    have h0 : (WithDom (FmpzMpolySlotCapNv p nv alloc) dP ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m := by framecalc using hmCtx
    rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, ⟨⟨n, cs, es, hlen, hbuf⟩, hdom⟩, hr⟩
    have hm' : (WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hr⟩
    exact ⟨n, cs, es, hlen, by framecalc using hm'⟩
  obtain ⟨n, cs, es, hcsLen, hmBuf⟩ := hBuf
  dsimp only [Func.wp, fmpz_mpoly_set_si, fmpz_mpoly_set_si_body]
  fbranch hv0 hvNz
  · have hvInt : v.toInt = 0 := by subst hv0; rfl
    obtain ⟨cPtr, ePtr, _, hcsLt, hnvLt, hesLen, _, hD, hflat⟩ := fmpzMpolyBufAt_withDom_unpack
      (by framecalc using hmBuf : (WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ _) m)
    obtain ⟨hst, hm1⟩ := store_cell64 (m := m) 0#64
      (by framecalc using hflat : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _) m)
    have hpack : (WithDom (FmpzMpolyAtCap st p (mpolyConstSpec nv v.toInt) alloc) dP ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) (storeMem m i64 (p + 16#64) 0#64) := by
      rw [hvInt]; unfold mpolyConstSpec; simp only [↓reduceIte]
      exact fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
        (hs := []) (cTail := cs) (eTail := es)
        (mpolyZero_isCanonical nv) (fun _ h => nomatch h) hnvLt rfl (by simpa using hcsLen)
        (by omega) hesLen trivial (by intro k; rw [hD k, hcsLen, hesLen, hcsLen])
        (by simp only [List.length_nil, List.nil_append, mpolyEncodeExps_nil];
            rw [← hcsLen]; framecalc using hm1)
    have hpackAt : (FlintPolyCtxAt ctx st ar ⋆
        WithDom (FmpzMpolyAtCap st p (mpolyConstSpec nv v.toInt) alloc) dP ⋆ R)
        (storeMem m i64 (p + 16#64) 0#64) := by
      have h1 := mpolyCtxPtrs_to_at (by framecalc using hpack :
        (MpolyCtxPtrs ctx pool arena st ar ⋆ _) (storeMem m i64 (p + 16#64) 0#64))
      framecalc using h1
    wp_unfold; refine ⟨hst, ?_⟩
    exact (hQ 1#64 st ar alloc dP _ (Or.inr rfl) hwfSt (PoolState.Extends.refl st)
      hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dP)).1 rfl hpackAt
  · have hvIntNz : v.toInt ≠ 0 := by
      intro h; apply hvNz
      have : v.toNat = 0 := by
        have hlt := BitVec.isLt v
        have hti := BitVec.toInt_eq_toNat_cond v
        split at hti <;> omega
      exact BitVec.eq_of_toNat_eq this
    have hUnp := mpolyCtxPtrs_unpack (by framecalc using hmBuf :
      (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
    have hldPool : loadVal m i64 ctx = some pool :=
      loadVal_cell64 (by framecalc using hUnp)
    refine ⟨pool, hldPool, ?_⟩
    refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
    refine ⟨st, cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar ⋆
      WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ R, hwfSt, by framecalc using hUnp, ?_⟩
    dsimp only; intro h st1 m1 hwfSt1 hExtSt1 hhRes hm1
    fbranch hh0 hhNz
    · have hm1Slot : (FlintPolyCtxAt ctx st1 ar ⋆ WithDom (FmpzMpolySlotCapNv p nv alloc) dP ⋆
          R) m1 := by
        have hCtx1 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (by framecalc using hm1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
           FlintArenaAt arena ar ⋆ _) m1))
        have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p nv alloc)
          (fun _ hb => ⟨n, cs, es, hcsLen, hb⟩)
          (by framecalc using hCtx1 : (WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ _) m1)
        framecalc using hSl
      exact (hQ 0#64 st1 ar alloc dP m1 (Or.inl rfl) hwfSt1 hExtSt1 hwfAr
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dP)).2 rfl hm1Slot
    · have hhDen : BigInt.Denotes st1 h v.toInt := by
        rcases hhRes with h0 | hd
        · exact absurd h0 hhNz
        · exact hd
      have hldAr : loadVal m1 i64 (ctx + 8#64) = some arena :=
        loadVal_cell64 (by framecalc using hm1)
      refine ⟨arena, hldAr, ?_⟩
      refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, nv, n, cs, es, dP,
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆ R,
        hwfAr, by framecalc using hm1, ?_⟩
      dsimp only; intro rc ar1 cs1 es1 dP1 m2 hrc hwfAr1 hExtAr1 hCons1 _
      refine ⟨fun h1 hle1 h1le _ _ hm2 => ?_, fun h0 hdEq hm2 => ?_⟩
      · subst h1
        have h1le' : 1 ≤ cs1.length := by simpa using h1le
        obtain ⟨cPtr1, ePtr1, _, hcs1Lt, hnvLt, hes1Len, _, hD1, hflat1⟩ :=
          fmpzMpolyBufAt_withDom_unpack (by framecalc using hm2 :
            (WithDom (FmpzMpolyBufAt p nv n cs1 es1) dP1 ⋆ _) m2)
        have hldC1 : loadVal m2 i64 p = some cPtr1 := loadVal_cell64 (by framecalc using hflat1)
        obtain ⟨hstC, hm3⟩ := array64_store_idx_mp (a := cPtr1) (xs := cs1) (i := 0#64) (v := h)
          (by simp; omega) (by framecalc using hflat1 : (array64 cPtr1 cs1 ⋆ _) m2)
        have hldNv3 : loadVal (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h) i64 (p + 32#64) =
            some (BitVec.ofNat 64 nv) := loadVal_cell64 (by framecalc using hm3)
        have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
        have hcs2Split : cs1.set 0 h = [h] ++ cs1.drop 1 := by
          cases cs1 with
          | nil => simp at h1le'
          | cons _ tl => simp
        wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        refine ⟨cPtr1, hldC1, hstC, ?_⟩
        refine wp_join0 (fun m4 =>
          ∃ eTail' : List (BitVec 32),
            eTail'.length = (cs1.drop 1).length * nv ∧
            (MpolyCtxPtrs ctx pool arena st1 ar1 ⋆ cell64 p cPtr1 ⋆ cell64 (p + 8#64) ePtr1 ⋆
             cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
             cell64 (p + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
             cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
             array64 cPtr1 ([h] ++ cs1.drop 1) ⋆
             array (t := i32) ePtr1 (mpolyEncodeExps (mpolyConstSpec nv v.toInt).terms ++ eTail') ⋆
             R) m4)
          (fun _ m4 hInv4 => ?_) (fun J hJ => ?_)
        · rcases hInv4 with ⟨eTail', het', hm4⟩
          simp only [Blocks.get]; wp_unfold
          obtain ⟨hstL, hm5⟩ := store_cell64 (m := m4) 1#64
            (by framecalc using hm4 : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _) m4)
          have hconstCan : mpolyIsCanonical (mpolyConstSpec nv v.toInt) := by
            unfold mpolyConstSpec; simp only [hvIntNz, ↓reduceIte]
            refine ⟨fun t ht => ?_, trivial⟩
            simp only [List.mem_singleton] at ht; subst ht
            exact ⟨hvIntNz, by simp⟩
          have hu32 : mpolyExpsU32 (mpolyConstSpec nv v.toInt).terms := by
            unfold mpolyConstSpec; simp only [hvIntNz, ↓reduceIte]
            intro t ht x hx; simp only [List.mem_singleton] at ht; subst ht
            have := List.eq_of_mem_replicate hx; subst this; decide
          have hden1 : BigIntListDenotes st1 [h]
              ((mpolyConstSpec nv v.toInt).terms.map fun t => t.coeff) := by
            unfold mpolyConstSpec; simp only [hvIntNz, ↓reduceIte]; exact ⟨hhDen, trivial⟩
          have hlenConst : (mpolyConstSpec nv v.toInt).terms.length = 1 := by
            unfold mpolyConstSpec; simp [hvIntNz]
          have hnvConst : (mpolyConstSpec nv v.toInt).nvars = nv := by
            unfold mpolyConstSpec; simp [hvIntNz]
          have hpack : (WithDom (FmpzMpolyAtCap st1 p (mpolyConstSpec nv v.toInt) cs1.length) dP1 ⋆
              (MpolyCtxPtrs ctx pool arena st1 ar1 ⋆ R)) (storeMem m4 i64 (p + 16#64) 1#64) :=
            fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr1) (ePtr := ePtr1)
              (hs := [h]) (cTail := cs1.drop 1) (eTail := eTail')
              hconstCan hu32 (by rw [hnvConst]; exact hnvLt) (by simp [hlenConst])
              (by simp; omega) hcs1Lt (by rw [hnvConst]; exact het') hden1
              (by intro k; rw [hD1 k, hes1Len, hnvConst])
              (by rw [hlenConst, hnvConst]; framecalc using hm5)
          have hpackAt : (FlintPolyCtxAt ctx st1 ar1 ⋆
              WithDom (FmpzMpolyAtCap st1 p (mpolyConstSpec nv v.toInt) cs1.length) dP1 ⋆ R)
              (storeMem m4 i64 (p + 16#64) 1#64) := by
            have h1 := mpolyCtxPtrs_to_at (by framecalc using hpack :
              (MpolyCtxPtrs ctx pool arena st1 ar1 ⋆ _) (storeMem m4 i64 (p + 16#64) 1#64))
            framecalc using h1
          refine ⟨hstL, ?_⟩
          exact (hQ 1#64 st1 ar1 cs1.length dP1 _ (Or.inr rfl) hwfSt1 hExtSt1
            hwfAr1 hExtAr1 hCons1).1 rfl hpackAt
        · wp_unfold; refine ⟨BitVec.ofNat 64 nv, hldNv3, ?_⟩
          fbranch hnvPos hnvZero
          · have hnvGt0 : 0 < nv := by rw [← hnvNat]; exact hnvPos
            have hldE3 : loadVal (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h) i64 (p + 8#64) =
                some ePtr1 := loadVal_cell64 (by framecalc using hm3)
            have hnvLe : nv ≤ cs1.length * nv := by
              have h1 := Nat.mul_le_mul_right nv h1le'; simpa using h1
            have hFoc := array32_slice_focus (a := ePtr1) (xs := es1) (off := 0) (len := nv)
              (by rw [hes1Len, Nat.zero_add]; exact hnvLe)
            have hm3' : (array64 cPtr1 ([h] ++ cs1.drop 1) ⋆
                (MpolyCtxPtrs ctx pool arena st1 ar1 ⋆ array (t := i32) ePtr1 es1 ⋆
                 cell64 p cPtr1 ⋆ cell64 (p + 8#64) ePtr1 ⋆
                 cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
                 cell64 (p + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
                 cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ R))
                (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h) := by
              have h' := hm3; simp only [show (0#64 : BitVec 64).toNat = 0 from rfl] at h'
              rw [hcs2Split] at h'
              have hCtx := mpolyCtxPtrs_pack (by framecalc using h' :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
                 FlintArenaAt arena ar1 ⋆ _) (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h))
              framecalc using hCtx
            rw [hFoc] at hm3'
            refine ⟨ePtr1, hldE3, BitVec.ofNat 64 nv, hldNv3, ?_⟩
            refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
            have ha0 : ePtr1 + BitVec.ofNat 64 (4 * 0) = ePtr1 := by simp
            rw [ha0] at hm3'
            refine ⟨(es1.drop 0).take nv, _,
              by rw [List.length_take_of_le (by simp [hes1Len]; exact hnvLe), hnvNat],
              by framecalc using hm3', ?_⟩
            intro m4 hm4
            have hRep := array32_slice_repack (a := ePtr1) (xs := es1)
              (ys := List.replicate nv 0#32) (off := 0) (len := nv)
              (by rw [hes1Len, Nat.zero_add]; exact hnvLe) (by simp)
            rw [ha0] at hRep
            have hm4' : ((array (t := i32) ePtr1 (List.replicate nv 0#32) ⋆
                (array (t := i32) ePtr1 (es1.take 0) ⋆
                 array (t := i32) (ePtr1 + BitVec.ofNat 64 (4 * (0 + nv))) (es1.drop (0 + nv)))) ⋆
                (MpolyCtxPtrs ctx pool arena st1 ar1 ⋆ cell64 p cPtr1 ⋆ cell64 (p + 8#64) ePtr1 ⋆
                 cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
                 cell64 (p + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
                 cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                 array64 cPtr1 ([h] ++ cs1.drop 1) ⋆ R)) m4 := by
              rw [hnvNat] at hm4; framecalc using hm4
            rw [hRep] at hm4'
            have henc : mpolyEncodeExps (mpolyConstSpec nv v.toInt).terms =
                List.replicate nv 0#32 := by
              unfold mpolyConstSpec; simp [hvIntNz, mpolyEncodeExps]
            have hdropLen : (es1.drop nv).length = (cs1.drop 1).length * nv := by
              rw [List.length_drop, List.length_drop, hes1Len, Nat.sub_mul, Nat.one_mul]
            refine hJ m4 ⟨es1.drop nv, hdropLen, ?_⟩
            rw [henc]; simp only [List.take_zero, List.nil_append, Nat.zero_add] at hm4'
            framecalc using hm4'
          · have hnvEq0 : nv = 0 := by
              have : (BitVec.ofNat 64 nv).toNat = 0 := by simpa using hnvZero
              rw [hnvNat] at this; exact this
            have hes1Nil : es1 = [] := List.eq_nil_of_length_eq_zero (by rw [hes1Len, hnvEq0]; simp)
            have henc : mpolyEncodeExps (mpolyConstSpec nv v.toInt).terms = [] := by
              unfold mpolyConstSpec; simp [hvIntNz, hnvEq0, mpolyEncodeExps]
            have h' := hm3; simp only [show (0#64 : BitVec 64).toNat = 0 from rfl] at h'
            rw [hcs2Split, hes1Nil] at h'
            have hCtx := mpolyCtxPtrs_pack (by framecalc using h' :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
               FlintArenaAt arena ar1 ⋆ _) (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h))
            refine hJ _ ⟨[], by simp [hnvEq0], ?_⟩
            rw [henc, List.nil_append]; framecalc using hCtx
      · subst h0; subst hdEq
        wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hCtx1 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (by framecalc using hm2 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
           FlintArenaAt arena ar1 ⋆ _) m2))
        have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p nv alloc)
          (fun _ hb => ⟨n, cs, es, hcsLen, hb⟩)
          (by framecalc using hCtx1 : (WithDom (FmpzMpolyBufAt p nv n cs es) dP1 ⋆ _) m2)
        exact (hQ 0#64 st1 ar1 alloc dP1 m2 (Or.inl rfl) hwfSt1 hExtSt1 hwfAr1 hExtAr1 hCons1).2
          rfl (by framecalc using hSl)

/-- `fmpz_mpoly_is_zero(p) -> 1` iff `P.terms = []`. -/
theorem fmpz_mpoly_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpzMpolyIsZeroSpec xs m Q X → Func.wp Γ fmpz_mpoly_is_zero.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, P, R, _, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨cPtr, ePtr, hs, cTail, eTail, _, _, hlen, hlt, _,
    _, hm1⟩, hr⟩
  have h12 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hr⟩
  have hld : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    loadVal_cell64 (m := m) (by framecalc using h12)
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_mpoly_is_zero, fmpz_mpoly_is_zero_body]
  fjoin_vars (inv := fun r m0 => m0 = m ∧ r = if P.terms = [] then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; wp_unfold; exact hQ
  · wp_unfold; refine ⟨BitVec.ofNat 64 P.terms.length, hld, ?_⟩
    fbranch hz hnz
    · have hnil : P.terms = [] := by
        have := congrArg BitVec.toNat hz; rw [hlenNat] at this
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      exact hJ 1#64 m ⟨rfl, by simp [hnil]⟩
    · have hne : P.terms ≠ [] := fun h0 => hnz (by rw [h0]; rfl)
      exact hJ 0#64 m ⟨rfl, by simp [hne]⟩

/-- `fmpz_mpoly_is_one(pool, p) -> 1` iff `P = mpolyOne P.nvars`. -/
theorem fmpz_mpoly_is_one_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hExpZero : Γ.Has "mpoly_exp_is_zero" mpolyExpIsZeroSpec) :
    ∀ xs m Q X, fmpzMpolyIsOneSpec xs m Q X → Func.wp Γ fmpz_mpoly_is_one.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, P, R, hwfSt, hm, hQ⟩
  have hm0 : (FmpzMpolyAt st p P ⋆ (BiPool.At pool st ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, ⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hlen,
    hlt, het, hden, hm1⟩, hr⟩
  have hflat : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆
      array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆
      BiPool.At pool st ⋆ R) m := by
    have h12 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hr⟩; framecalc using h12
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    loadVal_cell64 (by framecalc using hflat)
  dsimp only [Func.wp, fmpz_mpoly_is_one, fmpz_mpoly_is_one_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 P.terms.length, hldLen, ?_⟩
  fbranch hne1 heq1
  · have hnotOne : P ≠ mpolyOne P.nvars := by
      intro hEq; apply hne1; rw [hEq]; rfl
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnotOne)] at hQ; exact hQ
  · have hlen1 : P.terms.length = 1 := by
      have := congrArg BitVec.toNat heq1; rw [hlenNat] at this; simpa using this
    cases hts : P.terms with
    | nil => rw [hts] at hlen1; simp at hlen1
    | cons t0 rest =>
      cases rest with
      | cons _ _ => rw [hts] at hlen1; simp at hlen1
      | nil =>
        have hnvLt : P.nvars < 2 ^ 62 :=
          fmpzMpolyAt_nvars_lt_of_ne_nil (by rw [hts]; intro h; cases h)
            (⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hlen, hlt, het, hden, hm1⟩)
        have hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        cases hs with
        | nil => simp [hts] at hlen
        | cons h0 hsRest =>
          cases hsRest with
          | cons _ _ => simp [hts] at hlen
          | nil =>
            have hc0Den : BigInt.Denotes st h0 t0.coeff := by
              rw [hts] at hden; exact hden.1
            have hldC : loadVal m i64 p = some cPtr := loadVal_cell64 (by framecalc using hflat)
            have hldH0 : loadVal m i64 (cPtr + 0#64 * 8#64) = some h0 :=
              array64_load_idx_mp (m := m) (a := cPtr) (xs := [h0] ++ cTail) (i := 0#64)
                (by simp) (by framecalc using hflat)
            refine ⟨cPtr, hldC, h0, hldH0, ?_⟩
            refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
            refine ⟨st, t0.coeff, 1, _, hwfSt, hc0Den, BigInt.Denotes.one st,
              by framecalc using hflat, ?_⟩
            fbranch hcmpNe hcmpEq
            · have hcNe1 : t0.coeff ≠ 1 := fun h => hcmpNe ((cmpInt64_eq_zero_iff_kit _ _).mpr h)
              have hnotOne : P ≠ mpolyOne P.nvars := by
                intro hEq; apply hcNe1
                have h := congrArg FmpzMpoly.terms hEq
                rw [hts] at h; simp [mpolyOne] at h; exact congrArg MpolyTerm.coeff h
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnotOne)] at hQ; exact hQ
            · have hcEq1 : t0.coeff = 1 := (cmpInt64_eq_zero_iff_kit _ _).mp hcmpEq
              have hldNv : loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) :=
                loadVal_cell64 (by framecalc using hflat)
              refine ⟨BitVec.ofNat 64 P.nvars, hldNv, ?_⟩
              have ht0Len : t0.exp.length = P.nvars :=
                (hcan.1 t0 (by rw [hts]; exact List.mem_cons_self ..)).2
              have ht0U32 : ∀ x ∈ t0.exp, x < 2 ^ 32 :=
                hu32 t0 (by rw [hts]; exact List.mem_cons_self ..)
              fbranch hnvPos hnvZero
              · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
                have hldE : loadVal m i64 (p + 8#64) = some ePtr :=
                  loadVal_cell64 (by framecalc using hflat)
                have hrowEq : mpolyEncodeExps P.terms ++ eTail =
                    t0.exp.map (BitVec.ofNat 32) ++ eTail := by
                  rw [hts, mpolyEncodeExps_cons, mpolyEncodeExps_nil, List.append_nil]
                have hArrSplit : array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) =
                    (array (t := i32) ePtr (t0.exp.map (BitVec.ofNat 32)) ⋆
                     array (t := i32) (ePtr + BitVec.ofNat 64 (4 * P.nvars)) eTail) := by
                  rw [hrowEq, array_append (t := i32), List.length_map, ht0Len]; rfl
                rw [hArrSplit] at hflat
                refine ⟨ePtr, hldE, BitVec.ofNat 64 P.nvars, hldNv, ?_⟩
                refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
                refine ⟨t0.exp.map (BitVec.ofNat 32), _, by rw [List.length_map, ht0Len, hnvNat],
                  by framecalc using hflat, ?_⟩
                by_cases hAllZ : ∀ x ∈ t0.exp.map (BitVec.ofNat 32), x = 0#32
                · have hite1 : (if ∀ x ∈ t0.exp.map (BitVec.ofNat 32), x = 0#32 then
                      (1#64 : BitVec 64) else 0#64) = 1#64 :=
                    ite_eq_left_iff.mpr (fun h => absurd hAllZ h)
                  rw [hite1]
                  have hexpZ : t0.exp = List.replicate P.nvars 0 := by
                    rw [← ht0Len, ← mpolyExpIsZero_iff_replicate, mpolyExpIsZero_iff]
                    intro x hx
                    have hbx := hAllZ (BitVec.ofNat 32 x) (List.mem_map_of_mem hx)
                    have htn := congrArg BitVec.toNat hbx
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ht0U32 x hx)] at htn
                    simpa using htn
                  have hIsOne : P = mpolyOne P.nvars := by
                    cases P with
                    | mk nvP tsP =>
                      dsimp only at hts ht0Len hexpZ ⊢; subst hts
                      cases t0 with | mk c0 e0 =>
                        dsimp only at hcEq1 hexpZ ⊢; subst hcEq1; subst hexpZ; rfl
                  rw [ite_eq_left_iff.mpr (fun h => absurd hIsOne h)] at hQ
                  wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => hQ⟩
                · have hite0 : (if ∀ x ∈ t0.exp.map (BitVec.ofNat 32), x = 0#32 then
                      (1#64 : BitVec 64) else 0#64) = 0#64 :=
                    ite_eq_right_iff.mpr (fun h => absurd h hAllZ)
                  rw [hite0]
                  have hNotOne : P ≠ mpolyOne P.nvars := by
                    intro hEq; apply hAllZ
                    have h := congrArg FmpzMpoly.terms hEq
                    rw [hts] at h; simp [mpolyOne] at h
                    have hexpEq : t0.exp = List.replicate P.nvars 0 := congrArg MpolyTerm.exp h
                    intro x hx; rw [hexpEq] at hx
                    simp only [List.mem_map] at hx
                    rcases hx with ⟨y, hy, rfl⟩
                    have hy0 := List.eq_of_mem_replicate hy; subst hy0; rfl
                  rw [ite_eq_right_iff.mpr (fun h => absurd h hNotOne)] at hQ
                  wp_unfold; refine ⟨fun _ => hQ, fun h => absurd rfl h⟩
              · have hnvEq0 : P.nvars = 0 := by
                  have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by simpa using hnvZero
                  rw [hnvNat] at this; exact this
                have hexpNil : t0.exp = [] := List.eq_nil_of_length_eq_zero (by omega)
                have hIsOne : P = mpolyOne P.nvars := by
                  cases P with
                  | mk nvP tsP =>
                    dsimp only at hts hnvEq0 hexpNil ⊢; subst hts; subst hnvEq0
                    cases t0 with | mk c0 e0 =>
                      dsimp only at hcEq1 hexpNil ⊢; subst hcEq1; subst hexpNil; rfl
                rw [ite_eq_left_iff.mpr (fun h => absurd hIsOne h)] at hQ
                exact hQ

end

end LeanQbe.T.Examples.Flint.Proofs
