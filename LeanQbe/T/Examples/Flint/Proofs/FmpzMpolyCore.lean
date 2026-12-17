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

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_ld32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (h : loadVal m i32 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : BitVec 32} {k : Expr Val Cont rs}
    (h : storeOk m i32 p) (hk : wp Γ Q X k (storeMem m i32 p v)) :
    wp Γ Q X (.store (t := i32) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st32_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : BitVec 32} {k : Expr Val Cont rs}
    (h : storeOk m i32 p) (hk : wp Γ Q X k (storeMem m i32 p v)) :
    wp Γ Q X (.store (t := i32) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

/-! ## 0. Private Pure-Kernel `Nat`/`BitVec` Micro-Kit -/

private theorem mp_lt64_of_56 {n : Nat} (h : n < 2 ^ 56) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem mp_lt64_of_62 {n : Nat} (h : n < 2 ^ 62) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem mp_mul8_le64 {n : Nat} (h : n < 2 ^ 56) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 8)) (by decide))
private theorem mp_mul8_lt64 {n : Nat} (h : n ≤ 0x0FFFFFFF) : 8 * n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 h) (by decide)
private theorem mp_mul4_lt64 {n : Nat} (h : n ≤ 0x0FFFFFFF) : 4 * n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 h) (by decide)
private theorem mp_ofNat_lt64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem mp_bv64_add1 {x n : BitVec 64} (h : x.toNat < n.toNat) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h n.isLt)]
private theorem mp_bv64_add1_lt {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hn)]
private theorem mp_sub_dec {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem mp_eq_of_le_ge {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Nat.le_antisymm h1 h2
private theorem mp_eq_of_lt_succ_not_lt {k v : Nat} (h1 : k < v + 1) (h2 : ¬ k < v) : k = v :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem mp_align8_ge (n : Nat) : n ≤ ((n + 7) / 8) * 8 := by
  have h1 := Nat.div_add_mod (n + 7) 8
  have h2 : (n + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have h3 : n + 7 ≤ ((n + 7) / 8) * 8 + 7 := by
    rw [Nat.mul_comm ((n + 7) / 8) 8]; conv => lhs; rw [← h1]
    exact Nat.add_le_add_left h2 _
  exact Nat.le_of_add_le_add_right h3
private theorem mp_align8_lt64 {n : Nat} (h : n + 7 < 2 ^ 64) : align8 n < 2 ^ 64 := by
  unfold align8
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self (n + 7) 8) h
private theorem mp_align8_mul8 {n : Nat} (hpos : 0 < n) :
    ((if 8 * n = 0 then 8 else 8 * n) + 7) / 8 * 8 = 8 * n := by
  have hne : 8 * n ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hpos)
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.mul_add_div (by decide),
    show 7 / 8 = 0 by decide, Nat.add_zero, Nat.mul_comm]
private theorem mp_align8_pos_eq {n : Nat} (hpos : 0 < n) :
    ((if n = 0 then 8 else n) + 7) / 8 * 8 = ((n + 7) / 8) * 8 := by
  rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_gt hpos))]
private theorem mp_bv32_zext64 (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
private theorem mp_bv32_sum64 (x y : BitVec 32) :
    (x.zeroExtend 64 + y.zeroExtend 64).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, mp_bv32_zext64, mp_bv32_zext64,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add x.isLt y.isLt) (by decide))]
private theorem mp_bv64_toInt_eq_zero {v : BitVec 64} (h : v.toInt = 0) : v.toNat = 0 := by
  have hti := BitVec.toInt_eq_toNat_cond v
  rw [h] at hti
  split at hti
  · exact Int.ofNat.inj hti.symm
  · exact absurd (Int.ofNat.inj (Int.sub_eq_zero.mp hti.symm)) (Nat.ne_of_lt v.isLt)
private theorem mp_mul_idx4_eq {i nv : BitVec 64} (hprod : i.toNat * nv.toNat < 2 ^ 64) :
    i * nv * (4 : BitVec 64) = BitVec.ofNat 64 (4 * (i.toNat * nv.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprod, Nat.mul_comm]

/-! ## 1. Pure Exponent-Loop Helpers -/

private theorem mpolyExpCmp_drop_step {ea eb : List (BitVec 32)} {v : Nat}
    (hla : ea.length = eb.length) (hv : v < ea.length)
    (heq : ∀ k, (hk : k < v) → ea[k]'(Nat.lt_trans hk hv) = eb[k]'(hla ▸ Nat.lt_trans hk hv)) :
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
    (heq : ∀ k, (hk : k < ea.length) → ea[k]'hk = eb[k]'(hla ▸ hk)) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) = .eq := by
  have h : ea = eb := List.ext_getElem hla (fun i h1 _ => heq i h1)
  rw [h, mpolyExpCmp_refl]

private theorem mpolyExpCmp_lt_of_prefix {ea eb : List (BitVec 32)} {v : Nat}
    (hla : ea.length = eb.length) (hv : v < ea.length)
    (heq : ∀ k, (hk : k < v) → ea[k]'(Nat.lt_trans hk hv) = eb[k]'(hla ▸ Nat.lt_trans hk hv))
    (hlt : (ea[v]'hv).toNat < (eb[v]'(hla ▸ hv)).toNat) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) = .lt := by
  rw [mpolyExpCmp_drop_step hla hv heq,
    List.drop_eq_getElem_cons (l := ea) hv, List.drop_eq_getElem_cons (l := eb) (hla ▸ hv)]
  simp only [List.map_cons, mpolyExpCmp, hlt, ↓reduceIte]

private theorem mpolyExpCmp_gt_of_prefix {ea eb : List (BitVec 32)} {v : Nat}
    (hla : ea.length = eb.length) (hv : v < ea.length)
    (heq : ∀ k, (hk : k < v) → ea[k]'(Nat.lt_trans hk hv) = eb[k]'(hla ▸ Nat.lt_trans hk hv))
    (hgt : (eb[v]'(hla ▸ hv)).toNat < (ea[v]'hv).toNat) :
    mpolyExpCmp (ea.map BitVec.toNat) (eb.map BitVec.toNat) = .gt := by
  rw [mpolyExpCmp_drop_step hla hv heq,
    List.drop_eq_getElem_cons (l := ea) hv, List.drop_eq_getElem_cons (l := eb) (hla ▸ hv)]
  have hnot : ¬ (ea[v]'hv).toNat < (eb[v]'(hla ▸ hv)).toNat := Nat.not_lt.mpr (Nat.le_of_lt hgt)
  simp only [List.map_cons, mpolyExpCmp, hnot, hgt, ↓reduceIte]

private theorem mpolyExpAdd_getElem : ∀ {ea eb : List Nat} (hla : ea.length = eb.length)
    (k : Nat) (hk : k < ea.length),
    (mpolyExpAdd ea eb)[k]'(by rw [mpolyExpAdd_length ea eb hla]; exact hk) =
      ea[k]'hk + eb[k]'(hla ▸ hk)
  | [], [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _ :: _, _, 0, _ => rfl
  | _ :: _, _ :: _, hla, k + 1, hk =>
    mpolyExpAdd_getElem (Nat.succ.inj hla) k (Nat.lt_of_succ_lt_succ hk)

private theorem mpolyExpSub_getElem : ∀ {ea eb : List Nat} (hla : ea.length = eb.length)
    (k : Nat) (hk : k < ea.length),
    (mpolyExpSub ea eb)[k]'(by rw [mpolyExpSub_length ea eb hla]; exact hk) =
      ea[k]'hk - eb[k]'(hla ▸ hk)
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
  have hcap64 : ar.cap < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left ar.cap ar.bufPtr.toNat) hfit
  have htop64 : ar.top < 2 ^ 64 := Nat.lt_of_le_of_lt htop hcap64
  have htopNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := mp_ofNat_lt64 htop64
  have hcapNat : (BitVec.ofNat 64 ar.cap).toNat = ar.cap := mp_ofNat_lt64 hcap64
  have hldBuf : loadVal m i64 arena = some ar.bufPtr :=
    loadVal_cell64 (fperm% [FlintArenaAt] hm)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (fperm% [FlintArenaAt] hm)
  have hldCap : loadVal m i64 (arena + 16#64) = some (BitVec.ofNat 64 ar.cap) :=
    loadVal_cell64 (fperm% [FlintArenaAt] hm)
  let req := if bytes.toNat = 0 then 8 else bytes.toNat
  let al := ((req + 7) / 8) * 8
  dsimp only [Func.wp, fmpz_mpoly_arena_alloc, fmpz_mpoly_arena_alloc_body]
  fjoin_vars (inv := fun b m0 => m0 = m ∧ b.toNat = req)
  · rintro ⟨rfl, hbEq⟩
    fsteps_straight; refine wp_ld hldCap ?_; fsteps_straight; refine wp_ld hldTop ?_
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
      have halToNat : ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat = al := by
        rw [hmask, bv64_align8_toNat b (mp_align8_lt64 hb7), hbEq]; rfl
      have hwf0 : ar.Wf := ⟨htop, hcap, htm, hpos, hfit⟩
      fbranch hbad1 hok1
      · fsteps_straight; exact hQ 0#64 m0 (Or.inl ⟨rfl, hm⟩)
      · fbranch hbad2 hok2
        · fsteps_straight; exact hQ 0#64 m0 (Or.inl ⟨rfl, hm⟩)
        · have halLeRem : al ≤ ar.cap - ar.top := by
            rw [← halToNat, ← hremNat]; exact hok2
          have htopAlLe : ar.top + al ≤ ar.cap := by
            have h1 := Nat.add_le_add_left halLeRem ar.top; rwa [Nat.add_sub_of_le htop] at h1
          have htopAdd : BitVec.ofNat 64 ar.top + ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
              BitVec.ofNat 64 (ar.top + al) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, htopNat, halToNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt htopAlLe hcap64)]
          obtain ⟨hstOk, hm1⟩ := arena_alloc_step (al := al) hwf0 halLeRem hm
          have hptrNe : ar.bufPtr + BitVec.ofNat 64 ar.top ≠ 0#64 := by
            intro h0; have := congrArg BitVec.toNat h0
            have hltFit : ar.bufPtr.toNat + ar.top < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.add_le_add_left htop ar.bufPtr.toNat) hfit
            rw [BitVec.toNat_add, htopNat, Nat.mod_eq_of_lt hltFit] at this
            exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)) this
          fsteps_straight; refine wp_ld hldBuf ?_; fsteps_straight; refine wp_ld hldTop ?_
          fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight; refine wp_st hstOk ?_
          fsteps_straight
          change Q (ar.bufPtr + BitVec.ofNat 64 ar.top, ())
            (storeMem m0 i64 (arena + 8#64)
              (BitVec.ofNat 64 ar.top + (b + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64)))
          rw [htopAdd]
          exact hQ (ar.bufPtr + BitVec.ofNat 64 ar.top) _ (Or.inr ⟨rfl, hptrNe, halLeRem,
            ArenaState.Wf.bump hwf0 halLeRem (Nat.mul_mod_left _ 8),
            ArenaState.Extends.bump ar al, hm1⟩)
  · fbranch h0 hnz
    · have hb0 : bytes.toNat = 0 := bv64_eq_zero_toNat h0
      fsteps_straight; exact hJ 8#64 m ⟨rfl, by simp [req, hb0]⟩
    · have hbnz : bytes.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
      fsteps_straight; exact hJ bytes m ⟨rfl, by simp [req, hbnz]⟩

private theorem mpoly_exp_cmp_disj_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpCmpSpec xs m Q X → Func.wp Γ mpoly_exp_cmp.body xs m Q X := by
  rintro ⟨aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ea, eb, R, hla, hlb, hm, hQ⟩
  have hlab : ea.length = eb.length := hla.trans hlb.symm
  dsimp only [Func.wp, mpoly_exp_cmp, mpoly_exp_cmp_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ml = m ∧ ∃ hvle : v.toNat ≤ nvars.toNat,
      ∀ k, (hk : k < v.toNat) →
        ea[k]'(hla ▸ Nat.lt_of_lt_of_le hk hvle) = eb[k]'(hlb ▸ Nat.lt_of_lt_of_le hk hvle))
  · rintro ⟨rfl, hvle, hpref⟩
    fbranch hvlt hvge
    · have hva : v.toNat < ea.length := hla.symm ▸ hvlt
      have hvb : v.toNat < eb.length := hlb.symm ▸ hvlt
      have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'hva) :=
        array32_load_idx hva (fperm% hm)
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'hvb) :=
        array32_load_idx hvb (fperm% hm)
      fsteps_straight; refine wp_ld32 hlda ?_; fsteps_straight; refine wp_ld32 hldb ?_
      fbranch hlt hge1
      · have hcmp := mpolyExpCmp_lt_of_prefix hlab hva hpref hlt
        rw [hcmp] at hQ; fsteps_straight; exact hQ
      · fsteps_straight; refine wp_ld32 hlda ?_; fsteps_straight; refine wp_ld32 hldb ?_
        fbranch hgt hle1
        · have hcmp := mpolyExpCmp_gt_of_prefix hlab hva hpref hgt
          rw [hcmp] at hQ; fsteps_straight; exact hQ
        · have hvEq : ea[v.toNat]'hva = eb[v.toNat]'hvb :=
            BitVec.eq_of_toNat_eq (mp_eq_of_le_ge hle1 hge1)
          have hv1 : (v + 1#64).toNat = v.toNat + 1 := mp_bv64_add1 hvlt
          fsteps_straight
          refine hBack (v + 1#64) ml (by rw [hv1]; exact mp_sub_dec hvlt)
            ⟨rfl, by rw [hv1]; exact hvlt, fun k hk => ?_⟩
          by_cases hkv : k < v.toNat
          · exact hpref k hkv
          · have hkeq : k = v.toNat := mp_eq_of_lt_succ_not_lt (hv1 ▸ hk) hkv
            subst hkeq; exact hvEq
    · have hvEq : v.toNat = nvars.toNat := mp_eq_of_le_ge hvle hvge
      have hcmp := mpolyExpCmp_eq_of_forall_eq hlab (fun k hk => hpref k (hvEq ▸ hla ▸ hk))
      rw [hcmp] at hQ; fsteps_straight; exact hQ
  · fsteps_straight
    exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private theorem mpoly_exp_cmp_self_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpCmpSelfSpec xs m Q X → Func.wp Γ mpoly_exp_cmp.body xs m Q X := by
  rintro ⟨aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ea, R, rfl, hla, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_cmp, mpoly_exp_cmp_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml => ml = m ∧ v.toNat ≤ nvars.toNat)
  · rintro ⟨rfl, hvle⟩
    fbranch hvlt hvge
    · have hva : v.toNat < ea.length := hla.symm ▸ hvlt
      have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'hva) :=
        array32_load_idx hva (fperm% hm)
      fsteps_straight; refine wp_ld32 hlda ?_; fsteps_straight; refine wp_ld32 hlda ?_
      fbranch hlt hge1
      · exact absurd hlt (Nat.lt_irrefl _)
      · fsteps_straight; refine wp_ld32 hlda ?_; fsteps_straight; refine wp_ld32 hlda ?_
        fbranch hgt hle1
        · exact absurd hgt (Nat.lt_irrefl _)
        · have hv1 : (v + 1#64).toNat = v.toNat + 1 := mp_bv64_add1 hvlt
          fsteps_straight
          exact hBack (v + 1#64) ml (by rw [hv1]; exact mp_sub_dec hvlt)
            ⟨rfl, by rw [hv1]; exact hvlt⟩
    · fsteps_straight; exact hQ
  · fsteps_straight; exact hJ 0#64 m ⟨rfl, Nat.zero_le _⟩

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
    · have hvs : v.toNat < ss.length := hls.symm ▸ hvlt
      have hvd : v.toNat < dsL.length := hdsLen.symm ▸ hvlt
      have hlds : loadVal ml i32 (srcPtr + v * 4#64) = some (ss[v.toNat]'hvs) :=
        array32_load_idx hvs (fperm% hml)
      obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := ss[v.toNat]'hvs)
        hvd (fperm% hml : (array (t := i32) dstPtr dsL ⋆ _) ml)
      have hv1 : (v + 1#64).toNat = v.toNat + 1 := mp_bv64_add1 hvlt
      fsteps_straight; refine wp_ld32 hlds ?_; fsteps_straight; refine wp_st32 hst ?_
      fsteps_straight
      refine hBack (v + 1#64) _ (by rw [hv1]; exact mp_sub_dec hvlt)
        ⟨dsL.set v.toNat (ss[v.toNat]'hvs),
        by rw [hv1]; exact hvlt, by simp [hdsLen], ?_, fperm% hml1⟩
      rw [hv1, List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hvd),
        List.take_succ_eq_append_getElem hvs, List.getElem_set_self,
        List.take_set_of_le (Nat.le_refl _), htake]
    · have hvEq : v.toNat = nvars.toNat := mp_eq_of_le_ge hvle hvge
      have hEq : dsL = ss := by
        have := htake; rw [hvEq, List.take_of_length_le (Nat.le_of_eq hdsLen),
          List.take_of_length_le (Nat.le_of_eq hls)] at this; exact this
      subst hEq; fsteps_straight; exact hQ ml hml
  · fsteps_straight; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld, by simp, hm⟩

private theorem mpoly_exp_copy_self_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpCopySelfSpec xs m Q X → Func.wp Γ mpoly_exp_copy.body xs m Q X := by
  rintro ⟨dstPtr, srcPtr, nvars, ⟨⟩⟩ m Q X ⟨ss, R, rfl, hls, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_copy, mpoly_exp_copy_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml => v.toNat ≤ nvars.toNat ∧ (array (t := i32) dstPtr ss ⋆ R) ml)
  · rintro ⟨hvle, hml⟩
    fbranch hvlt hvge
    · have hvs : v.toNat < ss.length := hls.symm ▸ hvlt
      have hlds : loadVal ml i32 (dstPtr + v * 4#64) = some (ss[v.toNat]'hvs) :=
        array32_load_idx hvs (fperm% hml)
      obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := ss[v.toNat]'hvs) hvs hml
      have hset : ss.set v.toNat (ss[v.toNat]'hvs) = ss := List.set_getElem_self ..
      rw [hset] at hml1
      have hv1 : (v + 1#64).toNat = v.toNat + 1 := mp_bv64_add1 hvlt
      fsteps_straight; refine wp_ld32 hlds ?_; fsteps_straight; refine wp_st32 hst ?_
      fsteps_straight
      exact hBack (v + 1#64) _ (by rw [hv1]; exact mp_sub_dec hvlt) ⟨by rw [hv1]; exact hvlt, hml1⟩
    · fsteps_straight; exact hQ ml hml
  · fsteps_straight; exact hJ 0#64 m ⟨Nat.zero_le _, hm⟩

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
    · have hvd : v.toNat < dsL.length := hdsLen.symm ▸ hvlt
      obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := 0#32) hvd hml
      have hv1 : (v + 1#64).toNat = v.toNat + 1 := mp_bv64_add1 hvlt
      fsteps_straight; refine wp_st32_imm hst ?_; fsteps_straight
      refine hBack (v + 1#64) _ (by rw [hv1]; exact mp_sub_dec hvlt)
        ⟨dsL.set v.toNat 0#32, by rw [hv1]; exact hvlt, by simp [hdsLen], ?_, hml1⟩
      rw [hv1, List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hvd),
        List.getElem_set_self, List.take_set_of_le (Nat.le_refl _), htake, List.replicate_succ']
    · have hvEq : v.toNat = nvars.toNat := mp_eq_of_le_ge hvle hvge
      have hEq : dsL = List.replicate nvars.toNat 0#32 := by
        have := htake; rw [hvEq, List.take_of_length_le (Nat.le_of_eq hdsLen)] at this; exact this
      subst hEq; fsteps_straight; exact hQ ml hml
  · fsteps_straight; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld, by simp, hm⟩

/-- `mpoly_exp_is_zero(e, nvars) -> 1` iff all `e[0..nvars)` equal `0`. -/
theorem mpoly_exp_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpIsZeroSpec xs m Q X → Func.wp Γ mpoly_exp_is_zero.body xs m Q X := by
  rintro ⟨ePtr, nvars, ⟨⟩⟩ m Q X ⟨es, R, hle, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_is_zero, mpoly_exp_is_zero_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ml = m ∧ ∃ hvle : v.toNat ≤ nvars.toNat,
      ∀ k, (hk : k < v.toNat) → es[k]'(hle ▸ Nat.lt_of_lt_of_le hk hvle) = 0#32)
  · rintro ⟨rfl, hvle, hpref⟩
    fbranch hvlt hvge
    · have hve : v.toNat < es.length := hle.symm ▸ hvlt
      have hlde : loadVal ml i32 (ePtr + v * 4#64) = some (es[v.toNat]'hve) :=
        array32_load_idx hve hm
      fsteps_straight; refine wp_ld32 hlde ?_
      fbranch hnz hz
      · have hnot : ¬ ∀ x ∈ es, x = 0#32 := fun hall => hnz (hall _ (List.getElem_mem hve))
        simp only [hnot, ↓reduceIte] at hQ
        fsteps_straight; exact hQ
      · have hv1 : (v + 1#64).toNat = v.toNat + 1 := mp_bv64_add1 hvlt
        fsteps_straight
        refine hBack (v + 1#64) ml (by rw [hv1]; exact mp_sub_dec hvlt)
          ⟨rfl, by rw [hv1]; exact hvlt, fun k hk => ?_⟩
        by_cases hkv : k < v.toNat
        · exact hpref k hkv
        · have hkeq : k = v.toNat := mp_eq_of_lt_succ_not_lt (hv1 ▸ hk) hkv
          subst hkeq; exact hz
    · have hvEq : v.toNat = nvars.toNat := mp_eq_of_le_ge hvle hvge
      have hall : ∀ x ∈ es, x = 0#32 := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact hpref k (hvEq ▸ hle ▸ hk)
      have hite : (if ∀ x ∈ es, x = 0#32 then (1#64 : BitVec 64) else 0#64) = 1#64 :=
        ite_eq_left_iff.mpr (fun h => absurd hall h)
      rw [hite] at hQ
      fsteps_straight; exact hQ
  · fsteps_straight
    exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- `mpoly_exp_divides(a, b, nvars) -> 1` iff `b[v] ≤ a[v]` for all `v < nvars`. -/
theorem mpoly_exp_divides_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpDividesSpec xs m Q X → Func.wp Γ mpoly_exp_divides.body xs m Q X := by
  rintro ⟨aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ea, eb, R, hla, hlb, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_divides, mpoly_exp_divides_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ml = m ∧ ∃ hvle : v.toNat ≤ nvars.toNat,
      ∀ k, (hk : k < v.toNat) →
        (eb[k]'(hlb ▸ Nat.lt_of_lt_of_le hk hvle)).toNat ≤
          (ea[k]'(hla ▸ Nat.lt_of_lt_of_le hk hvle)).toNat)
  · rintro ⟨rfl, hvle, hpref⟩
    fbranch hvlt hvge
    · have hva : v.toNat < ea.length := hla.symm ▸ hvlt
      have hvb : v.toNat < eb.length := hlb.symm ▸ hvlt
      have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'hva) :=
        array32_load_idx hva (fperm% hm)
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'hvb) :=
        array32_load_idx hvb (fperm% hm)
      fsteps_straight; refine wp_ld32 hldb ?_; fsteps_straight; refine wp_ld32 hlda ?_
      fbranch hgt hle1
      · have hfalse : mpolyExpDivides (ea.map BitVec.toNat) (eb.map BitVec.toNat) = false := by
          cases hdiv : mpolyExpDivides (ea.map BitVec.toNat) (eb.map BitVec.toNat) with
          | false => rfl
          | true =>
            have ⟨_, hall⟩ := (mpolyExpDivides_iff _ _).mp hdiv
            have hle' := hall v.toNat (by rw [List.length_map]; exact hva)
              (by rw [List.length_map]; exact hvb)
            simp only [List.getElem_map] at hle'
            exact absurd hgt (Nat.not_lt.mpr hle')
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ
        fsteps_straight; exact hQ
      · have hv1 : (v + 1#64).toNat = v.toNat + 1 := mp_bv64_add1 hvlt
        fsteps_straight
        refine hBack (v + 1#64) ml (by rw [hv1]; exact mp_sub_dec hvlt)
          ⟨rfl, by rw [hv1]; exact hvlt, fun k hk => ?_⟩
        by_cases hkv : k < v.toNat
        · exact hpref k hkv
        · have hkeq : k = v.toNat := mp_eq_of_lt_succ_not_lt (hv1 ▸ hk) hkv
          subst hkeq; exact hle1
    · have hvEq : v.toNat = nvars.toNat := mp_eq_of_le_ge hvle hvge
      have htrue : mpolyExpDivides (ea.map BitVec.toNat) (eb.map BitVec.toNat) = true := by
        rw [mpolyExpDivides_iff]
        refine ⟨by simp [hla, hlb], fun k h1 _ => ?_⟩
        simp only [List.getElem_map]
        rw [List.length_map, hla] at h1
        exact hpref k (hvEq ▸ h1)
      simp only [htrue, ↓reduceIte] at hQ
      fsteps_straight; exact hQ
  · fsteps_straight
    exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private theorem mpoly_exp_add_disj_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpAddDisjSpec xs m Q X → Func.wp Γ mpoly_exp_add.body xs m Q X := by
  rintro ⟨dstPtr, aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ds, ea, eb, R, hld, hla, hlb, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_add, mpoly_exp_add_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ∃ (dsL : List (BitVec 32)) (hvle : v.toNat ≤ nvars.toNat) (hdsLen : dsL.length = nvars.toNat),
        (∀ k, (hk : k < v.toNat) →
          (ea[k]'(hla ▸ Nat.lt_of_lt_of_le hk hvle)).toNat +
            (eb[k]'(hlb ▸ Nat.lt_of_lt_of_le hk hvle)).toNat < 2 ^ 32 ∧
          (dsL[k]'(hdsLen ▸ Nat.lt_of_lt_of_le hk hvle)).toNat =
            (ea[k]'(hla ▸ Nat.lt_of_lt_of_le hk hvle)).toNat +
            (eb[k]'(hlb ▸ Nat.lt_of_lt_of_le hk hvle)).toNat) ∧
        (array (t := i32) dstPtr dsL ⋆ array (t := i32) aPtr ea ⋆
         array (t := i32) bPtr eb ⋆ R) ml)
  · rintro ⟨dsL, hvle, hdsLen, hpref, hml⟩
    fbranch hvlt hvge
    · have hva : v.toNat < ea.length := hla.symm ▸ hvlt
      have hvb : v.toNat < eb.length := hlb.symm ▸ hvlt
      have hvd : v.toNat < dsL.length := hdsLen.symm ▸ hvlt
      have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'hva) :=
        array32_load_idx hva (fperm% hml)
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'hvb) :=
        array32_load_idx hvb (fperm% hml)
      fsteps_straight; refine wp_ld32 hlda ?_; fsteps_straight; refine wp_ld32 hldb ?_
      let sa : BitVec 64 := (ea[v.toNat]'hva).zeroExtend 64
      let sb : BitVec 64 := (eb[v.toNat]'hvb).zeroExtend 64
      have hsumNat : (sa + sb).toNat = (ea[v.toNat]'hva).toNat + (eb[v.toNat]'hvb).toNat :=
        mp_bv32_sum64 _ _
      fbranch hovf hok
      · fsteps_straight; exact (hQ 0#64 dsL ml (Or.inl rfl) hdsLen).2 rfl hml
      · have hfit32 : (ea[v.toNat]'hva).toNat + (eb[v.toNat]'hvb).toNat < 2 ^ 32 := by
          have hleF : (sa + sb).toNat ≤ 0xFFFFFFFF := hok
          rw [hsumNat] at hleF; exact Nat.lt_of_le_of_lt hleF (by decide)
        let s32 : BitVec 32 := (sa + sb).truncate 32
        have hs32Nat : s32.toNat = (ea[v.toNat]'hva).toNat + (eb[v.toNat]'hvb).toNat := by
          rw [show s32.toNat = (sa + sb).toNat % 2 ^ 32 by simp [s32], hsumNat,
            Nat.mod_eq_of_lt hfit32]
        obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := s32) hvd
          (fperm% hml : (array (t := i32) dstPtr dsL ⋆ _) ml)
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := mp_bv64_add1 hvlt
        fsteps_straight; refine wp_st32 hst ?_; fsteps_straight
        refine hBack (v + 1#64) _ (by rw [hv1]; exact mp_sub_dec hvlt)
          ⟨dsL.set v.toNat s32, by rw [hv1]; exact hvlt, by simp [hdsLen],
          fun k hk => ?_, fperm% hml1⟩
        by_cases hkv : k < v.toNat
        · simpa [List.getElem_set_ne (Nat.ne_of_gt hkv)] using hpref k hkv
        · have hkeq : k = v.toNat := mp_eq_of_lt_succ_not_lt (hv1 ▸ hk) hkv
          subst hkeq
          simp [List.getElem_set_self, hfit32, hs32Nat]
    · have hvEq : v.toNat = nvars.toNat := mp_eq_of_le_ge hvle hvge
      have hmap : dsL.map BitVec.toNat =
          mpolyExpAdd (ea.map BitVec.toNat) (eb.map BitVec.toNat) := by
        apply List.ext_getElem
        · rw [List.length_map, mpolyExpAdd_length _ _ (by simp [hla, hlb]), List.length_map,
            hdsLen, hla]
        · intro k h1 _
          have hkN : k < nvars.toNat := by simp [hdsLen] at h1; exact h1
          rw [List.getElem_map, mpolyExpAdd_getElem (by simp [hla, hlb]) k
            (by rw [List.length_map, hla]; exact hkN), List.getElem_map, List.getElem_map]
          exact (hpref k (hvEq ▸ hkN)).2
      fsteps_straight
      exact (hQ 1#64 dsL ml (Or.inr rfl) hdsLen).1 rfl
        (fun i h1 _ => (hpref i (hvEq ▸ hla ▸ h1)).1) hmap hml
  · fsteps_straight; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld,
      fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩

private theorem mpoly_exp_add_same_ab_wp (Γ : Env) :
    ∀ xs m Q X, mpolyExpAddSameABSpec xs m Q X → Func.wp Γ mpoly_exp_add.body xs m Q X := by
  rintro ⟨dstPtr, aPtr, bPtr, nvars, ⟨⟩⟩ m Q X ⟨ds, ea, R, rfl, hld, hla, hm, hQ⟩
  dsimp only [Func.wp, mpoly_exp_add, mpoly_exp_add_body]
  fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
    (inv := fun v ml =>
      ∃ (dsL : List (BitVec 32)) (hvle : v.toNat ≤ nvars.toNat) (hdsLen : dsL.length = nvars.toNat),
        (∀ k, (hk : k < v.toNat) →
          (ea[k]'(hla ▸ Nat.lt_of_lt_of_le hk hvle)).toNat +
            (ea[k]'(hla ▸ Nat.lt_of_lt_of_le hk hvle)).toNat < 2 ^ 32 ∧
          (dsL[k]'(hdsLen ▸ Nat.lt_of_lt_of_le hk hvle)).toNat =
            (ea[k]'(hla ▸ Nat.lt_of_lt_of_le hk hvle)).toNat +
            (ea[k]'(hla ▸ Nat.lt_of_lt_of_le hk hvle)).toNat) ∧
        (array (t := i32) dstPtr dsL ⋆ array (t := i32) aPtr ea ⋆ R) ml)
  · rintro ⟨dsL, hvle, hdsLen, hpref, hml⟩
    fbranch hvlt hvge
    · have hva : v.toNat < ea.length := hla.symm ▸ hvlt
      have hvd : v.toNat < dsL.length := hdsLen.symm ▸ hvlt
      have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'hva) :=
        array32_load_idx hva (fperm% hml)
      fsteps_straight; refine wp_ld32 hlda ?_; fsteps_straight; refine wp_ld32 hlda ?_
      let sa : BitVec 64 := (ea[v.toNat]'hva).zeroExtend 64
      have hsumNat : (sa + sa).toNat = (ea[v.toNat]'hva).toNat + (ea[v.toNat]'hva).toNat :=
        mp_bv32_sum64 _ _
      fbranch hovf hok
      · fsteps_straight; exact (hQ 0#64 dsL ml (Or.inl rfl) hdsLen).2 rfl hml
      · have hfit32 : (ea[v.toNat]'hva).toNat + (ea[v.toNat]'hva).toNat < 2 ^ 32 := by
          have hleF : (sa + sa).toNat ≤ 0xFFFFFFFF := hok
          rw [hsumNat] at hleF; exact Nat.lt_of_le_of_lt hleF (by decide)
        let s32 : BitVec 32 := (sa + sa).truncate 32
        have hs32Nat : s32.toNat = (ea[v.toNat]'hva).toNat + (ea[v.toNat]'hva).toNat := by
          rw [show s32.toNat = (sa + sa).toNat % 2 ^ 32 by simp [s32], hsumNat,
            Nat.mod_eq_of_lt hfit32]
        obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := s32) hvd
          (fperm% hml : (array (t := i32) dstPtr dsL ⋆ _) ml)
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := mp_bv64_add1 hvlt
        fsteps_straight; refine wp_st32 hst ?_; fsteps_straight
        refine hBack (v + 1#64) _ (by rw [hv1]; exact mp_sub_dec hvlt)
          ⟨dsL.set v.toNat s32, by rw [hv1]; exact hvlt, by simp [hdsLen],
          fun k hk => ?_, fperm% hml1⟩
        by_cases hkv : k < v.toNat
        · simpa [List.getElem_set_ne (Nat.ne_of_gt hkv)] using hpref k hkv
        · have hkeq : k = v.toNat := mp_eq_of_lt_succ_not_lt (hv1 ▸ hk) hkv
          subst hkeq
          simp [List.getElem_set_self, hfit32, hs32Nat]
    · have hvEq : v.toNat = nvars.toNat := mp_eq_of_le_ge hvle hvge
      have hmap : dsL.map BitVec.toNat =
          mpolyExpAdd (ea.map BitVec.toNat) (ea.map BitVec.toNat) := by
        apply List.ext_getElem
        · rw [List.length_map, mpolyExpAdd_length _ _ rfl, List.length_map, hdsLen, hla]
        · intro k h1 _
          have hkN : k < nvars.toNat := by simp [hdsLen] at h1; exact h1
          rw [List.getElem_map, mpolyExpAdd_getElem rfl k
            (by rw [List.length_map, hla]; exact hkN), List.getElem_map]
          exact (hpref k (hvEq ▸ hkN)).2
      fsteps_straight
      exact (hQ 1#64 dsL ml (Or.inr rfl) hdsLen).1 rfl
        (fun i h1 => (hpref i (hvEq ▸ hla ▸ h1)).1) hmap hml
  · fsteps_straight; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld,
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
          (dsL[k]'(hdsLen ▸ Nat.lt_of_lt_of_le hk hvle)).toNat =
            (ea[k]'(hla ▸ Nat.lt_of_lt_of_le hk hvle)).toNat -
            (eb[k]'(hlb ▸ Nat.lt_of_lt_of_le hk hvle)).toNat) ∧
        (array (t := i32) dstPtr dsL ⋆ array (t := i32) aPtr ea ⋆
         array (t := i32) bPtr eb ⋆ R) ml)
  · rintro ⟨dsL, hvle, hdsLen, hpref, hml⟩
    fbranch hvlt hvge
    · have hva : v.toNat < ea.length := hla.symm ▸ hvlt
      have hvb : v.toNat < eb.length := hlb.symm ▸ hvlt
      have hvd : v.toNat < dsL.length := hdsLen.symm ▸ hvlt
      have hlda : loadVal ml i32 (aPtr + v * 4#64) = some (ea[v.toNat]'hva) :=
        array32_load_idx hva (fperm% hml)
      have hldb : loadVal ml i32 (bPtr + v * 4#64) = some (eb[v.toNat]'hvb) :=
        array32_load_idx hvb (fperm% hml)
      let d32 : BitVec 32 := ea[v.toNat]'hva - eb[v.toNat]'hvb
      have hd32Nat : d32.toNat = (ea[v.toNat]'hva).toNat - (eb[v.toNat]'hvb).toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hleAll v.toNat hva hvb))
      obtain ⟨hst, hml1⟩ := array32_store_idx (i := v) (v := d32) hvd
        (fperm% hml : (array (t := i32) dstPtr dsL ⋆ _) ml)
      have hv1 : (v + 1#64).toNat = v.toNat + 1 := mp_bv64_add1 hvlt
      fsteps_straight; refine wp_ld32 hlda ?_; fsteps_straight; refine wp_ld32 hldb ?_
      fsteps_straight; refine wp_st32 hst ?_; fsteps_straight
      refine hBack (v + 1#64) _ (by rw [hv1]; exact mp_sub_dec hvlt)
        ⟨dsL.set v.toNat d32, by rw [hv1]; exact hvlt, by simp [hdsLen],
        fun k hk => ?_, fperm% hml1⟩
      by_cases hkv : k < v.toNat
      · simpa [List.getElem_set_ne (Nat.ne_of_gt hkv)] using hpref k hkv
      · have hkeq : k = v.toNat := mp_eq_of_lt_succ_not_lt (hv1 ▸ hk) hkv
        subst hkeq
        simp [List.getElem_set_self, hd32Nat]
    · have hvEq : v.toNat = nvars.toNat := mp_eq_of_le_ge hvle hvge
      have hmap : dsL.map BitVec.toNat =
          mpolyExpSub (ea.map BitVec.toNat) (eb.map BitVec.toNat) := by
        apply List.ext_getElem
        · rw [List.length_map, mpolyExpSub_length _ _ (by simp [hla, hlb]), List.length_map,
            hdsLen, hla]
        · intro k h1 _
          have hkN : k < nvars.toNat := by simp [hdsLen] at h1; exact h1
          rw [List.getElem_map, mpolyExpSub_getElem (by simp [hla, hlb]) k
            (by rw [List.length_map, hla]; exact hkN), List.getElem_map, List.getElem_map]
          exact hpref k (hvEq ▸ hkN)
      fsteps_straight; exact hQ dsL ml hdsLen hmap hml
  · fsteps_straight; exact hJ 0#64 m ⟨ds, Nat.zero_le _, hld,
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
    fmpzMpolyBufAt_withDom_unpack (fperm% hm :
      (WithDom (FmpzMpolyBufAt p nv n cs es) dOld ⋆ (FlintArenaAt arena ar ⋆ R)) m)
  have hcsNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := mp_ofNat_lt64 (mp_lt64_of_56 hcsLt)
  have hnNat : (BitVec.ofNat 64 n).toNat = n :=
    mp_ofNat_lt64 (Nat.lt_of_le_of_lt hnle (mp_lt64_of_56 hcsLt))
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := mp_ofNat_lt64 hnvLt
  have hldAlloc : loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (fperm% hflat)
  have hldNv : loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nv) :=
    loadVal_cell64 (fperm% hflat)
  dsimp only [Func.wp, fmpz_mpoly_fit_length, fmpz_mpoly_fit_length_body]
  fsteps_straight; refine wp_ld hldAlloc ?_
  fbranch hge hltLen
  · fsteps_straight
    exact (hQ 1#64 ar cs es dOld m (Or.inr rfl) hwf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dOld) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)).1
      rfl (Nat.le_refl _) (by rw [← hcsNat]; exact hge) rfl rfl hm
  · have hltNat : cs.length < len.toNat := by rw [← hcsNat]; exact hltLen
    fbranch hbig hsmall
    · fsteps_straight
      exact (hQ 0#64 ar cs es dOld m (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
        (ArenaState.Conserves.refl ar dOld) (fun h => absurd hltNat (Nat.not_lt.mpr h))).2
        rfl rfl hm
    · have hlenLe : len.toNat ≤ 0x0FFFFFFF := hsmall
      have hlenPos : 0 < len.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hltNat
      have hlen56 : len.toNat < 2 ^ 56 := Nat.lt_of_le_of_lt hlenLe (by decide)
      fsteps_straight; refine wp_ld hldNv ?_; fsteps_straight
      refine wp_join0_same (len.toNat * nv ≤ 0x0FFFFFFF) (fun _ hProdLe => ?_) (fun J hJ => ?_)
      · simp only [Blocks.get]; fsteps_straight
        have hncBytes : (len * 8#64).toNat = 8 * len.toNat := by
          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mul_comm len.toNat 8, Nat.mod_eq_of_lt (mp_mul8_lt64 hlenLe)]
        have hncAl : ((if (len * 8 : BitVec 64).toNat = 0 then 8 else (len * 8 : BitVec 64).toNat) +
            7) / 8 * 8 = 8 * len.toNat := by
          change ((if (len * 8#64).toNat = 0 then 8 else (len * 8#64).toNat) + 7) / 8 * 8 = _
          rw [hncBytes]; exact mp_align8_mul8 hlenPos
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar, WithDom (FmpzMpolyBufAt p nv n cs es) dOld ⋆ R, hwf, fperm% hm, ?_⟩
        dsimp only; intro nc m1 hAlloc1
        fbranch hncNull hncNn
        · rcases hAlloc1 with ⟨_, hm1⟩ | ⟨_, hne, _⟩
          · fsteps_straight
            exact (hQ 0#64 ar cs es dOld m1 (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
              (ArenaState.Conserves.refl ar dOld) (fun h => absurd hltNat (Nat.not_lt.mpr h))).2
              rfl rfl (fperm% hm1)
          · exact absurd hncNull hne
        · rcases hAlloc1 with ⟨h0, _⟩ | ⟨hncEq, _, hncLe, hwf1, hExt1, hm1⟩
          · exact absurd h0 hncNn
          rw [hncAl] at hncLe hwf1 hExt1 hm1
          obtain ⟨csInit, hcsInitLen, hm1Arr⟩ :=
            region_to_array64_sep_mp (n := len.toNat) (Nat.le_of_lt (mp_mul8_lt64 hlenLe))
              (fperm% hm1 : (region nc (8 * len.toNat) ⋆ _) m1)
          let ar1 := ar.bump (8 * len.toNat)
          fsteps_straight
          fjoin_vars (inv := fun ne m2 =>
            ∃ (ar2 : ArenaState) (esInit : List (BitVec 32)),
              ar2.Wf ∧ ar1.Extends ar2 ∧ esInit.length = len.toNat * nv ∧
              (∀ k, (inRange ne (4 * (len.toNat * nv)) k ∨ ar2.retired k) ↔
                (ar1.retired k ∨ ar1.Delta ar2 k)) ∧
              (FlintArenaAt arena ar2 ⋆ array64 nc csInit ⋆ array (t := i32) ne esInit ⋆
               WithDom (FmpzMpolyBufAt p nv n cs es) dOld ⋆ R) m2)
          · rintro ⟨ar2, esInit, hwf2, hExt12, hesInitLen, hDomNe, hm2⟩
            obtain ⟨cPtr', ePtr', _, _, _, _, _, hdOld', hflat2⟩ :=
              fmpzMpolyBufAt_withDom_unpack (fperm% hm2 :
                (WithDom (FmpzMpolyBufAt p nv n cs es) dOld ⋆ _) m2)
            have hExt02 := ArenaState.Extends.trans hExt1 hExt12
            fsteps_straight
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
                loadVal_cell64 (fperm% hml)
              fsteps_straight; refine wp_ld hldL ?_
              fbranch hilt hige
              · rw [hnNat] at hilt
                have hiCs : i.toNat < cs.length := Nat.lt_of_lt_of_le hilt hnle
                have hiLen : i.toNat < len.toNat := Nat.lt_trans hiCs hltNat
                have hiCsL : i.toNat < csL.length := hcsLLen.symm ▸ hiLen
                have hldC : loadVal ml i64 p = some cPtr' :=
                  loadVal_cell64 (fperm% hml)
                have hldCi : loadVal ml i64 (cPtr' + i * 8#64) = some (cs[i.toNat]'hiCs) :=
                  array64_load_idx_mp hiCs (fperm% hml)
                obtain ⟨hstC, hml1⟩ := array64_store_idx_mp (i := i) (v := cs[i.toNat]'hiCs)
                  hiCsL (fperm% hml : (array64 nc csL ⋆ _) ml)
                have hcsL'Len : (csL.set i.toNat (cs[i.toNat]'hiCs)).length = len.toNat := by
                  simp [hcsLLen]
                have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
                  mp_bv64_add1_lt hiCs (mp_lt64_of_56 hcsLt)
                have htkC' : (csL.set i.toNat (cs[i.toNat]'hiCs)).take (i + 1#64).toNat =
                    cs.take (i + 1#64).toNat := by
                  rw [hi1, List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hiCsL),
                    List.take_succ_eq_append_getElem hiCs, List.getElem_set_self,
                    List.take_set_of_le (Nat.le_refl _), htkC]
                fsteps_straight; refine wp_ld hldC ?_; fsteps_straight; refine wp_ld hldCi ?_
                fsteps_straight; refine wp_st hstC ?_; fsteps_straight
                refine wp_join0 (fun ml2 =>
                  ∃ esL' : List (BitVec 32),
                    esL'.length = len.toNat * nv ∧
                    esL'.take ((i.toNat + 1) * nv) = es.take ((i.toNat + 1) * nv) ∧
                    (FlintArenaAt arena ar2 ⋆
                     array64 nc (csL.set i.toNat (cs[i.toNat]'hiCs)) ⋆
                     array (t := i32) ne esL' ⋆
                     cell64 p cPtr' ⋆ cell64 (p + 8#64) ePtr' ⋆
                     cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
                     cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
                     cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                     array64 cPtr' cs ⋆ array (t := i32) ePtr' es ⋆ R) ml2)
                  (fun _ ml2 hInv2 => ?_) (fun J hJ => ?_)
                · rcases hInv2 with ⟨esL', hesL'Len, htkE', hml2⟩
                  simp only [Blocks.get]; fsteps_straight
                  exact hBack (i + 1#64) ml2 (by rw [hi1]; exact mp_sub_dec hilt)
                    ⟨csL.set i.toNat (cs[i.toNat]'hiCs), esL', by rw [hi1]; exact hilt, hcsL'Len,
                      hesL'Len, htkC', by rw [hi1]; exact htkE', hml2⟩
                · fbranch hnvPos hnvZero
                  · have hnvGt0 : 0 < nv := by rw [← hnvNat]; exact hnvPos
                    have hldE : loadVal (storeMem ml i64 (nc + i * 8#64) (cs[i.toNat]'hiCs))
                        i64 (p + 8#64) = some ePtr' :=
                      loadVal_cell64 (fperm% hml1)
                    have hsumNv : i.toNat * nv + nv = (i.toNat + 1) * nv := by
                      rw [Nat.add_mul, Nat.one_mul]
                    have hmulBound : (i.toNat + 1) * nv ≤ len.toNat * nv :=
                      Nat.mul_le_mul_right nv hiLen
                    have hmulBoundOld : (i.toNat + 1) * nv ≤ cs.length * nv :=
                      Nat.mul_le_mul_right nv hiCs
                    have hiNvLe : i.toNat * nv ≤ len.toNat * nv :=
                      Nat.le_trans (Nat.le_add_right _ nv) (hsumNv.symm ▸ hmulBound)
                    have hiNv64 : i.toNat * nv < 2 ^ 64 :=
                      Nat.lt_of_le_of_lt (Nat.le_trans hiNvLe hProdLe) (by decide)
                    have hptrNe : ne + i * BitVec.ofNat 64 nv * (4 : BitVec 64) =
                        ne + BitVec.ofNat 64 (4 * (i.toNat * nv)) := by
                      congr 1; simpa only [hnvNat] using mp_mul_idx4_eq (nv := BitVec.ofNat 64 nv)
                        (by rw [hnvNat]; exact hiNv64)
                    have hptrE : ePtr' + i * BitVec.ofNat 64 nv * (4 : BitVec 64) =
                        ePtr' + BitVec.ofNat 64 (4 * (i.toNat * nv)) := by
                      congr 1; simpa only [hnvNat] using mp_mul_idx4_eq (nv := BitVec.ofNat 64 nv)
                        (by rw [hnvNat]; exact hiNv64)
                    have hFocNe := array32_slice_focus (a := ne) (xs := esL)
                      (off := i.toNat * nv) (len := nv) (by rw [hesLLen, hsumNv]; exact hmulBound)
                    have hFocE := array32_slice_focus (a := ePtr') (xs := es)
                      (off := i.toNat * nv) (len := nv) (by rw [hesLen, hsumNv]; exact hmulBoundOld)
                    have hmFoc := hml1
                    rw [hFocNe, hFocE] at hmFoc
                    fsteps_straight; refine wp_ld hldE ?_; fsteps_straight
                    refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
                    rw [hptrNe, hptrE]
                    have hdropLeL : nv ≤ (esL.drop (i.toNat * nv)).length := by
                      rw [List.length_drop, hesLLen]
                      exact Nat.le_sub_of_add_le' (hsumNv.symm ▸ hmulBound)
                    have hdropLeE : nv ≤ (es.drop (i.toNat * nv)).length := by
                      rw [List.length_drop, hesLen]
                      exact Nat.le_sub_of_add_le' (hsumNv.symm ▸ hmulBoundOld)
                    refine ⟨(esL.drop (i.toNat * nv)).take nv, (es.drop (i.toNat * nv)).take nv,
                      _, by rw [List.length_take_of_le hdropLeL, hnvNat],
                      by rw [List.length_take_of_le hdropLeE, hnvNat],
                      fperm% hmFoc, ?_⟩
                    intro ml2 hml2
                    let row := (es.drop (i.toNat * nv)).take nv
                    have hrowLen : row.length = nv := List.length_take_of_le hdropLeE
                    have hRepE := array32_slice_repack (a := ne) (xs := esL) (ys := row)
                      (off := i.toNat * nv) (len := nv) (by rw [hesLLen, hsumNv]; exact hmulBound)
                      hrowLen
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
                          array64 nc (csL.set i.toNat (cs[i.toNat]'hiCs)) ⋆
                          cell64 p cPtr' ⋆ cell64 (p + 8#64) ePtr' ⋆
                          cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
                          cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
                          cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
                          array64 cPtr' cs ⋆ R))) ml2 := fperm% hml2
                    rw [hRepE, ← hFocE] at hml2'
                    let esL' := esL.take (i.toNat * nv) ++ row ++ esL.drop (i.toNat * nv + nv)
                    have hesL'Len : esL'.length = len.toNat * nv := by
                      dsimp only [esL']
                      rw [List.length_append, List.length_append,
                        List.length_take_of_le (hesLLen.symm ▸ hiNvLe), List.length_drop, hesLLen,
                        hrowLen, Nat.add_sub_of_le (hsumNv.symm ▸ hmulBound)]
                    have htkE' : esL'.take ((i.toNat + 1) * nv) = es.take ((i.toNat + 1) * nv) := by
                      have hsum : (i.toNat + 1) * nv = i.toNat * nv + nv := by
                        rw [Nat.add_mul, Nat.one_mul]
                      have hprefLen : (esL.take (i.toNat * nv) ++ row).length = i.toNat * nv + nv :=
                        by
                        rw [List.length_append, List.length_take_of_le (hesLLen.symm ▸ hiNvLe),
                          hrowLen]
                      rw [hsum, show esL' = (esL.take (i.toNat * nv) ++ row) ++
                          esL.drop (i.toNat * nv + nv) from rfl, List.take_left' hprefLen, htkE]
                      have hEsSplit : es.take (i.toNat * nv + nv) =
                          es.take (i.toNat * nv) ++ (es.drop (i.toNat * nv)).take nv := by
                        rw [List.take_add]
                      exact hEsSplit.symm
                    fsteps_straight; exact hJ _ ⟨esL', hesL'Len, htkE', fperm% hml2'⟩
                  · have hnvEq0 : nv = 0 := by
                      have : (BitVec.ofNat 64 nv).toNat = 0 := by simpa using hnvZero
                      rw [hnvNat] at this; exact this
                    fsteps_straight; exact hJ _ ⟨esL, hesLLen, by simp [hnvEq0], fperm% hml1⟩
              · rw [hnNat] at hige
                have hiEq : i.toNat = n := mp_eq_of_le_ge hile hige
                rw [hiEq] at htkC htkE
                obtain ⟨hst1, hml1⟩ := store_cell64 nc (fperm% hml : (cell64 p cPtr' ⋆ _) ml)
                obtain ⟨hst2, hml2⟩ := store_cell64 ne
                  (fperm% hml1 : (cell64 (p + 8#64) ePtr' ⋆ _) (storeMem ml i64 p nc))
                obtain ⟨hst3, hml3⟩ := store_cell64 len
                  (fperm% hml2 : (cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆ _)
                    (storeMem (storeMem ml i64 p nc) i64 (p + 8#64) ne))
                have hlenBv : len = BitVec.ofNat 64 csL.length := by
                  rw [hcsLLen]
                  exact BitVec.eq_of_toNat_eq
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
                have hAbs1 := arena_absorb_array64 (mp_mul8_le64 hcsLt)
                  (fperm% hml3 : (FlintArenaAt arena ar2 ⋆ array64 cPtr' cs ⋆ _)
                    (storeMem (storeMem (storeMem ml i64 p nc) i64 (p + 8#64) ne)
                      i64 (p + 24#64) len))
                have hAbs2 := arena_absorb_array32 (Nat.le_of_lt hesBytesLt)
                  (fperm% hAbs1 :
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
                    (hcsLLen.symm ▸ Nat.le_trans hnle (Nat.le_of_lt hltNat))
                    (hcsLLen.symm ▸ hlen56) hnvLt (by rw [hcsLLen, hesLLen]) (fun _ => Iff.rfl)
                    (by rw [← hlenBv]; fperm hAbs2)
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
                  constructor
                  · rintro ((hp | hnc | hne) | ((har2 | hc') | he'))
                    · exact Or.inl (hd1.mpr (Or.inl hp))
                    · exact Or.inr (Or.inr (hdltEq.mpr (hdlt02.mpr (Or.inl (hdlt1.mpr hnc)))))
                    · rcases hd2.mp (Or.inl hne) with hr | hd12
                      · exact Or.inr (Or.inl hr)
                      · exact Or.inr (Or.inr (hdltEq.mpr (hdlt02.mpr (Or.inr hd12))))
                    · rcases hd2.mp (Or.inr har2) with hr | hd12
                      · exact Or.inr (Or.inl hr)
                      · exact Or.inr (Or.inr (hdltEq.mpr (hdlt02.mpr (Or.inr hd12))))
                    · exact Or.inl (hd1.mpr (Or.inr (Or.inl hc')))
                    · exact Or.inl (hd1.mpr (Or.inr (Or.inr he')))
                  · rintro (hold | hret | hdlt')
                    · rcases hd1.mp hold with hp | hc' | he'
                      · exact Or.inl (Or.inl hp)
                      · exact Or.inr (Or.inl (Or.inr hc'))
                      · exact Or.inr (Or.inr he')
                    · rcases hd2.mpr (Or.inl hret) with hne | har2
                      · exact Or.inl (Or.inr (Or.inr hne))
                      · exact Or.inr (Or.inl (Or.inl har2))
                    · rcases hdlt02.mp (hdltEq.mp hdlt') with h1 | h12
                      · exact Or.inl (Or.inr (Or.inl (hdlt1.mp h1)))
                      · rcases hd2.mpr (Or.inr h12) with hne | har2
                        · exact Or.inl (Or.inr (Or.inr hne))
                        · exact Or.inr (Or.inl (Or.inl har2))
                fsteps_straight; refine wp_st hst1 ?_; fsteps_straight; refine wp_st hst2 ?_
                fsteps_straight; refine wp_st hst3 ?_; fsteps_straight
                exact (hQ 1#64 ar' csL esL dNew _ (Or.inr rfl)
                  (ArenaState.Wf.retire (ArenaState.Wf.retire hwf2))
                  (ArenaState.Extends.trans hExt02
                    (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                      (ArenaState.Extends.retire _ _)))
                  hcons (fun h => absurd hltNat (Nat.not_lt.mpr h))).1
                  rfl (hcsLLen.symm ▸ Nat.le_of_lt hltNat) (Nat.le_of_eq hcsLLen.symm)
                  htkC htkE (fperm% hpack)
            · fsteps_straight
              exact hJ 0#64 m2 ⟨csInit, esInit, Nat.zero_le _, hcsInitLen, hesInitLen,
                by simp, by simp, fperm% hflat2⟩
          · fbranch hnvPos hnvZero
            · have hnvGt0 : 0 < nv := by rw [← hnvNat]; exact hnvPos
              have hProd64 : len.toNat * nv < 2 ^ 64 := Nat.lt_of_le_of_lt hProdLe (by decide)
              have hneBytes : (len * BitVec.ofNat 64 nv * 4#64).toNat = 4 * (len.toNat * nv) := by
                rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat,
                  show (4#64 : BitVec 64).toNat = 4 from rfl,
                  Nat.mod_eq_of_lt hProd64, Nat.mul_comm _ 4,
                  Nat.mod_eq_of_lt (mp_mul4_lt64 hProdLe)]
              let neReq := 4 * (len.toNat * nv)
              let neAl := ((neReq + 7) / 8) * 8
              have hneReqPos : 0 < neReq :=
                Nat.mul_pos (by decide) (Nat.mul_pos hlenPos hnvGt0)
              have hneAlLt64 : neAl < 2 ^ 64 :=
                mp_align8_lt64 (Nat.lt_of_le_of_lt
                  (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hProdLe) 7) (by decide))
              have hneAlEq : ((if (len * BitVec.ofNat 64 nv * (4 : BitVec 64)).toNat = 0 then 8
                  else (len * BitVec.ofNat 64 nv * (4 : BitVec 64)).toNat) + 7) / 8 * 8 = neAl := by
                change ((if (len * BitVec.ofNat 64 nv * 4#64).toNat = 0 then 8
                  else (len * BitVec.ofNat 64 nv * 4#64).toNat) + 7) / 8 * 8 = neAl
                rw [hneBytes]; exact mp_align8_pos_eq hneReqPos
              fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar1, array64 nc csInit ⋆ WithDom (FmpzMpolyBufAt p nv n cs es) dOld ⋆ R,
                hwf1, fperm% hm1Arr, ?_⟩
              dsimp only; intro ne m2 hAlloc2
              fbranch hneNull hneNn
              · rcases hAlloc2 with ⟨_, hm2⟩ | ⟨_, hne, _⟩
                · have hAbsNc := arena_absorb_array64
                    (hcsInitLen.symm ▸ Nat.le_of_lt (mp_mul8_lt64 hlenLe))
                    (fperm% hm2 : (FlintArenaAt arena ar1 ⋆ array64 nc csInit ⋆ _) m2)
                  let arFail := ar1.retire (inRange nc (8 * csInit.length))
                  have hconsFail : ar.Conserves arFail dOld dOld := by
                    intro k
                    have hdlt : ar.Delta arFail k ↔ inRange nc (8 * len.toNat) k := by
                      rw [hncEq]; simp [arFail, ar1, ArenaState.Delta, ArenaState.retire,
                        ArenaState.bump]
                    dsimp only [arFail, ar1, ArenaState.retire, ArenaState.bump] at hdlt ⊢
                    rw [hcsInitLen]
                    constructor
                    · rintro (ho | hr | hnc)
                      · exact Or.inl ho
                      · exact Or.inr (Or.inl hr)
                      · exact Or.inr (Or.inr (hdlt.mpr hnc))
                    · rintro (ho | hr | hd)
                      · exact Or.inl ho
                      · exact Or.inr (Or.inl hr)
                      · exact Or.inr (Or.inr (hdlt.mp hd))
                  fsteps_straight
                  exact (hQ 0#64 arFail cs es dOld m2 (Or.inl rfl) (ArenaState.Wf.retire hwf1)
                    (ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire _ _))
                    hconsFail (fun h => absurd hltNat (Nat.not_lt.mpr h))).2 rfl rfl (fperm% hAbsNc)
                · exact absurd hneNull hne
              · rcases hAlloc2 with ⟨h0, _⟩ | ⟨hneEq, _, hneLe, hwf2, hExt12, hm2⟩
                · exact absurd h0 hneNn
                rw [hneAlEq] at hneLe hwf2 hExt12 hm2
                have hpadSum : neReq + (neAl - neReq) = neAl :=
                  Nat.add_sub_of_le (mp_align8_ge neReq)
                have hsp : region ne neAl =
                    (region ne neReq ⋆ region (ne + BitVec.ofNat 64 neReq) (neAl - neReq)) := by
                  simpa [hpadSum] using region_split (a := ne) (n1 := neReq) (n2 := neAl - neReq)
                    (hpadSum.symm ▸ Nat.le_of_lt hneAlLt64)
                rw [hsp] at hm2
                obtain ⟨esInit, hesInitLen, hm2Arr⟩ :=
                  region_to_array32_sep (n := len.toNat * nv) (Nat.le_of_lt (mp_mul4_lt64 hProdLe))
                    (fperm% hm2 : (region ne (4 * (len.toNat * nv)) ⋆ _) m2)
                have hm2Pad := arena_absorb_region
                  (Nat.le_trans (Nat.sub_le neAl neReq) (Nat.le_of_lt hneAlLt64))
                  (fperm% hm2Arr :
                    (FlintArenaAt arena (ar1.bump neAl) ⋆
                     region (ne + BitVec.ofNat 64 neReq) (neAl - neReq) ⋆ _) m2)
                let ar2 := (ar1.bump neAl).retire
                  (inRange (ne + BitVec.ofNat 64 neReq) (neAl - neReq))
                have hDomNe : ∀ k, (inRange ne (4 * (len.toNat * nv)) k ∨ ar2.retired k) ↔
                    (ar1.retired k ∨ ar1.Delta ar2 k) := by
                  intro k
                  have hadd := inRange_add_iff (a := ne) (k := k) (n1 := neReq)
                    (n2 := neAl - neReq) (hpadSum.symm ▸ Nat.le_of_lt hneAlLt64)
                  rw [hpadSum] at hadd
                  have hdlt : ar1.Delta ar2 k ↔ inRange ne neAl k := by
                    rw [hneEq]; simp [ar2, ArenaState.Delta, ArenaState.retire, ArenaState.bump]
                  dsimp only [ar2, ArenaState.retire, ArenaState.bump] at hdlt ⊢
                  change (inRange ne neReq k ∨ ar1.retired k ∨
                    inRange (ne + BitVec.ofNat 64 neReq) (neAl - neReq) k) ↔ _
                  constructor
                  · rintro (h1 | hr | h2)
                    · exact Or.inr (hdlt.mpr (hadd.mpr (Or.inl h1)))
                    · exact Or.inl hr
                    · exact Or.inr (hdlt.mpr (hadd.mpr (Or.inr h2)))
                  · rintro (hr | hd)
                    · exact Or.inr (Or.inl hr)
                    · rcases hadd.mp (hdlt.mp hd) with h1 | h2
                      · exact Or.inl h1
                      · exact Or.inr (Or.inr h2)
                fsteps_straight
                exact hJ ne m2 ⟨ar2, esInit, ArenaState.Wf.retire hwf2,
                  ArenaState.Extends.trans hExt12 (ArenaState.Extends.retire _ _),
                  hesInitLen, hDomNe, fperm% hm2Pad⟩
            · have hnvEq0 : nv = 0 := by
                have : (BitVec.ofNat 64 nv).toNat = 0 := by simpa using hnvZero
                rw [hnvNat] at this; exact this
              fsteps_straight
              refine hJ 0#64 m1 ⟨ar1, [], hwf1, ArenaState.Extends.refl ar1, by simp [hnvEq0],
                fun k => by simp [hnvEq0, inRange_zero, ArenaState.Delta.self], ?_⟩
              rw [array_nil]; fperm hm1Arr
      · fbranch hnvGt0 hnvEq0
        · fbranch hlenTooBig hlenDivOk
          · fsteps_straight
            exact (hQ 0#64 ar cs es dOld m (Or.inl rfl) hwf (ArenaState.Extends.refl ar)
              (ArenaState.Conserves.refl ar dOld) (fun h => absurd hltNat (Nat.not_lt.mpr h))).2
              rfl rfl hm
          · have hdivNat : (0x0FFFFFFF#64 / BitVec.ofNat 64 nv).toNat = 0x0FFFFFFF / nv := by
              rw [BitVec.toNat_udiv, hnvNat]; rfl
            have hleDiv : len.toNat ≤ 0x0FFFFFFF / nv := by rw [← hdivNat]; exact hlenDivOk
            have hProdLe : len.toNat * nv ≤ 0x0FFFFFFF :=
              Nat.le_trans (Nat.mul_le_mul_right nv hleDiv) (Nat.div_mul_le_self 0x0FFFFFFF nv)
            fsteps_straight; exact hJ hProdLe
        · have hnv0 : nv = 0 := by
            have hnvLe0 : (BitVec.ofNat 64 nv).toNat ≤ 0 := by simpa using hnvEq0
            rw [hnvNat] at hnvLe0; exact Nat.eq_zero_of_le_zero hnvLe0
          fsteps_straight; exact hJ (by simp [hnv0])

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
    · fsteps_straight
      exact (hQ 0#64 ar (fun _ => False) [] [] m1 hwf (ArenaState.Extends.refl ar)).1
        rfl (ArenaState.Conserves.refl ar _) hm1
    · exact absurd hnull hne
  · rcases hAllocRes with ⟨h0, _⟩ | ⟨hpEq, _, h40Le, hwf1, hExt1, hm1⟩
    · exact absurd h0 hnn
    rw [hal40] at h40Le hwf1 hExt1 hm1
    obtain ⟨w0, w1, w2, w3, w4, hm1Hdr⟩ := region_to_fmpzMpolyHdr_sep
      (fperm% hm1 : (region p 40 ⋆ _) m1)
    let ar1 := ar.bump 40
    obtain ⟨hs0, hm2⟩ := store_cell64 0#64 (fperm% hm1Hdr : (cell64 p w0 ⋆ _) m1)
    obtain ⟨hs1, hm3⟩ := store_cell64 0#64 (fperm% hm2 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨hs2, hm4⟩ := store_cell64 0#64 (fperm% hm3 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨hs3, hm5⟩ := store_cell64 0#64 (fperm% hm4 : (cell64 (p + 24#64) w3 ⋆ _) _)
    obtain ⟨hs4, hm6⟩ := store_cell64 nvars (fperm% hm5 : (cell64 (p + 32#64) w4 ⋆ _) _)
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
      fperm hm6
    have hcons0 : ar.Conserves ar1 (fun _ => False) d0 := by
      intro k
      have hdlt : ar.Delta ar1 k ↔ inRange p 40 k := by
        rw [hpEq]; simp [ar1, ArenaState.Delta, ArenaState.bump]
      dsimp only [ar1, d0, ArenaState.bump] at hdlt ⊢
      constructor
      · rintro (hp | hr)
        · exact Or.inr (Or.inr (hdlt.mpr hp))
        · exact Or.inr (Or.inl hr)
      · rintro (hf | hr | hd)
        · exact False.elim hf
        · exact Or.inr hr
        · exact Or.inl (hdlt.mp hd)
    fsteps_straight; refine wp_st_imm hs0 ?_; fsteps_straight; refine wp_st_imm hs1 ?_
    fsteps_straight; refine wp_st_imm hs2 ?_; fsteps_straight; refine wp_st_imm hs3 ?_
    fsteps_straight; refine wp_st hs4 ?_; fsteps_straight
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
      simp only [Blocks.get]; fsteps_straight
      exact (hQ p arOut dP cs es mOut hwfO hExtO).2 hnn hcapO hesO hConsO hmO
    · fbranch hcapPos hcapZero
      · refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar1, nvars.toNat, 0, [], [], d0, R, hwf1, fperm% hpack0, ?_⟩
        dsimp only; intro rc ar2 cs' es' dNew m' hrc hwf2 hExt12 hCons12 _
        have hExt02 := ArenaState.Extends.trans hExt1 hExt12
        have hCons02 := ArenaState.Conserves.trans hExt1 hExt12 hwf2 hcons0 hCons12
        refine ⟨fun h1 hle1 hlenLe _ _ hm' => ?_, fun h0 hdEq hm' => ?_⟩
        · subst h1
          have hes'Len : es'.length = cs'.length * nvars.toNat := by
            obtain ⟨_, _, _, _, _, hlen', _, _, _⟩ := fmpzMpolyBufAt_withDom_unpack
              (fperm% hm' : (WithDom (FmpzMpolyBufAt p nvars.toNat 0 cs' es') dNew ⋆
                    _) m')
            exact hlen'
          fguard; fsteps_straight
          exact hJ m' ⟨ar2, dNew, cs', es', hwf2, hExt02, hlenLe, hes'Len, hCons02, hm'⟩
        · subst h0; subst hdEq
          have hMem := withDom_toMemDom (fperm% hm' : (WithDom _ d0 ⋆ _) m')
          have hAbs := arena_absorb_memDom (fperm% hMem :
            (FlintArenaAt arena ar2 ⋆ MemDom d0 ⋆ R) m')
          let arFail := ar2.retire d0
          have hconsFail : ar.Conserves arFail (fun _ => False) (fun _ => False) := by
            intro k
            have hc := hCons02 k
            have hd : ar.Delta arFail k ↔ ar.Delta ar2 k := by
              simp [arFail, ArenaState.Delta, ArenaState.retire]
            dsimp only [arFail, ArenaState.retire] at hd ⊢
            constructor
            · rintro (hf | hr2 | hd0)
              · exact False.elim hf
              · rcases hc.mp (Or.inr hr2) with hf | hr | hda
                · exact False.elim hf
                · exact Or.inr (Or.inl hr)
                · exact Or.inr (Or.inr (hd.mpr hda))
              · rcases hc.mp (Or.inl hd0) with hf | hr | hda
                · exact False.elim hf
                · exact Or.inr (Or.inl hr)
                · exact Or.inr (Or.inr (hd.mpr hda))
            · rintro (hf | hr | hda)
              · exact False.elim hf
              · rcases hc.mpr (Or.inr (Or.inl hr)) with hd0 | hr2
                · exact Or.inr (Or.inr hd0)
                · exact Or.inr (Or.inl hr2)
              · rcases hc.mpr (Or.inr (Or.inr (hd.mp hda))) with hd0 | hr2
                · exact Or.inr (Or.inr hd0)
                · exact Or.inr (Or.inl hr2)
          fguard; fsteps_straight
          exact (hQ 0#64 arFail (fun _ => False) [] [] m' (ArenaState.Wf.retire hwf2)
            (ArenaState.Extends.trans hExt02 (ArenaState.Extends.retire _ _))).1
            rfl hconsFail hAbs
      · have hcap0 : cap.toNat = 0 := by simpa using hcapZero
        fsteps_straight
        exact hJ _ ⟨ar1, d0, [], [], hwf1, hExt1, by simp [hcap0], by simp, hcons0,
          fperm% hpack0⟩

/-- `fmpz_mpoly_zero(p)`: sets `p->length = 0`, preserving `nvars`, `alloc`, and domain. -/
theorem fmpz_mpoly_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpzMpolyZeroSpec xs m Q X → Func.wp Γ fmpz_mpoly_zero.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, nv, alloc, dP, R, _, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨n, cs, es, hlen, hbuf⟩, hdom⟩, hr⟩
  have h0 : (WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hr⟩
  obtain ⟨cPtr, ePtr, _, hcsLt, hnvLt, hesLen, _, hD, hflat⟩ := fmpzMpolyBufAt_withDom_unpack h0
  obtain ⟨hst, hm1⟩ := store_cell64 0#64
    (fperm% hflat : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _) m)
  have hpack : (WithDom (FmpzMpolyAtCap st p (mpolyZero nv) alloc) dP ⋆ R)
      (storeMem m i64 (p + 16#64) 0#64) :=
    fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
      (hs := []) (cTail := cs) (eTail := es)
      (mpolyZero_isCanonical nv) (fun _ h => nomatch h) hnvLt rfl (by simpa using hlen)
      (hlen ▸ hcsLt) hesLen trivial
      (by intro k; rw [hD k, hlen, hesLen, hlen]; rfl)
      (by simp only [mpolyZero, List.length_nil, List.nil_append, mpolyEncodeExps_nil];
          rw [← hlen]; fperm hm1)
  dsimp only [Func.wp, fmpz_mpoly_zero, fmpz_mpoly_zero_body]
  fsteps_straight; refine wp_st_imm hst ?_; fsteps_straight; exact hQ _ hpack

/-- `fmpz_mpoly_push_term(arena, p, coeff, exp) -> {0, 1}`: appends `(coeff, exp)` to raw `p`. -/
theorem fmpz_mpoly_push_term_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec) :
    ∀ xs m Q X, fmpzMpolyPushTermSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_push_term.body xs m Q X := by
  rintro ⟨arena, p, coeffH, expPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, P, c, alloc, expWs, dP, R, hwfSt, hwfAr, hdc, hexpLen, hm, hQ⟩
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, hal, hlt, het, _, hden,
      hD, hflat⟩ := fmpzMpolyRawAtCap_withDom_unpack (fperm% hm :
        (WithDom (FmpzMpolyRawAtCap st p P alloc) dP ⋆
         (FlintArenaAt arena ar ⋆ optExpArrayAt expPtr P.nvars expWs ⋆ R)) m)
  have hlenLeAl : P.terms.length ≤ alloc := hlen ▸ hal ▸ Nat.le_add_right hs.length cTail.length
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length :=
    mp_ofNat_lt64 (Nat.lt_of_le_of_lt hlenLeAl (mp_lt64_of_56 hlt))
  have halNat : (BitVec.ofNat 64 alloc).toNat = alloc := mp_ofNat_lt64 (mp_lt64_of_56 hlt)
  have hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := mp_ofNat_lt64 hnvLt
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    loadVal_cell64 (fperm% hflat)
  have hldAlloc : loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 alloc) :=
    loadVal_cell64 (fperm% hflat)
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
      (by simp only [List.length_append, hal]; fperm hflat)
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
    simp only [Blocks.get]; fsteps_straight
    obtain ⟨cPtr1, ePtr1, _, hcs1Lt, _, hes1Len, hes1BytesLt, hD1, hflat1⟩ :=
      fmpzMpolyBufAt_withDom_unpack (fperm% hm1 :
        (WithDom (FmpzMpolyBufAt p P.nvars P.terms.length cs1 es1) dP1 ⋆ _) m1)
    have hldL1 : loadVal m1 i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
      loadVal_cell64 (fperm% hflat1)
    have hldC1 : loadVal m1 i64 p = some cPtr1 := loadVal_cell64 (fperm% hflat1)
    have hldNv1 : loadVal m1 i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) :=
      loadVal_cell64 (fperm% hflat1)
    obtain ⟨hstC, hm2⟩ := array64_store_idx_mp (a := cPtr1) (xs := cs1)
      (i := BitVec.ofNat 64 P.terms.length) (v := coeffH) (hlenNat.symm ▸ hlt1)
      (fperm% hflat1 : (array64 cPtr1 cs1 ⋆ _) m1)
    let cs2 := cs1.set P.terms.length coeffH
    have hcs2Eq : cs1.set (BitVec.ofNat 64 P.terms.length).toNat coeffH = cs2 := by
      rw [hlenNat]
    rw [hcs2Eq] at hm2
    have hcs2Split : cs2 = (hs ++ [coeffH]) ++ cs1.drop (P.terms.length + 1) := by
      have h2 : cs2.take P.terms.length = hs := by
        rw [← htkC1]; exact List.take_set_of_le (Nat.le_refl _)
      have h3 : cs2.take (P.terms.length + 1) = hs ++ [coeffH] := by
        rw [List.take_succ_eq_append_getElem (by simp [cs2]; exact hlt1), h2]
        simp [cs2]
      have h4 : cs2.drop (P.terms.length + 1) = cs1.drop (P.terms.length + 1) :=
        List.drop_set_of_lt (Nat.lt_succ_self _)
      rw [← h3, ← h4, List.take_append_drop]
    have hldNv2 : loadVal (storeMem m1 i64 (cPtr1 + BitVec.ofNat 64 P.terms.length * 8#64) coeffH)
        i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) :=
      loadVal_cell64 (fperm% hm2)
    refine wp_ld hldL1 ?_; fsteps_straight; refine wp_ld hldC1 ?_; fsteps_straight
    refine wp_st hstC ?_; fsteps_straight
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
      simp only [Blocks.get]; fsteps_straight
      have hlen1Bv : BitVec.ofNat 64 P.terms.length + 1#64 =
          BitVec.ofNat 64 P'.terms.length := by
        have hlt1_64 : P.terms.length + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hlt1 (mp_lt64_of_56 hcs1Lt)
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hlenNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1_64]
        simp only [P', List.length_append, List.length_singleton, Nat.mod_eq_of_lt hlt1_64]
      obtain ⟨hstL, hm4⟩ := store_cell64 (m := m3) (BitVec.ofNat 64 P'.terms.length)
        (fperm% hm3 : (cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆ _) m3)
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
        rw [List.length_append, List.length_singleton, List.length_drop, hlen]
        exact Nat.add_sub_of_le hlt1
      have hpack : (WithDom (FmpzMpolyRawAtCap st p P' cs1.length) dP1 ⋆
          (FlintArenaAt arena ar1 ⋆ optExpArrayAt expPtr P.nvars expWs ⋆ R))
          (storeMem m3 i64 (p + 16#64) (BitVec.ofNat 64 P'.terms.length)) :=
        fmpzMpolyRawAtCap_withDom_pack (p := p) (cPtr := cPtr1) (ePtr := ePtr1)
          (hs := hs ++ [coeffH]) (cTail := cs1.drop (P.terms.length + 1)) (eTail := eTail')
          hlenE' hu32' hnvLt (by simp [P', hlen]) hhal' hcs1Lt het' hden'
          (by intro k; rw [hD1 k, hes1Len]) (fperm% hm4)
      refine wp_st hstL ?_; fsteps_straight
      change Q (1#64, ()) (storeMem m3 i64 (p + 16#64) (BitVec.ofNat 64 P.terms.length + 1#64))
      rw [hlen1Bv]
      exact (hQ 1#64 ar1 cs1.length dP1 _ (Or.inr rfl) hwf1 hExt1 hCons1).1 rfl
        (fperm% hpack)
    · fsteps_straight; refine wp_ld hldNv2 ?_
      fbranch hnvPos hnvZero
      · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
        have hnvNe0 : P.nvars ≠ 0 := Nat.ne_of_gt hnvGt0
        have hldE1 :
          loadVal (storeMem m1 i64 (cPtr1 + BitVec.ofNat 64 P.terms.length * 8#64) coeffH)
            i64 (p + 8#64) = some ePtr1 := loadVal_cell64 (fperm% hm2)
        have hldNv3 :
          loadVal (storeMem m1 i64 (cPtr1 + BitVec.ofNat 64 P.terms.length * 8#64) coeffH)
            i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) :=
          loadVal_cell64 (fperm% hm2)
        have hsumNv : P.terms.length * P.nvars + P.nvars = (P.terms.length + 1) * P.nvars := by
          rw [Nat.add_mul, Nat.one_mul]
        have hbound : (P.terms.length + 1) * P.nvars ≤ cs1.length * P.nvars :=
          Nat.mul_le_mul_right P.nvars hlt1
        have hprod64 : P.terms.length * P.nvars < 2 ^ 64 := by
          have h1 : P.terms.length * P.nvars ≤ es1.length :=
            Nat.le_trans (Nat.le_add_right _ P.nvars) (hes1Len ▸ hsumNv.symm ▸ hbound)
          exact Nat.lt_of_le_of_lt h1
            (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hes1BytesLt)
        have hptrE : ePtr1 + BitVec.ofNat 64 P.terms.length * BitVec.ofNat 64 P.nvars *
            (4 : BitVec 64) = ePtr1 + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars)) := by
          congr 1; simpa only [hlenNat, hnvNat] using
            mp_mul_idx4_eq (i := BitVec.ofNat 64 P.terms.length) (nv := BitVec.ofNat 64 P.nvars)
              (by rw [hlenNat, hnvNat]; exact hprod64)
        have hFoc := array32_slice_focus (a := ePtr1) (xs := es1)
          (off := P.terms.length * P.nvars) (len := P.nvars) (by rw [hes1Len, hsumNv]; exact hbound)
        have hmFoc := hm2
        rw [hFoc] at hmFoc
        unfold optExpArrayAt at hmFoc
        simp only [hnvNe0, ↓reduceIte] at hmFoc
        fsteps_straight; refine wp_ld hldE1 ?_; fsteps_straight; refine wp_ld hldNv3 ?_
        fsteps_straight; refine wp_ld hldNv3 ?_; fsteps_straight
        refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
        rw [hptrE]
        have hdropLe : P.nvars ≤ (es1.drop (P.terms.length * P.nvars)).length := by
          rw [List.length_drop, hes1Len]; exact Nat.le_sub_of_add_le' (hsumNv.symm ▸ hbound)
        refine ⟨(es1.drop (P.terms.length * P.nvars)).take P.nvars, expWs, _,
          by rw [List.length_take_of_le hdropLe, hnvNat],
          by rw [hexpLen, hnvNat], fperm% hmFoc, ?_⟩
        intro m3 hm3
        have hRep := array32_slice_repack (a := ePtr1) (xs := es1) (ys := expWs)
          (off := P.terms.length * P.nvars) (len := P.nvars) (by rw [hes1Len, hsumNv]; exact hbound)
          hexpLen
        have hm3' : ((array (t :=
              i32) (ePtr1 + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) expWs ⋆
            (array (t := i32) ePtr1 (es1.take (P.terms.length * P.nvars)) ⋆
             array (t := i32) (ePtr1 + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars + P.nvars)))
               (es1.drop (P.terms.length * P.nvars + P.nvars)))) ⋆
            (FlintArenaAt arena ar1 ⋆ cell64 p cPtr1 ⋆ cell64 (p + 8#64) ePtr1 ⋆
             cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
             cell64 (p + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
             cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
             array64 cPtr1 cs2 ⋆ array (t := i32) expPtr expWs ⋆ R)) m3 := fperm% hm3
        rw [hRep, htkE1, hcs2Split] at hm3'
        have henc' : mpolyEncodeExps P'.terms = mpolyEncodeExps P.terms ++ expWs := by
          simp only [P', mpolyEncodeExps_append, mpolyEncodeExps_cons, mpolyEncodeExps_nil,
            List.append_nil, bv32_map_toNat_ofNat]
        rw [← henc'] at hm3'
        have hdropLen : (es1.drop (P.terms.length * P.nvars + P.nvars)).length =
            (cs1.drop (P.terms.length + 1)).length * P.nvars := by
          rw [List.length_drop, List.length_drop, hes1Len, hsumNv, Nat.sub_mul]
        fsteps_straight
        refine hJ2 m3 ⟨es1.drop (P.terms.length * P.nvars + P.nvars), hdropLen, ?_⟩
        unfold optExpArrayAt; simp only [hnvNe0, ↓reduceIte]
        fperm hm3'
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
        fsteps_straight
        refine hJ2 _ ⟨[], by simp [hnvEq0], ?_⟩
        rw [hencNil, List.nil_append]
        fperm hm2
  · fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight; refine wp_ld hldAlloc ?_
    fbranch hge hltAlloc
    · rw [hlenNat, halNat] at hge
      have hldAlloc2 : loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 alloc) := hldAlloc
      fsteps_straight
      fjoin_vars (inv := fun ncap m0 => m0 = m ∧ alloc < ncap.toNat)
      · rintro ⟨rfl, hncapGt⟩
        fsteps_straight; refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar, P.nvars, P.terms.length, hs ++ cTail, mpolyEncodeExps P.terms ++ eTail,
          dP, optExpArrayAt expPtr P.nvars expWs ⋆ R, hwfAr, fperm% hRawBuf, ?_⟩
        dsimp only; intro rc ar1 cs1 es1 dP1 m1 hrc hwf1 hExt1 hCons1 _
        refine ⟨fun h1 hle1 hlenLe htkC1 htkE1 hm1 => ?_, fun h0 hdEq hm1 => ?_⟩
        · subst h1
          have htkHs : cs1.take P.terms.length = hs := by
            rw [htkC1, ← hlen, List.take_left]
          have htkEs : es1.take (P.terms.length * P.nvars) = mpolyEncodeExps P.terms := by
            rw [htkE1, ← mpolyEncodeExps_length hlenE, List.take_left]
          fguard; fsteps_straight
          exact hJ m1 ⟨ar1, cs1, es1, dP1, hwf1, hExt1, hCons1,
            Nat.lt_of_le_of_lt hlenLeAl (Nat.lt_of_lt_of_le hncapGt hlenLe), htkHs, htkEs,
            fperm% hm1⟩
        · subst h0; subst hdEq
          obtain ⟨cPtr1, ePtr1, _, _, _, _, _, hD1, hflat1⟩ := fmpzMpolyBufAt_withDom_unpack
            (fperm% hm1 : (WithDom (FmpzMpolyBufAt p P.nvars P.terms.length
              (hs ++ cTail) (mpolyEncodeExps P.terms ++ eTail)) dP1 ⋆ _) m1)
          have hraw1 : (WithDom (FmpzMpolyRawAtCap st p P alloc) dP1 ⋆
              (FlintArenaAt arena ar1 ⋆ optExpArrayAt expPtr P.nvars expWs ⋆ R)) m1 :=
            fmpzMpolyRawAtCap_withDom_pack (p := p) (cPtr := cPtr1) (ePtr := ePtr1)
              (hs := hs) (cTail := cTail) (eTail := eTail) hlenE hu32 hnvLt hlen hal hlt het hden
              (by intro k; rw [hD1 k]; simp only [List.length_append, hal,
                mpolyEncodeExps_length hlenE, het, ← hlen, ← Nat.add_mul])
              (by simp only [List.length_append, hal] at hflat1; fperm hflat1)
          fguard; fsteps_straight
          exact (hQ 0#64 ar1 alloc dP1 m1 (Or.inl rfl) hwf1 hExt1 hCons1).2 rfl rfl
            (fperm% hraw1)
      · fsteps_straight; refine wp_ld hldAlloc2 ?_
        fbranch hlt8 hge8
        · rw [halNat, show (8 : BitVec 64).toNat = 8 from rfl] at hlt8
          fsteps_straight; exact hJ 8#64 m ⟨rfl, hlt8⟩
        · rw [halNat, show (8 : BitVec 64).toNat = 8 from rfl] at hge8
          fsteps_straight; refine wp_ld hldAlloc2 ?_; fsteps_straight
          have hmul2 : (BitVec.ofNat 64 alloc * (2 : BitVec 64)).toNat = 2 * alloc := by
            rw [BitVec.toNat_mul, halNat, show (2 : BitVec 64).toNat = 2 from rfl,
              Nat.mul_comm alloc 2,
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (by decide))
                (by decide))]
          have halPos : 0 < alloc := Nat.lt_of_lt_of_le (by decide) hge8
          exact hJ (BitVec.ofNat 64 alloc * 2#64) m ⟨rfl, by
            change alloc < (BitVec.ofNat 64 alloc * (2 : BitVec 64)).toNat
            rw [hmul2, Nat.two_mul]; exact Nat.lt_add_of_pos_right halPos⟩
    · rw [hlenNat, halNat] at hltAlloc
      fsteps_straight
      refine hJ m ⟨ar, hs ++ cTail, mpolyEncodeExps P.terms ++ eTail, dP, hwfAr,
        ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar dP, by simp [hal, hltAlloc],
        by rw [← hlen, List.take_left],
        by rw [← mpolyEncodeExps_length hlenE, List.take_left], fperm% hRawBuf⟩

/-- `fmpz_mpoly_one(arena, p) -> {0, 1}`: sets `p = 1`, zero-realloc when `1 ≤ alloc`. -/
theorem fmpz_mpoly_one_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec) :
    ∀ xs m Q X, fmpzMpolyOneSpec xs m Q X → Func.wp Γ fmpz_mpoly_one.body xs m Q X := by
  rintro ⟨arena, p, ⟨⟩⟩ m Q X ⟨st, ar, nv, alloc, dP, R, hwfSt, hwfAr, hm, hQ⟩
  have hBuf : ∃ n cs es, cs.length = alloc ∧
      (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ R) m := by
    have h0 : (WithDom (FmpzMpolySlotCapNv p nv alloc) dP ⋆ (FlintArenaAt arena ar ⋆ R)) m :=
      fperm% hm
    rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, ⟨⟨n, cs, es, hlen, hbuf⟩, hdom⟩, hr⟩
    have hm' : (WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ (FlintArenaAt arena ar ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hr⟩
    exact ⟨n, cs, es, hlen, fperm% hm'⟩
  obtain ⟨n, cs, es, hcsLen, hmBuf⟩ := hBuf
  dsimp only [Func.wp, fmpz_mpoly_one, fmpz_mpoly_one_body]
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, nv, n, cs, es, dP, R, hwfAr, hmBuf, ?_⟩
  dsimp only; intro rc ar1 cs1 es1 dP1 m1 hrc hwf1 hExt1 hCons1 hNoRealloc
  refine ⟨fun h1 hle1 h1le _ _ hm1 => ?_, fun h0 hdEq hm1 => ?_⟩
  · subst h1
    have h1le' : 1 ≤ cs1.length := by simpa using h1le
    obtain ⟨cPtr1, ePtr1, _, hcs1Lt, hnvLt, hes1Len, _, hD1, hflat1⟩ :=
      fmpzMpolyBufAt_withDom_unpack (fperm% hm1 :
        (WithDom (FmpzMpolyBufAt p nv n cs1 es1) dP1 ⋆ _) m1)
    have hldC1 : loadVal m1 i64 p = some cPtr1 := loadVal_cell64 (fperm% hflat1)
    obtain ⟨hstC, hm2⟩ := array64_store_idx_mp (a := cPtr1) (xs := cs1) (i := 0#64) (v := 3#64)
      h1le' (fperm% hflat1 : (array64 cPtr1 cs1 ⋆ _) m1)
    have hldNv2 : loadVal (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64) i64 (p + 32#64) =
        some (BitVec.ofNat 64 nv) := loadVal_cell64 (fperm% hm2)
    have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
    have hcs2Split : cs1.set 0 3#64 = [3#64] ++ cs1.drop 1 := by
      cases cs1 with
      | nil => simp at h1le'
      | cons _ tl => simp
    fguard; fsteps_straight; refine wp_ld hldC1 ?_; fsteps_straight; refine wp_st_imm hstC ?_
    fsteps_straight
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
      simp only [Blocks.get]; fsteps_straight
      obtain ⟨hstL, hm4⟩ := store_cell64 (m := m3) 1#64
        (fperm% hm3 : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _) m3)
      have hu32 : mpolyExpsU32 (mpolyOne nv).terms := by
        intro t ht x hx; simp only [mpolyOne, List.mem_singleton] at ht; subst ht
        have := List.eq_of_mem_replicate hx; subst this; decide
      have hden1 : BigIntListDenotes st [3#64] ((mpolyOne nv).terms.map fun t => t.coeff) :=
        ⟨BigInt.Denotes.one st, trivial⟩
      have hhal1 : ([3#64] : List (BitVec 64)).length + (cs1.drop 1).length = cs1.length := by
        rw [List.length_singleton, List.length_drop, Nat.add_sub_of_le h1le']
      have hpack : (WithDom (FmpzMpolyAtCap st p (mpolyOne nv) cs1.length) dP1 ⋆
          (FlintArenaAt arena ar1 ⋆ R)) (storeMem m3 i64 (p + 16#64) 1#64) :=
        fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr1) (ePtr := ePtr1)
          (hs := [3#64]) (cTail := cs1.drop 1) (eTail := eTail')
          (mpolyOne_isCanonical nv) hu32 hnvLt rfl hhal1 hcs1Lt het' hden1
          (by intro k; rw [hD1 k, hes1Len]; rfl)
          (by have hlen1 : (mpolyOne nv).terms.length = 1 := rfl
              rw [hlen1, mpolyOne_nvars]; fperm hm4)
      refine wp_st_imm hstL ?_; fsteps_straight
      exact (hQ 1#64 ar1 cs1.length dP1 _ (Or.inr rfl) hwf1 hExt1 hCons1
        (fun h1al => by
          have ⟨_, hA, hD, hC, _⟩ := hNoRealloc (by simp [hcsLen]; exact h1al)
          exact ⟨rfl, hA, hD, by rw [hC, hcsLen]⟩)).1 rfl (fperm% hpack)
    · fsteps_straight; refine wp_ld hldNv2 ?_
      fbranch hnvPos hnvZero
      · have hnvGt0 : 0 < nv := by rw [← hnvNat]; exact hnvPos
        have hldE2 : loadVal (storeMem m1 i64 (cPtr1 + 0#64 * 8#64) 3#64) i64 (p + 8#64) =
            some ePtr1 := loadVal_cell64 (fperm% hm2)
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
          rw [hcs2Split] at h; fperm h
        rw [hFoc] at hm2'
        fsteps_straight; refine wp_ld hldE2 ?_; fsteps_straight; refine wp_ld hldNv2 ?_
        fsteps_straight; refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
        have ha0 : ePtr1 + BitVec.ofNat 64 (4 * 0) = ePtr1 := by simp
        rw [ha0] at hm2'
        refine ⟨(es1.drop 0).take nv, _,
          by rw [List.length_take_of_le (by simp [hes1Len]; exact hnvLe), hnvNat],
          fperm% hm2', ?_⟩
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
          rw [hnvNat] at hm3; fperm hm3
        rw [hRep] at hm3'
        have henc : mpolyEncodeExps (mpolyOne nv).terms = List.replicate nv 0#32 := by
          simp [mpolyOne, mpolyEncodeExps]
        have hdropLen : (es1.drop nv).length = (cs1.drop 1).length * nv := by
          rw [List.length_drop, List.length_drop, hes1Len, Nat.sub_mul, Nat.one_mul]
        fsteps_straight; refine hJ m3 ⟨es1.drop nv, hdropLen, ?_⟩
        rw [henc]; simp only [List.take_zero, List.nil_append, Nat.zero_add] at hm3'
        fperm hm3'
      · have hnvEq0 : nv = 0 := by
          have : (BitVec.ofNat 64 nv).toNat = 0 := by simpa using hnvZero
          rw [hnvNat] at this; exact this
        have hes1Nil : es1 = [] := List.eq_nil_of_length_eq_zero (by rw [hes1Len, hnvEq0]; simp)
        have henc : mpolyEncodeExps (mpolyOne nv).terms = [] := by
          simp [mpolyOne, hnvEq0, mpolyEncodeExps]
        have h := hm2; simp only [show (0#64 : BitVec 64).toNat = 0 from rfl] at h
        rw [hcs2Split, hes1Nil] at h
        fsteps_straight; refine hJ _ ⟨[], by simp [hnvEq0], ?_⟩
        rw [henc, List.nil_append]; fperm h
  · subst h0; subst hdEq; fguard; fsteps_straight
    have hslot : (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolySlotCapNv p nv alloc) dP1 ⋆ R) m1 := by
      have hm' : (WithDom (FmpzMpolyBufAt p nv n cs es) dP1 ⋆ (FlintArenaAt arena ar1 ⋆ R)) m1 :=
        fperm% hm1
      have h1 := withDom_mono_pred (P' := FmpzMpolySlotCapNv p nv alloc)
        (fun _ hb => ⟨n, cs, es, hcsLen, hb⟩) hm'
      fperm h1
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
    (fperm% hm : (FlintPolyCtxAt ctx st ar ⋆
      (WithDom (FmpzMpolySlotCapNv p nv alloc) dP ⋆ R)) m)
  have hBuf : ∃ n cs es, cs.length = alloc ∧
      (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ R) m := by
    have h0 : (WithDom (FmpzMpolySlotCapNv p nv alloc) dP ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m := fperm% hmCtx
    rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, ⟨⟨n, cs, es, hlen, hbuf⟩, hdom⟩, hr⟩
    have hm' : (WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hr⟩
    exact ⟨n, cs, es, hlen, fperm% hm'⟩
  obtain ⟨n, cs, es, hcsLen, hmBuf⟩ := hBuf
  dsimp only [Func.wp, fmpz_mpoly_set_si, fmpz_mpoly_set_si_body]
  fbranch hv0 hvNz
  · have hvInt : v.toInt = 0 := by subst hv0; rfl
    obtain ⟨cPtr, ePtr, _, hcsLt, hnvLt, hesLen, _, hD, hflat⟩ := fmpzMpolyBufAt_withDom_unpack
      (fperm% hmBuf : (WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ _) m)
    obtain ⟨hst, hm1⟩ := store_cell64 (m := m) 0#64
      (fperm% hflat : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _) m)
    have hpack : (WithDom (FmpzMpolyAtCap st p (mpolyConstSpec nv v.toInt) alloc) dP ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) (storeMem m i64 (p + 16#64) 0#64) := by
      rw [hvInt]; unfold mpolyConstSpec; simp only [↓reduceIte]
      exact fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
        (hs := []) (cTail := cs) (eTail := es)
        (mpolyZero_isCanonical nv) (fun _ h => nomatch h) hnvLt rfl (by simpa using hcsLen)
        (hcsLen ▸ hcsLt) hesLen trivial (by intro k; rw [hD k, hcsLen, hesLen, hcsLen])
        (by simp only [List.length_nil, List.nil_append, mpolyEncodeExps_nil];
            rw [← hcsLen]; fperm hm1)
    have hpackAt := mpolyCtxPtrs_to_at (fperm% hpack : (MpolyCtxPtrs ctx pool arena st ar ⋆ _) _)
    fsteps_straight; refine wp_st_imm hst ?_; fsteps_straight
    exact (hQ 1#64 st ar alloc dP _ (Or.inr rfl) hwfSt (PoolState.Extends.refl st)
      hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dP)).1 rfl (fperm% hpackAt)
  · have hvIntNz : v.toInt ≠ 0 :=
      fun h => hvNz (BitVec.eq_of_toNat_eq (mp_bv64_toInt_eq_zero h))
    have hUnp := mpolyCtxPtrs_unpack (fperm% hmBuf :
      (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
    have hldPool : loadVal m i64 ctx = some pool :=
      loadVal_cell64 (fperm% hUnp)
    fsteps_straight; refine wp_ld hldPool ?_; fsteps_straight
    refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
    refine ⟨st, cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar ⋆
      WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ R, hwfSt, fperm% hUnp, ?_⟩
    dsimp only; intro h st1 m1 hwfSt1 hExtSt1 hhRes hm1
    fbranch hh0 hhNz
    · have hm1Slot : (FlintPolyCtxAt ctx st1 ar ⋆ WithDom (FmpzMpolySlotCapNv p nv alloc) dP ⋆
          R) m1 := by
        have hCtx1 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (fperm% hm1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
           FlintArenaAt arena ar ⋆ _) m1))
        have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p nv alloc)
          (fun _ hb => ⟨n, cs, es, hcsLen, hb⟩)
          (fperm% hCtx1 : (WithDom (FmpzMpolyBufAt p nv n cs es) dP ⋆ _) m1)
        fperm hSl
      fsteps_straight
      exact (hQ 0#64 st1 ar alloc dP m1 (Or.inl rfl) hwfSt1 hExtSt1 hwfAr
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dP)).2 rfl hm1Slot
    · have hhDen := hhRes.resolve_left hhNz
      have hldAr : loadVal m1 i64 (ctx + 8#64) = some arena :=
        loadVal_cell64 (fperm% hm1)
      fsteps_straight; refine wp_ld hldAr ?_; fsteps_straight
      refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, nv, n, cs, es, dP,
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆ R,
        hwfAr, fperm% hm1, ?_⟩
      dsimp only; intro rc ar1 cs1 es1 dP1 m2 hrc hwfAr1 hExtAr1 hCons1 _
      refine ⟨fun h1 hle1 h1le _ _ hm2 => ?_, fun h0 hdEq hm2 => ?_⟩
      · subst h1
        have h1le' : 1 ≤ cs1.length := by simpa using h1le
        obtain ⟨cPtr1, ePtr1, _, hcs1Lt, hnvLt, hes1Len, _, hD1, hflat1⟩ :=
          fmpzMpolyBufAt_withDom_unpack (fperm% hm2 :
            (WithDom (FmpzMpolyBufAt p nv n cs1 es1) dP1 ⋆ _) m2)
        have hldC1 : loadVal m2 i64 p = some cPtr1 := loadVal_cell64 (fperm% hflat1)
        obtain ⟨hstC, hm3⟩ := array64_store_idx_mp (a := cPtr1) (xs := cs1) (i := 0#64) (v := h)
          h1le' (fperm% hflat1 : (array64 cPtr1 cs1 ⋆ _) m2)
        have hldNv3 : loadVal (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h) i64 (p + 32#64) =
            some (BitVec.ofNat 64 nv) := loadVal_cell64 (fperm% hm3)
        have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
        have hcs2Split : cs1.set 0 h = [h] ++ cs1.drop 1 := by
          cases cs1 with
          | nil => simp at h1le'
          | cons _ tl => simp
        fguard; fsteps_straight; refine wp_ld hldC1 ?_; fsteps_straight; refine wp_st hstC ?_
        fsteps_straight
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
          simp only [Blocks.get]; fsteps_straight
          obtain ⟨hstL, hm5⟩ := store_cell64 (m := m4) 1#64
            (fperm% hm4 : (cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ _) m4)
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
              (by rw [List.length_singleton, List.length_drop, Nat.add_sub_of_le h1le']) hcs1Lt
              (by rw [hnvConst]; exact het') hden1
              (by intro k; rw [hD1 k, hes1Len, hnvConst])
              (by rw [hlenConst, hnvConst]; fperm hm5)
          have hpackAt := mpolyCtxPtrs_to_at (fperm% hpack :
            (MpolyCtxPtrs ctx pool arena st1 ar1 ⋆ _) _)
          refine wp_st_imm hstL ?_; fsteps_straight
          exact (hQ 1#64 st1 ar1 cs1.length dP1 _ (Or.inr rfl) hwfSt1 hExtSt1
            hwfAr1 hExtAr1 hCons1).1 rfl (fperm% hpackAt)
        · fsteps_straight; refine wp_ld hldNv3 ?_
          fbranch hnvPos hnvZero
          · have hnvGt0 : 0 < nv := by rw [← hnvNat]; exact hnvPos
            have hldE3 : loadVal (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h) i64 (p + 8#64) =
                some ePtr1 := loadVal_cell64 (fperm% hm3)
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
              have hCtx := mpolyCtxPtrs_pack (fperm% h' :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
                 FlintArenaAt arena ar1 ⋆ _) (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h))
              fperm hCtx
            rw [hFoc] at hm3'
            fsteps_straight; refine wp_ld hldE3 ?_; fsteps_straight; refine wp_ld hldNv3 ?_
            fsteps_straight; refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
            have ha0 : ePtr1 + BitVec.ofNat 64 (4 * 0) = ePtr1 := by simp
            rw [ha0] at hm3'
            refine ⟨(es1.drop 0).take nv, _,
              by rw [List.length_take_of_le (by simp [hes1Len]; exact hnvLe), hnvNat],
              fperm% hm3', ?_⟩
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
              rw [hnvNat] at hm4; fperm hm4
            rw [hRep] at hm4'
            have henc : mpolyEncodeExps (mpolyConstSpec nv v.toInt).terms =
                List.replicate nv 0#32 := by
              unfold mpolyConstSpec; simp [hvIntNz, mpolyEncodeExps]
            have hdropLen : (es1.drop nv).length = (cs1.drop 1).length * nv := by
              rw [List.length_drop, List.length_drop, hes1Len, Nat.sub_mul, Nat.one_mul]
            fsteps_straight; refine hJ m4 ⟨es1.drop nv, hdropLen, ?_⟩
            rw [henc]; simp only [List.take_zero, List.nil_append, Nat.zero_add] at hm4'
            fperm hm4'
          · have hnvEq0 : nv = 0 := by
              have : (BitVec.ofNat 64 nv).toNat = 0 := by simpa using hnvZero
              rw [hnvNat] at this; exact this
            have hes1Nil : es1 = [] := List.eq_nil_of_length_eq_zero (by rw [hes1Len, hnvEq0]; simp)
            have henc : mpolyEncodeExps (mpolyConstSpec nv v.toInt).terms = [] := by
              unfold mpolyConstSpec; simp [hvIntNz, hnvEq0, mpolyEncodeExps]
            have h' := hm3; simp only [show (0#64 : BitVec 64).toNat = 0 from rfl] at h'
            rw [hcs2Split, hes1Nil] at h'
            have hCtx := mpolyCtxPtrs_pack (fperm% h' :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
               FlintArenaAt arena ar1 ⋆ _) (storeMem m2 i64 (cPtr1 + 0#64 * 8#64) h))
            fsteps_straight; refine hJ _ ⟨[], by simp [hnvEq0], ?_⟩
            rw [henc, List.nil_append]; fperm hCtx
      · subst h0; subst hdEq; fguard; fsteps_straight
        have hCtx1 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (fperm% hm2 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
           FlintArenaAt arena ar1 ⋆ _) m2))
        have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p nv alloc)
          (fun _ hb => ⟨n, cs, es, hcsLen, hb⟩)
          (fperm% hCtx1 : (WithDom (FmpzMpolyBufAt p nv n cs es) dP1 ⋆ _) m2)
        exact (hQ 0#64 st1 ar1 alloc dP1 m2 (Or.inl rfl) hwfSt1 hExtSt1 hwfAr1 hExtAr1 hCons1).2
          rfl (fperm% hSl)

/-- `fmpz_mpoly_is_zero(p) -> 1` iff `P.terms = []`. -/
theorem fmpz_mpoly_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpzMpolyIsZeroSpec xs m Q X → Func.wp Γ fmpz_mpoly_is_zero.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨st, P, R, _, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨cPtr, ePtr, hs, cTail, eTail, _, _, hlen, hlt, _,
    _, hm1⟩, hr⟩
  have h12 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hr⟩
  have hld : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    loadVal_cell64 (m := m) (fperm% h12)
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length :=
    mp_ofNat_lt64 (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_of_eq hlen.symm) (Nat.le_add_right hs.length cTail.length))
      (mp_lt64_of_56 hlt))
  dsimp only [Func.wp, fmpz_mpoly_is_zero, fmpz_mpoly_is_zero_body]
  fjoin_vars (inv := fun r m0 => m0 = m ∧ r = if P.terms = [] then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · fsteps_straight; refine wp_ld hld ?_
    fbranch hz hnz
    · have hnil : P.terms = [] := by
        have := congrArg BitVec.toNat hz; rw [hlenNat] at this
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      fsteps_straight; exact hJ 1#64 m ⟨rfl, by simp [hnil]⟩
    · have hne : P.terms ≠ [] := fun h0 => hnz (by rw [h0]; rfl)
      fsteps_straight; exact hJ 0#64 m ⟨rfl, by simp [hne]⟩

/-- `fmpz_mpoly_is_one(pool, p) -> 1` iff `P = mpolyOne P.nvars`. -/
theorem fmpz_mpoly_is_one_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hExpZero : Γ.Has "mpoly_exp_is_zero" mpolyExpIsZeroSpec) :
    ∀ xs m Q X, fmpzMpolyIsOneSpec xs m Q X → Func.wp Γ fmpz_mpoly_is_one.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, P, R, hwfSt, hm, hQ⟩
  have hm0 : (FmpzMpolyAt st p P ⋆ (BiPool.At pool st ⋆ R)) m := fperm% hm
  rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, ⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hlen,
    hlt, het, hden, hm1⟩, hr⟩
  have hflat : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆
      array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆
      BiPool.At pool st ⋆ R) m := by
    have h12 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hr⟩; fperm h12
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length :=
    mp_ofNat_lt64 (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_of_eq hlen.symm) (Nat.le_add_right hs.length cTail.length))
      (mp_lt64_of_56 hlt))
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    loadVal_cell64 (fperm% hflat)
  dsimp only [Func.wp, fmpz_mpoly_is_one, fmpz_mpoly_is_one_body]
  fsteps_straight; refine wp_ld hldLen ?_
  fbranch hne1 heq1
  · have hnotOne : P ≠ mpolyOne P.nvars := by
      intro hEq; apply hne1; rw [hEq]; rfl
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnotOne)] at hQ; fsteps_straight; exact hQ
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
        have hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars :=
          mp_ofNat_lt64 (mp_lt64_of_62 hnvLt)
        cases hs with
        | nil => simp [hts] at hlen
        | cons h0 hsRest =>
          cases hsRest with
          | cons _ _ => simp [hts] at hlen
          | nil =>
            have hc0Den : BigInt.Denotes st h0 t0.coeff := by
              rw [hts] at hden; exact hden.1
            have hldC : loadVal m i64 p = some cPtr := loadVal_cell64 (fperm% hflat)
            have hldH0 : loadVal m i64 (cPtr + 0#64 * 8#64) = some h0 :=
              array64_load_idx_mp (m := m) (a := cPtr) (xs := [h0] ++ cTail) (i := 0#64)
                (by simp) (fperm% hflat)
            fsteps_straight; refine wp_ld hldC ?_; fsteps_straight; refine wp_ld hldH0 ?_
            fsteps_straight; refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
            refine ⟨st, t0.coeff, 1, _, hwfSt, hc0Den, BigInt.Denotes.one st,
              fperm% hflat, ?_⟩
            fbranch hcmpNe hcmpEq
            · have hcNe1 : t0.coeff ≠ 1 := fun h => hcmpNe ((cmpInt64_eq_zero_iff_kit _ _).mpr h)
              have hnotOne : P ≠ mpolyOne P.nvars := by
                intro hEq; apply hcNe1
                have h := congrArg FmpzMpoly.terms hEq
                rw [hts] at h; simp [mpolyOne] at h; exact congrArg MpolyTerm.coeff h
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnotOne)] at hQ
              fsteps_straight; exact hQ
            · have hcEq1 : t0.coeff = 1 := (cmpInt64_eq_zero_iff_kit _ _).mp hcmpEq
              have hldNv : loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) :=
                loadVal_cell64 (fperm% hflat)
              fsteps_straight; refine wp_ld hldNv ?_
              have ht0Len : t0.exp.length = P.nvars :=
                (hcan.1 t0 (by rw [hts]; exact List.mem_cons_self ..)).2
              have ht0U32 : ∀ x ∈ t0.exp, x < 2 ^ 32 :=
                hu32 t0 (by rw [hts]; exact List.mem_cons_self ..)
              fbranch hnvPos hnvZero
              · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
                have hldE : loadVal m i64 (p + 8#64) = some ePtr :=
                  loadVal_cell64 (fperm% hflat)
                have hrowEq : mpolyEncodeExps P.terms ++ eTail =
                    t0.exp.map (BitVec.ofNat 32) ++ eTail := by
                  rw [hts, mpolyEncodeExps_cons, mpolyEncodeExps_nil, List.append_nil]
                have hArrSplit : array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) =
                    (array (t := i32) ePtr (t0.exp.map (BitVec.ofNat 32)) ⋆
                     array (t := i32) (ePtr + BitVec.ofNat 64 (4 * P.nvars)) eTail) := by
                  rw [hrowEq, array_append (t := i32), List.length_map, ht0Len]; rfl
                rw [hArrSplit] at hflat
                fsteps_straight; refine wp_ld hldE ?_; fsteps_straight; refine wp_ld hldNv ?_
                fsteps_straight; refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
                refine ⟨t0.exp.map (BitVec.ofNat 32), _, by rw [List.length_map, ht0Len, hnvNat],
                  fperm% hflat, ?_⟩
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
                  fguard; fsteps_straight; exact hQ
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
                  fguard; fsteps_straight; exact hQ
              · have hnvEq0 : P.nvars = 0 := by
                  have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by simpa using hnvZero
                  rw [hnvNat] at this; exact this
                have hexpNil : t0.exp = [] := List.eq_nil_of_length_eq_zero (ht0Len.trans hnvEq0)
                have hIsOne : P = mpolyOne P.nvars := by
                  cases P with
                  | mk nvP tsP =>
                    dsimp only at hts hnvEq0 hexpNil ⊢; subst hts; subst hnvEq0
                    cases t0 with | mk c0 e0 =>
                      dsimp only at hcEq1 hexpNil ⊢; subst hcEq1; subst hexpNil; rfl
                rw [ite_eq_left_iff.mpr (fun h => absurd hIsOne h)] at hQ
                fsteps_straight; exact hQ

end

end LeanQbe.T.Examples.Flint.Proofs
