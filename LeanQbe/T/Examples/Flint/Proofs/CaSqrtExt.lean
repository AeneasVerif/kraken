/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc WP Soundness Proofs for `ca_sqrt_denest_nf`, `ca_sqrt`, `ca_abs` (`CaSqrtExt.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fns 41–43 of `Flint/Src/Ca.lean`.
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
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 0. Zero-Solver Algebraic, Order & Allocation Helpers -/

private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := Int) (· * ·) := ⟨Int.mul_assoc⟩
private local instance : Std.Commutative (α := Int) (· * ·) := ⟨Int.mul_comm⟩

private theorem cse_rat_le_of_not_lt {a b : Rat} (h : ¬ b < a) : a ≤ b := Rat.not_lt.mp h
private theorem cse_rat_not_lt_of_le {a b : Rat} (h : a ≤ b) : ¬ b < a := Rat.not_lt.mpr h
private theorem cse_rat_ne_of_pos {q : Rat} (h : (0 : Rat) < q) : q ≠ 0 :=
  fun h0 => Rat.lt_irrefl (h0 ▸ h)
private theorem cse_rat_pos_of_not_lt_ne {q : Rat} (hge : ¬ q < 0) (hne : q ≠ 0) : (0 : Rat) < q :=
  Rat.lt_of_le_of_ne (cse_rat_le_of_not_lt hge) hne.symm
private theorem cse_rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) fun he =>
    cse_rat_not_lt_of_le (he ▸ h2) h1
private theorem cse_rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) fun he =>
    cse_rat_not_lt_of_le (he ▸ h1) h2
private theorem cse_rat_neg_pos_of_lt {q : Rat} (h : q < 0) : (0 : Rat) < -q := by
  have h1 := (Rat.add_lt_add_right (c := -q)).mpr h; rwa [Rat.add_neg_cancel, Rat.zero_add] at h1
private theorem cse_rat_lt_zero_of_neg_pos {q : Rat} (h : (0 : Rat) < -q) : q < 0 := by
  have h1 := (Rat.add_lt_add_right (c := q)).mpr h; rwa [Rat.zero_add, Rat.neg_add_cancel] at h1
private theorem cse_rat_neg_nonneg_of_nonpos {q : Rat} (h : q ≤ 0) : (0 : Rat) ≤ -q := by
  have h1 := (Rat.add_le_add_right (c := -q)).mpr h; rwa [Rat.add_neg_cancel, Rat.zero_add] at h1
private theorem cse_rat_div_eq_of_mul {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0)
    (hm : a * d = c * b) : a / b = c / d := by
  rw [Rat.div_def, Rat.div_def]
  have h1 : (a * b⁻¹) * (b * d) = (c * d⁻¹) * (b * d) := by
    rw [show (a * b⁻¹) * (b * d) = a * (b⁻¹ * b) * d by ac_rfl,
      show (c * d⁻¹) * (b * d) = c * (d⁻¹ * d) * b by ac_rfl,
      Rat.inv_mul_cancel _ hb, Rat.inv_mul_cancel _ hd, Rat.mul_one, Rat.mul_one, hm]
  have h2 := congrArg (· * (b * d)⁻¹) h1
  rwa [Rat.mul_assoc (a * b⁻¹), Rat.mul_assoc (c * d⁻¹),
    Rat.mul_inv_cancel _ (fun h => (Rat.mul_eq_zero.mp h).elim hb hd),
    Rat.mul_one, Rat.mul_one] at h2
private theorem cse_rat_neg_sub (a b : Rat) : -a - b = -(a + b) := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add]
private theorem cse_rat_neg_add_eq (a b : Rat) : -a + b = -(a - b) := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
private theorem cse_rat_neg_mul_neg (a b : Rat) : (-a) * (-b) = a * b := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
private theorem cse_rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem cse_rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem cse_rat_sq_nonneg (q : Rat) : (0 : Rat) ≤ q * q := by
  by_cases h : 0 ≤ q
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -q := cse_rat_neg_nonneg_of_nonpos (Rat.le_of_lt (Rat.not_le.mp h))
    rw [← cse_rat_neg_mul_neg]; exact Rat.mul_nonneg h2 h2
private theorem cse_rat_diff_sq (c a : Rat) : (c - a) * (c + a) = c * c - a * a := by
  rw [cse_rat_sub_mul, Rat.mul_add, Rat.mul_add, Rat.sub_eq_add_neg, Rat.neg_add,
    show c * c + c * a + (-(a * c) + -(a * a)) = c * c + (c * a + -(c * a)) + -(a * a) by
      rw [Rat.mul_comm a c]; ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
private theorem cse_rat_half_nonneg {x : Rat} (hx : (0 : Rat) ≤ x) : (0 : Rat) ≤ x / 2 :=
  Rat.div_def x 2 ▸ Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)))
private theorem cse_rat_add_self_half (a : Rat) : (a + a) / 2 = a := by
  have h2 : (2 : Rat) = 1 + 1 := by
    rw [show (2 : Rat) = ((1 + 1 : Nat) : Rat) from rfl, Rat.natCast_add]; rfl
  rw [Rat.div_def, show a + a = a * 2 by rw [h2, Rat.mul_add, Rat.mul_one],
    Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
private theorem cse_rat_half_add_sub (c a : Rat) : (c + a) / 2 - (c - a) / 2 = a := by
  rw [Rat.div_def, Rat.div_def, ← cse_rat_sub_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.neg_add, Rat.neg_neg, show c + a + (-c + a) = (c + -c) + (a + a) by ac_rfl,
    Rat.add_neg_cancel, Rat.zero_add, ← Rat.div_def, cse_rat_add_self_half]
private theorem cse_rat_half_mul (c a : Rat) :
    ((c + a) / 2) * ((c - a) / 2) = (c * c - a * a) / 4 := by
  have h4 : (4 : Rat) = 2 * 2 := by
    rw [show (4 : Rat) = ((2 * 2 : Nat) : Rat) from rfl, Rat.natCast_mul]; rfl
  have h24 : (2 : Rat)⁻¹ * (2 : Rat)⁻¹ = (4 : Rat)⁻¹ := by
    have h1 : (4 : Rat) * ((2 : Rat)⁻¹ * (2 : Rat)⁻¹) = 1 := by
      rw [h4, show (2 * 2 : Rat) * ((2 : Rat)⁻¹ * (2 : Rat)⁻¹) =
          (2 * (2 : Rat)⁻¹) * (2 * (2 : Rat)⁻¹) by ac_rfl,
        Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
    have h2 := congrArg ((4 : Rat)⁻¹ * ·) h1
    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel 4 (by decide), Rat.one_mul, Rat.mul_one] at h2
  rw [Rat.div_def, Rat.div_def, Rat.div_def,
    show (c + a) * (2 : Rat)⁻¹ * ((c - a) * (2 : Rat)⁻¹) =
      ((c - a) * (c + a)) * ((2 : Rat)⁻¹ * (2 : Rat)⁻¹) by ac_rfl,
    cse_rat_diff_sq, h24]
private theorem cse_rat_sub_add_cancel {a b c : Rat} (h : c * c = a * a + b * b) :
    c * c - a * a = b * b := by
  rw [h, Rat.sub_eq_add_neg, show a * a + b * b + -(a * a) = b * b + (a * a + -(a * a)) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero]
private theorem cse_creal_neg_le_neg {a b : CReal} (h : a ≤ b) : -b ≤ -a := by
  have h1 := CReal.add_le_add_left (c := -a + -b) h
  rwa [show -a + -b + a = -b + (a + -a) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero,
    show -a + -b + b = -a + (b + -b) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem cse_creal_neg_pos_to_neg {x : CReal} (h : (0 : CReal) < -x) : x < 0 :=
  ⟨by have h1 := cse_creal_neg_le_neg h.1; rwa [CReal.neg_neg, CReal.neg_zero] at h1,
    fun hx => h.2 (by rw [hx, CReal.neg_zero])⟩
private theorem cse_creal_add_eq_zero {a b : CReal} (h : a + b = 0) : b = -a := by
  have h1 := congrArg (-a + ·) h
  rwa [← CReal.add_assoc, CReal.neg_add_cancel, CReal.zero_add, CReal.add_zero] at h1
private theorem cse_evalZPolyC_quad_sq {c : Int} {z : CComplex}
    (hRoot : evalZPolyC [c, 0, 1] z = (0, 0)) :
    CComplex.cMul z z = (-CReal.ofRat (c : Rat), 0) := by
  simp only [evalZPolyC, Rat.intCast_one, Rat.intCast_zero, CReal.ofRat_one, CReal.ofRat_zero]
    at hRoot
  have h1 := congrArg Prod.fst hRoot; have h2 := congrArg Prod.snd hRoot
  dsimp only [CComplex.cAdd, CComplex.cMul] at h1 h2
  simp only [CReal.mul_zero, CReal.sub_zero, CReal.add_zero, CReal.zero_add, CReal.mul_one] at h1 h2
  exact CComplex.ext (cse_creal_add_eq_zero h1) h2
private theorem cse_ccomplex_mul_zero_im (a b : CReal) :
    CComplex.cMul (a, 0) (b, 0) = (a * b, 0) :=
  CComplex.ext (by dsimp only [CComplex.cMul]; rw [CReal.mul_zero, CReal.sub_zero])
    (by dsimp only [CComplex.cMul]; rw [CReal.mul_zero, CReal.zero_mul, CReal.add_zero])
private theorem cse_ccomplex_add_zero_im (a b : CReal) :
    CComplex.cAdd (a, 0) (b, 0) = (a + b, 0) :=
  CComplex.ext rfl (by dsimp only [CComplex.cAdd]; rw [CReal.add_zero])
private theorem cse_ccomplex_sub_zero_im (a b : CReal) :
    CComplex.cSub (a, 0) (b, 0) = (a - b, 0) :=
  CComplex.ext rfl (by dsimp only [CComplex.cSub]; rw [CReal.sub_zero])
private theorem cse_denotes_inline_one {st : PoolState} : BigInt.Denotes st 3#64 1 :=
  Or.inl ⟨by unfold isInlineInt; decide, by unfold encodeInline; decide⟩
private theorem cse_denotes_inline_neg1 {st : PoolState} :
    BigInt.Denotes st 0xFFFFFFFFFFFFFFFF#64 (-1) :=
  Or.inl ⟨by unfold isInlineInt; decide, by unfold encodeInline; decide⟩
private theorem cse_len_lt64_of_alloc58 {n m t : Nat} (h1 : m = n) (h2 : m + t < 2 ^ 58) :
    n < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt (h1 ▸ Nat.le_add_right m t) h2) (by decide)

private theorem cse_alloc_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} {a1 a2 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (har : ar.Wf) (ha1 : a1.val = L.arenaPtr) (bytes : BitVec 64) (ha2 : a2.val = bytes)
    {al : Nat} (hal : ((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8 * 8 = al)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m)
    (hK : ∀ (p : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctx st ar' cs ⋆ ((if p = 0#64 then emp else region p al) ⋆ R)) m' →
      wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc" (a1, a2, ()) k) m :=
  wp_ca_arena_alloc_opt hAlloc har ha1 bytes ha2 hal hm fun p ar' m' har' hE hm' =>
    hK p ar' m' har' hE (sep_assoc (CaCtxFullAt L ctx st ar' cs) _ R ▸ hm')

private theorem cse_jnz0 {Γ : Env} {Q : Post [i64]} {X : XPost} {p : BitVec 64}
    {cont : Expr Val Cont [i64]} {m : Mem 64}
    (h0 : p = 0#64 → Q (0#64, ()) m) (hnz : p ≠ 0#64 → wp Γ Q X cont m) :
    wp Γ Q X (.let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p, Arg.imm 0, ()) }
      fun b => .jnz (Arg.var b.1) (.ret (Arg.imm 0, ())) cont) m := by
  fbranch hp0 hpNz
  · exact h0 hp0
  · exact hnz hpNz

private theorem cse_jnz_ne_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {v c : BitVec 64}
    {cont : Expr Val Cont [i64]} {m : Mem 64}
    (hne : v ≠ c → Q (0#64, ()) m) (heq : v = c → wp Γ Q X cont m) :
    wp Γ Q X (.let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var v, Arg.imm c, ()) }
      fun b => .jnz (Arg.var b.1) (.ret (Arg.imm 0, ())) cont) m := by
  fbranch h1 h2
  · exact hne h1
  · exact heq h2

private theorem cse_alloc16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (har : ar.Wf) (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m)
    (hK : ∀ (p : BitVec 64) (ar' : ArenaState) (m' : Mem 64), ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctx st ar' cs ⋆ ((if p = 0#64 then emp else region p 16) ⋆ R)) m' →
      wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
      (Arg.var L.arenaPtr, Arg.imm 16#64, ()) k) m :=
  cse_alloc_step (al := 16) hAlloc har rfl 16#64 rfl (by decide) hm hK

public section

/-! ## 1. Shared Algebraic & Heap Helpers -/

private theorem bigInt_denotes_zero_iff_se {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro heq; subst heq; exact bigInt_denotes_one_eq_zero hd
  · intro hz; subst hz
    rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
    · rw [heq]; unfold encodeInline; decide
    · exact absurd (by unfold isInlineInt; decide) hni

private theorem cmpInt64_eq_zero_iff_se {a b : Int} : cmpInt64 a b = 0#64 ↔ a = b :=
  cmpInt64_eq_zero_iff_kit a b

private theorem bigRat_mkNorm_eq_ofRat (zn zd : Int) (hzd : zd ≠ 0) :
    BigRat.mkNorm zn zd hzd = BigRat.ofRat ((zn : Rat) / (zd : Rat)) := by
  let n' : Int := if zd < 0 then -zn else zn
  let d' : Nat := zd.natAbs
  let g : Nat := Nat.gcd n'.natAbs d'
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hzd)
  have hmul1 : n'.tdiv (g : Int) * (g : Int) = n' := Int.tdiv_mul_cancel_of_dvd
    (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)))
  have hmul2 : (d' / g) * g = d' := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hmul : (BigRat.mkNorm zn zd hzd).num * zd = zn * ((BigRat.mkNorm zn zd hzd).den : Int) := by
    change n'.tdiv (g : Int) * zd = zn * ((d' / g : Nat) : Int)
    have h1 : n'.tdiv (g : Int) * (d' : Int) = n' * ((d' / g : Nat) : Int) := by
      apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hgPos))
      rw [show n'.tdiv (g : Int) * (d' : Int) * (g : Int) =
        (n'.tdiv (g : Int) * (g : Int)) * (d' : Int) by ac_rfl, hmul1]
      rw [Int.mul_assoc, ← Int.natCast_mul, hmul2]
    by_cases hlt : zd < 0
    · have hnd : n' = -zn := by dsimp only [n']; rw [ite_eq_left hlt]
      have hdd : (d' : Int) = -zd := by
        cases zd with
        | ofNat n => exact absurd hlt (Int.not_lt.mpr (Int.natCast_nonneg n))
        | negSucc _ => rfl
      rw [hnd, hdd, Int.mul_neg, Int.neg_mul] at h1; rw [hnd]; exact Int.neg_inj.mp h1
    · have hnd : n' = zn := by dsimp only [n']; rw [ite_eq_right hlt]
      have hdd : (d' : Int) = zd := by
        cases zd with | ofNat _ => rfl | negSucc n => exact absurd (Int.negSucc_lt_zero n) hlt
      rw [hnd, hdd] at h1; rw [hnd]; exact h1
  have hq : ((BigRat.mkNorm zn zd hzd).num : Rat) / ((BigRat.mkNorm zn zd hzd).den : Rat) =
      (zn : Rat) / (zd : Rat) :=
    cse_rat_div_eq_of_mul
      (cse_rat_ne_of_pos (Rat.natCast_pos.mpr (BigRat.mkNorm zn zd hzd).den_pos))
      (fun h => hzd (Rat.intCast_inj.mp (by rwa [Rat.intCast_zero])))
      (by simpa only [Rat.intCast_mul, Rat.intCast_natCast] using
        congrArg (fun x : Int => (x : Rat)) hmul)
  let r : Rat := (BigRat.mkNorm zn zd hzd).toRat
  have hrEq : r = (zn : Rat) / (zd : Rat) := by
    rw [show r = (r.num : Rat) / (r.den : Rat) by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]]; exact hq
  exact BigRat.ext (by change r.num = (BigRat.ofRat _).num; rw [← hrEq]; rfl)
    (by change r.den = (BigRat.ofRat _).den; rw [← hrEq]; rfl)

private theorem rat_lt_zero_iff_num {q : Rat} : q < 0 ↔ q.num < 0 := by
  have hqEq : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hdPos : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr q.den_pos
  refine ⟨fun hlt => Int.lt_of_not_ge fun hge => cse_rat_not_lt_of_le ?_ hlt, fun hlt => ?_⟩
  · rw [hqEq, Rat.div_def]
    exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hge) (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
  · rw [hqEq, Rat.div_def]
    have h2 := Rat.mul_pos
      (cse_rat_neg_pos_of_lt (by rw [← Rat.intCast_zero]; exact Rat.intCast_lt_intCast.mpr hlt))
      (Rat.inv_pos.mpr hdPos)
    rw [Rat.neg_mul] at h2; exact cse_rat_lt_zero_of_neg_pos h2

private theorem rat_eq_zero_iff_num {q : Rat} : q = 0 ↔ q.num = 0 :=
  ⟨fun h => by subst h; rfl,
   fun h => Rat.ext h (by have hr := q.reduced; rw [h] at hr; simpa using hr)⟩

private theorem bigRatAtRat_to_reads {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (BigRat.AtRat st p q ⋆ R) m) :
    BigRatReads st m p q := by
  obtain ⟨m1, _, rfl, hd, h1, _⟩ := sep_iff.mp h
  exact ⟨m1, memSub_union_left hd, h1⟩

private theorem bigRatAtRat_load_num {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (BigRat.AtRat st p q ⋆ R) m) :
    ∃ qnH : BitVec 64, loadVal m i64 p = some qnH ∧ BigInt.Denotes st qnH q.num := by
  obtain ⟨m1, m2, rfl, hd, ⟨qn, qd, hc, hn, _⟩, _⟩ := sep_iff.mp h
  exact ⟨qn, loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (fperm% hc)), hn⟩

private theorem bigRat_ne_of_sep_aux {p : BitVec 64} {m1 m2 : Mem 64}
    (hd : m1.inter m2 = ∅) (h1 : p ∈ m1) (h2 : p ∈ m2) : False :=
  (eq_empty_iff_forall_not_mem.mp hd p) (by rw [inter_eq, mem_inter_iff]; exact ⟨h1, h2⟩)

private theorem mem_of_load64_se {m : Mem 64} {p v : BitVec 64} (hv : loadVal m i64 p = some v) :
    p ∈ m := by
  simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
  obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hv
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)

private theorem bigRatAtRat_ne_of_sep {st : PoolState} {p1 p2 : BitVec 64} {q1 q2 : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (BigRat.AtRat st p1 q1 ⋆ BigRat.AtRat st p2 q2 ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, ⟨qn1, _, hc1, _, _⟩, h2⟩ := sep_iff.mp
    (fperm% h : (BigRat.AtRat st p1 q1 ⋆ (BigRat.AtRat st p1 q2 ⋆ R)) m)
  obtain ⟨m2a, m2b, rfl, hd2, ⟨qn2, _, hc2, _, _⟩, _⟩ := sep_iff.mp h2
  exact bigRat_ne_of_sep_aux hd
    (mem_of_load64_se (loadVal_cell64 (fperm% hc1 : (cell64 p1 qn1 ⋆ _) m1)))
    (mem_of_load64_se (loadVal_of_memSub (memSub_union_left hd2)
      (loadVal_cell64 (fperm% hc2 : (cell64 p1 qn2 ⋆ _) m2a))))

private theorem bigRatSlot_ne_atRat {st : PoolState} {p1 p2 : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (BigRat.Slot p1 ⋆ BigRat.AtRat st p2 q ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, ⟨w0, _, hc1⟩, h2⟩ := sep_iff.mp
    (fperm% h : (BigRat.Slot p1 ⋆ (BigRat.AtRat st p1 q ⋆ R)) m)
  obtain ⟨m2a, m2b, rfl, hd2, ⟨qn2, _, hc2, _, _⟩, _⟩ := sep_iff.mp h2
  exact bigRat_ne_of_sep_aux hd
    (mem_of_load64_se (loadVal_cell64 (fperm% hc1 : (cell64 p1 w0 ⋆ _) m1)))
    (mem_of_load64_se (loadVal_of_memSub (memSub_union_left hd2)
      (loadVal_cell64 (fperm% hc2 : (cell64 p1 qn2 ⋆ _) m2a))))

private theorem caFieldArrayAt_split_se {st : PoolState} {p : BitVec 64} {fs : List CaFieldEntry}
    {i : Nat} (hi : i < fs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFieldArrayAt st p fs ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaFieldFullAt st (p + BitVec.ofNat 64 (96 * i)) (fs[i]'hi) ⋆ F) m := by
  have hsp : fs = fs.take i ++ (fs[i]'hi) :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i fs).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caFieldArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaFieldArrayAt] at h1
  exact ⟨_, by have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; fperm h0⟩

private theorem caExtArrayAt_split_se {st : PoolState} {p : BitVec 64} {es : List CaExtEntry}
    {i : Nat} (hi : i < es.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaExtArrayAt st p es ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaExtFullAt st (p + BitVec.ofNat 64 (224 * i)) (es[i]'hi) ⋆ F) m := by
  have hsp : es = es.take i ++ (es[i]'hi) :: es.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i es).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caExtArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaExtArrayAt] at h1
  exact ⟨_, by have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; fperm h0⟩

private theorem bv64_mul_96_se (n : Nat) :
    BitVec.ofNat 64 n * 96 = BitVec.ofNat 64 (96 * n) :=
  BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (96 : BitVec 64).toNat = 96 from rfl]
    rw [Nat.mod_mul_mod, Nat.mul_comm])

private theorem bv64_mul_224_se (n : Nat) :
    BitVec.ofNat 64 n * 224 = BitVec.ofNat 64 (224 * n) :=
  BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (224 : BitVec 64).toNat = 224 from rfl]
    rw [Nat.mod_mul_mod, Nat.mul_comm])

private theorem caBrBin_disj_pre {poolPtr out a b : BitVec 64} {st : PoolState}
    {qa qb : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BiPool.At poolPtr st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
           BigRat.AtRat st b qb ⋆ R) m) :
    ((if out = a then if out = b then fun m0 => qa = qb ∧ BigRat.AtRat st out qa m0
      else BigRat.AtRat st out qa
     else if out = b then BigRat.AtRat st out qb else BigRat.Slot out) ⋆ BiPool.At poolPtr st ⋆
     (fun mR => (out ≠ a → BigRatReads st mR a qa) ∧ (out ≠ b → BigRatReads st mR b qb) ∧
       (BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆ R) mR)) m := by
  have hneA : out ≠ a :=
    bigRatSlot_ne_atRat (fperm% hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ _) m)
  have hneB : out ≠ b :=
    bigRatSlot_ne_atRat (fperm% hm : (BigRat.Slot out ⋆ BigRat.AtRat st b qb ⋆ _) m)
  simp only [hneA, hneB, ↓reduceIte]
  obtain ⟨mL, mR, hu, hd, hL, hR⟩ := sep_iff.mp (fperm% hm :
    ((BigRat.Slot out ⋆ BiPool.At poolPtr st) ⋆
      (BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆ R)) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hd, hL,
    ⟨fun _ => bigRatAtRat_to_reads (R := BigRat.AtRat st b qb ⋆ R) (fperm% hR),
     fun _ => bigRatAtRat_to_reads (R := BigRat.AtRat st a qa ⋆ R) (fperm% hR), hR⟩⟩

private theorem caBrBin_same_pre {poolPtr out b : BitVec 64} {st : PoolState}
    {qa qb : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BiPool.At poolPtr st ⋆ BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ R) m) :
    ((if out = out then if out = b then fun m0 => qa = qb ∧ BigRat.AtRat st out qa m0
      else BigRat.AtRat st out qa
     else if out = b then BigRat.AtRat st out qb else BigRat.Slot out) ⋆ BiPool.At poolPtr st ⋆
     (fun mR => (out ≠ out → BigRatReads st mR out qa) ∧ (out ≠ b → BigRatReads st mR b qb) ∧
       (BigRat.AtRat st b qb ⋆ R) mR)) m := by
  have hneB : out ≠ b :=
    bigRatAtRat_ne_of_sep
      (fperm% hm : (BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ _) m)
  simp only [hneB, ↓reduceIte]
  obtain ⟨mL, mR, hu, hd, hL, hR⟩ := sep_iff.mp (fperm% hm :
    ((BigRat.AtRat st out qa ⋆ BiPool.At poolPtr st) ⋆ (BigRat.AtRat st b qb ⋆ R)) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hd, hL,
    ⟨fun h => absurd rfl h, fun _ => bigRatAtRat_to_reads (R := R) hR, hR⟩⟩

private theorem caBrBin_sq_pre {poolPtr out a : BitVec 64} {st : PoolState}
    {qa : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BiPool.At poolPtr st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R) m) :
    ((if out = a then if out = a then fun m0 => qa = qa ∧ BigRat.AtRat st out qa m0
      else BigRat.AtRat st out qa
     else if out = a then BigRat.AtRat st out qa else BigRat.Slot out) ⋆ BiPool.At poolPtr st ⋆
     (fun mR => (out ≠ a → BigRatReads st mR a qa) ∧ (out ≠ a → BigRatReads st mR a qa) ∧
       (BigRat.AtRat st a qa ⋆ R) mR)) m := by
  have hneA : out ≠ a :=
    bigRatSlot_ne_atRat (fperm% hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ _) m)
  simp only [hneA, ↓reduceIte]
  obtain ⟨mL, mR, hu, hd, hL, hR⟩ := sep_iff.mp (fperm% hm :
    ((BigRat.Slot out ⋆ BiPool.At poolPtr st) ⋆ (BigRat.AtRat st a qa ⋆ R)) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hd, hL,
    ⟨fun _ => bigRatAtRat_to_reads (R := R) hR,
     fun _ => bigRatAtRat_to_reads (R := R) hR, hR⟩⟩

private theorem caArbNeg_contains_se {v : ArbVal} {x : CReal} (h : v.contains x) :
    (caArbNeg v).contains (-x) := by
  cases v with
  | indet => trivial
  | ball b =>
    obtain ⟨hlo, hhi⟩ := h
    refine ⟨?_, ?_⟩
    · rw [cse_rat_neg_sub, CReal.ofRat_neg]; exact cse_creal_neg_le_neg hhi
    · rw [cse_rat_neg_add_eq, CReal.ofRat_neg]; exact cse_creal_neg_le_neg hlo

private theorem caExtArrayAt_split_enc {st : PoolState} {p : BitVec 64} {es : List CaExtEntry}
    {i : Nat} {e : CaExtEntry} {P : FmpzPoly} {zVal : CComplex}
    (hGet : es[i]? = some e) (hKind : e.kind = .qqbar P zVal) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaExtArrayAt st p es ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (AcbAt st (p + BitVec.ofNat 64 (224 * i) + 136#64) e.enc ⋆ F st ⋆ R) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      (∀ s' R' m0,
        (AcbAt s' (p + BitVec.ofNat 64 (224 * i) + 136#64) e.enc ⋆ F s' ⋆ R') m0 →
        (CaExtArrayAt s' p es ⋆ R') m0) := by
  have hi : i < es.length := (List.getElem?_eq_some_iff.mp hGet).1
  have heEq : es[i]'hi = e := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hGet)
  have hsp : es = es.take i ++ e :: es.drop (i + 1) := by
    rw [← heEq, ← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i es).symm
  have htk : (es.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  obtain ⟨m1, m2, hu12, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caExtArrayAt_append, htk] at h1; simp only [CaExtArrayAt] at h1
  obtain ⟨mPre, mSuf, huPS, hdPS, hPre, hSuf⟩ := sep_iff.mp h1
  obtain ⟨mE, mDrop, huED, hdED, ⟨hash, auxFlag, hE⟩, hDrop⟩ := sep_iff.mp hSuf
  rw [hKind] at hE; dsimp only [caExtTag] at hE
  let ePtr := p + BitVec.ofNat 64 (224 * i)
  let argW : BitVec 64 := e.argIdx.elim 0xFFFFFFFFFFFFFFFF#64 (BitVec.ofNat 64)
  have hE' : (cell64 ePtr 0#64 ⋆ cell64 (ePtr + 8#64) (BitVec.ofNat 64 e.prec) ⋆
      cell64 (ePtr + 16#64) argW ⋆ cell64 (ePtr + 24#64) hash ⋆
      (FmpzPolyAt st (ePtr + 32#64) P ⋆ AcbAt st (ePtr + 56#64) e.qEnc) ⋆
      AcbAt st (ePtr + 136#64) e.enc ⋆ cell64 (ePtr + 216#64) auxFlag) mE := by
    dsimp only [ePtr, argW]; cases hAI : e.argIdx <;> simpa only [hAI, Option.elim] using hE
  let F : PoolState → Mem 64 → Prop := fun s =>
    CaExtArrayAt s p (es.take i) ⋆ CaExtArrayAt s (ePtr + 224#64) (es.drop (i + 1)) ⋆
    cell64 ePtr 0#64 ⋆ cell64 (ePtr + 8#64) (BitVec.ofNat 64 e.prec) ⋆
    cell64 (ePtr + 16#64) argW ⋆ cell64 (ePtr + 24#64) hash ⋆
    FmpzPolyAt s (ePtr + 32#64) P ⋆ AcbAt s (ePtr + 56#64) e.qEnc ⋆
    cell64 (ePtr + 216#64) auxFlag
  refine ⟨F, ?_, ?_, ?_⟩
  · have hAll := sep_iff.mpr ⟨m1, m2, hu12, hd,
      sep_iff.mpr ⟨mPre, mSuf, huPS, hdPS, hPre,
        sep_iff.mpr ⟨mE, mDrop, huED, hdED, hE', hDrop⟩⟩, h2⟩
    dsimp only [F, ePtr] at hAll ⊢; fperm hAll
  · intro s1 s2 m0 hExt hF; dsimp only [F] at hF ⊢
    fsep_apply! [CaExtArrayAt.mono hExt, FmpzPolyAt.mono hExt, AcbAt.mono hExt] at hF
    fperm hF
  · intro s' R' m0 hm0; dsimp only [F, ePtr] at hm0
    obtain ⟨mA, mB, hu, hd0, hA, hB⟩ := sep_iff.mp (fperm% hm0 :
      ((CaExtArrayAt s' p (es.take i) ⋆
        ((cell64 (p + BitVec.ofNat 64 (224 * i)) 0#64 ⋆
          cell64 (p + BitVec.ofNat 64 (224 * i) + 8#64) (BitVec.ofNat 64 e.prec) ⋆
          cell64 (p + BitVec.ofNat 64 (224 * i) + 16#64) argW ⋆
          cell64 (p + BitVec.ofNat 64 (224 * i) + 24#64) hash ⋆
          (FmpzPolyAt s' (p + BitVec.ofNat 64 (224 * i) + 32#64) P ⋆
           AcbAt s' (p + BitVec.ofNat 64 (224 * i) + 56#64) e.qEnc) ⋆
          AcbAt s' (p + BitVec.ofNat 64 (224 * i) + 136#64) e.enc ⋆
          cell64 (p + BitVec.ofNat 64 (224 * i) + 216#64) auxFlag) ⋆
         CaExtArrayAt s' (p + BitVec.ofNat 64 (224 * i) + 224#64) (es.drop (i + 1)))) ⋆ R') m0)
    obtain ⟨m1', m2', rfl, hd1', h1', h2'⟩ := sep_iff.mp hA
    obtain ⟨mE', mD', rfl, hd2', hE'', hD'⟩ := sep_iff.mp h2'
    have hPack : CaExtArrayAt s' p es (m1'.union (mE'.union mD')) := by
      rw [hsp, caExtArrayAt_append, htk]; simp only [CaExtArrayAt]
      refine sep_iff.mpr ⟨m1', mE'.union mD', rfl, hd1', h1',
        sep_iff.mpr ⟨mE', mD', rfl, hd2', ⟨hash, auxFlag, ?_⟩, hD'⟩⟩
      rw [hKind]; dsimp only [caExtTag]; dsimp only [argW] at hE''
      cases hAI : e.argIdx <;> simpa only [hAI, Option.elim] using hE''
    exact sep_iff.mpr ⟨m1'.union (mE'.union mD'), mB, hu, hd0, hPack, hB⟩

private theorem caCtxFullAt_split_pool_extEnc {L : CaCtxLayout} {ctx : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {ei : Nat} {e : CaExtEntry}
    {P : FmpzPoly} {zVal : CComplex} {R : Mem 64 → Prop} {m : Mem 64}
    (hGetE : cs.exts[ei]? = some e) (hKind : e.kind = .qqbar P zVal)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (BiPool.At L.poolPtr st ⋆
        AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * ei) + 136#64) e.enc ⋆ F st ⋆ R) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      (∀ s' R' m0,
        (BiPool.At L.poolPtr s' ⋆
          AcbAt s' (L.extsPtr + BitVec.ofNat 64 (224 * ei) + 136#64) e.enc ⋆ F s' ⋆ R') m0 →
        (CaCtxFullAt L ctx s' ar cs ⋆ R') m0) := by
  obtain ⟨hwf, hUnp⟩ := caCtxFullAt_unpack hm
  obtain ⟨hq1, hq2, hq3, hQ⟩ := caQqbarCtxPtrs_unpack (fperm% hUnp :
    (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆ _)
      m)
  obtain ⟨Fe, hSpE, hMoE, hReE⟩ := caExtArrayAt_split_enc hGetE hKind
    (fperm% hQ : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  let StaticQ := cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
    FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap
  let StaticC := cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
    cell64 (ctx + 16#64) L.qctxPtr ⋆ cell64 (ctx + 24#64) L.extsPtr ⋆
    cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctx + 48#64) L.fieldsPtr ⋆
    cell64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctx + 72#64) L.argsPtr ⋆
    cell64 (ctx + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆ cell64 (ctx + 96#64) cs.precLim ⋆
    cell64 (ctx + 104#64) cs.vietaLim ⋆ cell64 (ctx + 112#64) cs.trigForm ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  let F : PoolState → Mem 64 → Prop := fun s =>
    Fe s ⋆ CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆ StaticQ ⋆ StaticC
  refine ⟨F, by dsimp only [F, StaticQ, StaticC]; fperm hSpE, ?_, ?_⟩
  · intro s1 s2 m0 hExt hF
    dsimp only [F] at hF ⊢
    fsep_apply [hMoE s1 s2 _ hExt, CaFieldArrayAt.mono hExt, CaArgArrayAt.mono hExt] at hF
    fperm hF
  · intro s' R' m0 hm0
    dsimp only [F] at hm0
    have h1 := hReE s' _ m0 (fperm% hm0)
    have h2 : (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr
        L.scrCap s' ar ⋆ (CaExtArrayAt s' L.extsPtr cs.exts ⋆
        CaFieldArrayAt s' L.fieldsPtr cs.fields ⋆
        CaArgArrayAt s' L.argsPtr cs.args cs.argSnap ⋆ StaticC ⋆ R')) m0 :=
      caQqbarCtxPtrs_pack hq1 hq2 hq3 (by dsimp only [StaticQ] at h1; fperm h1)
    exact caCtxFullAt_pack hwf (by dsimp only [StaticC] at h2; fperm h2)

private theorem caSqrtDenest_root_gauss {zVal : CComplex}
    (hRoot : evalZPolyC [1, 0, 1] zVal = (0, 0)) : zVal = (0, 1) ∨ zVal = (0, -1) := by
  have hsq : CComplex.cMul zVal zVal = (-1, 0) := by
    have h := cse_evalZPolyC_quad_sq hRoot
    rwa [Rat.intCast_one, CReal.ofRat_one] at h
  have hsqM1 : caComplexSqrt (-1, 0) = (0, 1) := by
    have hlt : (-1 : CReal) < 0 := by
      simpa only [CReal.ofRat_neg, CReal.ofRat_one, CReal.ofRat_zero] using
        (cReal_ofRat_lt_iff (-1) 0).mpr (by decide)
    have h01 : (0 : CReal) ≤ 1 := by
      simpa only [CReal.ofRat_zero, CReal.ofRat_one] using (CReal.ofRat_le_iff 0 1).mpr (by decide)
    rw [caComplexSqrt_real_neg hlt]
    congr 1; rw [CReal.neg_neg]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg _) h01 (by rw [cSqrt_mul_self h01, CReal.mul_one])
  rcases sq_eq_iff_pm_caComplexSqrt.mp hsq with h | h
  · left; rwa [hsqM1] at h
  · right; rw [h, hsqM1]; exact CComplex.ext CReal.neg_zero rfl

private theorem caSqrtDenest_root_quad {d : Int} {zVal : CComplex} (hd : 0 ≤ d)
    (hRoot : evalZPolyC [-d, 0, 1] zVal = (0, 0)) :
    zVal = (cSqrt (CReal.ofRat (d : Rat)), 0) ∨ zVal = (-cSqrt (CReal.ofRat (d : Rat)), 0) := by
  have hsq : CComplex.cMul zVal zVal = (CReal.ofRat (d : Rat), 0) := by
    have h := cse_evalZPolyC_quad_sq hRoot
    rwa [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_neg] at h
  have hdNN : (0 : CReal) ≤ CReal.ofRat (d : Rat) :=
    (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr hd)
  rcases sq_eq_iff_pm_caComplexSqrt.mp hsq with h | h
  · left; rwa [caComplexSqrt_real_nonneg hdNN] at h
  · right; rw [h, caComplexSqrt_real_nonneg hdNN]
    exact CComplex.ext rfl CReal.neg_zero

private theorem caSqrtDenest_norm_nonneg {qa qb qc : Rat} (hqcNN : 0 ≤ qc)
    (hNorm : qc * qc = qa * qa + qb * qb) :
    (0 : CReal) ≤ CReal.ofRat ((qc + qa) / 2) ∧ (0 : CReal) ≤ CReal.ofRat ((qc - qa) / 2) := by
  have hqbSqNN : 0 ≤ qb * qb := cse_rat_sq_nonneg qb
  have h1 : (qc - qa) * (qc + qa) = qb * qb := by
    rw [cse_rat_diff_sq, cse_rat_sub_add_cancel hNorm]
  refine ⟨(CReal.ofRat_le_iff 0 _).mpr (cse_rat_half_nonneg (cse_rat_le_of_not_lt fun hlt => ?_)),
    (CReal.ofRat_le_iff 0 _).mpr (cse_rat_half_nonneg (cse_rat_le_of_not_lt fun hlt => ?_))⟩
  · have hqa : qa < -qc := by
      have h := (Rat.add_lt_add_left (c := -qc)).mpr hlt
      rwa [Rat.add_zero, show -qc + (qc + qa) = qa + (qc + -qc) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero] at h
    have h6 : (0 : Rat) < -qc + -qa := by
      have h := (Rat.add_lt_add_right (c := -qa)).mpr hqa; rwa [Rat.add_neg_cancel] at h
    have h7 : -qc ≤ qc := by
      have h := (Rat.add_le_add_right (c := -qc)).mpr (Rat.add_nonneg hqcNN hqcNN)
      rwa [Rat.zero_add, show qc + qc + -qc = qc + (qc + -qc) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero] at h
    have hma : (0 : Rat) < qc - qa := by
      rw [Rat.sub_eq_add_neg]
      exact cse_rat_lt_of_lt_of_le h6 ((Rat.add_le_add_right (c := -qa)).mpr h7)
    have hpos := Rat.mul_pos hma (cse_rat_neg_pos_of_lt hlt)
    rw [Rat.mul_neg, h1] at hpos
    exact cse_rat_not_lt_of_le hqbSqNN (cse_rat_lt_zero_of_neg_pos hpos)
  · have hqa : qc < qa := by
      have h := (Rat.add_lt_add_right (c := qa)).mpr hlt
      rwa [Rat.zero_add, Rat.sub_eq_add_neg, show qc + -qa + qa = qc + (-qa + qa) by ac_rfl,
        Rat.neg_add_cancel, Rat.add_zero] at h
    have hpa : 0 < qc + qa := cse_rat_lt_of_le_of_lt (Rat.add_nonneg hqcNN hqcNN)
      ((Rat.add_lt_add_left (c := qc)).mpr hqa)
    have hpos := Rat.mul_pos (cse_rat_neg_pos_of_lt hlt) hpa
    rw [Rat.neg_mul, h1] at hpos
    exact cse_rat_not_lt_of_le hqbSqNN (cse_rat_lt_zero_of_neg_pos hpos)

private theorem caSqrtDenest_effNeg_iff {qb : Rat} {genNeg bNeg : BitVec 64}
    (hqb0 : qb ≠ 0) (hGen : genNeg = 0#64 ∨ genNeg = 1#64)
    (hBNeg : (bNeg = 1#64 ∧ qb < 0) ∨ (bNeg = 0#64 ∧ ¬ qb < 0)) :
    (bNeg ^^^ genNeg ≠ 0#64) ↔ (if genNeg = 1#64 then -qb else qb) < 0 := by
  rcases hGen with rfl | rfl <;> rcases hBNeg with ⟨rfl, hlt⟩ | ⟨rfl, hge⟩
  · exact ⟨fun _ => by simpa [show (0#64 : BitVec 64) ≠ 1#64 by decide] using hlt,
      fun _ => by decide⟩
  · exact ⟨fun h => absurd rfl h, fun h => by
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at h; exact absurd h hge⟩
  · exact ⟨fun h => absurd rfl h, fun h => by
      simp only [↓reduceIte] at h
      exact False.elim (cse_rat_not_lt_of_le (Rat.le_of_lt (cse_rat_neg_pos_of_lt hlt)) h)⟩
  · exact ⟨fun _ => by
      simp only [↓reduceIte]
      have hpos : (0 : Rat) < qb := cse_rat_pos_of_not_lt_ne hge hqb0
      exact cse_rat_lt_zero_of_neg_pos (by rwa [Rat.neg_neg]),
      fun _ => by decide⟩

private theorem caSqrtDenest_gauss_cand_sq {qa qb qc : Rat} {genNeg bNeg : BitVec 64}
    (hqcNN : 0 ≤ qc) (hNorm : qc * qc = qa * qa + qb * qb)
    (hGen : genNeg = 0#64 ∨ genNeg = 1#64)
    (hBNeg : (bNeg = 1#64 ∧ qb < 0) ∨ (bNeg = 0#64 ∧ ¬ qb < 0)) :
    let u : CComplex := (cSqrt (CReal.ofRat ((qc + qa) / 2)), 0)
    let vi : CComplex := (0, cSqrt (CReal.ofRat ((qc - qa) / 2)))
    let w : CComplex := if bNeg ^^^ genNeg ≠ 0#64 then CComplex.cSub u vi else CComplex.cAdd u vi
    let qbEff : Rat := if genNeg = 1#64 then -qb else qb
    CComplex.cMul w w = (CReal.ofRat qa, CReal.ofRat qbEff) := by
  intro u vi w qbEff
  have hNormEff : qc * qc = qa * qa + qbEff * qbEff := by
    dsimp only [qbEff]
    rcases hGen with rfl | rfl
    · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hNorm
    · simp only [↓reduceIte, cse_rat_neg_mul_neg]; exact hNorm
  by_cases hqb0 : qb = 0
  · subst hqb0
    have hEff0 : qbEff = 0 := by
      dsimp only [qbEff]; split
      · exact Rat.neg_zero
      · rfl
    obtain ⟨hPNN, hMNN⟩ := caSqrtDenest_norm_nonneg hqcNN hNorm
    have hu2 := cSqrt_mul_self hPNN; have hv2 := cSqrt_mul_self hMNN
    have huv0 : cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2)) = 0 := by
      have hmul0 : ((qc + qa) / 2) * ((qc - qa) / 2) = 0 := by
        rw [cse_rat_half_mul, cse_rat_sub_add_cancel hNorm, Rat.mul_zero, Rat.div_def, Rat.zero_mul]
      have hsq : (cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2))) *
          (cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2))) = 0 := by
        rw [show (cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2))) *
              (cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2))) =
              (cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc + qa) / 2))) *
              (cSqrt (CReal.ofRat ((qc - qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2))) by ac_rfl,
          hu2, hv2, ← CReal.ofRat_mul, hmul0, CReal.ofRat_zero]
      exact (CReal.mul_eq_zero_iff.mp hsq).elim id id
    rw [hEff0, CReal.ofRat_zero]; dsimp only [w, u, vi]
    have hdiff : CReal.ofRat ((qc + qa) / 2) - CReal.ofRat ((qc - qa) / 2) = CReal.ofRat qa := by
      rw [← CReal.ofRat_sub, cse_rat_half_add_sub]
    split
    · exact CComplex.ext
        (by dsimp only [CComplex.cMul, CComplex.cSub]
            rw [CReal.sub_zero, CReal.zero_sub, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg,
              hu2, hv2, hdiff])
        (by dsimp only [CComplex.cMul, CComplex.cSub]
            rw [CReal.sub_zero, CReal.zero_sub, CReal.mul_neg, CReal.neg_mul, huv0,
              CReal.mul_comm (cSqrt (CReal.ofRat ((qc - qa) / 2))), huv0, CReal.neg_zero,
              CReal.add_zero])
    · exact CComplex.ext
        (by dsimp only [CComplex.cMul, CComplex.cAdd]
            rw [CReal.add_zero, CReal.zero_add, hu2, hv2, hdiff])
        (by dsimp only [CComplex.cMul, CComplex.cAdd]
            rw [CReal.add_zero, CReal.zero_add, huv0,
              CReal.mul_comm (cSqrt (CReal.ofRat ((qc - qa) / 2))), huv0, CReal.add_zero])
  · have hEffEq := caSqrtDenest_effNeg_iff hqb0 hGen hBNeg
    have hg := caSqrt_denest_gauss_sq (a := qa) (b := qbEff) (c := qc) hqcNN hNormEff
    have hwEq : w = caComplexSqrt (CReal.ofRat qa, CReal.ofRat qbEff) := by
      rw [← hg]; dsimp only [w, u, vi]
      by_cases hlt : qbEff < 0
      · have hne : bNeg ^^^ genNeg ≠ 0#64 := hEffEq.mpr hlt
        rw [ite_eq_left hne, ite_eq_left hlt]
        exact CComplex.ext (by dsimp only [CComplex.cSub]; exact CReal.sub_zero _)
          (by dsimp only [CComplex.cSub]; exact CReal.zero_sub _)
      · have heq : ¬ bNeg ^^^ genNeg ≠ 0#64 := fun h => hlt (hEffEq.mp h)
        rw [ite_eq_right heq, ite_eq_right hlt]
        exact CComplex.ext (by dsimp only [CComplex.cAdd]; exact CReal.add_zero _)
          (by dsimp only [CComplex.cAdd]; exact CReal.zero_add _)
    rw [hwEq]; exact sq_eq_iff_pm_caComplexSqrt.mpr (Or.inl rfl)

private theorem caSqrtDenest_quad_cand_sq {qa qb qc : Rat} {d : Int} {genNeg bNeg : BitVec 64}
    (hd : 0 < d) (ha : 0 < qa) (hc : 0 ≤ qc) (hamc : 0 ≤ (qa - qc) / 2)
    (hNorm : qc * qc = qa * qa - (d : Rat) * (qb * qb))
    (hGen : genNeg = 0#64 ∨ genNeg = 1#64)
    (hBNeg : (bNeg = 1#64 ∧ qb < 0) ∨ (bNeg = 0#64 ∧ ¬ qb < 0)) :
    let u : CComplex := (cSqrt (CReal.ofRat ((qa + qc) / 2)), 0)
    let v : CComplex := (cSqrt (CReal.ofRat ((qa - qc) / 2)), 0)
    let w : CComplex := if bNeg ^^^ genNeg ≠ 0#64 then CComplex.cSub u v else CComplex.cAdd u v
    let qbEff : Rat := if genNeg = 1#64 then -qb else qb
    CComplex.cMul w w = (CReal.ofRat qa + CReal.ofRat qbEff * cSqrt (CReal.ofRat (d : Rat)), 0) :=
      by
  intro u v w qbEff
  have hNormEff : qc * qc = qa * qa - (d : Rat) * (qbEff * qbEff) := by
    dsimp only [qbEff]
    rcases hGen with rfl | rfl
    · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hNorm
    · simp only [↓reduceIte, cse_rat_neg_mul_neg]; exact hNorm
  by_cases hqb0 : qb = 0
  · subst hqb0
    have hEff0 : qbEff = 0 := by
      dsimp only [qbEff]; split
      · exact Rat.neg_zero
      · rfl
    have hcEq : qc = qa := by
      have hsq : qc * qc = qa * qa := by
        rwa [Rat.mul_zero, Rat.mul_zero, cse_rat_sub_zero] at hNorm
      have hdiff0 : (qc - qa) * (qc + qa) = 0 := by
        rw [cse_rat_diff_sq, hsq, Rat.sub_self]
      have hpos : (0 : Rat) < qc + qa := cse_rat_lt_of_le_of_lt hc
        (by have h := (Rat.add_lt_add_left (c := qc)).mpr ha; rwa [Rat.add_zero] at h)
      have hne : qc + qa ≠ 0 := cse_rat_ne_of_pos hpos
      have hsub0 : qc - qa = 0 := (Rat.mul_eq_zero.mp hdiff0).resolve_right hne
      have h := congrArg (· + qa) hsub0
      rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h
    have hv0 : cSqrt (CReal.ofRat ((qa - qc) / 2)) = 0 := by
      rw [hcEq, Rat.sub_self, Rat.div_def, Rat.zero_mul, CReal.ofRat_zero]
      exact CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.le_refl 0)
        (by rw [cSqrt_mul_self (CReal.le_refl 0), CReal.zero_mul])
    have hu2 : cSqrt (CReal.ofRat ((qa + qc) / 2)) * cSqrt (CReal.ofRat ((qa + qc) / 2)) =
        CReal.ofRat qa := by
      rw [hcEq, cse_rat_add_self_half]
      exact cSqrt_mul_self ((CReal.ofRat_le_iff 0 qa).mpr (Rat.le_of_lt ha))
    rw [hEff0, CReal.ofRat_zero, CReal.zero_mul, CReal.add_zero]
    dsimp only [w, u, v]; rw [hv0]
    split
    · rw [cse_ccomplex_sub_zero_im, CReal.sub_zero, cse_ccomplex_mul_zero_im, hu2]
    · rw [cse_ccomplex_add_zero_im, CReal.add_zero, cse_ccomplex_mul_zero_im, hu2]
  · have hEffEq := caSqrtDenest_effNeg_iff hqb0 hGen hBNeg
    have hdPosQ : (0 : Rat) < (d : Rat) := by
      rw [← Rat.intCast_zero]; exact Rat.intCast_lt_intCast.mpr hd
    have hq := caSqrt_denest_quad_sq hdPosQ ha hc hamc hNormEff
    dsimp only at hq; dsimp only [w, u, v]
    by_cases hlt : qbEff < 0
    · have hne : bNeg ^^^ genNeg ≠ 0#64 := hEffEq.mpr hlt
      rw [ite_eq_left hne]
      rw [ite_eq_left hlt] at hq
      rw [cse_ccomplex_sub_zero_im, cse_ccomplex_mul_zero_im, hq]
    · have heq : ¬ bNeg ^^^ genNeg ≠ 0#64 := fun h => hlt (hEffEq.mp h)
      rw [ite_eq_right heq]
      rw [ite_eq_right hlt] at hq
      rw [cse_ccomplex_add_zero_im, cse_ccomplex_mul_zero_im, hq]

/-! ## 2. `ca_sqrt_denest_nf_wp` (Fn 41) -/

private noncomputable def caSqrtDenestGenSignExpr (isImag : Bool)
    (poolPtr ePtr negP : BitVec 64) (Jgen : Cont [i64]) : Expr Val Cont [i64] :=
  (.let_ { code := .add i64, args := (Arg.var ePtr, Arg.imm (if isImag then 176 else 136), ()) }
     fun p1 =>
   .call (as := [i64, i64]) (bs := [i64]) "arb_is_positive"
     (Arg.var poolPtr, Arg.var p1.1, ()) fun r1 =>
   .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
   .jnz (Arg.var b1.1) (.jump Jgen (Arg.imm 0, ()))
     (.let_ { code := .add i64, args := (Arg.var ePtr, Arg.imm 136, ()) } fun p2 =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "acb_neg"
        (Arg.var poolPtr, Arg.var negP, Arg.var p2.1, ()) fun r2 =>
      .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
      .jnz (Arg.var b2.1)
        (if isImag then
          .let_ { code := .add i64, args := (Arg.var negP, Arg.imm 40, ()) } fun p3 =>
          .call (as := [i64, i64]) (bs := [i64]) "arb_is_positive"
            (Arg.var poolPtr, Arg.var p3.1, ()) fun r3 =>
          .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
          .jnz (Arg.var b3.1) (.jump Jgen (Arg.imm 1, ())) (.ret (Arg.imm 0, ()))
        else
          .call (as := [i64, i64]) (bs := [i64]) "arb_is_positive"
            (Arg.var poolPtr, Arg.var negP, ()) fun r3 =>
          .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
          .jnz (Arg.var b3.1) (.jump Jgen (Arg.imm 1, ())) (.ret (Arg.imm 0, ())))
        (.ret (Arg.imm 0, ()))))

private noncomputable abbrev jnzZero (v : Val i64) (cont : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var v, Arg.imm 0, ()) } fun b =>
  .jnz (Arg.var b.1) (.ret (Arg.imm 0, ())) cont

private noncomputable def caSqrtDenestCombineExpr
    (poolPtr ctx resPtr xPtr candP uP vP bP genNeg : BitVec 64) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _Jb =>
    Blocks.cons (fun bNeg =>
      .let_ { code := .xor i64, args := (Arg.var bNeg.1, Arg.var genNeg, ()) } fun effN =>
      .group (sig := [[]]) (fun _Jc =>
        Blocks.cons (fun _ =>
          .call (as := [i64, i64, i64]) (bs := [i64]) "ca_certify_sqrt_sign"
            (Arg.var ctx, Arg.var candP, Arg.var xPtr, ()) fun rC => jnzZero rC.1 <|
          .call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
            (Arg.var ctx, Arg.var resPtr, Arg.var candP, ()) fun rCp => .ret (Arg.var rCp.1, ()))
          Blocks.nil)
       fun Jcert =>
       .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var effN.1, Arg.imm 0, ()) } fun bEff =>
       .jnz (Arg.var bEff.1)
         (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_sub"
            (Arg.var ctx, Arg.var candP, Arg.var uP, Arg.var vP, ()) fun rS =>
          jnzZero rS.1 (.jump Jcert.1 ()))
         (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add"
            (Arg.var ctx, Arg.var candP, Arg.var uP, Arg.var vP, ()) fun rA =>
          jnzZero rA.1 (.jump Jcert.1 ()))) Blocks.nil)
   fun Jbneg =>
   .load i64 (Arg.var bP) fun bNum =>
   .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
     (Arg.var poolPtr, Arg.var bNum, ()) fun rNeg =>
   .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var rNeg.1, Arg.imm 0, ()) } fun bNeg =>
   .jnz (Arg.var bNeg.1) (.jump Jbneg.1 (Arg.imm 1, ())) (.jump Jbneg.1 (Arg.imm 0, ()))

private noncomputable def caSqrtDenestHalfExpr
    (poolPtr xP yP hpP hmP twoP : BitVec 64) (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
    (Arg.var poolPtr, Arg.var hpP, Arg.var xP, Arg.var yP, ()) fun p1 => jnzZero p1.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
    (Arg.var poolPtr, Arg.var hpP, Arg.var hpP, Arg.var twoP, ()) fun p2 => jnzZero p2.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
    (Arg.var poolPtr, Arg.var hmP, Arg.var xP, Arg.var yP, ()) fun p3 => jnzZero p3.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
    (Arg.var poolPtr, Arg.var hmP, Arg.var hmP, Arg.var twoP, ()) fun p4 => jnzZero p4.1 cont

private noncomputable def caSqrtDenestAllocNegCandExpr (arenaPtr : BitVec 64)
    (K : Val i64 → Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
    (Arg.var arenaPtr, Arg.imm 80, ()) fun negP =>
  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
    (Arg.var arenaPtr, Arg.imm 144, ()) fun candP =>
  jnzZero negP.1 <| jnzZero candP.1 <| K negP.1 candP.1

private noncomputable def caSqrtDenestCase1Expr
    (poolPtr arenaPtr ctx resPtr xPtr ePtr aP bP cP hpP hmP twoP : BitVec 64) :
    Expr Val Cont [i64] :=
  caSqrtDenestAllocNegCandExpr arenaPtr fun negP candP =>
  .group (sig := [[i64]]) (fun _Jg =>
    Blocks.cons (fun gNeg =>
      caSqrtDenestHalfExpr poolPtr cP aP hpP hmP twoP <|
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var arenaPtr, Arg.imm 144, ()) fun uP =>
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var arenaPtr, Arg.imm 144, ()) fun vP =>
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var arenaPtr, Arg.imm 144, ()) fun icP =>
      jnzZero uP.1 <| jnzZero vP.1 <| jnzZero icP.1 <|
      .call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
        (Arg.var ctx, Arg.var uP.1, Arg.var hpP, ()) fun rU => jnzZero rU.1 <|
      .call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
        (Arg.var ctx, Arg.var vP.1, Arg.var hmP, ()) fun rV => jnzZero rV.1 <|
      .call (as := [i64, i64]) (bs := [i64]) "ca_i"
        (Arg.var ctx, Arg.var icP.1, ()) fun rI => jnzZero rI.1 <|
      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
        (Arg.var ctx, Arg.var vP.1, Arg.var vP.1, Arg.var icP.1, ()) fun rM => jnzZero rM.1 <|
      caSqrtDenestCombineExpr poolPtr ctx resPtr xPtr candP uP.1 vP.1 bP gNeg.1) Blocks.nil)
   fun Jgen => caSqrtDenestGenSignExpr true poolPtr ePtr negP Jgen.1

private noncomputable def caSqrtDenestCase2Expr
    (poolPtr arenaPtr ctx resPtr xPtr ePtr aP bP cP hpP hmP twoP : BitVec 64) :
    Expr Val Cont [i64] :=
  caSqrtDenestAllocNegCandExpr arenaPtr fun negP candP =>
  .group (sig := [[i64]]) (fun _Jg =>
    Blocks.cons (fun gNeg =>
      caSqrtDenestHalfExpr poolPtr aP cP hpP hmP twoP <|
      .load i64 (Arg.var hmP) fun hmNum =>
      .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
        (Arg.var poolPtr, Arg.var hmNum, ()) fun rHN =>
      .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var rHN.1, Arg.imm 0, ()) } fun bHN =>
      .jnz (Arg.var bHN.1) (.ret (Arg.imm 0, ())) <|
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var arenaPtr, Arg.imm 144, ()) fun uP =>
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var arenaPtr, Arg.imm 144, ()) fun vP =>
      jnzZero uP.1 <| jnzZero vP.1 <|
      .call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
        (Arg.var ctx, Arg.var uP.1, Arg.var hpP, ()) fun rU => jnzZero rU.1 <|
      .call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
        (Arg.var ctx, Arg.var vP.1, Arg.var hmP, ()) fun rV => jnzZero rV.1 <|
      caSqrtDenestCombineExpr poolPtr ctx resPtr xPtr candP uP.1 vP.1 bP gNeg.1) Blocks.nil)
   fun Jgen => caSqrtDenestGenSignExpr false poolPtr ePtr negP Jgen.1

private noncomputable def caSqrtDenestBrComputeExpr
    (poolPtr arenaPtr ctx resPtr xPtr ePtr dBi aP bP dRP a2P b2P db2P normP cP hpP hmP twoP :
      BitVec 64) : Expr Val Cont [i64] :=
  .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 32, ()) } fun p1 =>
  .load i64 (Arg.var p1.1) fun cPtr0 =>
  .let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 8, ()) } fun p2 =>
  .let_ { code := .add i64, args := (Arg.var cPtr0, Arg.var p2.1, ()) } fun p3 =>
  .load i64 (Arg.var p3.1) fun h0 =>
  .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 40, ()) } fun p4 =>
  .load i64 (Arg.var p4.1) fun den0 =>
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
    (Arg.var poolPtr, Arg.var aP, Arg.var h0, Arg.var den0, ()) fun r1 => jnzZero r1.1 <|
  .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 32, ()) } fun p5 =>
  .load i64 (Arg.var p5.1) fun cPtr1 =>
  .let_ { code := .mul i64, args := (Arg.imm 1, Arg.imm 8, ()) } fun p6 =>
  .let_ { code := .add i64, args := (Arg.var cPtr1, Arg.var p6.1, ()) } fun p7 =>
  .load i64 (Arg.var p7.1) fun h1 =>
  .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 40, ()) } fun p8 =>
  .load i64 (Arg.var p8.1) fun den1 =>
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
    (Arg.var poolPtr, Arg.var bP, Arg.var h1, Arg.var den1, ()) fun r2 => jnzZero r2.1 <|
  .let_ { code := .sext 32 64, args := (Arg.imm 2, ()) } fun twoI =>
  .call (as := [i64, i64, i64]) (bs := [i64]) "br_from_i64"
    (Arg.var poolPtr, Arg.var twoP, Arg.var twoI.1, ()) fun r3 => jnzZero r3.1 <|
  .store (t := i64) (Arg.var dBi) (Arg.var dRP) <|
  .let_ { code := .add i64, args := (Arg.var dRP, Arg.imm 8, ()) } fun pd8 =>
  .store (t := i64) (Arg.imm 3) (Arg.var pd8.1) <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
    (Arg.var poolPtr, Arg.var a2P, Arg.var aP, Arg.var aP, ()) fun r4 => jnzZero r4.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
    (Arg.var poolPtr, Arg.var b2P, Arg.var bP, Arg.var bP, ()) fun r5 => jnzZero r5.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
    (Arg.var poolPtr, Arg.var db2P, Arg.var dRP, Arg.var b2P, ()) fun r6 => jnzZero r6.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
    (Arg.var poolPtr, Arg.var normP, Arg.var a2P, Arg.var db2P, ()) fun r7 => jnzZero r7.1 <|
  .call (as := [i64, i64, i64]) (bs := [i64]) "ca_br_sqrt_exact"
    (Arg.var ctx, Arg.var cP, Arg.var normP, ()) fun r8 => jnzZero r8.1 <|
  .call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
    (Arg.var poolPtr, Arg.var dBi, Arg.imm 0xFFFFFFFFFFFFFFFF, ()) fun rCmp =>
  .let_ { code := .sext 32 64, args := (Arg.imm 0, ()) } fun z0 =>
  .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rCmp.1, Arg.var z0.1, ()) } fun bCmp =>
  .jnz (Arg.var bCmp.1)
    (caSqrtDenestCase1Expr poolPtr arenaPtr ctx resPtr xPtr ePtr aP bP cP hpP hmP twoP) <|
  .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
    (Arg.var poolPtr, Arg.var dBi, ()) fun rDN =>
  .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rDN.1, Arg.imm 0, ()) } fun bDN =>
  .jnz (Arg.var bDN.1)
    (.load i64 (Arg.var aP) fun aNum1 =>
     .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
       (Arg.var poolPtr, Arg.var aNum1, ()) fun rAN =>
     .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rAN.1, Arg.imm 0, ()) } fun bAN =>
     .jnz (Arg.var bAN.1)
       (.load i64 (Arg.var aP) fun aNum2 =>
        .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var aNum2, Arg.imm 1, ()) } fun bAZ =>
        .jnz (Arg.var bAZ.1)
          (caSqrtDenestCase2Expr poolPtr arenaPtr ctx resPtr xPtr ePtr aP bP cP hpP hmP twoP)
          (.ret (Arg.imm 0, ())))
       (.ret (Arg.imm 0, ())))
    (.ret (Arg.imm 0, ()))

private noncomputable def caSqrtDenestAlloc11Expr (arenaPtr : BitVec 64)
    (k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  let a16 (f : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
    .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
      (Arg.var arenaPtr, Arg.imm 16, ()) f
  a16 fun p1 => a16 fun p2 => a16 fun p3 => a16 fun p4 => a16 fun p5 => a16 fun p6 =>
  a16 fun p7 => a16 fun p8 => a16 fun p9 => a16 fun p10 => a16 fun p11 =>
  jnzZero p1.1 <| jnzZero p2.1 <| jnzZero p3.1 <| jnzZero p4.1 <| jnzZero p5.1 <|
  jnzZero p6.1 <| jnzZero p7.1 <| jnzZero p8.1 <| jnzZero p9.1 <| jnzZero p10.1 <|
  jnzZero p11.1 <| k p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 p8.1 p9.1 p10.1 p11.1

private noncomputable def caSqrtDenestOuterExpr (ctx resPtr xPtr : BitVec 64) :
    Expr Val Cont [i64] :=
  let jNe (v : Val i64) (c : BitVec 64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
    .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var v, Arg.imm c, ()) } fun b =>
    .jnz (Arg.var b.1) (.ret (Arg.imm 0, ())) k
  let ldOff (p : Val i64) (off : BitVec 64) (k : Val i64 → Expr Val Cont [i64]) :
      Expr Val Cont [i64] :=
    .let_ { code := .add i64, args := (Arg.var p, Arg.imm off, ()) } fun q =>
    .load i64 (Arg.var q.1) k
  let ldArr (p : Val i64) (idx : BitVec 64) (k : Val i64 → Expr Val Cont [i64]) :
      Expr Val Cont [i64] :=
    .let_ { code := .mul i64, args := (Arg.imm idx, Arg.imm 8, ()) } fun o =>
    .let_ { code := .add i64, args := (Arg.var p, Arg.var o.1, ()) } fun q =>
    .load i64 (Arg.var q.1) k
  ldOff ctx 48 fun flds => .load i64 (Arg.var xPtr) fun fIdx =>
  .let_ { code := .mul i64, args := (Arg.var fIdx, Arg.imm 96, ()) } fun p2 =>
  .let_ { code := .add i64, args := (Arg.var flds, Arg.var p2.1, ()) } fun fPtr =>
  .load i64 (Arg.var fPtr.1) fun fKind => jNe fKind 1 <|
  ldOff xPtr 48 fun xLen => jNe xLen 2 <|
  ldOff ctx 24 fun exts => ldOff fPtr.1 16 fun extIdxs => ldArr extIdxs 0 fun eIdx =>
  .let_ { code := .mul i64, args := (Arg.var eIdx, Arg.imm 224, ()) } fun p11 =>
  .let_ { code := .add i64, args := (Arg.var exts, Arg.var p11.1, ()) } fun ePtr =>
  .load i64 (Arg.var ePtr.1) fun eKind => jNe eKind 0 <|
  ldOff ePtr.1 40 fun pLen => jNe pLen 3 <|
  .load i64 (Arg.var ctx) fun poly0 => .load i64 (Arg.var poly0) fun pool =>
  ldOff ePtr.1 32 fun pc1 => ldArr pc1 1 fun c1 => jNe c1 1 <|
  ldOff ePtr.1 32 fun pc2 => ldArr pc2 2 fun c2 =>
  .call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp" (Arg.var pool, Arg.var c2, Arg.imm 3, ())
    fun rCmp =>
  .let_ { code := .sext 32 64, args := (Arg.imm 0, ()) } fun z0 =>
  .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var rCmp.1, Arg.var z0.1, ()) } fun bCmp =>
  .jnz (Arg.var bCmp.1) (.ret (Arg.imm 0, ())) <|
  ldOff ePtr.1 32 fun pc0 => ldArr pc0 0 fun c0 =>
  .call (as := [i64, i64]) (bs := [i64]) "bi_neg" (Arg.var pool, Arg.var c0, ()) fun dBi =>
  jnzZero dBi.1 <| .load i64 (Arg.var ctx) fun poly1 => ldOff poly1 8 fun arena =>
  caSqrtDenestAlloc11Expr arena fun aP bP dRP a2P b2P db2P normP cP hpP hmP twoP =>
  caSqrtDenestBrComputeExpr pool arena ctx resPtr xPtr ePtr.1 dBi.1
    aP bP dRP a2P b2P db2P normP cP hpP hmP twoP

private theorem cse_alloc11_slots {Γ : Env} {Q : Post [i64]} {X : XPost} {L : CaCtxLayout}
    {ctx : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec) (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m)
    (hFail : ∀ (ar' : ArenaState) (P : Mem 64 → Prop) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' → (CaCtxFullAt L ctx st ar' cs ⋆ P ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ (aP bP dRP a2P b2P db2P normP cP hpP hmP twoP : BitVec 64)
      (ar' : ArenaState) (m' : Mem 64), ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctx st ar' cs ⋆ BigRat.Slot aP ⋆ BigRat.Slot bP ⋆ BigRat.Slot dRP ⋆
        BigRat.Slot a2P ⋆ BigRat.Slot b2P ⋆ BigRat.Slot db2P ⋆ BigRat.Slot normP ⋆
        BigRat.Slot cP ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.Slot twoP ⋆ R ⋆ emp) m' →
      wp Γ Q X (k aP bP dRP a2P b2P db2P normP cP hpP hmP twoP) m') :
    wp Γ Q X (caSqrtDenestAlloc11Expr L.arenaPtr k) m := by
  dsimp only [caSqrtDenestAlloc11Expr, jnzZero]
  refine cse_alloc16 hAlloc har hm fun aP ar1 m1 har1 hE1 hm1 =>
    cse_alloc16 hAlloc har1 hm1 fun bP ar2 m2 har2 hE2 hm2 =>
    cse_alloc16 hAlloc har2 hm2 fun dRP ar3 m3 har3 hE3 hm3 =>
    cse_alloc16 hAlloc har3 hm3 fun a2P ar4 m4 har4 hE4 hm4 =>
    cse_alloc16 hAlloc har4 hm4 fun b2P ar5 m5 har5 hE5 hm5 =>
    cse_alloc16 hAlloc har5 hm5 fun db2P ar6 m6 har6 hE6 hm6 =>
    cse_alloc16 hAlloc har6 hm6 fun normP ar7 m7 har7 hE7 hm7 =>
    cse_alloc16 hAlloc har7 hm7 fun cP ar8 m8 har8 hE8 hm8 =>
    cse_alloc16 hAlloc har8 hm8 fun hpP ar9 m9 har9 hE9 hm9 =>
    cse_alloc16 hAlloc har9 hm9 fun hmP ar10 m10 har10 hE10 hm10 =>
    cse_alloc16 hAlloc har10 hm10 fun twoP ar11 m11 har11 hE11 hm11 => ?_
  have hEAll : ar.Extends ar11 :=
    ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2 (ArenaState.Extends.trans hE3
      (ArenaState.Extends.trans hE4 (ArenaState.Extends.trans hE5 (ArenaState.Extends.trans hE6
        (ArenaState.Extends.trans hE7 (ArenaState.Extends.trans hE8 (ArenaState.Extends.trans hE9
          (ArenaState.Extends.trans hE10 hE11)))))))))
  have hF : Q (0#64, ()) m11 := hFail ar11 _ m11 har11 hEAll (fperm% hm11)
  refine cse_jnz0 (fun _ => hF) fun h1 => cse_jnz0 (fun _ => hF) fun h2 =>
    cse_jnz0 (fun _ => hF) fun h3 => cse_jnz0 (fun _ => hF) fun h4 =>
    cse_jnz0 (fun _ => hF) fun h5 => cse_jnz0 (fun _ => hF) fun h6 =>
    cse_jnz0 (fun _ => hF) fun h7 => cse_jnz0 (fun _ => hF) fun h8 =>
    cse_jnz0 (fun _ => hF) fun h9 => cse_jnz0 (fun _ => hF) fun h10 =>
    cse_jnz0 (fun _ => hF) fun h11 => ?_
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ↓reduceIte] at hm11
  fsep_apply! [fun {p m} (h : region p 16 m) => region16_to_bigRatSlot h] at hm11
  exact hK aP bP dRP a2P b2P db2P normP cP hpP hmP twoP ar11 m11 har11 hEAll (fperm% hm11)

private theorem cse_br_bin_step {Γ : Env} {Q : Post [i64]} {X : XPost} {fn : String}
    {P : Rat → Rat → Prop} {f : Rat → Rat → Rat}
    {pool out a b : BitVec 64} {st : PoolState} {qa qb : Rat} {R : Mem 64 → Prop}
    {m : Mem 64} {cont : Expr Val Cont [i64]}
    (hFn : Γ.Has fn (CaDeps.brBinOomSpec P f)) (hst : st.Wf) (hP : P qa qb)
    (hPre : ((if out = a then
        if out = b then fun m0 => qa = qb ∧ BigRat.AtRat st out qa m0
        else BigRat.AtRat st out qa
      else if out = b then BigRat.AtRat st out qb else BigRat.Slot out) ⋆ BiPool.At pool st ⋆
      (fun mR => (out ≠ a → BigRatReads st mR a qa) ∧
        (out ≠ b → BigRatReads st mR b qb) ∧ R mR)) m)
    (hFail : ∀ st' m', CaPoolStep st st' → (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R) m' →
      Q (0#64, ()) m')
    (hOk : ∀ st' m', CaPoolStep st st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (f qa qb) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) fn
      (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun r => jnzZero r.1 cont) m := by
  refine wp_call_spec hFn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, R, hst, hP, hPre, fun rc st' m' _ hPS => ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; exact cse_jnz0 (fun h => absurd h (by decide)) (fun _ => hOk st' m' hPS hm')
  · subst h0; exact cse_jnz0 (fun _ => hFail st' m' hPS hm') (fun h => absurd rfl h)

private theorem caSqrtDenest_bigRat_mono4 {st1 st2 : PoolState} {p1 p2 p3 p4 : BitVec 64}
    {q1 q2 q3 q4 : Rat} {F : Mem 64 → Prop} {m : Mem 64} (hExt : st1.Extends st2)
    (hm : (BigRat.AtRat st1 p1 q1 ⋆ BigRat.AtRat st1 p2 q2 ⋆ BigRat.AtRat st1 p3 q3 ⋆
      BigRat.AtRat st1 p4 q4 ⋆ F) m) :
    (BigRat.AtRat st2 p1 q1 ⋆ BigRat.AtRat st2 p2 q2 ⋆ BigRat.AtRat st2 p3 q3 ⋆
      BigRat.AtRat st2 p4 q4 ⋆ F) m := by
  fsep_apply! [BigRat.AtRat.mono hExt] at hm
  fperm hm

private theorem caExtRegion144_to_caFullSlot {p : BitVec 64} {m : Mem 64}
    (h : region p 144 m) : CaFullSlot p m := caHdrSlot_to_caFullSlot h

private theorem caExtRegion80_to_acbSlot {p : BitVec 64} {m : Mem 64}
    (h : region p 80 m) : AcbSlot p m := caTail_region80_to_acbSlot h

private theorem caSqrtDenest_alloc_neg_cand (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr aP bP cP hpP hmP twoP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {qa qb qc : Rat} {R PExtra : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {K : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hStep0 : CaStep st st0 ar ar0 cs cs)
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
      BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st0 twoP 2 ⋆
      CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ (negP candP : BitVec 64) (arN2 : ArenaState) (mN2 : Mem 64),
      arN2.Wf → CaStep st st0 ar arN2 cs cs →
      (CaCtxFullAt L ctx st0 arN2 cs ⋆ AcbSlot negP ⋆ CaFullSlot candP ⋆
       BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆ BigRat.AtRat st0 cP qc ⋆
       BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st0 twoP 2 ⋆
       CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) mN2 → wp Γ Q X (K negP candP) mN2) :
    wp Γ Q X (caSqrtDenestAllocNegCandExpr L.arenaPtr K) m0 := by
  dsimp only [caSqrtDenestAllocNegCandExpr, jnzZero]
  refine cse_alloc_step (al := 80) hAlloc hStep0.2.2.1 rfl 80#64 rfl (by decide)
    (fperm% hm0) (fun negP arN1 mN1 harN1 hEN1 hmN1 => ?_)
  refine cse_alloc_step (al := 144) hAlloc harN1 rfl 144#64 rfl (by decide)
    hmN1 (fun candP arN2 mN2 harN2 hEN2 hmN2 => ?_)
  have hStepN2 := CaStep.trans hStep0
    (CaStep.of_arena hStep0.1 harN2 (ArenaState.Extends.trans hEN1 hEN2))
  have hFailN2 : Q (0#64, ()) mN2 := by
    have s1 := hmN2; fsep_apply [caUnaryPre_to_caFullSlot] at s1
    exact hFail st0 arN2 cs _ mN2 hStepN2 (fperm% s1)
  fbranch hneg0 hnegNz; · exact hFailN2
  fbranch hcand0 hcandNz; · exact hFailN2
  simp only [show negP ≠ 0#64 from hnegNz, show candP ≠ 0#64 from hcandNz, ↓reduceIte] at hmN2
  fsep_apply [caExtRegion80_to_acbSlot, caExtRegion144_to_caFullSlot] at hmN2
  exact hK negP candP arN2 mN2 harN2 hStepN2 (fperm% hmN2)

private theorem caSqrtDenest_br_half (Γ : Env)
    (hBrAdd : Γ.Has "br_add" CaDeps.brAddOomSpec)
    (hBrSub : Γ.Has "br_sub" CaDeps.brSubOomSpec)
    (hBrDiv : Γ.Has "br_div" CaDeps.brDivOomSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr candP pX pY bP hpP hmP twoP : BitVec 64}
    {st stG : PoolState} {ar arN2 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {qx qy qb : Rat} {R PExtra : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {cont : Expr Val Cont [i64]} {mG : Mem 64}
    (hStepG : CaStep st stG ar arN2 cs cs)
    (hmG : (CaCtxFullAt L ctx stG arN2 cs ⋆ CaFullSlot candP ⋆ BigRat.AtRat stG pX qx ⋆
      BigRat.AtRat stG pY qy ⋆ BigRat.AtRat stG bP qb ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
      BigRat.AtRat stG twoP 2 ⋆ CaUnaryPre L stG cs resPtr xPtr x R ⋆ PExtra) mG)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hCont : ∀ (st4 : PoolState) (m4 : Mem 64), CaPoolStep stG st4 →
      (CaCtxFullAt L ctx st4 arN2 cs ⋆ CaFullSlot candP ⋆
       BigRat.AtRat st4 hpP ((qx + qy) / 2) ⋆ BigRat.AtRat st4 hmP ((qx - qy) / 2) ⋆
       BigRat.AtRat st4 bP qb ⋆ BigRat.AtRat st4 pX qx ⋆ BigRat.AtRat st4 pY qy ⋆
       BigRat.AtRat st4 twoP 2 ⋆ CaUnaryPre L st4 cs resPtr xPtr x R ⋆ PExtra) m4 →
      wp Γ Q X cont m4) :
    wp Γ Q X (caSqrtDenestHalfExpr L.poolPtr pX pY hpP hmP twoP cont) mG := by
  dsimp only [caSqrtDenestHalfExpr, jnzZero]
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ :=
    caCtxFullAt_split_pool (fperm% hmG : (CaCtxFullAt L ctx stG arN2 cs ⋆ _) mG)
  let StaticH := CaFullSlot candP ⋆ BigRat.AtRat stG bP qb ⋆ Fp stG ⋆
    CaUnaryPre L stG cs resPtr xPtr x R ⋆ PExtra
  have hSpPB : (BiPool.At L.poolPtr stG ⋆ BigRat.Slot hpP ⋆ BigRat.AtRat stG pX qx ⋆
      BigRat.AtRat stG pY qy ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat stG twoP 2 ⋆ StaticH) mG := by
    dsimp only [StaticH]; fperm hSpP
  have hFailP : ∀ (st' : PoolState) (P : Mem 64 → Prop) (m' : Mem 64), CaPoolStep stG st' →
      (BiPool.At L.poolPtr st' ⋆ StaticH ⋆ P) m' → Q (0#64, ()) m' := fun st' P m' hPS' hm' => by
    dsimp only [StaticH] at hm'
    fsep_apply [hMoP stG st' _ hPS'.2] at hm'
    have s2 := hReP st' _ m' (fperm% hm')
    fsep_apply [caUnaryPre_to_caFullSlot] at s2
    exact hFail st' arN2 cs _ m' (CaStep.trans hStepG (CaStep.of_pool hPS' hStepG.2.2.1))
      (fperm% s2)
  have h2Ne : (2 : Rat) ≠ 0 := by decide
  refine cse_br_bin_step hBrAdd hStepG.1 trivial (caBrBin_disj_pre (fperm% hSpPB))
    (fun st1 m1 hPS1 hm1 => hFailP st1 _ m1 hPS1 (fperm% hm1)) fun st1 m1 hPS1 hm1 => ?_
  fsep_apply [BigRat.AtRat.mono hPS1.2 (p := twoP)] at hm1
  refine cse_br_bin_step hBrDiv hPS1.1 h2Ne (caBrBin_same_pre (fperm% hm1))
    (fun st2 m2 hPS2 hm2 => hFailP st2 _ m2 ⟨hPS2.1, .trans hPS1.2 hPS2.2⟩ (fperm% hm2))
    fun st2 m2 hPS2 hm2 => ?_
  have hPS02 : CaPoolStep stG st2 := ⟨hPS2.1, .trans hPS1.2 hPS2.2⟩
  fsep_apply [BigRat.AtRat.mono hPS02.2 (p := pX), BigRat.AtRat.mono hPS02.2 (p := pY),
    BigRat.AtRat.mono hPS2.2 (p := twoP)] at hm2
  refine cse_br_bin_step hBrSub hPS2.1 trivial (caBrBin_disj_pre (fperm% hm2))
    (fun st3 m3 hPS3 hm3 => hFailP st3 _ m3 ⟨hPS3.1, .trans hPS02.2 hPS3.2⟩ (fperm% hm3))
    fun st3 m3 hPS3 hm3 => ?_
  have hPS03 : CaPoolStep stG st3 := ⟨hPS3.1, .trans hPS02.2 hPS3.2⟩
  fsep_apply [BigRat.AtRat.mono hPS3.2 (p := twoP)] at hm3
  refine cse_br_bin_step hBrDiv hPS3.1 h2Ne (caBrBin_same_pre (fperm% hm3))
    (fun st4 m4 hPS4 hm4 => hFailP st4 _ m4 ⟨hPS4.1, .trans hPS03.2 hPS4.2⟩ (fperm% hm4))
    fun st4 m4 hPS4 hm4 => ?_
  have hPS04 : CaPoolStep stG st4 := ⟨hPS4.1, .trans hPS03.2 hPS4.2⟩
  fsep_apply [hMoP stG st4 _ hPS04.2] at hm4
  have s2 := hReP st4 _ m4 (fperm% hm4)
  have hE34 := PoolState.Extends.trans hPS3.2 hPS4.2
  fsep_apply! [BigRat.AtRat.mono hE34, BigRat.AtRat.mono hPS04.2,
    BigRat.AtRat.mono hPS4.2, caUnaryPre_mono hPS04.2 (CaCtxState.Extends.refl cs)] at s2
  exact hCont st4 m4 hPS04 (fperm% s2)

private theorem caSqrtDenest_gen_sign_wp (Γ : Env) (isImag : Bool)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr negP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {ei : Nat} {ent : CaExtEntry} {P : FmpzPoly} {zVal : CComplex}
    {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jgen : Cont [i64]} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs) (hGetE : cs.exts[ei]? = some ent)
    (hKind : ent.kind = .qqbar P zVal) (hCont : ent.enc.contains zVal)
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ AcbSlot negP ⋆
      CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hJgen : ∀ (gNeg : BitVec 64) (st' : PoolState) (P' : Mem 64 → Prop) (m' : Mem 64),
      CaPoolStep st0 st' →
      ((gNeg = 0#64 ∧ (if isImag then (0 : CReal) < zVal.2 else (0 : CReal) < zVal.1)) ∨
       (gNeg = 1#64 ∧ (if isImag then zVal.2 < 0 else zVal.1 < 0))) →
      (CaCtxFullAt L ctx st' ar0 cs ⋆ CaUnaryPre L st' cs resPtr xPtr x R ⋆ P' ⋆ PExtra) m' →
      Jgen (gNeg, ()) m') :
    wp Γ Q X (caSqrtDenestGenSignExpr isImag L.poolPtr
      (L.extsPtr + BitVec.ofNat 64 (224 * ei)) negP Jgen) m0 := by
  let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * ei)
  obtain ⟨F, hSp, hMo, hRe⟩ := caCtxFullAt_split_pool_extEnc hGetE hKind
    (fperm% hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ _) m0)
  have hFail0 : ∀ (st' : PoolState) (P' : Mem 64 → Prop) (m' : Mem 64), CaPoolStep st0 st' →
      (BiPool.At L.poolPtr st' ⋆ AcbAt st' (ePtr + 136#64) ent.enc ⋆ F st0 ⋆ P' ⋆
        CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m' → Q (0#64, ()) m' :=
    fun st' P' m' hPS' hm' => by
      fsep_apply [hMo st0 st' _ hPS'.2, caUnaryPre_to_caFullSlot] at hm'
      exact hFail st' ar0 cs _ m' (CaStep.trans hStep0 (CaStep.of_pool hPS' hStep0.2.2.1))
        (fperm% (hRe st' _ m' (fperm% hm')))
  have h176 : ePtr + 136#64 + 40#64 = ePtr + 176#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [caSqrtDenestGenSignExpr]; fsteps_straight
  have hSpArb : (BiPool.At L.poolPtr st0 ⋆
      ArbAt st0 (ePtr + 136#64) ent.enc.1 ⋆ ArbAt st0 (ePtr + 176#64) ent.enc.2 ⋆
      F st0 ⋆ AcbSlot negP ⋆ CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m0 := by
    have hU := sep_mono (P' := ArbAt st0 (ePtr + 136#64) ent.enc.1 ⋆
        ArbAt st0 (ePtr + 176#64) ent.enc.2)
      (fun _ h => by unfold AcbAt at h; rwa [h176] at h)
      (fperm% hSp : (AcbAt st0 (ePtr + 136#64) ent.enc ⋆ _) m0)
    fperm hU
  have hArb1 : (BiPool.At L.poolPtr st0 ⋆
      ArbAt st0 (L.extsPtr + BitVec.ofNat 64 (224 * ei) + if isImag then 176#64 else 136#64)
        (if isImag then ent.enc.2 else ent.enc.1) ⋆
      (ArbAt st0 (L.extsPtr + BitVec.ofNat 64 (224 * ei) + if isImag then 136#64 else 176#64)
        (if isImag then ent.enc.1 else ent.enc.2) ⋆ F st0 ⋆ AcbSlot negP ⋆
        CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra)) m0 := by
    cases isImag
    · dsimp only [ePtr] at hSpArb; simp only [Bool.false_eq_true, ↓reduceIte]
      fperm hSpArb
    · dsimp only [ePtr] at hSpArb; simp only [↓reduceIte]; fperm hSpArb
  refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, if isImag then ent.enc.2 else ent.enc.1, _, hStep0.1, hArb1,
    fun rc1 hrc1 hPos1 => ?_⟩
  dsimp only; fsteps_straight
  fbranch h1Nz h1Z
  · fsteps_straight
    have hrc1Eq : rc1 = 1#64 := hrc1.resolve_left h1Nz
    refine hJgen 0#64 st0 (AcbSlot negP) m0 ⟨hStep0.1, PoolState.Extends.refl st0⟩
      (Or.inl ⟨rfl, ?_⟩) (fperm% hm0)
    cases isImag
    · exact hPos1 hrc1Eq zVal.1 hCont.1
    · exact hPos1 hrc1Eq zVal.2 hCont.2
  · fsteps_straight
    refine wp_call_spec hAcbNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st0, ent.enc, _, hStep0.1, fperm% hSp, fun rc2 st1 m1 hrc2 hPS1 => ?_⟩
    dsimp only; refine ⟨fun h12 hm1 => ?_, fun h02 hm1 => ?_⟩
    · subst h12; fguard
      have hm1Arb : (BiPool.At L.poolPtr st1 ⋆
          ArbAt st1 negP (caArbNeg ent.enc.1) ⋆ ArbAt st1 (negP + 40#64) (caArbNeg ent.enc.2) ⋆
          AcbAt st1 (ePtr + 136#64) ent.enc ⋆ F st0 ⋆
          CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m1 := by
        have hU := sep_mono (P' := ArbAt st1 negP (caArbNeg ent.enc.1) ⋆
            ArbAt st1 (negP + 40#64) (caArbNeg ent.enc.2))
          (fun _ h => by unfold AcbAt caAcbNeg at h; exact h)
          (fperm% hm1 : (AcbAt st1 negP (caAcbNeg ent.enc) ⋆ _) m1)
        fperm hU
      have hStep1Ok : (if isImag then zVal.2 < 0 else zVal.1 < 0) → Jgen (1#64, ()) m1 :=
        fun hNeg => by
          fsep_apply [hMo st0 st1 _ hPS1.2,
            caUnaryPre_mono hPS1.2 (CaCtxState.Extends.refl cs)] at hm1
          exact hJgen 1#64 st1 (AcbAt st1 negP (caAcbNeg ent.enc)) m1 hPS1
            (Or.inr ⟨rfl, hNeg⟩) (fperm% (hRe st1 _ m1 (fperm% hm1)))
      cases isImag
      · simp only [Bool.false_eq_true, ↓reduceIte]; fsteps_straight
        refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, caArbNeg ent.enc.1, _, hPS1.1, fperm% hm1Arb,
          fun rc3 hrc3 hPos3 => ?_⟩
        dsimp only; fsteps_straight; fbranch h3Nz h3Z
        · fsteps_straight
          have hNegPos := hPos3 (hrc3.resolve_left h3Nz) (-zVal.1) (caArbNeg_contains_se hCont.1)
          exact hStep1Ok (cse_creal_neg_pos_to_neg hNegPos)
        · fsteps_straight; exact hFail0 st1 _ m1 hPS1 (fperm% hm1)
      · simp only [↓reduceIte]; fsteps_straight
        refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, caArbNeg ent.enc.2, _, hPS1.1, fperm% hm1Arb,
          fun rc3 hrc3 hPos3 => ?_⟩
        dsimp only; fsteps_straight; fbranch h3Nz h3Z
        · fsteps_straight
          have hNegPos := hPos3 (hrc3.resolve_left h3Nz) (-zVal.2) (caArbNeg_contains_se hCont.2)
          exact hStep1Ok (cse_creal_neg_pos_to_neg hNegPos)
        · fsteps_straight; exact hFail0 st1 _ m1 hPS1 (fperm% hm1)
    · subst h02; fguard; fsteps_straight
      exact hFail0 st1 _ m1 hPS1 (fperm% hm1)

private theorem caSqrtDenest_combine_cert_copy (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hCaSub : Γ.Has "ca_sub" caSubFullSpec)
    (hCaAdd : Γ.Has "ca_add" caAddFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr candP uP vP bP genNeg : BitVec 64}
    {st stM : PoolState} {ar arM : ArenaState} {cs csM : CaCtxState}
    {x uE vE : CaElemRef} {qb : Rat} {zu zv : CComplex}
    {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mM : Mem 64}
    (hStep0M : CaStep st stM ar arM cs csM) (hcsWf : cs.Wf L)
    (hwfX : CaElemWf cs x) (hwfU : CaElemWf csM uE) (hwfV : CaElemWf csM vE)
    (hscU : caFieldScale csM (caElemFieldIdx uE) = 1)
    (hscV : caFieldScale csM (caElemFieldIdx vE) = 1)
    (hDenU : caDen csM.toRef uE = some zu) (hDenV : caDen csM.toRef vE = some zv)
    (hSq : ∀ bNeg : BitVec 64, ((bNeg = 1#64 ∧ qb < 0) ∨ (bNeg = 0#64 ∧ ¬ qb < 0)) →
      ∀ z : CComplex, caDen cs.toRef x = some z →
        let w := if bNeg ^^^ genNeg ≠ 0#64 then CComplex.cSub zu zv else CComplex.cAdd zu zv
        CComplex.cMul w w = z)
    (hmM : (CaCtxFullAt L ctx stM arM csM ⋆ CaFullSlot candP ⋆ CaFullAt stM uP uE ⋆
      CaFullAt stM vP vE ⋆ BigRat.AtRat stM bP qb ⋆
      CaUnaryPre L stM csM resPtr xPtr x R ⋆ PExtra) mM)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z, caDen cs.toRef x = some z → caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (caSqrtDenestCombineExpr L.poolPtr ctx resPtr xPtr candP uP vP bP genNeg) mM := by
  dsimp only [caSqrtDenestCombineExpr, jnzZero]
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun b => b)
    (fun bNeg m0 => m0 = mM ∧ ((bNeg = 1#64 ∧ qb < 0) ∨ (bNeg = 0#64 ∧ ¬ qb < 0)))
    (fun _ bNeg m0 ⟨hm0, hBNeg⟩ => ?_)
    (fun Jb hJb => ?_)
  rotate_left
  · obtain ⟨bNumH, hldBN, hDenBN⟩ :=
      bigRatAtRat_load_num (fperm% hmM : (BigRat.AtRat stM bP qb ⋆ _) mM)
    obtain ⟨FpM, hSpPM, _, _⟩ :=
      caCtxFullAt_split_pool (fperm% hmM : (CaCtxFullAt L ctx stM arM csM ⋆ _) mM)
    refine wp_ld hldBN ?_
    refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨stM, qb.num, _, hStep0M.1, hDenBN, fperm% hSpPM, ?_⟩
    dsimp only; fsteps_straight; fbranch hNegB hPosB
    · fsteps_straight
      have hqbLt : qb < 0 := rat_lt_zero_iff_num.mpr (by
        by_cases h : qb.num < 0
        · exact h
        · simp only [h, ↓reduceIte] at hNegB; exact absurd rfl hNegB)
      exact hJb 1#64 mM ⟨rfl, Or.inl ⟨rfl, hqbLt⟩⟩
    · fsteps_straight
      have hqbGe : ¬ qb < 0 := fun hlt => by
        have hn := rat_lt_zero_iff_num.mp hlt
        simp only [hn, ↓reduceIte] at hPosB; exact absurd hPosB (by decide)
      exact hJb 0#64 mM ⟨rfl, Or.inr ⟨rfl, hqbGe⟩⟩
  subst m0; simp only [Blocks.get]; fsteps_straight
  -- Join `Jcert`: `ca_certify_sqrt_sign(ctx, cand, x)` -> `ca_copy_struct(ctx, res, cand)`
  refine wp_join0 (fun mC => ∃ stC arC csC candE wC P',
      CaStep st stC ar arC cs csC ∧ CaElemWf csC candE ∧
      caFieldScale csC (caElemFieldIdx candE) = 1 ∧
      caDen csC.toRef candE = some wC ∧
      (∀ z, caDen cs.toRef x = some z → CComplex.cMul wC wC = z) ∧
      (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC candP candE ⋆
       CaUnaryPre L stC csC resPtr xPtr x R ⋆ P') mC)
    (fun _ mC ⟨stC, arC, csC, candE, wC, P', hStepC, hwfC, hscC, hDenC, hSqC, hmC⟩ => by
      simp only [Blocks.get]; fsteps_straight
      have hCertPre : (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC candP candE ⋆
          CaReadPre L stC csC xPtr x (CaUnaryPre L stC csC resPtr xPtr x R ⋆ P')) mC := by
        obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (fperm% hmC :
          ((CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC candP candE) ⋆
           (CaUnaryPre L stC csC resPtr xPtr x R ⋆ P')) mC)
        obtain ⟨mU, _, huU, hdU, hU, _⟩ := sep_iff.mp hO
        exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
          ⟨CaReadable.mono_mem (by rw [← huU]; exact memSub_union_left hdU)
            (caUnaryPre_to_readable hU), hO⟩⟩
      refine wp_call_spec hCert ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stC, arC, csC, candE, x, _, hStepC.1, hStepC.2.2.1, hwfC,
        caElemWf_mono_ctx hStepC.2.2.2.2.1 hwfX, hCertPre,
        fun rcC stC' arC' csC' candE' mC' hrcC hStepC' => ?_⟩
      have hStepCC' := CaStep.trans hStepC hStepC'
      dsimp only; refine ⟨fun h1C hwfC' hscC' _ hCertSq _ hmC' => ?_, fun h0C hmC' => ?_⟩
      · subst h1C; fguard; fsteps_straight
        fsep_apply [caUnaryPre_to_caFullSlot] at hmC'
        have hCpPre : (CaCtxFullAt L ctx stC' arC' csC' ⋆
            CaUnaryPre L stC' csC' resPtr candP candE'
              (CaFullAt stC' candP candE' ⋆ R ⋆ P')) mC' :=
          caFullSlot_readable_to_unaryPre_ctx (fperm% hmC')
            (fun _ hR => Or.inl (caFullAt_to_caReads (R := R ⋆ P') (fperm% hR)))
        refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
        refine Or.inl ⟨L, stC', arC', csC', candE', _, hStepCC'.1, hStepCC'.2.2.1, hwfC', hCpPre,
          fun rcCp arF mF hrcCp harF hExtF => ?_⟩
        have hStepF := CaStep.trans hStepCC' (CaStep.of_arena hStepCC'.1 harF hExtF)
        dsimp only; refine ⟨fun h1Cp hmF => ?_, fun h0Cp hmF => ?_⟩
        · subst h1Cp; fsteps_straight
          refine hSucc stC' arF csC' candE' _ mF hStepF hwfC' (hscC' hscC) (fun z hz => ?_)
            (fperm% hmF)
          exact hCertSq z wC (caDen_mono_ctx hcsWf hStepC.2.2.2.2.1 hz) hDenC (hSqC z hz)
        · subst h0Cp; fsteps_straight; exact hFail stC' arF csC' _ mF hStepF (fperm% hmF)
      · subst h0C; fguard; fsteps_straight
        fsep_apply [caUnaryPre_to_caFullSlot] at hmC'
        exact hFail stC' arC' csC' _ mC' hStepCC' (fperm% hmC'))
    (fun Jcert hJcert => ?_)
  let RestM := BigRat.AtRat stM bP qb ⋆ CaUnaryPre L stM csM resPtr xPtr x R ⋆ PExtra
  have hBinPre : (CaCtxFullAt L ctx stM arM csM ⋆
      CaBinPre L stM csM candP uP vP uE vE
        (CaFullAt stM uP uE ⋆ CaFullAt stM vP vE ⋆ RestM)) mM :=
    caFullSlot_readable_to_binPre_ctx (by dsimp only [RestM]; fperm hmM)
      (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stM vP vE ⋆ RestM)
        (fperm% hR)))
      (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stM uP uE ⋆ RestM)
        (fperm% hR)))
  fbranch hEffNz hEffZ
  · refine wp_call_spec hCaSub ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM, arM, csM, uE, vE, _, hStep0M.1, hStep0M.2.2.1, hwfU, hwfV, hBinPre,
      fun rcS stS arS csS candE mS hrcS hStepS => ?_⟩
    dsimp only; refine ⟨fun h1S hwfR hscR hDenR _ hmS => ?_, fun h0S hmS => ?_⟩
    · subst h1S; fguard; fsteps_straight; dsimp only [RestM] at hmS
      fsep_apply [caUnaryPre_mono hStepS.2.1 hStepS.2.2.2.2.1] at hmS
      refine hJcert mS ⟨stS, arS, csS, candE, CComplex.cSub zu zv, _, CaStep.trans hStep0M hStepS,
        hwfR, hscR hscU hscV, hDenR zu zv hDenU hDenV trivial, fun z hz => ?_,
        fperm% hmS⟩
      have h1 := hSq bNeg hBNeg z hz
      have hne : bNeg ^^^ genNeg ≠ 0#64 := hEffNz
      rwa [ite_eq_left_iff.mpr (fun h => absurd hne h)] at h1
    · subst h0S; fguard; fsteps_straight; dsimp only [RestM] at hmS
      fsep_apply [caUnaryPre_to_caFullSlot] at hmS
      exact hFail stS arS csS _ mS (CaStep.trans hStep0M hStepS) (fperm% hmS)
  · refine wp_call_spec hCaAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM, arM, csM, uE, vE, _, hStep0M.1, hStep0M.2.2.1, hwfU, hwfV, hBinPre,
      fun rcA stA arA csA candE mA hrcA hStepA => ?_⟩
    dsimp only; refine ⟨fun h1A hwfR hscR hDenR _ hmA => ?_, fun h0A hmA => ?_⟩
    · subst h1A; fguard; fsteps_straight; dsimp only [RestM] at hmA
      fsep_apply [caUnaryPre_mono hStepA.2.1 hStepA.2.2.2.2.1] at hmA
      refine hJcert mA ⟨stA, arA, csA, candE, CComplex.cAdd zu zv, _, CaStep.trans hStep0M hStepA,
        hwfR, hscR hscU hscV, hDenR zu zv hDenU hDenV trivial, fun z hz => ?_,
        fperm% hmA⟩
      have h1 := hSq bNeg hBNeg z hz
      have heq : ¬ bNeg ^^^ genNeg ≠ 0#64 := fun h => h hEffZ
      rwa [ite_eq_right_iff.mpr (fun h => absurd h heq)] at h1
    · subst h0A; fguard; fsteps_straight; dsimp only [RestM] at hmA
      fsep_apply [caUnaryPre_to_caFullSlot] at hmA
      exact hFail stA arA csA _ mA (CaStep.trans hStep0M hStepA) (fperm% hmA)

private theorem caSqrtDenest_sqrt_rat2_wp (Γ : Env)
    (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr candP uP vP hpP hmP bP : BitVec 64}
    {st st4 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {qp qm qb : Rat} {R F : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {cont : Expr Val Cont [i64]} {m0 : Mem 64}
    (hStep0 : CaStep st st4 ar ar0 cs cs)
    (hm0 : (CaCtxFullAt L ctx st4 ar0 cs ⋆ CaFullSlot candP ⋆ CaFullSlot uP ⋆
      CaFullSlot vP ⋆ BigRat.AtRat st4 hpP qp ⋆ BigRat.AtRat st4 hmP qm ⋆
      BigRat.AtRat st4 bP qb ⋆ CaUnaryPre L st4 cs resPtr xPtr x R ⋆ F) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hCont : ∀ (stU stV : PoolState) (arV : ArenaState) (csV : CaCtxState)
      (uE vE : CaElemRef) (mV : Mem 64),
      CaStep st stV ar arV cs csV → csV.Wf L → CaElemWf csV uE → CaElemWf csV vE →
      caFieldScale csV (caElemFieldIdx uE) = 1 → caFieldScale csV (caElemFieldIdx vE) = 1 →
      caDen csV.toRef uE = some (caComplexSqrt (CReal.ofRat qp, 0)) →
      caDen csV.toRef vE = some (caComplexSqrt (CReal.ofRat qm, 0)) →
      (CaCtxFullAt L ctx stV arV csV ⋆ CaFullSlot candP ⋆ CaFullAt stV uP uE ⋆
       CaFullAt stV vP vE ⋆ BigRat.AtRat stV bP qb ⋆
       CaUnaryPre L stV csV resPtr xPtr x R ⋆ F ⋆
       BigRat.AtRat stU hmP qm ⋆ BigRat.AtRat st4 hpP qp) mV →
      wp Γ Q X cont mV) :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
         (Arg.var ctx, Arg.var uP, Arg.var hpP, ()) fun rU => jnzZero rU.1 <|
       .call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
         (Arg.var ctx, Arg.var vP, Arg.var hmP, ()) fun rV => jnzZero rV.1 cont) m0 := by
  dsimp only [jnzZero]
  have hPreU : (CaCtxFullAt L ctx st4 ar0 cs ⋆ CaFullSlot uP ⋆
      (fun mR => BigRatReads st4 mR hpP qp ∧
        (CaFullSlot candP ⋆ CaFullSlot vP ⋆ BigRat.AtRat st4 hpP qp ⋆
         BigRat.AtRat st4 hmP qm ⋆ BigRat.AtRat st4 bP qb ⋆
         CaUnaryPre L st4 cs resPtr xPtr x R ⋆ F) mR)) m0 := by
    obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (fperm% hm0 :
      ((CaCtxFullAt L ctx st4 ar0 cs ⋆ CaFullSlot uP) ⋆
       (CaFullSlot candP ⋆ CaFullSlot vP ⋆ BigRat.AtRat st4 hpP qp ⋆
        BigRat.AtRat st4 hmP qm ⋆ BigRat.AtRat st4 bP qb ⋆
        CaUnaryPre L st4 cs resPtr xPtr x R ⋆ F)) m0)
    exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (fperm% hO), hO⟩⟩
  refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st4, ar0, cs, qp, _, hStep0.1, hStep0.2.2.1, hPreU,
    fun rcU stU arU csU uE mU hrcU hStepU => ?_⟩
  dsimp only; refine ⟨fun h1U hwfU hscU hDenU hmU => ?_, fun h0U hmU => ?_⟩
  · subst h1U; fguard; fsteps_straight
    have hStep0U := CaStep.trans hStep0 hStepU
    have hcsUWf : csU.Wf L :=
      (caCtxFullAt_unpack (fperm% hmU : (CaCtxFullAt L ctx stU arU csU ⋆ _) mU)).1
    fsep_apply [BigRat.AtRat.mono hStepU.2.1 (p := hmP), BigRat.AtRat.mono hStepU.2.1 (p := bP),
      caUnaryPre_mono hStepU.2.1 hStepU.2.2.2.2.1] at hmU
    have hmU' : (CaCtxFullAt L ctx stU arU csU ⋆ CaFullSlot vP ⋆
        (fun mR => BigRatReads stU mR hmP qm ∧
          (CaFullSlot candP ⋆ CaFullAt stU uP uE ⋆ BigRat.AtRat stU hmP qm ⋆
           BigRat.AtRat stU bP qb ⋆ CaUnaryPre L stU csU resPtr xPtr x R ⋆
           F ⋆ BigRat.AtRat st4 hpP qp) mR)) mU := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (fperm% hmU :
        ((CaCtxFullAt L ctx stU arU csU ⋆ CaFullSlot vP) ⋆
         (CaFullSlot candP ⋆ CaFullAt stU uP uE ⋆ BigRat.AtRat stU hmP qm ⋆
          BigRat.AtRat stU bP qb ⋆ CaUnaryPre L stU csU resPtr xPtr x R ⋆
          F ⋆ BigRat.AtRat st4 hpP qp)) mU)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (fperm% hO), hO⟩⟩
    refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stU, arU, csU, qm, _, hStep0U.1, hStep0U.2.2.1, hmU',
      fun rcV stV arV csV vE mV hrcV hStepV => ?_⟩
    dsimp only; refine ⟨fun h1V hwfV hscV hDenV hmV => ?_, fun h0V hmV => ?_⟩
    · subst h1V; fguard
      have hcsVWf : csV.Wf L :=
        (caCtxFullAt_unpack (fperm% hmV : (CaCtxFullAt L ctx stV arV csV ⋆ _) mV)).1
      fsep_apply [CaFullAt.mono hStepV.2.1 (p := uP), BigRat.AtRat.mono hStepV.2.1 (p := bP),
        caUnaryPre_mono hStepV.2.1 hStepV.2.2.2.2.1] at hmV
      exact hCont stU stV arV csV uE vE mV (CaStep.trans hStep0U hStepV) hcsVWf
        (caElemWf_mono_ctx hStepV.2.2.2.2.1 hwfU) hwfV
        (by rw [caFieldScale_elem_mono hcsUWf hStepV.2.2.2.2.1 hwfU]; exact hscU) hscV
        (caDen_mono_ctx hcsUWf hStepV.2.2.2.2.1 hDenU) hDenV (fperm% hmV)
    · subst h0V; fguard; fsteps_straight
      fsep_apply [caUnaryPre_to_caFullSlot] at hmV
      exact hFail stV arV csV _ mV (CaStep.trans hStep0U hStepV) (fperm% hmV)
  · subst h0U; fguard; fsteps_straight
    fsep_apply [caUnaryPre_to_caFullSlot] at hmU
    exact hFail stU arU csU _ mU (CaStep.trans hStep0 hStepU) (fperm% hmU)

private theorem caSqrtDenest_case1 (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBrAdd : Γ.Has "br_add" CaDeps.brAddOomSpec) (hBrSub : Γ.Has "br_sub" CaDeps.brSubOomSpec)
    (hBrDiv : Γ.Has "br_div" CaDeps.brDivOomSpec) (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec) (hCaMul : Γ.Has "ca_mul" caMulFullSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec) (hCaSub : Γ.Has "ca_sub" caSubFullSpec)
    (hCaAdd : Γ.Has "ca_add" caAddFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr aP bP cP hpP hmP twoP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {ei : Nat} {ent : CaExtEntry} {P : FmpzPoly} {zVal : CComplex}
    {qa qb qc : Rat} {R PExtra : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs) (hcsWf : cs.Wf L) (hwfX : CaElemWf cs x)
    (hGetE : cs.exts[ei]? = some ent) (hKind : ent.kind = .qqbar P zVal)
    (hCont : ent.enc.contains zVal)
    (hRoot : evalZPolyC [1, 0, 1] zVal = (0, 0))
    (hqcNN : 0 ≤ qc) (hNorm : qc * qc = qa * qa + qb * qb)
    (hDenX : ∀ z, caDen cs.toRef x = some z →
      z = CComplex.cAdd (CReal.ofRat qa, 0) (CComplex.cMul zVal (CReal.ofRat qb, 0)))
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
            BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st0 twoP 2 ⋆
            CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z, caDen cs.toRef x = some z → caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (caSqrtDenestCase1Expr L.poolPtr L.arenaPtr ctx resPtr xPtr
      (L.extsPtr + BitVec.ofNat 64 (224 * ei)) aP bP cP hpP hmP twoP) m0 := by
  dsimp only [caSqrtDenestCase1Expr]
  refine caSqrtDenest_alloc_neg_cand Γ hAlloc hStep0 hm0 hFail
    (fun negP candP arN2 mN2 harN2 hStepN2 hmN2Sl => ?_)
  dsimp only [jnzZero]
  refine wp_join_state (α := BitVec 64 × PoolState × (Mem 64 → Prop)) (proj := fun s => (s.1, ()))
    (fun ⟨genNeg, stG, PG⟩ mG =>
      CaPoolStep st0 stG ∧
      ((genNeg = 0#64 ∧ zVal = (0, 1)) ∨ (genNeg = 1#64 ∧ zVal = (0, -1))) ∧
      (CaCtxFullAt L ctx stG arN2 cs ⋆ CaFullSlot candP ⋆ BigRat.AtRat stG aP qa ⋆
       BigRat.AtRat stG bP qb ⋆ BigRat.AtRat stG cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
       BigRat.AtRat stG twoP 2 ⋆ CaUnaryPre L stG cs resPtr xPtr x R ⋆ PG ⋆ PExtra) mG)
    (fun _ ⟨genNeg, stG, PG⟩ mG ⟨hPSG, hGenSign, hmG⟩ => ?_)
    (fun Jg hJg => caSqrtDenest_gen_sign_wp (xPtr := xPtr) (x := x)
      (PExtra := CaFullSlot candP ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
        BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
        BigRat.AtRat st0 twoP 2 ⋆ PExtra)
      Γ true hArbPos hAcbNeg hStepN2 hGetE hKind hCont (fperm% hmN2Sl) hFail
      (fun gNeg stG P' mG hPSG hSign hmG => by
        have s4 := caSqrtDenest_bigRat_mono4 hPSG.2 (fperm% hmG :
          (BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆ BigRat.AtRat st0 cP qc ⋆
           BigRat.AtRat st0 twoP 2 ⋆ _) mG)
        refine hJg (gNeg, stG, P') mG ⟨hPSG, ?_, fperm% s4⟩
        have h01 := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
        rw [CReal.ofRat_zero, CReal.ofRat_one] at h01
        rcases caSqrtDenest_root_gauss hRoot with hzI | hzNI <;>
          rcases hSign with ⟨rfl, hPos⟩ | ⟨rfl, hNeg⟩
        · exact Or.inl ⟨rfl, hzI⟩
        · rw [hzI] at hNeg; exact absurd (CReal.le_antisymm h01.1 hNeg.1) h01.2
        · rw [hzNI] at hPos
          have h10 : (1 : CReal) ≤ 0 := by
            have h := cse_creal_neg_le_neg hPos.1
            rwa [CReal.neg_neg, CReal.neg_zero] at h
          exact absurd (CReal.le_antisymm h01.1 h10) h01.2
        · exact Or.inr ⟨rfl, hzNI⟩))
  simp only [Blocks.get]
  have hStepG := CaStep.trans hStepN2 (CaStep.of_pool hPSG harN2)
  refine caSqrtDenest_br_half Γ hBrAdd hBrSub hBrDiv hStepG
    (fperm% hmG) hFail (fun st4 m4 hPS04 hm4Ctx => ?_)
  have hStep04 := CaStep.trans hStepG (CaStep.of_pool hPS04 harN2)
  refine cse_alloc_step (al := 144) hAlloc harN2 rfl 144#64 rfl (by decide)
    (fperm% hm4Ctx) (fun uP ar1 m5 har1 hExt1 hm5 => ?_)
  refine cse_alloc_step (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    hm5 (fun vP ar2 m6 har2 hExt2 hm6 => ?_)
  refine cse_alloc_step (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    hm6 (fun icP ar3 m7 har3 hExt3 hm7 => ?_)
  have hStep07 := CaStep.trans hStep04
    (CaStep.of_arena hStep04.1 har3
      (ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)))
  have hFailA : Q (0#64, ()) m7 := by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
      (fperm% hm7 : (CaUnaryPre L st4 cs resPtr xPtr x R ⋆ _) m7)
    exact hFail st4 ar3 cs _ m7 hStep07 (fperm% s1)
  fbranch hu0 huNz; · exact hFailA
  fbranch hv0 hvNz; · exact hFailA
  fbranch hic0 hicNz; · exact hFailA
  simp only [show uP ≠ 0#64 from huNz, show vP ≠ 0#64 from hvNz,
    show icP ≠ 0#64 from hicNz, ↓reduceIte] at hm7
  let Tail1 := BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆
    PG ⋆ PExtra
  fsep_apply! [caExtRegion144_to_caFullSlot] at hm7
  refine caSqrtDenest_sqrt_rat2_wp (F := CaFullSlot icP ⋆ Tail1) Γ hSqrtRat hStep07
    (by dsimp only [Tail1]; exact fperm% hm7) hFail
    (fun stU stV arV csV uE vE mV hStep0V hcsVWf hwfUV hwfV hscUV hscV hDenU hDenV hmV => ?_)
  dsimp only [jnzZero]; fsteps_straight
  refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stV, arV, csV, _, hStep0V.1, hStep0V.2.2.1, fperm% hmV,
    fun rcI stI arI csI icE mI hrcI hStepI => ?_⟩
  dsimp only; refine ⟨fun h1I hwfI hscI hDenI hmI => ?_, fun h0I hmI => ?_⟩
  · subst h1I; fguard; fsteps_straight
    have hStep0I := CaStep.trans hStep0V hStepI
    fsep_apply [CaFullAt.mono hStepI.2.1 (p := vP)] at hmI
    let RestI := CaFullSlot candP ⋆ CaFullAt stV uP uE ⋆ BigRat.AtRat stV bP qb ⋆
      CaUnaryPre L stV csV resPtr xPtr x R ⋆ BigRat.AtRat stU hmP ((qc - qa) / 2) ⋆
      BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆ Tail1
    have hMulPre : (CaCtxFullAt L ctx stI arI csI ⋆ CaBinPre L stI csI vP vP icP vE icE
        (CaFullAt stI icP icE ⋆ RestI)) mI := by
      obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ :=
        sep_iff.mp (by dsimp only [RestI, Tail1]; fperm hmI :
        (CaCtxFullAt L ctx stI arI csI ⋆
          (CaFullAt stI vP vE ⋆ CaFullAt stI icP icE ⋆ RestI)) mI)
      exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
        caFullAt_caReads_to_binPre_self (L := L) (st := stI) (cs := csI)
          (fperm% hO)
          (fun _ hR => caFullAt_to_caReads (R := RestI) (fperm% hR))⟩
    have hscVI : caFieldScale csI (caElemFieldIdx vE) = 1 := by
      rw [caFieldScale_elem_mono hcsVWf hStepI.2.2.2.2.1 hwfV]; exact hscV
    refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stI, arI, csI, vE, icE, _, hStep0I.1, hStep0I.2.2.1,
      caElemWf_mono_ctx hStepI.2.2.2.2.1 hwfV, hwfI, hMulPre,
      fun rcM stM arM csM viE mM hrcM hStepM => ?_⟩
    dsimp only; refine ⟨fun h1M hwfVI hscVI' hDenVI _ _ hmM => ?_, fun h0M hmM => ?_⟩
    · subst h1M; fguard; dsimp only [RestI] at hmM
      have hStep0M := CaStep.trans hStep0I hStepM
      have hStepVM := CaStep.trans hStepI hStepM
      have hmM' : (CaCtxFullAt L ctx stM arM csM ⋆ CaFullSlot candP ⋆
          CaFullAt stM uP uE ⋆ CaFullAt stM vP viE ⋆ BigRat.AtRat stM bP qb ⋆
          CaUnaryPre L stM csM resPtr xPtr x R ⋆
          (CaFullAt stI icP icE ⋆ BigRat.AtRat stU hmP ((qc - qa) / 2) ⋆
           BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆ Tail1)) mM := by
        fsep_apply [CaFullAt.mono hStepVM.2.1 (p := uP),
          BigRat.AtRat.mono hStepVM.2.1 (p := bP),
          caUnaryPre_mono hStepVM.2.1 hStepVM.2.2.2.2.1] at hmM
        dsimp only [Tail1]; fperm hmM
      obtain ⟨hPNN, hMNN⟩ := caSqrtDenest_norm_nonneg hqcNN hNorm
      have hDenU' : caDen csM.toRef uE = some (cSqrt (CReal.ofRat ((qc + qa) / 2)), 0) := by
        rw [caDen_mono_ctx hcsVWf hStepVM.2.2.2.2.1 hDenU, caComplexSqrt_real_nonneg hPNN]
      have hDenVI' : caDen csM.toRef viE = some (0, cSqrt (CReal.ofRat ((qc - qa) / 2))) := by
        rw [hDenVI _ _ (caDen_mono_ctx hcsVWf hStepI.2.2.2.2.1 hDenV) hDenI,
          caComplexSqrt_real_nonneg hMNN]
        congr 1; apply CComplex.ext
        · dsimp only [CComplex.cMul]; rw [CReal.mul_zero, CReal.zero_mul, CReal.sub_zero]
        · dsimp only [CComplex.cMul]; rw [CReal.mul_one, CReal.zero_mul, CReal.add_zero]
      have hscUM : caFieldScale csM (caElemFieldIdx uE) = 1 := by
        rw [caFieldScale_elem_mono hcsVWf hStepVM.2.2.2.2.1 hwfUV]; exact hscUV
      refine caSqrtDenest_combine_cert_copy Γ hIsNeg hCaSub hCaAdd hCert hCopy
        hStep0M hcsWf hwfX (caElemWf_mono_ctx hStepVM.2.2.2.2.1 hwfUV) hwfVI
        hscUM (hscVI' hscVI hscI) hDenU' hDenVI' (fun bNeg hBNeg z hz => ?_)
        hmM' hFail hSucc
      have hGen01 : genNeg = 0#64 ∨ genNeg = 1#64 :=
        hGenSign.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hSq := caSqrtDenest_gauss_cand_sq hqcNN hNorm hGen01 hBNeg
      dsimp only at hSq ⊢; rw [hSq, hDenX z hz]
      rcases hGenSign with ⟨rfl, hzI⟩ | ⟨rfl, hzNI⟩
      · rw [hzI]; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        exact CComplex.ext
          (by dsimp only [CComplex.cAdd, CComplex.cMul]
              rw [CReal.zero_mul, CReal.mul_zero, CReal.sub_zero, CReal.add_zero])
          (by dsimp only [CComplex.cAdd, CComplex.cMul]
              rw [CReal.zero_mul, CReal.one_mul, CReal.zero_add, CReal.zero_add])
      · rw [hzNI]; simp only [↓reduceIte, CReal.ofRat_neg]
        exact CComplex.ext
          (by dsimp only [CComplex.cAdd, CComplex.cMul]
              rw [CReal.zero_mul, CReal.mul_zero, CReal.sub_zero, CReal.add_zero])
          (by dsimp only [CComplex.cAdd, CComplex.cMul]
              rw [CReal.zero_mul, CReal.neg_mul, CReal.one_mul, CReal.zero_add, CReal.zero_add])
    · subst h0M; fguard; fsteps_straight; dsimp only [RestI] at hmM
      fsep_apply [caUnaryPre_to_caFullSlot] at hmM
      exact hFail stM arM csM _ mM (CaStep.trans hStep0I hStepM) (fperm% hmM)
  · subst h0I; fguard; fsteps_straight
    fsep_apply [caUnaryPre_to_caFullSlot] at hmI
    exact hFail stI arI csI _ mI (CaStep.trans hStep0V hStepI) (fperm% hmI)

private theorem caSqrtDenest_case2 (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBrAdd : Γ.Has "br_add" CaDeps.brAddOomSpec) (hBrSub : Γ.Has "br_sub" CaDeps.brSubOomSpec)
    (hBrDiv : Γ.Has "br_div" CaDeps.brDivOomSpec) (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec) (hCaSub : Γ.Has "ca_sub" caSubFullSpec)
    (hCaAdd : Γ.Has "ca_add" caAddFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr aP bP cP hpP hmP twoP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {ei : Nat} {ent : CaExtEntry} {P : FmpzPoly} {zVal : CComplex}
    {qa qb qc : Rat} {d : Int} {R PExtra : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs) (hcsWf : cs.Wf L) (hwfX : CaElemWf cs x)
    (hGetE : cs.exts[ei]? = some ent) (hKind : ent.kind = .qqbar P zVal)
    (hCont : ent.enc.contains zVal)
    (hRoot : evalZPolyC [-d, 0, 1] zVal = (0, 0))
    (hdGe0 : 0 ≤ d) (hqaPos : 0 < qa) (hqcNN : 0 ≤ qc)
    (hNorm : qc * qc = qa * qa - (d : Rat) * (qb * qb))
    (hDenX : ∀ z, caDen cs.toRef x = some z →
      z = CComplex.cAdd (CReal.ofRat qa, 0) (CComplex.cMul zVal (CReal.ofRat qb, 0)))
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
            BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st0 twoP 2 ⋆
            CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z, caDen cs.toRef x = some z → caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (caSqrtDenestCase2Expr L.poolPtr L.arenaPtr ctx resPtr xPtr
      (L.extsPtr + BitVec.ofNat 64 (224 * ei)) aP bP cP hpP hmP twoP) m0 := by
  dsimp only [caSqrtDenestCase2Expr]
  refine caSqrtDenest_alloc_neg_cand Γ hAlloc hStep0 hm0 hFail
    (fun negP candP arN2 mN2 harN2 hStepN2 hmN2Sl => ?_)
  dsimp only [jnzZero]
  refine wp_join_state (α := BitVec 64 × PoolState × (Mem 64 → Prop)) (proj := fun s => (s.1, ()))
    (fun ⟨genNeg, stG, PG⟩ mG =>
      CaPoolStep st0 stG ∧ 0 < d ∧
      ((genNeg = 0#64 ∧ zVal = (cSqrt (CReal.ofRat (d : Rat)), 0)) ∨
       (genNeg = 1#64 ∧ zVal = (-cSqrt (CReal.ofRat (d : Rat)), 0))) ∧
      (CaCtxFullAt L ctx stG arN2 cs ⋆ CaFullSlot candP ⋆ BigRat.AtRat stG aP qa ⋆
       BigRat.AtRat stG bP qb ⋆ BigRat.AtRat stG cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
       BigRat.AtRat stG twoP 2 ⋆ CaUnaryPre L stG cs resPtr xPtr x R ⋆ PG ⋆ PExtra) mG)
    (fun _ ⟨genNeg, stG, PG⟩ mG ⟨hPSG, hdPos, hGenSign, hmG⟩ => ?_)
    (fun Jg hJg => caSqrtDenest_gen_sign_wp (xPtr := xPtr) (x := x)
      (PExtra := CaFullSlot candP ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
        BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
        BigRat.AtRat st0 twoP 2 ⋆ PExtra)
      Γ false hArbPos hAcbNeg hStepN2 hGetE hKind hCont (fperm% hmN2Sl) hFail
      (fun gNeg stG P' mG hPSG hSign hmG => by
        have s4 := caSqrtDenest_bigRat_mono4 hPSG.2 (fperm% hmG :
          (BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆ BigRat.AtRat st0 cP qc ⋆
           BigRat.AtRat st0 twoP 2 ⋆ _) mG)
        have hz1Ne0 : zVal.1 ≠ 0 := by
          rcases hSign with ⟨_, hPos⟩ | ⟨_, hNeg⟩
          · exact hPos.2.symm
          · exact hNeg.2
        have hdPos : 0 < d := by
          by_cases hd0 : d = 0
          · exfalso; subst hd0
            have hsq0 : cSqrt (CReal.ofRat ((0 : Int) : Rat)) = 0 := by
              rw [Rat.intCast_zero, CReal.ofRat_zero]
              exact CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.le_refl 0)
                (by rw [cSqrt_mul_self (CReal.le_refl 0), CReal.zero_mul])
            rcases caSqrtDenest_root_quad hdGe0 hRoot with hzP | hzM
            · rw [hzP, hsq0] at hz1Ne0; exact hz1Ne0 rfl
            · rw [hzM, hsq0] at hz1Ne0; exact hz1Ne0 CReal.neg_zero
          · exact (Int.le_iff_lt_or_eq.mp hdGe0).resolve_right (Ne.symm hd0)
        refine hJg (gNeg, stG, P') mG ⟨hPSG, hdPos, ?_, fperm% s4⟩
        have hsdNN := cSqrt_nonneg (CReal.ofRat (d : Rat))
        rcases caSqrtDenest_root_quad hdGe0 hRoot with hzP | hzM <;>
          rcases hSign with ⟨rfl, hPos⟩ | ⟨rfl, hNeg⟩
        · exact Or.inl ⟨rfl, hzP⟩
        · rw [hzP] at hNeg; exfalso; exact hNeg.2 (CReal.le_antisymm hNeg.1 hsdNN)
        · rw [hzM] at hPos; exfalso; exact hPos.2 (by
            have hle : -cSqrt (CReal.ofRat (d : Rat)) ≤ 0 := by
              have h := cse_creal_neg_le_neg hsdNN; rwa [CReal.neg_zero] at h
            exact CReal.le_antisymm hPos.1 hle)
        · exact Or.inr ⟨rfl, hzM⟩))
  simp only [Blocks.get]
  have hStepG := CaStep.trans hStepN2 (CaStep.of_pool hPSG harN2)
  refine caSqrtDenest_br_half Γ hBrAdd hBrSub hBrDiv hStepG
    (fperm% hmG) hFail (fun st4 m4 hPS04 hm4Ctx => ?_)
  have hStep04 := CaStep.trans hStepG (CaStep.of_pool hPS04 harN2)
  obtain ⟨hmNumH, hldHMN, hDenHMN⟩ :=
    bigRatAtRat_load_num (fperm% hm4Ctx : (BigRat.AtRat st4 hmP _ ⋆ _) m4)
  obtain ⟨Fp4, hSpP4, _, _⟩ :=
    caCtxFullAt_split_pool (fperm% hm4Ctx : (CaCtxFullAt L ctx st4 arN2 cs ⋆ _) m4)
  refine wp_ld hldHMN ?_
  refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st4, ((qa - qc) / 2).num, _, hPS04.1, hDenHMN, fperm% hSpP4, ?_⟩
  dsimp only; fsteps_straight
  fbranch hNegHM hNNHM
  · fsteps_straight
    fsep_apply [caUnaryPre_to_caFullSlot] at hm4Ctx
    exact hFail st4 arN2 cs _ m4 hStep04 (fperm% hm4Ctx)
  have hHMNN : 0 ≤ (qa - qc) / 2 := by
    by_cases hlt : ((qa - qc) / 2) < 0
    · have hn := rat_lt_zero_iff_num.mp hlt
      simp only [hn, ↓reduceIte] at hNNHM; exact absurd hNNHM (by decide)
    · exact cse_rat_le_of_not_lt hlt
  refine cse_alloc_step (al := 144) hAlloc harN2 rfl 144#64 rfl (by decide)
    (fperm% hm4Ctx) (fun uP ar1 m5 har1 hExt1 hm5 => ?_)
  refine cse_alloc_step (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    hm5 (fun vP ar2 m6 har2 hExt2 hm6 => ?_)
  have hStep06 := CaStep.trans hStep04
    (CaStep.of_arena hStep04.1 har2 (ArenaState.Extends.trans hExt1 hExt2))
  have hFailA : Q (0#64, ()) m6 := by
    fsep_apply [caUnaryPre_to_caFullSlot] at hm6
    exact hFail st4 ar2 cs _ m6 hStep06 (fperm% hm6)
  fbranch hu0 huNz; · exact hFailA
  fbranch hv0 hvNz; · exact hFailA
  simp only [show uP ≠ 0#64 from huNz, show vP ≠ 0#64 from hvNz, ↓reduceIte] at hm6
  let Tail2 := BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆
    PG ⋆ PExtra
  fsep_apply! [caExtRegion144_to_caFullSlot] at hm6
  refine caSqrtDenest_sqrt_rat2_wp (F := Tail2) Γ hSqrtRat hStep06
    (by dsimp only [Tail2]; exact fperm% hm6) hFail
    (fun stU stV arV csV uE vE mV hStep0V _ hwfUV hwfV hscUV hscV hDenU hDenV hmV => ?_)
  have hPNN : (0 : CReal) ≤ CReal.ofRat ((qa + qc) / 2) :=
    (CReal.ofRat_le_iff 0 _).mpr (cse_rat_half_nonneg (Rat.add_nonneg (Rat.le_of_lt hqaPos) hqcNN))
  have hMNN : (0 : CReal) ≤ CReal.ofRat ((qa - qc) / 2) :=
    (CReal.ofRat_le_iff 0 _).mpr hHMNN
  have hDenU' : caDen csV.toRef uE = some (cSqrt (CReal.ofRat ((qa + qc) / 2)), 0) := by
    rw [hDenU, caComplexSqrt_real_nonneg hPNN]
  have hDenV' : caDen csV.toRef vE = some (cSqrt (CReal.ofRat ((qa - qc) / 2)), 0) := by
    rw [hDenV, caComplexSqrt_real_nonneg hMNN]
  refine caSqrtDenest_combine_cert_copy
    (PExtra := Tail2 ⋆ BigRat.AtRat stU hmP ((qa - qc) / 2) ⋆ BigRat.AtRat st4 hpP ((qa + qc) / 2))
    Γ hIsNeg hCaSub hCaAdd hCert hCopy
    hStep0V hcsWf hwfX hwfUV hwfV hscUV hscV hDenU' hDenV'
    (fun bNeg hBNeg z hz => ?_) (fperm% hmV) hFail hSucc
  have hGen01 : genNeg = 0#64 ∨ genNeg = 1#64 :=
    hGenSign.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hSq := caSqrtDenest_quad_cand_sq hdPos hqaPos hqcNN hHMNN hNorm hGen01 hBNeg
  dsimp only at hSq ⊢; rw [hSq, hDenX z hz]
  rcases hGenSign with ⟨rfl, hzP⟩ | ⟨rfl, hzM⟩
  · rw [hzP]; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
    rw [cse_ccomplex_mul_zero_im, cse_ccomplex_add_zero_im, CReal.mul_comm]
  · rw [hzM]; simp only [↓reduceIte, CReal.ofRat_neg]
    rw [cse_ccomplex_mul_zero_im, cse_ccomplex_add_zero_im, CReal.neg_mul, ← CReal.mul_neg,
      CReal.mul_comm]

private theorem qPolyOfZPoly_pair {c0 c1 : Int} {den : Nat} (hden : 0 < den)
    (hNorm : zPolyIsNormal [c0, c1]) :
    qPolyOfZPoly [c0, c1] den = [(c0 : Rat) / (den : Rat), (c1 : Rat) / (den : Rat)] := by
  have hc1Ne : c1 ≠ 0 := by
    intro h0; subst h0
    have : zPolyNormalise [c0, 0] = if c0 = 0 then [] else [c0] := rfl
    unfold zPolyIsNormal at hNorm; rw [this] at hNorm
    split at hNorm <;> cases hNorm
  have hq1Ne : (c1 : Rat) / (den : Rat) ≠ 0 := by
    intro h0
    have hdNe : (den : Rat) ≠ 0 := cse_rat_ne_of_pos (Rat.natCast_pos.mpr hden)
    have hmul := congrArg (· * (den : Rat)) h0
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdNe, Rat.mul_one, Rat.zero_mul] at hmul
    rw [← Rat.intCast_zero] at hmul
    exact hc1Ne (Rat.intCast_inj.mp hmul)
  have h1 : qPolyNormalise [(c1 : Rat) / (den : Rat)] = [(c1 : Rat) / (den : Rat)] := by
    change (if (c1 : Rat) / (den : Rat) = 0 then [] else [(c1 : Rat) / (den : Rat)]) = _
    simp only [hq1Ne, ↓reduceIte]
  unfold qPolyOfZPoly
  simp only [List.map_cons, List.map_nil]
  change (match qPolyNormalise [(c1 : Rat) / (den : Rat)] with
    | [] => if (c0 : Rat) / (den : Rat) = 0 then [] else [(c0 : Rat) / (den : Rat)]
    | cs' => (c0 : Rat) / (den : Rat) :: cs') = _
  rw [h1]

private theorem qPolyOfZPoly_length_eq {cs : FmpzPoly} {den : Nat} (hden : 0 < den)
    (hNorm : zPolyIsNormal cs) : (qPolyOfZPoly cs den).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      have haNe : a ≠ 0 := by
        intro h0; subst h0; unfold zPolyIsNormal at hNorm
        change [0] = [] at hNorm; cases hNorm
      have hqNe : (a : Rat) / (den : Rat) ≠ 0 := by
        intro h0
        have hdNe : (den : Rat) ≠ 0 := cse_rat_ne_of_pos (Rat.natCast_pos.mpr hden)
        have hmul := congrArg (· * (den : Rat)) h0
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdNe, Rat.mul_one, Rat.zero_mul,
          ← Rat.intCast_zero] at hmul
        exact haNe (Rat.intCast_inj.mp hmul)
      unfold qPolyOfZPoly
      simp only
        [List.map_cons, List.map_nil, qPolyNormalise, hqNe, ↓reduceIte, List.length_singleton]
    | cons b bs =>
      have hNormR : zPolyIsNormal (b :: bs) := by
        unfold zPolyIsNormal at hNorm ⊢
        unfold zPolyNormalise at hNorm
        cases hEq : zPolyNormalise (b :: bs) with
        | nil =>
          rw [hEq] at hNorm
          by_cases ha0 : a = 0 <;> simp [ha0] at hNorm
        | cons r rs => rw [hEq] at hNorm; injection hNorm
      have hLenR := ih hNormR
      have hRNe : qPolyOfZPoly (b :: bs) den ≠ [] := by
        intro h0; rw [h0] at hLenR; simp at hLenR
      unfold qPolyOfZPoly at hRNe hLenR ⊢
      simp only [List.map_cons] at hRNe hLenR ⊢
      change
        (match qPolyNormalise (List.map (fun c : Int => (c : Rat) / (den : Rat)) (b :: bs)) with
        | [] => if (a : Rat) / (den : Rat) = 0 then [] else [(a : Rat) / (den : Rat)]
        | cs' => (a : Rat) / (den : Rat) :: cs').length = _
      cases hq : qPolyNormalise (List.map (fun c : Int => (c : Rat) / (den : Rat)) (b :: bs)) with
      | nil => exact absurd hq hRNe
      | cons r rs =>
        simp only [List.map_cons] at hq
        rw [hq] at hLenR; simp [List.length_cons, hLenR]

private theorem caSqrtDenest_br_compute (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hBrFromI64 : Γ.Has "br_from_i64" CaDeps.brFromI64OomSpec)
    (hBrAdd : Γ.Has "br_add" CaDeps.brAddOomSpec) (hBrSub : Γ.Has "br_sub" CaDeps.brSubOomSpec)
    (hBrMul : Γ.Has "br_mul" CaDeps.brMulOomSpec) (hBrDiv : Γ.Has "br_div" CaDeps.brDivOomSpec)
    (hBrSqrt : Γ.Has "ca_br_sqrt_exact" caBrSqrtExactFullSpec)
    (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec) (hI : Γ.Has "ca_i" caIFullSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec) (hCaSub : Γ.Has "ca_sub" caSubFullSpec)
    (hCaAdd : Γ.Has "ca_add" caAddFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr dBi aP bP dRP a2P b2P db2P normP cP hpP hmP twoP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {fi ei : Nat} {poly : FmpqPoly} {ent : CaExtEntry} {P : FmpzPoly} {zVal : CComplex}
    {qa qb : Rat} {d : Int} {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs) (hcsWf : cs.Wf L)
    (hwfX : CaElemWf cs (.nf fi poly)) (hDenD : BigInt.Denotes st0 dBi d)
    (hGetE : cs.exts[ei]? = some ent) (hKind : ent.kind = .qqbar P zVal)
    (hCont : ent.enc.contains zVal)
    (hRoot : evalZPolyC [-d, 0, 1] zVal = (0, 0))
    (hDenX : ∀ z, caDen cs.toRef (.nf fi poly) = some z →
      z = CComplex.cAdd (CReal.ofRat qa, 0) (CComplex.cMul zVal (CReal.ofRat qb, 0)))
    (hLoadX : ∀ {st' : PoolState} {m' : Mem 64} {F' : Mem 64 → Prop},
      st0.Extends st' →
        (CaCtxFullAt L ctx st' ar0 cs ⋆ CaUnaryPre L st' cs resPtr xPtr (.nf fi poly) R ⋆ F') m' →
      ∃ (cPtr denH h0 h1 : BitVec 64) (c0 c1 den : Int), 0 < den ∧
        qa = (c0 : Rat) / (den : Rat) ∧ qb = (c1 : Rat) / (den : Rat) ∧
        loadVal m' i64 (xPtr + 32#64) = some cPtr ∧ loadVal m' i64 (xPtr + 40#64) = some denH ∧
        loadVal m' i64 cPtr = some h0 ∧ loadVal m' i64 (cPtr + 8#64) = some h1 ∧
        BigInt.Denotes st' denH den ∧ BigInt.Denotes st' h0 c0 ∧ BigInt.Denotes st' h1 c1)
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ BigRat.Slot aP ⋆ BigRat.Slot bP ⋆ BigRat.Slot dRP ⋆
            BigRat.Slot a2P ⋆ BigRat.Slot b2P ⋆ BigRat.Slot db2P ⋆ BigRat.Slot normP ⋆
            BigRat.Slot cP ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.Slot twoP ⋆
            CaUnaryPre L st0 cs resPtr xPtr (.nf fi poly) R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z, caDen cs.toRef (.nf fi poly) = some z →
        caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (caSqrtDenestBrComputeExpr L.poolPtr L.arenaPtr ctx resPtr xPtr
        (L.extsPtr + BitVec.ofNat 64 (224 * ei)) dBi aP bP dRP a2P b2P db2P
        normP cP hpP hmP twoP) m0 := by
  dsimp only [caSqrtDenestBrComputeExpr, jnzZero]
  fsteps_straight
  obtain
    ⟨cPtr0, denH0, h0, _, c0, _, den0, hden0Pos, hqaEq, _, hldC0, hldD0, hldH0, _, hDenD0, hDenH0,
      _⟩ :=
    hLoadX (PoolState.Extends.refl st0)
      (fperm% hm0 :
        (CaCtxFullAt L ctx st0 ar0 cs ⋆ CaUnaryPre L st0 cs resPtr xPtr (.nf fi poly) R ⋆ _) m0)
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ :=
    caCtxFullAt_split_pool (fperm% hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ _) m0)
  let Unch1 := BigRat.Slot cP ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ Fp st0 ⋆
    CaUnaryPre L st0 cs resPtr xPtr (.nf fi poly) R ⋆ PExtra
  have hSpPB : (BiPool.At L.poolPtr st0 ⋆ BigRat.Slot aP ⋆ BigRat.Slot bP ⋆ BigRat.Slot dRP ⋆
      BigRat.Slot a2P ⋆ BigRat.Slot b2P ⋆ BigRat.Slot db2P ⋆ BigRat.Slot normP ⋆
      BigRat.Slot twoP ⋆ Unch1) m0 := by
    dsimp only [Unch1]; fperm hSpP
  have hFailP : ∀ (st' : PoolState) (P : Mem 64 → Prop) (m' : Mem 64), CaPoolStep st0 st' →
      (BiPool.At L.poolPtr st' ⋆ Unch1 ⋆ P) m' → Q (0#64, ()) m' := fun st' P m' hPS' hm' => by
    dsimp only [Unch1] at hm'
    fsep_apply [hMoP st0 st' _ hPS'.2, caUnaryPre_to_caFullSlot] at hm'
    exact hFail st' ar0 cs _ m' (CaStep.trans hStep0 (CaStep.of_pool hPS' hStep0.2.2.1))
      (fperm% (hReP st' _ m' (fperm% hm')))
  refine wp_ld hldC0 ?_; fsteps_straight
  refine wp_ld (by simpa only [show (0 : BitVec 64) * 8 = 0#64 by decide, BitVec.add_zero]
    using hldH0) ?_; fsteps_straight
  refine wp_ld hldD0 ?_
  refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, c0, den0, _, hStep0.1, hDenH0, hDenD0, fperm% hSpPB,
    fun rc1 st1 m1 hrc1 hst1 hExt1 => ?_⟩
  dsimp only; refine ⟨fun h11 hzd1 hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fguard; fsteps_straight
    have hPS01 : CaPoolStep st0 st1 := ⟨hst1, hExt1⟩
    rw [bigRat_mkNorm_eq_ofRat c0 den0 hzd1, ← hqaEq] at hm1
    have hm1S3 := by
      have s1 := hm1; dsimp only [Unch1] at s1
      fsep_apply [hMoP st0 st1 _ hExt1, caUnaryPre_mono hExt1 (CaCtxState.Extends.refl cs)] at s1
      exact hReP st1 _ m1 (fperm% s1)
    obtain
      ⟨cPtr1, denH1, _, h1, _, c1, den1, hden1Pos, _, hqbEq, hldC1, hldD1, _, hldH1, hDenD1, _,
        hDenH1⟩ :=
      hLoadX hExt1 (fperm% hm1S3 :
        (CaCtxFullAt L ctx st1 ar0 cs ⋆ CaUnaryPre L st1 cs resPtr xPtr (.nf fi poly) R ⋆ _) m1)
    refine wp_ld hldC1 ?_; fsteps_straight
    refine wp_ld (by simpa only [show (1 : BitVec 64) * 8 = 8#64 by decide] using hldH1) ?_
    fsteps_straight; refine wp_ld hldD1 ?_
    refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, c1, den1, _, hst1, hDenH1, hDenD1, fperm% hm1,
      fun rc2 st2 m2 hrc2 hst2 hExt2 => ?_⟩
    dsimp only; refine ⟨fun h12 hzd2 hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fguard; fsteps_straight
      have hPS02 : CaPoolStep st0 st2 := ⟨hst2, PoolState.Extends.trans hExt1 hExt2⟩
      rw [bigRat_mkNorm_eq_ofRat c1 den1 hzd2, ← hqbEq] at hm2
      refine wp_call_spec hBrFromI64 ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, _, hst2, fperm% hm2, fun rc3 st3 m3 hrc3 hPS3 => ?_⟩
      dsimp only; refine ⟨fun h13 hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fguard; fsteps_straight
        have hPS03 : CaPoolStep st0 st3 := ⟨hPS3.1, PoolState.Extends.trans hPS02.2 hPS3.2⟩
        have hTwo2 : ((2#64 : BitVec 64).toInt : Rat) = 2 := by decide
        rw [hTwo2] at hm3
        let Unch2 := BigRat.At st3 twoP (BigRat.ofRat 2) ⋆ Unch1
        have hm3B : (BigRat.Slot dRP ⋆
            (BiPool.At L.poolPtr st3 ⋆ BigRat.At st1 aP (BigRat.ofRat qa) ⋆
             BigRat.At st2 bP (BigRat.ofRat qb) ⋆ BigRat.Slot a2P ⋆ BigRat.Slot b2P ⋆
             BigRat.Slot db2P ⋆ BigRat.Slot normP ⋆ Unch2)) m3 := by
          dsimp only [Unch2]; fperm [BigRat.AtRat] hm3
        obtain ⟨mDR, mODR, huDR, hdDR, ⟨w0, w1, hDR⟩, hODR⟩ := sep_iff.mp hm3B
        have hm3DR := sep_iff.mpr ⟨mDR, mODR, huDR, hdDR, hDR, hODR⟩
        obtain ⟨hstDR1, hmDR1⟩ :=
          store_cell64 (m := m3) dBi (fperm% hm3DR : (cell64 dRP w0 ⋆ _) m3)
        refine wp_st hstDR1 ?_; generalize storeMem m3 i64 dRP dBi = ms1 at hmDR1 ⊢
        fsteps_straight
        obtain ⟨hstDR2, hmDR2⟩ :=
          store_cell64 3#64 (fperm% hmDR1 : (cell64 (dRP + 8#64) w1 ⋆ _) ms1)
        refine wp_st_imm hstDR2 ?_; generalize storeMem ms1 i64 (dRP + 8#64) 3#64 = ms2 at hmDR2 ⊢
        have hmDRAt : (BiPool.At L.poolPtr st3 ⋆ BigRat.AtRat st3 aP qa ⋆ BigRat.AtRat st3 bP qb ⋆
            BigRat.AtRat st3 dRP (d : Rat) ⋆ BigRat.Slot a2P ⋆ BigRat.Slot b2P ⋆
            BigRat.Slot db2P ⋆ BigRat.Slot normP ⋆ Unch2) ms2 := by
          obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (fperm% hmDR2 :
            ((cell64 dRP dBi ⋆ cell64 (dRP + 8#64) 3#64) ⋆ _) ms2)
          have hAtD : BigRat.AtRat st3 dRP (d : Rat) m1 := by
            refine ⟨dBi, 3#64, h1, ?_, ?_⟩
            · simpa only [BigRat.ofRat, Rat.num_intCast] using BigInt.Denotes.mono hPS03.2 hDenD
            · simp only [BigRat.ofRat, Rat.den_intCast]; exact cse_denotes_inline_one (st := st3)
          have s0 := sep_iff.mpr ⟨m1, m2, hu, hd, hAtD, h2⟩
          fsep_apply [BigRat.At.mono (PoolState.Extends.trans hExt2 hPS3.2) (p := aP),
            BigRat.At.mono hPS3.2 (p := bP)] at s0
          fperm [BigRat.AtRat] s0
        refine cse_br_bin_step hBrMul hPS3.1 trivial (caBrBin_sq_pre (fperm% hmDRAt))
          (fun st4 m4 hPS4 hm4 => hFailP st4 _ m4 ⟨hPS4.1, .trans hPS03.2 hPS4.2⟩ (fperm% hm4))
          fun st4 m4 hPS4 hm4 => ?_
        have hPS04 : CaPoolStep st0 st4 := ⟨hPS4.1, .trans hPS03.2 hPS4.2⟩
        fsep_apply [BigRat.AtRat.mono hPS4.2 (p := bP)] at hm4
        refine cse_br_bin_step hBrMul hPS4.1 trivial (caBrBin_sq_pre (fperm% hm4))
          (fun st5 m5 hPS5 hm5 => hFailP st5 _ m5 ⟨hPS5.1, .trans hPS04.2 hPS5.2⟩ (fperm% hm5))
          fun st5 m5 hPS5 hm5 => ?_
        have hPS05 : CaPoolStep st0 st5 := ⟨hPS5.1, .trans hPS04.2 hPS5.2⟩
        fsep_apply [BigRat.AtRat.mono (.trans hPS4.2 hPS5.2) (p := dRP)] at hm5
        refine cse_br_bin_step hBrMul hPS5.1 trivial (caBrBin_disj_pre (fperm% hm5))
          (fun st6 m6 hPS6 hm6 => hFailP st6 _ m6 ⟨hPS6.1, .trans hPS05.2 hPS6.2⟩ (fperm% hm6))
          fun st6 m6 hPS6 hm6 => ?_
        have hPS06 : CaPoolStep st0 st6 := ⟨hPS6.1, .trans hPS05.2 hPS6.2⟩
        fsep_apply [BigRat.AtRat.mono (.trans hPS5.2 hPS6.2) (p := a2P)] at hm6
        refine cse_br_bin_step hBrSub hPS6.1 trivial (caBrBin_disj_pre (fperm% hm6))
          (fun st7 m7 hPS7 hm7 => hFailP st7 _ m7 ⟨hPS7.1, .trans hPS06.2 hPS7.2⟩ (fperm% hm7))
          fun st7 m7 hPS7 hm7 => ?_
        have hPS07 : CaPoolStep st0 st7 := ⟨hPS7.1, .trans hPS06.2 hPS7.2⟩
        have hStep07 := CaStep.trans hStep0 (CaStep.of_pool hPS07 hStep0.2.2.1)
        let Dead := BigRat.AtRat st5 dRP (d : Rat) ⋆ BigRat.AtRat st6 a2P (qa * qa) ⋆
          BigRat.AtRat st5 b2P (qb * qb) ⋆ BigRat.AtRat st6 db2P ((d : Rat) * (qb * qb)) ⋆ PExtra
        have hm7Ctx : (CaCtxFullAt L ctx st7 ar0 cs ⋆ BigRat.Slot cP ⋆
            (fun mR => BigRatReads st7 mR normP (qa * qa - (d : Rat) * (qb * qb)) ∧
              (BigRat.AtRat st7 normP (qa * qa - (d : Rat) * (qb * qb)) ⋆
               BigRat.AtRat st7 aP qa ⋆ BigRat.AtRat st7 bP qb ⋆ BigRat.AtRat st7 twoP 2 ⋆
               BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
               CaUnaryPre L st7 cs resPtr xPtr (.nf fi poly) R ⋆ Dead) mR)) m7 := by
          have hE57 := PoolState.Extends.trans hPS5.2 (.trans hPS6.2 hPS7.2)
          have hE47 := PoolState.Extends.trans hPS4.2 hE57
          fsep_apply [hMoP st0 st7 _ hPS07.2] at hm7
          have s2 := hReP st7 _ m7 (fperm% hm7)
          fsep_apply [BigRat.AtRat.mono hE47 (p := aP), BigRat.AtRat.mono hE57 (p := bP),
            BigRat.At.mono hE47 (p := twoP),
            caUnaryPre_mono hPS07.2 (CaCtxState.Extends.refl cs)] at s2
          obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by
            dsimp only [Dead]; fperm [BigRat.AtRat] s2 :
            ((CaCtxFullAt L ctx st7 ar0 cs ⋆ BigRat.Slot cP) ⋆
             (BigRat.AtRat st7 normP (qa * qa - (d : Rat) * (qb * qb)) ⋆
              BigRat.AtRat st7 aP qa ⋆ BigRat.AtRat st7 bP qb ⋆ BigRat.AtRat st7 twoP 2 ⋆
              BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
              CaUnaryPre L st7 cs resPtr xPtr (.nf fi poly) R ⋆ Dead)) m7)
          exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (fperm% hO), hO⟩⟩
        refine wp_call_spec hBrSqrt ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st7, ar0, cs, qa * qa - (d : Rat) * (qb * qb), _, hPS7.1, hStep0.2.2.1,
          hm7Ctx, fun rc8 st8 qc m8 hrc8 hPS8 => ?_⟩
        dsimp only; refine ⟨fun h18 hqcNN hqcSq hm8 => ?_, fun h08 hm8 => ?_⟩
        · subst h18; fguard; fsteps_straight
          have hPS08 : CaPoolStep st0 st8 := ⟨hPS8.1, .trans hPS07.2 hPS8.2⟩
          have hStep08 := CaStep.trans hStep0 (CaStep.of_pool hPS08 hStep0.2.2.1)
          have hm8' : (CaCtxFullAt L ctx st8 ar0 cs ⋆ BigRat.AtRat st8 aP qa ⋆
              BigRat.AtRat st8 bP qb ⋆ BigRat.AtRat st8 cP qc ⋆ BigRat.Slot hpP ⋆
              BigRat.Slot hmP ⋆ BigRat.AtRat st8 twoP 2 ⋆
              CaUnaryPre L st8 cs resPtr xPtr (.nf fi poly) R ⋆
              (BigRat.AtRat st7 normP (qa * qa - (d : Rat) * (qb * qb)) ⋆ Dead)) m8 := by
            fsep_apply [BigRat.AtRat.mono hPS8.2 (p := aP), BigRat.AtRat.mono hPS8.2 (p := bP),
              BigRat.AtRat.mono hPS8.2 (p := twoP),
              caUnaryPre_mono hPS8.2 (CaCtxState.Extends.refl cs)] at hm8
            fperm hm8
          have hFail8 : Q (0#64, ()) m8 := by
            have s1 := hm8'; fsep_apply [caUnaryPre_to_caFullSlot] at s1
            exact hFail st8 ar0 cs _ m8 hStep08 (fperm% s1)
          obtain ⟨Fp8, hSpP8, _, _⟩ :=
            caCtxFullAt_split_pool (fperm% hm8' : (CaCtxFullAt L ctx st8 ar0 cs ⋆ _) m8)
          refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨st8, d, -1, _, hPS8.1, BigInt.Denotes.mono hPS08.2 hDenD,
            cse_denotes_inline_neg1, fperm% hSpP8, ?_⟩
          dsimp only; fsteps_straight; fbranch hdNeg1 hdNeNeg1
          · have hdEqM1 : d = -1 := cmpInt64_eq_zero_iff_se.mp hdNeg1
            have hNorm1 : qc * qc = qa * qa + qb * qb := by
              rw [hdEqM1, Rat.intCast_neg, Rat.intCast_one, Rat.neg_mul, Rat.one_mul,
                Rat.sub_eq_add_neg, Rat.neg_neg] at hqcSq
              exact hqcSq
            have hRoot1 : evalZPolyC [1, 0, 1] zVal = (0, 0) := by
              rwa [hdEqM1, show -(-1 : Int) = 1 by decide] at hRoot
            exact caSqrtDenest_case1 Γ hAlloc hBrAdd hBrSub hBrDiv hSqrtRat hI hCaMul
              hIsNeg hCaSub hCaAdd hCert hArbPos hAcbNeg hCopy hStep08 hcsWf hwfX
              hGetE hKind hCont hRoot1 hqcNN hNorm1 hDenX hm8' hFail hSucc
          · refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨st8, d, _, hPS8.1, BigInt.Denotes.mono hPS08.2 hDenD, fperm% hSpP8, ?_⟩
            dsimp only; fsteps_straight; fbranch hdNN hdNeg
            · have hdGe0 : 0 ≤ d := Int.not_lt.mp fun hlt => by
                simp only [hlt, ↓reduceIte] at hdNN; exact absurd hdNN (by decide)
              obtain ⟨aNumH, hldAN, hDenAN⟩ :=
                bigRatAtRat_load_num (fperm% hm8' : (BigRat.AtRat st8 aP qa ⋆ _) m8)
              refine wp_ld hldAN ?_; refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨st8, qa.num, _, hPS8.1, hDenAN, fperm% hSpP8, ?_⟩
              dsimp only; fsteps_straight; fbranch haNN haNeg
              · refine wp_ld hldAN ?_; fsteps_straight; fbranch haNz haZ
                · have hqaPos : 0 < qa := by
                    have haGe0 : 0 ≤ qa.num := Int.not_lt.mp fun hlt => by
                      simp only [hlt, ↓reduceIte] at haNN; exact absurd haNN (by decide)
                    have haNe0 : qa.num ≠ 0 := fun h =>
                      haNz ((bigInt_denotes_zero_iff_se hDenAN).mpr h)
                    exact cse_rat_pos_of_not_lt_ne
                      (fun h => absurd (rat_lt_zero_iff_num.mp h) (Int.not_lt.mpr haGe0))
                      (fun h => haNe0 (rat_eq_zero_iff_num.mp h))
                  exact caSqrtDenest_case2 Γ hAlloc hBrAdd hBrSub hBrDiv hIsNeg hSqrtRat
                    hCaSub hCaAdd hCert hArbPos hAcbNeg hCopy hStep08 hcsWf hwfX
                    hGetE hKind hCont hRoot hdGe0 hqaPos hqcNN hqcSq hDenX hm8' hFail hSucc
                · fsteps_straight; exact hFail8
              · fsteps_straight; exact hFail8
            · fsteps_straight; exact hFail8
        · subst h08; fguard; fsteps_straight
          fsep_apply [caUnaryPre_to_caFullSlot] at hm8
          exact hFail st8 ar0 cs _ m8
            (CaStep.trans hStep0 (CaStep.of_pool ⟨hPS8.1, .trans hPS07.2 hPS8.2⟩ hStep0.2.2.1))
            (fperm% hm8)
      · subst h03; fguard; fsteps_straight
        exact hFailP st3 _ m3 ⟨hPS3.1, .trans hPS02.2 hPS3.2⟩ (fperm% hm3)
    · subst h02; fguard; fsteps_straight
      exact hFailP st2 _ m2 ⟨hst2, .trans hExt1 hExt2⟩ (fperm% hm2)
  · subst h01; fguard; fsteps_straight
    exact hFailP st1 _ m1 ⟨hst1, hExt1⟩ (fperm% hm1)

theorem ca_sqrt_denest_nf_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hBrFromI64 : Γ.Has "br_from_i64" CaDeps.brFromI64OomSpec)
    (hBrAdd : Γ.Has "br_add" CaDeps.brAddOomSpec) (hBrSub : Γ.Has "br_sub" CaDeps.brSubOomSpec)
    (hBrMul : Γ.Has "br_mul" CaDeps.brMulOomSpec) (hBrDiv : Γ.Has "br_div" CaDeps.brDivOomSpec)
    (hBrSqrt : Γ.Has "ca_br_sqrt_exact" caBrSqrtExactFullSpec)
    (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec) (hI : Γ.Has "ca_i" caIFullSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec) (hCaSub : Γ.Has "ca_sub" caSubFullSpec)
    (hCaAdd : Γ.Has "ca_add" caAddFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec) :
    ∀ xs m Q X, caSqrtDenestNfFullSpec xs m Q X →
      Func.wp Γ ca_sqrt_denest_nf.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, _, hNotSp, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
    exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (fperm% hmF)
  have hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z, caDen cs.toRef x = some z → caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m' :=
    fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1 rfl hwfR hscR hDenR
        (fperm% hmF)
  have hRdX0 : CaReads st m xPtr x := by
    obtain ⟨mL, mO, rfl, hdO, hL, hO⟩ := sep_iff.mp (fperm% hm :
      (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m)
    exact caReadable_to_caReads_full (sep_iff.mpr ⟨mL, mO, rfl, hdO, hL,
      ⟨caUnaryPre_to_readable hO, hO⟩⟩)
  have hStepRefl : CaStep st st ar ar cs cs :=
    ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar,
     CaCtxState.Extends.refl cs, id, id⟩
  have hRet0 : Q (0#64, ()) m := by
    have s1 := hm; fsep_apply [caUnaryPre_to_caFullSlot] at s1
    exact hFail st ar cs emp m hStepRefl (fperm% s1)
  have hFieldKind : ∃ (fIdx kindW : BitVec 64),
      loadVal m i64 xPtr = some fIdx ∧
      loadVal m i64 (L.fieldsPtr + fIdx * 96#64) = some kindW ∧
      (kindW = 1#64 → ∃ fi poly, x = .nf fi poly ∧ fIdx = BitVec.ofNat 64 fi) := by
    obtain ⟨_, hUnp⟩ := caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    cases x with
    | special tag => exact absurd rfl (hNotSp tag)
    | rat q =>
      have h0Lt : 0 < cs.fields.length := (List.getElem?_eq_some_iff.mp hcsWf.2.2.2.2.1).1
      obtain ⟨_, hF0⟩ := caFieldArrayAt_split_se h0Lt
        (fperm% hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
      have hGet0 : cs.fields[0]'h0Lt = .qq :=
        Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans hcsWf.2.2.2.2.1)
      rw [hGet0, show BitVec.ofNat 64 (96 * 0) = 0#64 by decide, BitVec.add_zero] at hF0
      unfold CaFieldFullAt at hF0; dsimp only at hF0
      refine ⟨0#64, 0#64, hRdX0.1, ?_, fun h => absurd h (by decide)⟩
      rw [show (0#64 : BitVec 64) * 96#64 = 0#64 by decide, BitVec.add_zero]
      exact loadVal_cell64 (fperm% hF0)
    | mpolyQ fi Nx Dx =>
      obtain ⟨es, ideal, isVieta, sc, vp, hGetF, _, _, _, _, _⟩ := hwfX
      have hfiLt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
      obtain ⟨_, hF⟩ := caFieldArrayAt_split_se hfiLt
        (fperm% hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
      have hFEq : cs.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp :=
        Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
      rw [hFEq] at hF; unfold CaFieldFullAt at hF
      obtain ⟨mF, _, huF, hdF, ⟨_, _, _, _, _, _, _, hFCells⟩, _⟩ := sep_iff.mp hF
      refine ⟨BitVec.ofNat 64 fi, 2#64, hRdX0.1, ?_, fun h => absurd h (by decide)⟩
      rw [show BitVec.ofNat 64 fi * 96#64 = BitVec.ofNat 64 (96 * fi) from bv64_mul_96_se fi]
      exact loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
        (loadVal_cell64 (fperm% hFCells))
    | nf fi poly =>
      obtain ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, _⟩ := hwfX
      obtain ⟨_, hF⟩ := caFieldArrayAt_split_se hfiLt
        (fperm% hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
      have hFEq : cs.fields[fi]'hfiLt = .nf extIdx nfMod :=
        Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
      rw [hFEq] at hF; unfold CaFieldFullAt at hF
      obtain ⟨mF, _, huF, hdF, ⟨_, hFCells⟩, _⟩ := sep_iff.mp hF
      refine ⟨BitVec.ofNat 64 fi, 1#64, hRdX0.1, ?_, fun _ => ⟨fi, poly, rfl, rfl⟩⟩
      rw [show BitVec.ofNat 64 fi * 96#64 = BitVec.ofNat 64 (96 * fi) from bv64_mul_96_se fi]
      exact loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
        (loadVal_cell64 (fperm% hFCells))
  obtain ⟨fIdx, kindW, hldFIdx, hldKindW, hKindNf⟩ := hFieldKind
  dsimp only [Func.wp, ca_sqrt_denest_nf]
  change wp Γ Q X (caSqrtDenestOuterExpr ctx resPtr xPtr) m
  dsimp only [caSqrtDenestOuterExpr, jnzZero]
  fsteps_straight
  refine wp_ld (caCtxFullAt_load_fields (fperm% hm)) ?_
  refine wp_ld hldFIdx ?_; fsteps_straight
  refine wp_ld hldKindW ?_
  refine cse_jnz_ne_ret0 (fun _ => hRet0) fun hKind1 => ?_
  obtain ⟨fi, poly, rfl, rfl⟩ := hKindNf hKind1
  rw [bv64_mul_96_se]
  obtain ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, hNormPoly⟩ := hwfX
  obtain ⟨_, hUnp⟩ := caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  obtain ⟨_, hF⟩ := caFieldArrayAt_split_se hfiLt
    (fperm% hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  have hFEq : cs.fields[fi]'hfiLt = .nf extIdx nfMod :=
    Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
  rw [hFEq] at hF; unfold CaFieldFullAt at hF
  obtain ⟨mF, _, huF, hdF, ⟨extPtr, hFCells⟩, _⟩ := sep_iff.mp hF
  have hSubF : memSub mF m := by rw [← huF]; exact memSub_union_left hdF
  fsteps_straight
  obtain ⟨mX, hSubX, xcs, xden, hxDenPos, hxNormCs, _, _, hxPolyEq,
    xcPtr, xdenH, xhs, xcTail, _, hxLen, hxAllocLt, hxHsD, hxDenD, hxCells⟩ := hRdX0.2.2.2
  have hldXLen : loadVal m i64 (xPtr + 48#64) = some (BitVec.ofNat 64 xcs.length) := by
    have hv := loadVal_of_memSub hSubX
      (loadVal_cell64
        (fperm% hxCells :
          (cell64 (xPtr + 32#64 + 16#64) (BitVec.ofNat 64 xcs.length) ⋆ _) mX))
    rwa [show xPtr + 32#64 + 16#64 = xPtr + 48#64 by rw [BitVec.add_assoc]; rfl] at hv
  refine wp_ld hldXLen ?_
  refine cse_jnz_ne_ret0 (fun _ => hRet0) fun hLenEq2 => ?_
  have hxCsLen2 : xcs.length = 2 := by
    have h1 := congrArg BitVec.toNat hLenEq2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cse_len_lt64_of_alloc58 hxLen hxAllocLt),
      show (2 : BitVec 64).toNat = 2 from rfl] at h1; exact h1
  rcases xcs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hxCsLen2
  let qa : Rat := (c0 : Rat) / (xden : Rat)
  let qb : Rat := (c1 : Rat) / (xden : Rat)
  have hPolyDef : poly = [qa, qb] := by
    rw [hxPolyEq]; exact qPolyOfZPoly_pair hxDenPos hxNormCs
  have hFWf := hcsWf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hGetF)
  obtain ⟨P, zVal, ent, hGetE, hKindE, _, _, _⟩ := hFWf.2
  have hExtLt : extIdx < cs.exts.length := (List.getElem?_eq_some_iff.mp hGetE).1
  have hldExtPtr : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) =
    some extPtr :=
    loadVal_of_memSub hSubF (loadVal_cell64 (fperm% hFCells))
  have hldExt0 : loadVal m i64 extPtr = some (BitVec.ofNat 64 extIdx) := by
    obtain ⟨mA, mOA, huA, hdA, hA, _⟩ := sep_iff.mp
      (fperm% hFCells : (array64 extPtr [BitVec.ofNat 64 extIdx] ⋆ _) mF)
    simp only [array64] at hA
    exact loadVal_of_memSub (memSub_trans (by rw [← huA]; exact memSub_union_left hdA) hSubF)
      (loadVal_cell64 (fperm% hA))
  fsteps_straight
  refine wp_ld (caCtxFullAt_load_exts (fperm% hm)) ?_; fsteps_straight
  refine wp_ld hldExtPtr ?_; fsteps_straight
  refine wp_ld (by simpa only [show (0 : BitVec 64) * 8 = 0#64 by decide, BitVec.add_zero]
    using hldExt0) ?_; fsteps_straight
  rw [bv64_mul_224_se]
  obtain ⟨_, hE⟩ := caExtArrayAt_split_se hExtLt
    (fperm% hUnp : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  have hEEq : cs.exts[extIdx]'hExtLt = ent :=
    Option.some.inj ((List.getElem?_eq_getElem hExtLt).symm.trans hGetE)
  rw [hEEq] at hE; unfold CaExtFullAt at hE
  rw [hKindE] at hE; dsimp only [caExtTag] at hE
  obtain ⟨mE, mOE, huE, hdE, ⟨_, _, hECells⟩, _⟩ := sep_iff.mp hE
  have hSubE : memSub mE m := by rw [← huE]; exact memSub_union_left hdE
  refine wp_ld (loadVal_of_memSub hSubE (loadVal_cell64 (fperm% hECells))) ?_
  refine cse_jnz_ne_ret0 (fun _ => hRet0) fun _ => ?_; fsteps_straight
  obtain ⟨mP, mOP, huP, hdP, ⟨hNormP, pcPtr, phs, pcTail, hpLen, hpAllocLt, hpHsD, hpCells⟩, _⟩ :=
    sep_iff.mp
      (fperm% hECells :
        (FmpzPolyAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx) + 32#64) P ⋆ _) mE)
  have hSubP : memSub mP m := memSub_trans (by rw [← huP]; exact memSub_union_left hdP) hSubE
  have hldPLen : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx) + 40#64) =
      some (BitVec.ofNat 64 P.length) := by
    have hv := loadVal_of_memSub hSubP (loadVal_cell64 (fperm% hpCells :
      (cell64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx) + 32#64 + 8#64)
        (BitVec.ofNat 64 P.length) ⋆ _) mP))
    rwa [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 by decide] at hv
  refine wp_ld hldPLen ?_
  refine cse_jnz_ne_ret0 (fun _ => hRet0) fun hPEq3 => ?_
  have hPLen3 : P.length = 3 := by
    have h1 := congrArg BitVec.toNat hPEq3
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cse_len_lt64_of_alloc58 hpLen hpAllocLt),
      show (3 : BitVec 64).toNat = 3 from rfl] at h1; exact h1
  rcases P with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> simp at hPLen3
  rcases phs with _ | ⟨ph0, _ | ⟨ph1, _ | ⟨ph2, _ | _⟩⟩⟩ <;> simp at hpLen
  obtain ⟨hDenP0, hDenP1, hDenP2, _⟩ := hpHsD
  have hldPC : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx) + 32#64) = some pcPtr :=
    loadVal_of_memSub hSubP (loadVal_cell64 (fperm% hpCells))
  obtain ⟨mAP, mOAP, huAP, hdAP, hAP, _⟩ := sep_iff.mp (fperm% hpCells :
    (array64 pcPtr ([ph0, ph1, ph2] ++ pcTail) ⋆ _) mP)
  simp only [List.cons_append, List.nil_append, array64, BitVec.add_assoc] at hAP
  have hSubAP : memSub mAP m := memSub_trans (by rw [← huAP]; exact memSub_union_left hdAP) hSubP
  have hldP0 : loadVal m i64 pcPtr = some ph0 :=
    loadVal_of_memSub hSubAP (loadVal_cell64 (fperm% hAP))
  have hldP1 : loadVal m i64 (pcPtr + 8#64) = some ph1 :=
    loadVal_of_memSub hSubAP (loadVal_cell64 (fperm% hAP))
  have hldP2 : loadVal m i64 (pcPtr + 16#64) = some ph2 :=
    loadVal_of_memSub hSubAP (loadVal_cell64 (fperm% hAP))
  fsteps_straight
  refine wp_ld (caCtxFullAt_load_poly (fperm% hm)) ?_
  refine wp_ld (caCtxFullAt_load_pool (fperm% hm)) ?_; fsteps_straight
  refine wp_ld hldPC ?_; fsteps_straight
  refine wp_ld (by simpa only [show (1 : BitVec 64) * 8 = 8#64 by decide] using hldP1) ?_
  refine cse_jnz_ne_ret0 (fun _ => hRet0) fun hp1Z => ?_
  have hp1Eq0 : p1 = 0 := (bigInt_denotes_zero_iff_se hDenP1).mp hp1Z
  subst hp1Eq0
  fsteps_straight; refine wp_ld hldPC ?_; fsteps_straight
  refine wp_ld (by simpa only [show (2 : BitVec 64) * 8 = 16#64 by decide] using hldP2) ?_
  obtain ⟨Fp0, hSpP0, hMoP0, hReP0⟩ :=
    caCtxFullAt_split_pool (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, p2, 1, _, hst, hDenP2, cse_denotes_inline_one, fperm% hSpP0, ?_⟩
  dsimp only; fsteps_straight
  fbranch hp2Ne1 hp2Eq1; · fsteps_straight; exact hRet0
  have hp2E1 : p2 = 1 := cmpInt64_eq_zero_iff_se.mp hp2Eq1
  subst hp2E1
  fsteps_straight; refine wp_ld hldPC ?_; fsteps_straight
  refine wp_ld (by simpa only [show (0 : BitVec 64) * 8 = 0#64 by decide, BitVec.add_zero]
    using hldP0) ?_
  refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
  refine
    ⟨st, p0, _, hst, hDenP0, fperm% hSpP0, fun dBi st1 m1 hst1 hExt1 hNegRes hm1 => ?_⟩
  dsimp only
  have hPS1 : CaPoolStep st st1 := ⟨hst1, hExt1⟩
  have hm1Ctx : (CaCtxFullAt L ctx st1 ar cs ⋆
      CaUnaryPre L st1 cs resPtr xPtr (.nf fi poly) R) m1 := by
    fsep_apply [hMoP0 st st1 _ hExt1, caUnaryPre_mono hExt1 (CaCtxState.Extends.refl cs)] at hm1
    exact fperm% (hReP0 st1 _ m1 (fperm% hm1))
  refine cse_jnz0 (fun _ => by
    fsep_apply [caUnaryPre_to_caFullSlot] at hm1Ctx
    exact hFail st1 ar cs emp m1 (CaStep.of_pool hPS1 har) (fperm% hm1Ctx)) fun hdbNz => ?_
  rcases hNegRes with h0 | hDenD
  · exact absurd h0 hdbNz
  fsteps_straight
  refine wp_ld (caCtxFullAt_load_poly (fperm% hm1Ctx)) ?_; fsteps_straight
  refine wp_ld (caCtxFullAt_load_arena (fperm% hm1Ctx)) ?_
  refine cse_alloc11_slots hAlloc har hm1Ctx
    (fun ar' P m' har' hE' hm' => by
      have s1 := hm'; fsep_apply [caUnaryPre_to_caFullSlot] at s1
      exact hFail st1 ar' cs _ m' (CaStep.of_poly ⟨hst1, hExt1, har', hE'⟩) (fperm% s1))
    fun aP bP dRP a2P b2P db2P normP cP hpP hmP twoP ar11 mA11 har11 hEAll hm11Sl => ?_
  have hStep11 : CaStep st st1 ar ar11 cs cs := CaStep.of_poly ⟨hst1, hExt1, har11, hEAll⟩
  have heWf := hcsWf.2.2.2.2.2.1 extIdx hExtLt; rw [hEEq] at heWf
  have hContE : ent.enc.contains zVal := by
    have h1 := heWf.2.1; rw [hKindE] at h1; exact h1
  have hRootE : evalZPolyC [-(-p0), 0, 1] zVal = (0, 0) := by
    have h1 := heWf.1; rw [hKindE] at h1
    simpa only [Int.neg_neg] using h1.2
  have hDenX : ∀ z, caDen cs.toRef (.nf fi poly) = some z →
      z = CComplex.cAdd (CReal.ofRat qa, 0) (CComplex.cMul zVal (CReal.ofRat qb, 0)) := by
    intro z hz
    simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some,
      CaFieldEntry.toRef, CaFieldRef.env, hGetE, hKindE, hPolyDef, evalQPolyC, CaExtKind.denote,
      List.getElem?_cons_zero] at hz
    rw [← Option.some.inj hz]
    exact CComplex.ext
      (by dsimp only [CComplex.cAdd, CComplex.cMul]
          simp only [CReal.mul_zero, CReal.sub_zero, CReal.add_zero])
      (by dsimp only [CComplex.cAdd, CComplex.cMul]
          simp only [CReal.mul_zero, CReal.sub_zero, CReal.add_zero, CReal.zero_add])
  have hLoadX : ∀ {st' : PoolState} {m' : Mem 64} {F' : Mem 64 → Prop},
      st1.Extends st' →
        (CaCtxFullAt L ctx st' ar11 cs ⋆
          CaUnaryPre L st' cs resPtr xPtr (.nf fi poly) R ⋆ F') m' →
      ∃ (cPtr denH h0 h1 : BitVec 64) (c0' c1' den' : Int), 0 < den' ∧
        qa = (c0' : Rat) / (den' : Rat) ∧ qb = (c1' : Rat) / (den' : Rat) ∧
        loadVal m' i64 (xPtr + 32#64) = some cPtr ∧ loadVal m' i64 (xPtr + 40#64) = some denH ∧
        loadVal m' i64 cPtr = some h0 ∧ loadVal m' i64 (cPtr + 8#64) = some h1 ∧
        BigInt.Denotes st' denH den' ∧ BigInt.Denotes st' h0 c0' ∧ BigInt.Denotes st' h1 c1' := by
    intro st' m' F' _ hm'
    have hRd' : CaReads st' m' xPtr (.nf fi poly) := by
      obtain ⟨mL, mO, rfl, hdO, hL, _⟩ := sep_iff.mp (fperm% hm' :
        ((CaCtxFullAt L ctx st' ar11 cs ⋆ CaUnaryPre L st' cs resPtr xPtr (.nf fi poly) R) ⋆ _) m')
      obtain ⟨mC, mU, rfl, hdCU, hC, hU⟩ := sep_iff.mp hL
      exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full
        (sep_iff.mpr ⟨mC, mU, rfl, hdCU, hC, ⟨caUnaryPre_to_readable hU, hU⟩⟩))
    obtain ⟨mX', hSubX', cs', den', hDenPos', hNorm', _, _, hPolyEq',
      cPtr', denH', hs', cTail', _, hLen', _, hHsD', hDenD', hCells'⟩ := hRd'.2.2.2
    have hCsLen' : cs'.length = 2 := by
      have h1 := qPolyOfZPoly_length_eq hDenPos' hNorm'
      rw [← hPolyEq', hPolyDef] at h1; exact h1.symm
    rcases cs' with _ | ⟨c0', _ | ⟨c1', _ | _⟩⟩ <;> simp at hCsLen'
    rcases hs' with _ | ⟨h0', _ | ⟨h1', _ | _⟩⟩ <;> simp at hLen'
    obtain ⟨hDen0', hDen1', _⟩ := hHsD'
    have hPairEq := qPolyOfZPoly_pair hDenPos' hNorm'; rw [← hPolyEq', hPolyDef] at hPairEq
    injection hPairEq with hqa' htl'; injection htl' with hqb' _
    obtain ⟨mArr', _, huArr', hdArr', hArr', _⟩ := sep_iff.mp (fperm% hCells' :
      (array64 cPtr' ([h0', h1'] ++ cTail') ⋆ _) mX')
    simp only [List.cons_append, List.nil_append, array64] at hArr'
    have hSubArr' := memSub_trans (by rw [← huArr']; exact memSub_union_left hdArr') hSubX'
    have hldD' : loadVal m' i64 (xPtr + 40#64) = some denH' := by
      have hv := loadVal_of_memSub hSubX' (loadVal_cell64 (fperm% hCells' :
        (cell64 (xPtr + 32#64 + 8#64) denH' ⋆ _) mX'))
      rwa [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 by decide] at hv
    exact ⟨cPtr', denH', h0', h1', c0', c1', (den' : Int), Int.natCast_pos.mpr hDenPos',
      by simpa only [Rat.intCast_natCast] using hqa',
      by simpa only [Rat.intCast_natCast] using hqb',
      loadVal_of_memSub hSubX' (loadVal_cell64 (fperm% hCells')), hldD',
      loadVal_of_memSub hSubArr' (loadVal_cell64 (fperm% hArr')),
      loadVal_of_memSub hSubArr' (loadVal_cell64 (fperm% hArr')), hDenD', hDen0', hDen1'⟩
  exact caSqrtDenest_br_compute Γ hCmp hIsNeg hAlloc hBrNorm hBrFromI64 hBrAdd hBrSub hBrMul
    hBrDiv hBrSqrt hSqrtRat hI hCaMul hCaSub hCaAdd hCert hArbPos hAcbNeg hCopy hStep11 hcsWf
    ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, hNormPoly⟩ hDenD hGetE hKindE hContE hRootE hDenX hLoadX
    hm11Sl hFail hSucc

#assert_std3 ca_sqrt_denest_nf_wp

end

end LeanQbe.T.Examples.Flint.Proofs
