/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Wire
public import LeanQbe.T.Logic.Arith

/-!
# `GrindCheckers.CommRing.Spec`: Monomial, Polynomial, and Tagged-BigNum Semantics

Pure algebraic specifications shared by Profile A (`BitVec 64`, native `u64`) and Profile B
(general `[Lean.Grind.CommRing α]` with tagged `i63` fast path + `LcnfC0BigNum` fallback):

* Monomial words `(var << 32) | pow` in an append-only `u64` `mon_pool` (`monSlice`, `MonValid`,
  `monWordsDen`, append-only invariance, and monomial merge-multiplication soundness).
* Profile A polynomials (`polyDenA` over `BitVec 64`) with permutation, negation, combination,
  and Cartesian-product distribution lemmas.
* Profile B tagged `i63` + `LcnfC0BigNum` coefficients (`coefVal`, `CoefValid`, append-only
  `bn_pool` invariance, canonical-zero `c = 1#64 ↔ coefVal = 0`) and `polyDenB` over ANY
  `[Lean.Grind.CommRing α]`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind Lean.Grind.CommRing
open LeanQbe.T

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## 1. Monomial Pool Semantics (Shared by Profile A and Profile B) -/

/-- Variable index stored in the upper 32 bits of a monomial factor word. -/
abbrev monWordVar (w : BitVec 64) : Nat := (w >>> 32).toNat

/-- Exponent stored in the lower 32 bits of a monomial factor word. -/
abbrev monWordPow (w : BitVec 64) : Nat := (w &&& 0xFFFFFFFF#64).toNat

/-- Pack `(var, pow)` (`< 2^32`) into a 64-bit monomial factor word `(var << 32) | pow`. -/
abbrev packMonWord (v p : BitVec 64) : BitVec 64 := (v <<< 32) ||| p

/-- Denotation of a single monomial factor word `x_v ^ p`. -/
noncomputable def monWordDen {α : Type} [Semiring α] (ctx : Context α) (w : BitVec 64) : α :=
  ctx.get (monWordVar w) ^ (monWordPow w)

/-- Denotation of a list of monomial factor words as their product. -/
noncomputable def monWordsDen {α : Type} [Semiring α] (ctx : Context α) :
    List (BitVec 64) → α
  | [] => 1
  | w :: t => monWordDen ctx w * monWordsDen ctx t

/-- Factor word slice stored in `pool` at offset `off` (`pool[off]` is the length). -/
def monSlice (pool : List (BitVec 64)) (off : Nat) : List (BitVec 64) :=
  (pool.drop (off + 1)).take (pool.getD off 0#64).toNat

/-- Monomial handle `off` is well-formed within prefix `pool[0..top)`. -/
def MonValid (pool : List (BitVec 64)) (top : Nat) (off : Nat) : Prop :=
  off < top ∧ top ≤ pool.length ∧ off + 1 + (pool.getD off 0#64).toNat ≤ top

theorem list_take_drop_prefix {α : Type} {l l' : List α} {top a n : Nat}
    (hpref : l'.take top = l.take top) (ha : a + n ≤ top) (hl : top ≤ l.length)
    (hl' : top ≤ l'.length) :
    (l'.drop a).take n = (l.drop a).take n := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro i hi1 hi2
    simp only [List.length_take, List.length_drop] at hi1
    simp only [List.getElem_take, List.getElem_drop]
    have hlt : a + i < top := by omega
    have h1 : (l'.take top)[a + i]'(by simp [List.length_take]; omega) =
        (l.take top)[a + i]'(by simp [List.length_take]; omega) := by
      congr 1
    simpa only [List.getElem_take] using h1

theorem list_getD_prefix {α : Type} (d : α) {l l' : List α} {top i : Nat}
    (hpref : l'.take top = l.take top) (hi : i < top) (hl : top ≤ l.length)
    (hl' : top ≤ l'.length) :
    l'.getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < l'.length),
    List.getElem?_eq_getElem (by omega : i < l.length), Option.getD_some]
  have h1 : (l'.take top)[i]'(by simp [List.length_take]; omega) =
      (l.take top)[i]'(by simp [List.length_take]; omega) := by
    congr 1
  simpa only [List.getElem_take] using h1

/-- Append-only `mon_pool` preserves `MonValid` and `monSlice`. -/
theorem monValid_prefix {pool pool' : List (BitVec 64)} {top top' off : Nat}
    (hpref : pool'.take top = pool.take top) (htop : top ≤ top') (hlen : top' ≤ pool'.length)
    (hv : MonValid pool top off) :
    MonValid pool' top' off ∧ monSlice pool' off = monSlice pool off := by
  rcases hv with ⟨hoff, hpl, hend⟩
  have hlenEq : pool'.getD off 0#64 = pool.getD off 0#64 :=
    list_getD_prefix 0#64 hpref hoff hpl (by omega)
  refine ⟨⟨by omega, hlen, by rw [hlenEq]; omega⟩, ?_⟩
  unfold monSlice
  rw [hlenEq]
  exact list_take_drop_prefix hpref hend hpl (by omega)

theorem monWordsDen_append {α : Type} [Semiring α] (ctx : Context α)
    (a b : List (BitVec 64)) :
    monWordsDen ctx (a ++ b) = monWordsDen ctx a * monWordsDen ctx b := by
  induction a with
  | nil => simp [monWordsDen, Semiring.one_mul]
  | cons w t ih =>
    simp only [List.cons_append, monWordsDen, ih, Semiring.mul_assoc]

theorem monWordsDen_singleton {α : Type} [Semiring α] (ctx : Context α) (w : BitVec 64) :
    monWordsDen ctx [w] = monWordDen ctx w := by
  simp [monWordsDen, Semiring.mul_one]

theorem bv64_pack_or_eq_add (v p : BitVec 64) (hv : v.toNat < 2 ^ 32) (hp : p.toNat < 2 ^ 32) :
    ((v <<< 32) ||| p).toNat = v.toNat * 2 ^ 32 + p.toNat := by
  have hshl : (v <<< 32).toNat = v.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hand : ((v <<< 32) &&& p) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hj : j < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [hj]
    · have htb : p.getLsbD j = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [htb, Bool.and_false]
  have hor : (v <<< 32) ||| p = (v <<< 32) + p :=
    (BitVec.add_eq_or_of_and_eq_zero (x := v <<< 32) (y := p) hand).symm
  rw [hor, BitVec.toNat_add, hshl, Nat.mod_eq_of_lt (by omega)]

theorem monWordVar_pack (v p : BitVec 64) (hv : v.toNat < 2 ^ 32) (hp : p.toNat < 2 ^ 32) :
    monWordVar (packMonWord v p) = v.toNat := by
  unfold monWordVar packMonWord
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv64_pack_or_eq_add v p hv hp]
  rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hp, Nat.add_zero]

theorem monWordPow_pack (v p : BitVec 64) (hv : v.toNat < 2 ^ 32) (hp : p.toNat < 2 ^ 32) :
    monWordPow (packMonWord v p) = p.toNat := by
  unfold monWordPow packMonWord
  rw [BitVec.toNat_and, bv64_pack_or_eq_add v p hv hp]
  change (v.toNat * 2 ^ 32 + p.toNat) &&& (2 ^ 32 - 1) = p.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]

theorem monWordDen_pow_add {α : Type} [Semiring α] (ctx : Context α) (w1 w2 : BitVec 64)
    (hvar : w1 >>> 32 = w2 >>> 32)
    (hfit : monWordPow w1 + monWordPow w2 < 2 ^ 32) :
    monWordDen ctx (packMonWord (w1 >>> 32) (BitVec.ofNat 64 (monWordPow w1 + monWordPow w2))) =
      monWordDen ctx w1 * monWordDen ctx w2 := by
  have hv_lt : (w1 >>> 32).toNat < 2 ^ 32 := by bv_omega
  have hp_lt : (BitVec.ofNat 64 (monWordPow w1 + monWordPow w2)).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit
  unfold monWordDen
  rw [monWordVar_pack _ _ hv_lt hp_lt, monWordPow_pack _ _ hv_lt hp_lt,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change ctx.get (monWordVar w1) ^ (monWordPow w1 + monWordPow w2) =
    ctx.get (monWordVar w1) ^ monWordPow w1 * ctx.get (monWordVar w2) ^ monWordPow w2
  have hvEq : monWordVar w1 = monWordVar w2 := congrArg BitVec.toNat hvar
  rw [← hvEq]
  exact Semiring.pow_add (ctx.get (monWordVar w1)) (monWordPow w1) (monWordPow w2)

/-- Merge step (take left) preserves product denotation in any `CommSemiring`. -/
theorem monWordsDen_merge_left {α : Type} [CommSemiring α] (ctx : Context α)
    (out a b : List (BitVec 64)) (w : BitVec 64) :
    monWordsDen ctx (out ++ [w]) * (monWordsDen ctx a * monWordsDen ctx b) =
      monWordsDen ctx out * (monWordsDen ctx (w :: a) * monWordsDen ctx b) := by
  rw [monWordsDen_append, monWordsDen_singleton]
  simp only [monWordsDen, Semiring.mul_assoc]

/-- Merge step (take right) preserves product denotation in any `CommSemiring`. -/
theorem monWordsDen_merge_right {α : Type} [CommSemiring α] (ctx : Context α)
    (out a b : List (BitVec 64)) (w : BitVec 64) :
    monWordsDen ctx (out ++ [w]) * (monWordsDen ctx a * monWordsDen ctx b) =
      monWordsDen ctx out * (monWordsDen ctx a * monWordsDen ctx (w :: b)) := by
  rw [monWordsDen_append, monWordsDen_singleton]
  simp only [monWordsDen, Semiring.mul_assoc]
  congr 1
  rw [← Semiring.mul_assoc (monWordDen ctx w), CommSemiring.mul_comm (monWordDen ctx w),
    Semiring.mul_assoc]

/-- Merge step (equal variable, add exponents) preserves product denotation in any `CommSemiring`.
  -/
theorem monWordsDen_merge_both {α : Type} [CommSemiring α] (ctx : Context α)
    (out a b : List (BitVec 64)) (w1 w2 : BitVec 64)
    (hvar : w1 >>> 32 = w2 >>> 32)
    (hfit : monWordPow w1 + monWordPow w2 < 2 ^ 32) :
    let w12 := packMonWord (w1 >>> 32) (BitVec.ofNat 64 (monWordPow w1 + monWordPow w2))
    monWordsDen ctx (out ++ [w12]) * (monWordsDen ctx a * monWordsDen ctx b) =
      monWordsDen ctx out * (monWordsDen ctx (w1 :: a) * monWordsDen ctx (w2 :: b)) := by
  intro w12
  rw [monWordsDen_append, monWordsDen_singleton, monWordDen_pow_add ctx w1 w2 hvar hfit]
  simp only [monWordsDen, Semiring.mul_assoc]
  congr 1; congr 1
  rw [← Semiring.mul_assoc (monWordDen ctx w2), CommSemiring.mul_comm (monWordDen ctx w2),
    Semiring.mul_assoc]

theorem monWordsDen_unit {α : Type} [Semiring α] (ctx : Context α)
    (pool : List (BitVec 64)) (off : Nat) (h0 : pool.getD off 0#64 = 0#64) :
    monWordsDen ctx (monSlice pool off) = 1 := by
  unfold monSlice
  rw [h0]
  rfl

theorem monWordsDen_single_var {α : Type} [Semiring α] (ctx : Context α)
    (pool : List (BitVec 64)) (off : Nat) (v : Nat) (hv : v < 2 ^ 32)
    (h1 : pool.getD off 0#64 = 1#64)
    (h2 : off + 1 < pool.length)
    (hw : pool.getD (off + 1) 0#64 = packMonWord (BitVec.ofNat 64 v) 1#64) :
    monWordsDen ctx (monSlice pool off) = ctx.get v := by
  unfold monSlice
  rw [h1]
  have htake : (pool.drop (off + 1)).take 1 = [pool[off + 1]'h2] := by
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop]; omega
    · intro i hi1 hi2
      simp only [List.length_singleton] at hi2
      have hi0 : i = 0 := by omega
      subst hi0
      simp
  change monWordsDen ctx ((pool.drop (off + 1)).take 1) = ctx.get v
  rw [htake, monWordsDen_singleton]
  have hget : pool[off + 1]'h2 = packMonWord (BitVec.ofNat 64 v) 1#64 := by
    rw [← hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  rw [hget]
  unfold monWordDen
  have hv_lt : (BitVec.ofNat 64 v).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hv
  have hp_lt : (1#64 : BitVec 64).toNat < 2 ^ 32 := by decide
  rw [monWordVar_pack _ _ hv_lt hp_lt, monWordPow_pack _ _ hv_lt hp_lt,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact Semiring.pow_one (ctx.get v)

/-! ## 2. Polynomial Term Slices & Profile A (`BitVec 64`) Semantics -/

/-- Extract a slice of `len` `(mon_off, coef)` term pairs starting at `base`. -/
def polySlice (tmon tcoef : List (BitVec 64)) (base len : Nat) :
    List (BitVec 64 × BitVec 64) :=
  ((tmon.drop base).take len).zip ((tcoef.drop base).take len)

/-- All monomial handles in a term list are valid in `pool[0..top)`. -/
def TermsMonValid (pool : List (BitVec 64)) (top : Nat)
    (ts : List (BitVec 64 × BitVec 64)) : Prop :=
  ∀ t ∈ ts, MonValid pool top t.1.toNat

/-- Profile A (`BitVec 64` native wrapping `u64`) polynomial denotation. -/
noncomputable def polyDenA (ctx : Context (BitVec 64)) (pool : List (BitVec 64)) :
    List (BitVec 64 × BitVec 64) → BitVec 64
  | [] => 0#64
  | (moff, c) :: t => c * monWordsDen ctx (monSlice pool moff.toNat) + polyDenA ctx pool t

theorem polyDenA_append (ctx : Context (BitVec 64)) (pool : List (BitVec 64))
    (a b : List (BitVec 64 × BitVec 64)) :
    polyDenA ctx pool (a ++ b) = polyDenA ctx pool a + polyDenA ctx pool b := by
  induction a with
  | nil => simp [polyDenA]
  | cons p t ih =>
    rcases p with ⟨m, c⟩
    simp only [List.cons_append, polyDenA, ih, BitVec.add_assoc]

theorem polyDenA_perm (ctx : Context (BitVec 64)) (pool : List (BitVec 64))
    {a b : List (BitVec 64 × BitVec 64)} (hp : a.Perm b) :
    polyDenA ctx pool a = polyDenA ctx pool b := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rcases x with ⟨m, c⟩
    simp only [polyDenA, ih]
  | swap x y l =>
    rcases x with ⟨mx, cx⟩
    rcases y with ⟨my, cy⟩
    simp only [polyDenA]
    rw [← BitVec.add_assoc, BitVec.add_comm (cy * _), BitVec.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem polyDenA_neg (ctx : Context (BitVec 64)) (pool : List (BitVec 64))
    (a : List (BitVec 64 × BitVec 64)) :
    polyDenA ctx pool (a.map fun p => (p.1, -p.2)) = - polyDenA ctx pool a := by
  induction a with
  | nil => simp [polyDenA]
  | cons p t ih =>
    rcases p with ⟨m, c⟩
    simp only [List.map_cons, polyDenA, ih]
    rw [Ring.neg_mul, AddCommGroup.neg_add]

theorem polyDenA_prefix (ctx : Context (BitVec 64))
    {pool pool' : List (BitVec 64)} {top top' : Nat}
    (hpref : pool'.take top = pool.take top) (htop : top ≤ top') (hlen : top' ≤ pool'.length)
    {ts : List (BitVec 64 × BitVec 64)} (hv : TermsMonValid pool top ts) :
    TermsMonValid pool' top' ts ∧ polyDenA ctx pool' ts = polyDenA ctx pool ts := by
  induction ts with
  | nil => exact ⟨(fun _ h => nomatch h), rfl⟩
  | cons p t ih =>
    rcases p with ⟨m, c⟩
    have hvHead : MonValid pool top m.toNat := hv (m, c) List.mem_cons_self
    have hvTail : TermsMonValid pool top t := fun x hx => hv x (.tail _ hx)
    obtain ⟨hvHead', hms⟩ := monValid_prefix hpref htop hlen hvHead
    obtain ⟨hvTail', hden⟩ := ih hvTail
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxt
      · exact hvHead'
      · exact hvTail' x hxt
    · simp only [polyDenA, hms, hden]

theorem polyDenA_const (ctx : Context (BitVec 64)) (pool : List (BitVec 64)) (c : BitVec 64)
    (h0 : pool.getD 0 0#64 = 0#64) :
    polyDenA ctx pool [(0#64, c)] = c := by
  simp only [polyDenA, BitVec.toNat_ofNat, Nat.zero_mod, monWordsDen_unit ctx pool 0 h0]
  rw [BitVec.add_zero]
  exact Semiring.mul_one c

theorem bv64_denoteInt56K_eq_sshiftRight (w : BitVec 64) :
    denoteInt56K (α := BitVec 64) (Nat.shiftRight w.toNat 8) = w.sshiftRight 8 := by
  have hwlt : w.toNat < 2 ^ 64 := w.isLt
  have harg : Nat.shiftRight w.toNat 8 < 72057594037927936 := shiftRight8_lt_of_lt64 w.toNat hwlt
  rw [denoteInt56K_eq_intCast _ harg]
  have hcast : (Int.cast (coef56K (Nat.shiftRight w.toNat 8)) : BitVec 64) =
      BitVec.ofInt 64 (coef56K (Nat.shiftRight w.toNat 8)) := rfl
  rw [hcast]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hargEq : Nat.shiftRight w.toNat 8 = w.toNat / 2 ^ 8 := by
    change w.toNat >>> 8 = w.toNat / 2 ^ 8
    exact Nat.shiftRight_eq_div_pow w.toNat 8
  unfold coef56K
  rw [hargEq]
  cases hb : Nat.blt (w.toNat / 2 ^ 8) 36028797018963968
  · have hge : 36028797018963968 ≤ w.toNat / 2 ^ 8 := by
      have : ¬ (w.toNat / 2 ^ 8 < 36028797018963968) := by
        intro hlt
        have ht : Nat.blt (w.toNat / 2 ^ 8) 36028797018963968 = true := by
          rw [Nat.blt_eq]; exact hlt
        rw [hb] at ht; cases ht
      omega
    have hmsb : w.msb = true := by
      rw [BitVec.msb_eq_decide]
      simp only [decide_eq_true_eq]
      omega
    have htoInt : w.toInt = (w.toNat : Int) - 2 ^ 64 := by
      rw [BitVec.toInt_eq_msb_cond, hmsb]; simp
    have hns : Int.negSucc (Nat.sub 72057594037927935 (w.toNat / 2 ^ 8)) =
        ((w.toNat / 2 ^ 8 : Nat) : Int) - 72057594037927936 := by
      rw [Int.negSucc_eq]
      have hsub : (Nat.sub 72057594037927935 (w.toNat / 2 ^ 8) : Int) =
          72057594037927935 - (w.toNat / 2 ^ 8 : Nat) := by
        change ((72057594037927935 - w.toNat / 2 ^ 8 : Nat) : Int) = _
        omega
      omega
    dsimp only
    rw [hns, htoInt, Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  · have hlt : w.toNat / 2 ^ 8 < 36028797018963968 := by
      rw [Nat.blt_eq] at hb; exact hb
    have hmsb : w.msb = false := by
      rw [BitVec.msb_eq_decide]
      simp only [decide_eq_false_iff_not]
      omega
    have htoInt : w.toInt = (w.toNat : Int) := by
      rw [BitVec.toInt_eq_msb_cond, hmsb]; simp
    change ((w.toNat / 2 ^ 8 : Nat) : Int).bmod (2 ^ 64) = w.toInt / ↑(2 ^ 8)
    rw [htoInt, Int.bmod_eq_of_le (by omega) (by omega)]
    omega

/-! ## 3. Profile B (`[CommRing α]` / Tagged `i63` + `LcnfC0BigNum`) Semantics -/

/-- Exact `Int` value of a Profile B tagged coefficient handle `c`:
* `(c &&& 1) = 1`: inline signed 63-bit integer `(c.sshiftRight 1).toInt ∈ [-2^62, 2^62 - 1]`.
* `(c &&& 1) = 0`: big-integer handle at `off = (c >>> 1).toNat` in `bnPool`, with header
  `hdr = (nlimbs << 1) | sign` followed by `nlimbs` little-endian `u64` limbs. -/
def coefVal (bnPool : List (BitVec 64)) (c : BitVec 64) : Int :=
  if (c &&& 1#64) = 1#64 then
    (c.sshiftRight 1).toInt
  else
    let off := (c >>> 1).toNat
    let hdr := bnPool.getD off 0#64
    let nlimbs := (hdr >>> 1).toNat
    let mag := limbsVal ((bnPool.drop (off + 1)).take nlimbs)
    if (hdr &&& 1#64) = 1#64 then -(mag : Int) else (mag : Int)

/-- Canonical validity of a Profile B coefficient handle within `bnPool[0..bnTop)`. -/
def CoefValid (bnPool : List (BitVec 64)) (bnTop : Nat) (c : BitVec 64) : Prop :=
  (c &&& 1#64) = 1#64 ∨
  ((c &&& 1#64) = 0#64 ∧ c ≠ 0#64 ∧
    let off := (c >>> 1).toNat
    let hdr := bnPool.getD off 0#64
    let n := (hdr >>> 1).toNat
    off < bnTop ∧ bnTop ≤ bnPool.length ∧ 1 ≤ n ∧ off + 1 + n ≤ bnTop ∧
    bnPool.getD (off + n) 0#64 ≠ 0#64)

/-- Canonical `0` handle is `1#64 = (0 <<< 1) ||| 1#64`. -/
theorem coefVal_one (bnPool : List (BitVec 64)) : coefVal bnPool 1#64 = 0 := by
  unfold coefVal
  rfl

theorem limbsVal_pos_of_last_ne_zero (xs : List (BitVec 64)) (hne : xs ≠ [])
    (hlast : xs.getLast hne ≠ 0#64) : 0 < limbsVal xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      show 0 < x.toNat + 2 ^ 64 * 0
      have : x.toNat ≠ 0 := fun hz => hlast (BitVec.eq_of_toNat_eq hz)
      omega
    | cons y t' =>
      have hne' : y :: t' ≠ [] := List.cons_ne_nil _ _
      have hlast' : (y :: t').getLast hne' ≠ 0#64 := by
        simpa [List.getLast_cons hne'] using hlast
      have hpos := ih hne' hlast'
      show 0 < x.toNat + 2 ^ 64 * limbsVal (y :: t')
      omega

/-- Every valid coefficient handle `c ≠ 1#64` denotes a nonzero `Int`! -/
theorem coefVal_ne_zero_of_valid {bnPool : List (BitVec 64)} {bnTop : Nat} {c : BitVec 64}
    (hv : CoefValid bnPool bnTop c) (hne : c ≠ 1#64) : coefVal bnPool c ≠ 0 := by
  rcases hv with hsm | ⟨h0, hc0, hoff, hbl, hn1, hend, htopNz⟩
  · unfold coefVal
    simp only [hsm, ↓reduceIte]
    intro hz
    have hcEq : c = 1#64 := by
      have hsr : (c.sshiftRight 1).toInt = 0 := hz
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow] at hsr
      have hodd : c.toNat % 2 = 1 := by
        have h1 : (c &&& 1#64).toNat = 1 := by rw [hsm]; rfl
        rw [BitVec.toNat_and] at h1
        change c.toNat &&& (2 ^ 1 - 1) = 1 at h1
        rw [Nat.and_two_pow_sub_one_eq_mod] at h1
        exact h1
      have hlt : c.toNat < 2 ^ 64 := c.isLt
      have hnat : c.toNat = 1 := by
        cases hmsb : c.msb
        · have : c.toInt = (c.toNat : Int) := by rw [BitVec.toInt_eq_msb_cond, hmsb]; simp
          rw [this] at hsr; omega
        · have : c.toInt = (c.toNat : Int) - 2 ^ 64 := by
            rw [BitVec.toInt_eq_msb_cond, hmsb]; simp
          rw [this] at hsr; omega
      exact BitVec.eq_of_toNat_eq hnat
    exact hne hcEq
  · unfold coefVal
    simp only [h0, show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte]
    generalize hoff_eq : (c >>> 1).toNat = off at hoff hn1 hend htopNz ⊢
    generalize hn_eq : ((bnPool.getD off 0#64) >>> 1).toNat = n at hn1 hend htopNz ⊢
    have hlen : ((bnPool.drop (off + 1)).take n).length = n := by
      simp only [List.length_take, List.length_drop]; omega
    have hlne : (bnPool.drop (off + 1)).take n ≠ [] := by
      intro hnil; rw [hnil] at hlen; simp at hlen; omega
    have hlastEq : ((bnPool.drop (off + 1)).take n).getLast hlne =
        bnPool.getD (off + n) 0#64 := by
      rw [List.getLast_eq_getElem]
      simp only [List.getElem_take, List.getElem_drop]
      have hpos : off + 1 + (((bnPool.drop (off + 1)).take n).length - 1) = off + n := by
        rw [hlen]; omega
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : off + n < bnPool.length), Option.getD_some]
      congr 1
    have hpos : 0 < limbsVal ((bnPool.drop (off + 1)).take n) :=
      limbsVal_pos_of_last_ne_zero _ hlne (hlastEq ▸ htopNz)
    split <;> omega

/-- Append-only `bn_pool` preserves `CoefValid` and `coefVal`. -/
theorem coefValid_prefix {bnPool bnPool' : List (BitVec 64)} {bnTop bnTop' : Nat} {c : BitVec 64}
    (hpref : bnPool'.take bnTop = bnPool.take bnTop) (htop : bnTop ≤ bnTop')
    (hlen : bnTop' ≤ bnPool'.length) (hv : CoefValid bnPool bnTop c) :
    CoefValid bnPool' bnTop' c ∧ coefVal bnPool' c = coefVal bnPool c := by
  rcases hv with hsm | ⟨h0, hc0, hoff, hbl, hn1, hend, htopNz⟩
  · refine ⟨Or.inl hsm, ?_⟩
    unfold coefVal; simp [hsm]
  · have hhdr : bnPool'.getD (c >>> 1).toNat 0#64 = bnPool.getD (c >>> 1).toNat 0#64 :=
      list_getD_prefix 0#64 hpref hoff hbl (by omega)
    have hlast : bnPool'.getD ((c >>> 1).toNat +
        ((bnPool.getD (c >>> 1).toNat 0#64) >>> 1).toNat) 0#64 =
        bnPool.getD ((c >>> 1).toNat + ((bnPool.getD (c >>> 1).toNat 0#64) >>> 1).toNat) 0#64 :=
      list_getD_prefix 0#64 hpref (by omega) hbl (by omega)
    have hlimbs : (bnPool'.drop ((c >>> 1).toNat + 1)).take
        ((bnPool.getD (c >>> 1).toNat 0#64) >>> 1).toNat =
        (bnPool.drop ((c >>> 1).toNat + 1)).take
        ((bnPool.getD (c >>> 1).toNat 0#64) >>> 1).toNat :=
      list_take_drop_prefix hpref hend hbl (by omega)
    refine ⟨Or.inr ⟨h0, hc0, ?_, hlen, ?_, ?_, ?_⟩, ?_⟩
    · exact Nat.lt_of_lt_of_le hoff htop
    · change 1 ≤ ((bnPool'.getD (c >>> 1).toNat 0#64) >>> 1).toNat; rw [hhdr]; exact hn1
    · change (c >>> 1).toNat + 1 + ((bnPool'.getD (c >>> 1).toNat 0#64) >>> 1).toNat ≤ bnTop'
      rw [hhdr]; omega
    · change bnPool'.getD ((c >>> 1).toNat +
        ((bnPool'.getD (c >>> 1).toNat 0#64) >>> 1).toNat) 0#64 ≠ 0#64
      rw [hhdr, hlast]; exact htopNz
    · unfold coefVal
      simp only [h0, show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte]
      rw [hhdr, hlimbs]

/-- Packing a small signed integer `z ∈ [-2^62, 2^62 - 1]` into `(z <<< 1) ||| 1#64`. -/
theorem coefVal_small_tag (bnPool : List (BitVec 64)) (bnTop : Nat) (z : Int)
    (hlo : -(2 ^ 62 : Int) ≤ z) (hhi : z < (2 ^ 62 : Int)) :
    let c := (BitVec.ofInt 64 z <<< 1) ||| 1#64
    CoefValid bnPool bnTop c ∧ coefVal bnPool c = z := by
  intro c
  have htag : (c &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j
    simp only [c, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases j with
    | zero => simp
    | succ k => simp
  refine ⟨Or.inl htag, ?_⟩
  unfold coefVal
  simp only [htag, ↓reduceIte]
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hcEq : c = BitVec.ofInt 64 (2 * z + 1) := by
    have hshl : BitVec.ofInt 64 z <<< 1 = BitVec.ofInt 64 (2 * z) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
      have h1 : 0 ≤ z % (2 ^ 64 : Int) := Int.emod_nonneg z (by decide)
      have h2 : 0 ≤ (2 * z) % (2 ^ 64 : Int) := Int.emod_nonneg (2 * z) (by decide)
      omega
    have hand : (BitVec.ofInt 64 (2 * z) &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofInt]
      change (Int.toNat (2 * z % (2 ^ 64 : Int))) &&& 1 = 0
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have h2 : 0 ≤ (2 * z) % (2 ^ 64 : Int) := Int.emod_nonneg (2 * z) (by decide)
      omega
    have hor := BitVec.add_eq_or_of_and_eq_zero (x := BitVec.ofInt 64 (2 * z)) (y := 1#64) hand
    simp only [c, hshl, ← hor]
    apply BitVec.eq_of_toInt_eq
    have h1 : (1#64 : BitVec 64).toInt = 1 := rfl
    have hb2z : (2 * z).bmod (2 ^ 64) = 2 * z := Int.bmod_eq_of_le (by omega) (by omega)
    have hb2z1 : (2 * z + 1).bmod (2 ^ 64) = 2 * z + 1 := Int.bmod_eq_of_le (by omega) (by omega)
    rw [BitVec.toInt_add, BitVec.toInt_ofInt, BitVec.toInt_ofInt, h1, hb2z, hb2z1]
  rw [hcEq, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-- All monomial and coefficient handles in a Profile B term list are valid. -/
def TermsValidB (pool : List (BitVec 64)) (mTop : Nat)
    (bnPool : List (BitVec 64)) (bTop : Nat) (ts : List (BitVec 64 × BitVec 64)) : Prop :=
  ∀ t ∈ ts, MonValid pool mTop t.1.toNat ∧ CoefValid bnPool bTop t.2

/-- Profile B polynomial denotation over ANY `[Lean.Grind.CommRing α]`. -/
noncomputable def polyDenB {α : Type} [CommRing α] (ctx : Context α)
    (pool bnPool : List (BitVec 64)) : List (BitVec 64 × BitVec 64) → α
  | [] => 0
  | (moff, c) :: t =>
    coefVal bnPool c • monWordsDen ctx (monSlice pool moff.toNat) + polyDenB ctx pool bnPool t

theorem polyDenB_append {α : Type} [CommRing α] (ctx : Context α)
    (pool bnPool : List (BitVec 64)) (a b : List (BitVec 64 × BitVec 64)) :
    polyDenB ctx pool bnPool (a ++ b) =
      polyDenB ctx pool bnPool a + polyDenB ctx pool bnPool b := by
  induction a with
  | nil => simp [polyDenB, AddCommMonoid.zero_add]
  | cons p t ih =>
    rcases p with ⟨m, c⟩
    simp only [List.cons_append, polyDenB, ih, AddCommMonoid.add_assoc]

theorem polyDenB_perm {α : Type} [CommRing α] (ctx : Context α)
    (pool bnPool : List (BitVec 64)) {a b : List (BitVec 64 × BitVec 64)} (hp : a.Perm b) :
    polyDenB ctx pool bnPool a = polyDenB ctx pool bnPool b := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rcases x with ⟨m, c⟩
    simp only [polyDenB, ih]
  | swap x y l =>
    rcases x with ⟨mx, cx⟩
    rcases y with ⟨my, cy⟩
    simp only [polyDenB]
    rw [← AddCommMonoid.add_assoc, AddCommMonoid.add_comm (coefVal bnPool cy • _),
      AddCommMonoid.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem polyDenB_prefix {α : Type} [CommRing α] (ctx : Context α)
    {pool pool' bnPool bnPool' : List (BitVec 64)} {mTop mTop' bTop bTop' : Nat}
    (hmPref : pool'.take mTop = pool.take mTop) (hmTop : mTop ≤ mTop')
        (hmLen : mTop' ≤ pool'.length)
    (hbPref : bnPool'.take bTop = bnPool.take bTop) (hbTop : bTop ≤ bTop')
    (hbLen : bTop' ≤ bnPool'.length)
    {ts : List (BitVec 64 × BitVec 64)} (hv : TermsValidB pool mTop bnPool bTop ts) :
    TermsValidB pool' mTop' bnPool' bTop' ts ∧
      polyDenB ctx pool' bnPool' ts = polyDenB ctx pool bnPool ts := by
  induction ts with
  | nil => exact ⟨(fun _ h => nomatch h), rfl⟩
  | cons p t ih =>
    rcases p with ⟨m, c⟩
    have hvHead := hv (m, c) List.mem_cons_self
    have hvTail : TermsValidB pool mTop bnPool bTop t := fun x hx => hv x (.tail _ hx)
    obtain ⟨hm', hms⟩ := monValid_prefix hmPref hmTop hmLen hvHead.1
    obtain ⟨hb', hcv⟩ := coefValid_prefix hbPref hbTop hbLen hvHead.2
    obtain ⟨ht', hden⟩ := ih hvTail
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxt
      · exact ⟨hm', hb'⟩
      · exact ht' x hxt
    · simp only [polyDenB, hms, hcv, hden]

theorem polyDenB_const {α : Type} [CommRing α] (ctx : Context α)
    (pool bnPool : List (BitVec 64)) (c : BitVec 64) (h0 : pool.getD 0 0#64 = 0#64) :
    polyDenB ctx pool bnPool [(0#64, c)] = Int.cast (coefVal bnPool c) := by
  simp only [polyDenB, BitVec.toNat_ofNat, Nat.zero_mod, monWordsDen_unit ctx pool 0 h0,
    AddCommMonoid.add_zero]
  rw [Ring.zsmul_eq_intCast_mul, Semiring.mul_one]

/-- Helper for Profile B multiplication: `(k₁ • m₁) * (k₂ • m₂) = (k₁ * k₂) • (m₁ * m₂)`. -/
theorem zsmul_mul_zsmul {α : Type} [CommRing α] (k1 k2 : Int) (m1 m2 : α) :
    (k1 • m1) * (k2 • m2) = (k1 * k2) • (m1 * m2) := by
  rw [Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul,
    Ring.intCast_mul]
  rw [Semiring.mul_assoc, Semiring.mul_assoc]
  congr 1
  rw [← Semiring.mul_assoc m1, CommSemiring.mul_comm m1 (Int.cast k2), Semiring.mul_assoc]

end LeanQbe.T.Examples.GrindCheckers.CommRing
