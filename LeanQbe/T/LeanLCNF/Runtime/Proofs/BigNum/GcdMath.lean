/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Arith
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModMath

/-!
# Pure Arithmetic Lemmas for Iterative Lehmer `bn_nat_gcd` (`GcdMath`)

Pure `Nat` / `BitVec 64` / `limbsVal` lemmas backing `bn_nat_gcd_wp`:
1. `ctz64` and binary Stein `gcd_11` correctness & termination.
2. Top-63-bit `(uh, vh)` extraction exactness (`lehmer_extract_top63`).
3. 63-bit Lehmer-Euclid matrix invariant (`LehmerInv`), initialization, even/odd step
   correctness (zero `u64` overflow, exact Euclidean step, `Nat.gcd` preservation, strict
   measure decrease `uh' + vh' < uh + vh`, strict outer progress `Vk < v0` for `mB ≠ 0`).
4. Single-limb and whole-array `lincomb_sub` (`c1 * X - c2 * Y = Z`) identities.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. `ctz64` and Binary Stein `gcd_11` Lemmas -/

private theorem mod_pow2_eq_zero_of_getLsbD_false_gcd (w : BitVec 64) {k : Nat} (hk64 : k ≤ 64)
    (hk : ∀ j < k, w.getLsbD j = false) : w.toNat % 2 ^ k = 0 := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have h0 := ih (Nat.le_of_lt hk64) fun j hj => hk j (Nat.lt_succ_of_lt hj)
    have hbit := hk k (Nat.lt_succ_self k)
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq] at hbit
    have hq : w.toNat / 2 ^ k % 2 = 0 := by
      cases hrem : w.toNat / 2 ^ k % 2 <;> simp_all <;> omega
    have hdiv : w.toNat = (w.toNat / 2 ^ k) * 2 ^ k + w.toNat % 2 ^ k := (Nat.div_add_mod' _ _).symm
    have h2 : w.toNat / 2 ^ k = (w.toNat / 2 ^ k / 2) * 2 := by
      have := Nat.div_add_mod' (w.toNat / 2 ^ k) 2
      omega
    rw [h0, Nat.add_zero, h2] at hdiv
    rw [hdiv, Nat.pow_succ', Nat.mul_assoc, Nat.mul_mod_left]

public theorem ctz64_spec {w : BitVec 64} (hne : w ≠ 0#64) :
    let s := w.reverse.clz.toNat
    s < 64 ∧
    w.toNat = (w >>> s).toNat * 2 ^ s ∧
    (w >>> s).toNat % 2 = 1 ∧
    0 < (w >>> s).toNat := by
  dsimp only
  have hlt : w.reverse.clz.toNat < 64 := by
    have h := (BitVec.ctz_lt_iff_ne_zero (x := w)).mpr hne
    rw [BitVec.ctz_eq_reverse_clz] at h
    simpa [BitVec.lt_def] using h
  have hb : w.getLsbD w.reverse.clz.toNat = true := by
    have ht := BitVec.getLsbD_true_ctz_of_ne_zero (x := w) hne
    rwa [BitVec.ctz_eq_reverse_clz] at ht
  have hlt_false : ∀ j < w.reverse.clz.toNat, w.getLsbD j = false := fun j hj => by
    rw [← BitVec.ctz_eq_reverse_clz] at hj
    exact BitVec.getLsbD_false_of_lt_ctz hj
  have hmod : w.toNat % 2 ^ w.reverse.clz.toNat = 0 :=
    mod_pow2_eq_zero_of_getLsbD_false_gcd w (Nat.le_of_lt hlt) hlt_false
  have hsh : (w >>> w.reverse.clz.toNat).toNat = w.toNat / 2 ^ w.reverse.clz.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hbit : (w.toNat / 2 ^ w.reverse.clz.toNat) % 2 = 1 := by
    rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq] at hb
    simpa using hb
  have heq : w.toNat = (w >>> w.reverse.clz.toNat).toNat * 2 ^ w.reverse.clz.toNat := by
    rw [hsh]
    have hdm := Nat.div_add_mod' w.toNat (2 ^ w.reverse.clz.toNat)
    omega
  refine ⟨hlt, heq, ?_, ?_⟩
  · rw [hsh]; exact hbit
  · rw [hsh]; omega

private theorem nat_gcd_mul_two_of_odd {a b : Nat} (ha : a % 2 = 1) :
    Nat.gcd a (b * 2) = Nat.gcd a b := by
  have hcop : Nat.Coprime a 2 := by
    unfold Nat.Coprime
    have hd : Nat.gcd a 2 ∣ 2 := Nat.gcd_dvd_right a 2
    have hda : Nat.gcd a 2 ∣ a := Nat.gcd_dvd_left a 2
    have hle : Nat.gcd a 2 ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < Nat.gcd a 2 := Nat.gcd_pos_of_pos_right a (by decide)
    have hne2 : Nat.gcd a 2 ≠ 2 := by
      intro h2
      rw [h2] at hda
      obtain ⟨k, hk⟩ := hda
      omega
    omega
  rw [Nat.gcd_comm a (b * 2), hcop.symm.gcd_mul_right_cancel b, Nat.gcd_comm]

private theorem nat_gcd_mul_two_pow_of_odd {a b k : Nat} (ha : a % 2 = 1) :
    Nat.gcd a (b * 2 ^ k) = Nat.gcd a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, nat_gcd_mul_two_of_odd ha, ih]

private theorem nat_gcd_strip_pow2 {a b sa sb : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    Nat.gcd (a * 2 ^ sa) (b * 2 ^ sb) = Nat.gcd a b * 2 ^ (min sa sb) := by
  by_cases hle : sa ≤ sb
  · have hmin : min sa sb = sa := Nat.min_eq_left hle
    have hpow : 2 ^ sb = 2 ^ (sb - sa) * 2 ^ sa := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    rw [hmin, hpow, ← Nat.mul_assoc, Nat.gcd_mul_right, nat_gcd_mul_two_pow_of_odd ha]
  · have hmin : min sa sb = sb := Nat.min_eq_right (by omega)
    have hpow : 2 ^ sa = 2 ^ (sa - sb) * 2 ^ sb := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    rw [hmin, hpow, ← Nat.mul_assoc, Nat.gcd_mul_right, Nat.gcd_comm,
      nat_gcd_mul_two_pow_of_odd hb, Nat.gcd_comm]

public theorem nat_gcd_stein_step {a b : BitVec 64}
    (hb : b.toNat % 2 = 1) (hgt : b.toNat < a.toNat) :
    let d := a - b
    let d' := d >>> d.reverse.clz.toNat
    d ≠ 0#64 ∧
    d'.toNat % 2 = 1 ∧
    d'.toNat < a.toNat ∧
    Nat.gcd d'.toNat b.toNat = Nat.gcd a.toNat b.toNat := by
  dsimp only
  have hd_nat : (a - b).toNat = a.toNat - b.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
  have hd_ne : a - b ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0
    rw [hd_nat] at this
    change a.toNat - b.toNat = 0 at this
    omega
  have hctz := ctz64_spec hd_ne
  dsimp only at hctz
  have hd_lt : ((a - b) >>> (a - b).reverse.clz.toNat).toNat < a.toNat := by
    have h1 : ((a - b) >>> (a - b).reverse.clz.toNat).toNat * 1 ≤
        ((a - b) >>> (a - b).reverse.clz.toNat).toNat * 2 ^ (a - b).reverse.clz.toNat :=
      Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
    rw [Nat.mul_one, ← hctz.2.1, hd_nat] at h1
    omega
  have hgcd_sub : Nat.gcd (a.toNat - b.toNat) b.toNat = Nat.gcd a.toNat b.toNat :=
    Nat.gcd_sub_self_left (m := b.toNat) (n := a.toNat) (by omega)
  have hgcd_eq : Nat.gcd ((a - b) >>> (a - b).reverse.clz.toNat).toNat b.toNat =
      Nat.gcd a.toNat b.toNat := by
    rw [← hgcd_sub, ← hd_nat, hctz.2.1, Nat.gcd_comm (_ * _) b.toNat,
      nat_gcd_mul_two_pow_of_odd hb, Nat.gcd_comm]
  exact ⟨hd_ne, hctz.2.2.1, hd_lt, hgcd_eq⟩

public theorem nat_gcd_stein_finish {gv0 gu0 g : BitVec 64}
    (hgv_ne : gv0 ≠ 0#64) (hgu_ne : gu0 ≠ 0#64)
    (hg : g.toNat = Nat.gcd (gv0 >>> gv0.reverse.clz.toNat).toNat
                            (gu0 >>> gu0.reverse.clz.toNat).toNat) :
    let sa := gv0.reverse.clz.toNat
    let sb := gu0.reverse.clz.toNat
    let sh := min sa sb
    sh < 64 ∧ (g <<< sh).toNat = Nat.gcd gv0.toNat gu0.toNat := by
  dsimp only
  have h1 := ctz64_spec hgv_ne; dsimp only at h1
  have h2 := ctz64_spec hgu_ne; dsimp only at h2
  have hshLt : min gv0.reverse.clz.toNat gu0.reverse.clz.toNat < 64 := by omega
  have hgcd : Nat.gcd gv0.toNat gu0.toNat =
      g.toNat * 2 ^ min gv0.reverse.clz.toNat gu0.reverse.clz.toNat := by
    rw [h1.2.1, h2.2.1, nat_gcd_strip_pow2 h1.2.2.1 h2.2.2.1, ← hg]
  have hle : g.toNat * 2 ^ min gv0.reverse.clz.toNat gu0.reverse.clz.toNat ≤ gv0.toNat := by
    rw [← hgcd]
    have hpos : 0 < gv0.toNat := by rw [h1.2.1]; exact Nat.mul_pos h1.2.2.2 (Nat.two_pow_pos _)
    exact Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)
  have hlt : g.toNat * 2 ^ min gv0.reverse.clz.toNat gu0.reverse.clz.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hle gv0.isLt
  refine ⟨hshLt, ?_⟩
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt, ← hgcd]

/-! ## 2. Top-63-Bit Extraction Exactness (`lehmer_extract_top63`) -/

private theorem nat_or_eq_add_of_pow_dvd_gcd {s a b : Nat} (hb : b < 2 ^ s) :
    (2 ^ s * a) ||| b = 2 ^ s * a + b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, Nat.mul_comm (2 ^ s) a, ← Nat.shiftLeft_eq]
  have hadd : (a <<< s + b).testBit k = (if k < s then b.testBit k else a.testBit (k - s)) := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm a (2 ^ s), Nat.add_comm]
    by_cases hk : k < s
    · simp only [hk, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ s = 2 ^ k * 2 ^ (s - k) := by
        rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      have hdiv : (b + 2 ^ s * a) / 2 ^ k = b / 2 ^ k + 2 ^ (s - k) * a := by
        rw [hpow, Nat.mul_assoc, Nat.mul_comm (2 ^ k),
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      rw [hdiv]
      have h2 : 2 ^ (s - k) = 2 * 2 ^ (s - k - 1) := by
        rw [← Nat.pow_succ']; exact congrArg (2 ^ ·) (by omega)
      rw [h2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · simp only [hk, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by
        rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ s) a,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hb, Nat.zero_add]
  rw [hadd, Nat.testBit_shiftLeft]
  by_cases hk : k < s
  · have hnot : ¬ (s ≤ k) := by omega
    simp [hk, hnot]
  · have hge : s ≤ k := by omega
    have hbf : b.testBit k = false := by
      have hlt : b < 2 ^ k := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
      rfl
    simp [hk, hge, hbf]

private theorem limbsVal_div_pow_top (xs : List (BitVec 64)) (n : Nat)
    (hn : 0 < n) (hlen : n ≤ xs.length) :
    limbsVal (xs.take n) / 2 ^ (64 * (n - 1)) = (xs[n - 1]'(by omega)).toNat := by
  have hsplit := limbsVal_take_succ (xs := xs) (i := n - 1) (by omega)
  rw [Nat.sub_add_cancel hn] at hsplit
  have hloLt : limbsVal (xs.take (n - 1)) < 2 ^ (64 * (n - 1)) :=
    limbsVal_take_lt_pow xs (n - 1)
  rw [hsplit, Nat.mul_comm (2 ^ (64 * (n - 1))),
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hloLt, Nat.zero_add]

private theorem limbsVal_div_pow_top2 (xs : List (BitVec 64)) (n s : Nat)
    (hn : 2 ≤ n) (hsPos : 0 < s) (hsLt : s < 64) (hlen : n ≤ xs.length)
    (htop : (xs[n - 1]'(by omega)).toNat * 2 ^ s < 2 ^ 64) :
    limbsVal (xs.take n) / 2 ^ (64 * (n - 1) - s) =
      (((xs[n - 1]'(by omega)) <<< s) ||| ((xs[n - 2]'(by omega)) >>> (64 - s))).toNat := by
  have hsplit1 := limbsVal_take_succ (xs := xs) (i := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hsplit1
  have hsplit2 := limbsVal_take_succ (xs := xs) (i := n - 2) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at hsplit2
  have hloLt : limbsVal (xs.take (n - 2)) < 2 ^ (64 * (n - 2)) :=
    limbsVal_take_lt_pow xs (n - 2)
  have hpow1 : 2 ^ (64 * (n - 1)) = 2 ^ (64 * (n - 1) - s) * 2 ^ s := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hpow2 : 2 ^ (64 * (n - 1) - s) = 2 ^ (64 * (n - 2)) * 2 ^ (64 - s) := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hdiv_lhs : limbsVal (xs.take n) / 2 ^ (64 * (n - 1) - s) =
      (xs[n - 1]'(by omega)).toNat * 2 ^ s + (xs[n - 2]'(by omega)).toNat / 2 ^ (64 - s) := by
    rw [hsplit1, hpow1,
      show 2 ^ (64 * (n - 1) - s) * 2 ^ s * (xs[n - 1]'(by omega)).toNat =
        ((xs[n - 1]'(by omega)).toNat * 2 ^ s) * 2 ^ (64 * (n - 1) - s) by ac_rfl,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      hsplit2, hpow2, ← Nat.div_div_eq_div_mul,
      Nat.mul_comm (2 ^ (64 * (n - 2))),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hloLt, Nat.zero_add, Nat.add_comm]
  have hshl : ((xs[n - 1]'(by omega)) <<< s).toNat = 2 ^ s * (xs[n - 1]'(by omega)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt htop, Nat.mul_comm]
  have hshr : ((xs[n - 2]'(by omega)) >>> (64 - s)).toNat =
      (xs[n - 2]'(by omega)).toNat / 2 ^ (64 - s) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hshrLt : ((xs[n - 2]'(by omega)) >>> (64 - s)).toNat < 2 ^ s := by
    rw [hshr]
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, show 64 - s + s = 64 by omega]
    exact (xs[n - 2]'(by omega)).isLt
  rw [hdiv_lhs, BitVec.toNat_or, hshl, nat_or_eq_add_of_pow_dvd_gcd hshrLt, hshr,
    Nat.mul_comm (2 ^ s)]

/-- Unified top-63-bit extraction correctness matching lines 874-893 of `LcnfC0BigNum.lean`.
Given `2 ≤ nb ≤ na`, trimmed top limb `u[na-1] ≠ 0`, and `vVal ≤ uVal`, the extracted
`(uh, vh)` satisfy `uh = uVal / 2^S`, `vh = vVal / 2^S`, `2^62 ≤ uh < 2^63`, `vh ≤ uh`,
with `S = 64 * (na - 1) - lz + 1`. -/
public theorem lehmer_extract_top63 {uXs vXs : List (BitVec 64)} {na nb : Nat}
    (hnb : 2 ≤ nb) (hnbLe : nb ≤ na)
    (huLen : na ≤ uXs.length) (hvLen : nb ≤ vXs.length)
    (htopNe : (uXs[na - 1]'(by omega)) ≠ 0#64)
    (hle : limbsVal (vXs.take nb) ≤ limbsVal (uXs.take na)) :
    let topU := uXs[na - 1]'(by omega)
    let lz := topU.clz
    let uh64 :=
      if lz = 0#64 then topU
      else (topU <<< lz.toNat) ||| ((uXs[na - 2]'(by omega)) >>> (64 - lz.toNat))
    let vh64 :=
      if lz = 0#64 then
        if h : nb = na then vXs[na - 1]'(by omega) else 0#64
      else
        if h : nb = na then
          ((vXs[na - 1]'(by omega)) <<< lz.toNat) ||| ((vXs[na - 2]'(by omega)) >>> (64 - lz.toNat))
        else if nb + 1 = na then
          (vXs[nb - 1]'(by omega)) >>> (64 - lz.toNat)
        else 0#64
    let uh := uh64 >>> 1
    let vh := vh64 >>> 1
    let S := 64 * (na - 1) - lz.toNat + 1
    lz.toNat < 64 ∧
    uh.toNat = limbsVal (uXs.take na) / 2 ^ S ∧
    vh.toNat = limbsVal (vXs.take nb) / 2 ^ S ∧
    2 ^ 62 ≤ uh.toNat ∧ uh.toNat < 2 ^ 63 ∧ vh.toNat ≤ uh.toNat ∧
    uh.toNat * 2 ^ S ≤ limbsVal (uXs.take na) ∧
    limbsVal (uXs.take na) < (uh.toNat + 1) * 2 ^ S ∧
    vh.toNat * 2 ^ S ≤ limbsVal (vXs.take nb) ∧
    limbsVal (vXs.take nb) < (vh.toNat + 1) * 2 ^ S := by
  dsimp only
  have hclz := clz64_bounds_of_ne_zero htopNe
  dsimp only at hclz
  let topU := uXs[na - 1]'(by omega)
  let lz := topU.clz
  have hlzLt : lz.toNat < 64 := hclz.1
  let S0 := 64 * (na - 1) - lz.toNat
  let S := S0 + 1
  have hdiv64 :
      (if lz = 0#64 then topU
       else (topU <<< lz.toNat) ||| ((uXs[na - 2]'(by omega)) >>> (64 - lz.toNat))).toNat =
        limbsVal (uXs.take na) / 2 ^ S0 ∧
      (if lz = 0#64 then
         if h : nb = na then vXs[na - 1]'(by omega) else 0#64
       else
         if h : nb = na then
           ((vXs[na - 1]'(by omega)) <<< lz.toNat) |||
             ((vXs[na - 2]'(by omega)) >>> (64 - lz.toNat))
         else if nb + 1 = na then
           (vXs[nb - 1]'(by omega)) >>> (64 - lz.toNat)
         else 0#64).toNat =
        limbsVal (vXs.take nb) / 2 ^ S0 ∧
      2 ^ 63 ≤ (if lz = 0#64 then topU
        else (topU <<< lz.toNat) ||| ((uXs[na - 2]'(by omega)) >>> (64 - lz.toNat))).toNat := by
    by_cases hlz0 : lz = 0#64
    · have hlzNat : lz.toNat = 0 := by rw [hlz0]; rfl
      have hS0 : S0 = 64 * (na - 1) := by dsimp [S0]; omega
      have htopGe : 2 ^ 63 ≤ topU.toNat := (clz64_eq_zero_iff_ge_pow63 htopNe).mp hlz0
      simp only [hlz0, ↓reduceIte, hS0]
      refine ⟨(limbsVal_div_pow_top uXs na (by omega) huLen).symm, ?_, htopGe⟩
      by_cases heq : nb = na
      · subst heq; simp only [↓reduceDIte]
        exact (limbsVal_div_pow_top vXs nb (by omega) hvLen).symm
      · simp only [heq, ↓reduceDIte]
        have hvLt : limbsVal (vXs.take nb) < 2 ^ (64 * (na - 1)) :=
          Nat.lt_of_lt_of_le (limbsVal_take_lt_pow vXs nb)
            (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt hvLt]; rfl
    · have hlzPos : 0 < lz.toNat := by
        rcases Nat.eq_zero_or_pos lz.toNat with h0 | hp
        · exact False.elim (hlz0 (BitVec.eq_of_toNat_eq h0))
        · exact hp
      simp only [hlz0, ↓reduceIte]
      have hu64 : ((topU <<< lz.toNat) ||| ((uXs[na - 2]'(by omega)) >>> (64 - lz.toNat))).toNat =
          limbsVal (uXs.take na) / 2 ^ S0 :=
        (limbsVal_div_pow_top2 uXs na lz.toNat (by omega) hlzPos hclz.1 huLen hclz.2.2).symm
      have huGe :
          2 ^ 63 ≤ ((topU <<< lz.toNat) ||| ((uXs[na - 2]'(by omega)) >>> (64 - lz.toNat))).toNat :=
        (clz64_shl_or_ge_pow63 htopNe hlzPos).1
      refine ⟨hu64, ?_, huGe⟩
      by_cases heq : nb = na
      · subst heq; simp only [↓reduceDIte]
        have hvTopLe : (vXs[nb - 1]'(by omega)).toNat ≤ topU.toNat := by
          have := Nat.div_le_div_right (c := 2 ^ (64 * (nb - 1))) hle
          rw [limbsVal_div_pow_top vXs nb (by omega) hvLen,
            limbsVal_div_pow_top uXs nb (by omega) huLen] at this
          exact this
        have hvTopMul : (vXs[nb - 1]'(by omega)).toNat * 2 ^ lz.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hvTopLe) hclz.2.2
        exact (limbsVal_div_pow_top2 vXs nb lz.toNat (by omega) hlzPos hclz.1 hvLen hvTopMul).symm
      · simp only [heq, ↓reduceDIte]
        by_cases h1 : nb + 1 = na
        · simp only [h1, ↓reduceIte]
          have hS0eq : S0 = 64 * (nb - 1) + (64 - lz.toNat) := by dsimp [S0]; omega
          rw [hS0eq, Nat.pow_add, ← Nat.div_div_eq_div_mul,
            limbsVal_div_pow_top vXs nb (by omega) hvLen,
            BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        · simp only [h1, ↓reduceIte]
          have hvLt : limbsVal (vXs.take nb) < 2 ^ S0 :=
            Nat.lt_of_lt_of_le (limbsVal_take_lt_pow vXs nb)
              (Nat.pow_le_pow_right (by decide) (by dsimp [S0]; omega))
          rw [Nat.div_eq_of_lt hvLt]; rfl
  let uh64 := if lz = 0#64 then topU
    else (topU <<< lz.toNat) ||| ((uXs[na - 2]'(by omega)) >>> (64 - lz.toNat))
  let vh64 := if lz = 0#64 then
      if h : nb = na then vXs[na - 1]'(by omega) else 0#64
    else
      if h : nb = na then
        ((vXs[na - 1]'(by omega)) <<< lz.toNat) ||| ((vXs[na - 2]'(by omega)) >>> (64 - lz.toNat))
      else if nb + 1 = na then
        (vXs[nb - 1]'(by omega)) >>> (64 - lz.toNat)
      else 0#64
  have huh : (uh64 >>> 1).toNat = limbsVal (uXs.take na) / 2 ^ S := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hdiv64.1,
      Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hvh : (vh64 >>> 1).toNat = limbsVal (vXs.take nb) / 2 ^ S := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hdiv64.2.1,
      Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have huhGe : 2 ^ 62 ≤ (uh64 >>> 1).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hge63 : 2 ^ 63 ≤ uh64.toNat := hdiv64.2.2
    omega
  have huhLt : (uh64 >>> 1).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := uh64.isLt; omega
  have hvhLe : (vh64 >>> 1).toNat ≤ (uh64 >>> 1).toNat := by
    rw [huh, hvh]; exact Nat.div_le_div_right hle
  have hdmU := Nat.div_add_mod' (limbsVal (uXs.take na)) (2 ^ S)
  have hmodU := Nat.mod_lt (limbsVal (uXs.take na)) (Nat.two_pow_pos S)
  have hdmV := Nat.div_add_mod' (limbsVal (vXs.take nb)) (2 ^ S)
  have hmodV := Nat.mod_lt (limbsVal (vXs.take nb)) (Nat.two_pow_pos S)
  change lz.toNat < 64 ∧
    (uh64 >>> 1).toNat = limbsVal (uXs.take na) / 2 ^ S ∧
    (vh64 >>> 1).toNat = limbsVal (vXs.take nb) / 2 ^ S ∧
    2 ^ 62 ≤ (uh64 >>> 1).toNat ∧ (uh64 >>> 1).toNat < 2 ^ 63 ∧
    (vh64 >>> 1).toNat ≤ (uh64 >>> 1).toNat ∧
    (uh64 >>> 1).toNat * 2 ^ S ≤ limbsVal (uXs.take na) ∧
    limbsVal (uXs.take na) < ((uh64 >>> 1).toNat + 1) * 2 ^ S ∧
    (vh64 >>> 1).toNat * 2 ^ S ≤ limbsVal (vXs.take nb) ∧
    limbsVal (vXs.take nb) < ((vh64 >>> 1).toNat + 1) * 2 ^ S
  refine ⟨hlzLt, huh, hvh, huhGe, huhLt, hvhLe, ?_, ?_, ?_, ?_⟩
  · rw [huh]; omega
  · rw [huh, Nat.add_mul, Nat.one_mul]; omega
  · rw [hvh]; omega
  · rw [hvh, Nat.add_mul, Nat.one_mul]; omega

/-! ## 3. 63-Bit Lehmer Inner Loop Invariant & Step Lemmas -/

/-- Exact loop invariant for the inner 63-bit Lehmer-Euclid loop of `bn_nat_gcd`. -/
@[expose] public def LehmerInv (u0 v0 S : Nat) (uh0 vh0 : BitVec 64)
    (uh vh mA mB mC mD : BitVec 64) (even : Bool) (Uk Vk : Nat) : Prop :=
  Vk ≤ Uk ∧ Nat.gcd Uk Vk = Nat.gcd u0 v0 ∧ Uk ≤ u0 ∧ Vk ≤ v0 ∧
  uh.toNat < 2 ^ 63 ∧ vh.toNat ≤ uh.toNat ∧
  1 ≤ mD.toNat ∧
  mA.toNat ≤ uh0.toNat ∧ mB.toNat ≤ uh0.toNat ∧
  mC.toNat ≤ uh0.toNat ∧ mD.toNat ≤ uh0.toNat ∧
  u0 = mD.toNat * Uk + mB.toNat * Vk ∧
  v0 = mC.toNat * Uk + mA.toNat * Vk ∧
  uh0.toNat = mD.toNat * uh.toNat + mB.toNat * vh.toNat ∧
  vh0.toNat = mC.toNat * uh.toNat + mA.toNat * vh.toNat ∧
  (even = true →
    Uk + mB.toNat * v0 = mA.toNat * u0 ∧
    Vk + mC.toNat * u0 = mD.toNat * v0 ∧
    uh.toNat * 2 ^ S ≤ Uk + mB.toNat * 2 ^ S ∧
    Uk < (uh.toNat + mA.toNat) * 2 ^ S ∧
    vh.toNat * 2 ^ S ≤ Vk + mC.toNat * 2 ^ S ∧
    Vk < (vh.toNat + mD.toNat) * 2 ^ S) ∧
  (even = false →
    Uk + mA.toNat * u0 = mB.toNat * v0 ∧
    Vk + mD.toNat * v0 = mC.toNat * u0 ∧
    uh.toNat * 2 ^ S ≤ Uk + mA.toNat * 2 ^ S ∧
    Uk < (uh.toNat + mB.toNat) * 2 ^ S ∧
    vh.toNat * 2 ^ S ≤ Vk + mD.toNat * 2 ^ S ∧
    Vk < (vh.toNat + mC.toNat) * 2 ^ S) ∧
  (mB ≠ 0#64 → Vk < v0)

public theorem lehmer_inv_init {u0 v0 S : Nat} {uh0 vh0 : BitVec 64}
    (hle : v0 ≤ u0)
    (huhGe : 2 ^ 62 ≤ uh0.toNat) (huhLt : uh0.toNat < 2 ^ 63) (hvhLe : vh0.toNat ≤ uh0.toNat)
    (huLo : uh0.toNat * 2 ^ S ≤ u0) (huHi : u0 < (uh0.toNat + 1) * 2 ^ S)
    (hvLo : vh0.toNat * 2 ^ S ≤ v0) (hvHi : v0 < (vh0.toNat + 1) * 2 ^ S) :
    LehmerInv u0 v0 S uh0 vh0 uh0 vh0 1#64 0#64 0#64 1#64 true u0 v0 := by
  refine ⟨hle, rfl, Nat.le_refl _, Nat.le_refl _, huhLt, hvhLe, by decide,
    by change 1 ≤ uh0.toNat; omega, by change 0 ≤ uh0.toNat; omega,
    by change 0 ≤ uh0.toNat; omega, by change 1 ≤ uh0.toNat; omega,
    by change u0 = 1 * u0 + 0 * v0; omega,
    by change v0 = 0 * u0 + 1 * v0; omega,
    by change uh0.toNat = 1 * uh0.toNat + 0 * vh0.toNat; omega,
    by change vh0.toNat = 0 * uh0.toNat + 1 * vh0.toNat; omega,
    (fun _ => ⟨by change u0 + 0 * v0 = 1 * u0; omega,
      by change v0 + 0 * u0 = 1 * v0; omega,
      by change uh0.toNat * 2 ^ S ≤ u0 + 0 * 2 ^ S; omega,
      by change u0 < (uh0.toNat + 1) * 2 ^ S; exact huHi,
      by change vh0.toNat * 2 ^ S ≤ v0 + 0 * 2 ^ S; omega,
      by change v0 < (vh0.toNat + 1) * 2 ^ S; exact hvHi⟩),
    (fun h => by cases h),
    (fun h => False.elim (h rfl))⟩

/-- Core arithmetic step shared by both `even = true` and `even = false` Lehmer iterations. -/
private theorem lehmer_step_core {u0 v0 S Uk Vk : Nat}
    {uh0 vh0 uh vh mA mB mC mD c0 c1 c2 c3 : BitVec 64}
    (huh0Lt : uh0.toNat < 2 ^ 63) (hvh0Le : vh0.toNat ≤ uh0.toNat)
    (hVkLe : Vk ≤ Uk) (hgcd : Nat.gcd Uk Vk = Nat.gcd u0 v0) (hVkLeV0 : Vk ≤ v0)
    (huhLt : uh.toNat < 2 ^ 63) (hvhLe : vh.toNat ≤ uh.toNat)
    (hmDpos : 1 ≤ mD.toNat)
    (hmDLe : mD.toNat ≤ uh0.toNat)
    (hu0Eq : u0 = mD.toNat * Uk + mB.toNat * Vk)
    (hv0Eq : v0 = mC.toNat * Uk + mA.toNat * Vk)
    (huh0Eq : uh0.toNat = mD.toNat * uh.toNat + mB.toNat * vh.toNat)
    (hvh0Eq : vh0.toNat = mC.toNat * uh.toNat + mA.toNat * vh.toNat)
    (hc0 : c0.toNat ≤ uh0.toNat) (hc1 : c1.toNat ≤ uh0.toNat)
    (hc3 : c3.toNat ≤ uh0.toNat)
    (hUlo : uh.toNat * 2 ^ S ≤ Uk + c1.toNat * 2 ^ S)
    (hUhi : Uk < (uh.toNat + c0.toNat) * 2 ^ S)
    (hVlo : vh.toNat * 2 ^ S ≤ Vk + c2.toNat * 2 ^ S)
    (hVhi : Vk < (vh.toNat + c3.toNat) * 2 ^ S)
    (hvhGt : c2.toNat < vh.toNat) (huhGe : c1.toNat ≤ uh.toNat)
    (hqEq : (uh + c0) / (vh - c2) = (uh - c1) / (vh + c3))
    (hqNe : (uh + c0) / (vh - c2) ≠ 0#64) :
    let q1 := (uh + c0) / (vh - c2)
    let tA := mA + q1 * mC
    let tB := mB + q1 * mD
    let rem := uh - q1 * vh
    let Vk' := Uk - q1.toNat * Vk
    -- No overflow in all u64 intermediates & outputs:
    (uh + c0).toNat = uh.toNat + c0.toNat ∧
    (uh - c1).toNat = uh.toNat - c1.toNat ∧
    (vh - c2).toNat = vh.toNat - c2.toNat ∧
    (vh + c3).toNat = vh.toNat + c3.toNat ∧
    1 ≤ q1.toNat ∧
    q1.toNat = (uh.toNat + c0.toNat) / (vh.toNat - c2.toNat) ∧
    q1.toNat = (uh.toNat - c1.toNat) / (vh.toNat + c3.toNat) ∧
    q1.toNat * vh.toNat ≤ uh.toNat ∧
    rem.toNat = uh.toNat - q1.toNat * vh.toNat ∧
    rem.toNat < vh.toNat ∧
    tA.toNat = mA.toNat + q1.toNat * mC.toNat ∧
    tB.toNat = mB.toNat + q1.toNat * mD.toNat ∧
    tA.toNat ≤ uh0.toNat ∧ tB.toNat ≤ uh0.toNat ∧ 1 ≤ tB.toNat ∧
    -- Exact Euclidean step:
    q1.toNat * Vk ≤ Uk ∧
    Vk' < Vk ∧
    Nat.gcd Vk Vk' = Nat.gcd u0 v0 ∧
    Vk' < v0 ∧
    -- Inverse equations & strict measure:
    u0 = tB.toNat * Vk + mD.toNat * Vk' ∧
    v0 = tA.toNat * Vk + mC.toNat * Vk' ∧
    uh0.toNat = tB.toNat * vh.toNat + mD.toNat * rem.toNat ∧
    vh0.toNat = tA.toNat * vh.toNat + mC.toNat * rem.toNat ∧
    vh.toNat + rem.toNat < uh.toNat + vh.toNat := by
  dsimp only
  have hMpos : 0 < 2 ^ S := Nat.two_pow_pos S
  have hAdd0 : (uh + c0).toNat = uh.toNat + c0.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hSub1 : (uh - c1).toNat = uh.toNat - c1.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr huhGe)
  have hSub2 : (vh - c2).toNat = vh.toNat - c2.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
  have hAdd3 : (vh + c3).toNat = vh.toNat + c3.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  let q1 := (uh + c0) / (vh - c2)
  have hq1_nat : q1.toNat = (uh.toNat + c0.toNat) / (vh.toNat - c2.toNat) := by
    dsimp [q1]; rw [BitVec.toNat_udiv, hAdd0, hSub2]
  have hq2_nat : q1.toNat = (uh.toNat - c1.toNat) / (vh.toNat + c3.toNat) := by
    dsimp [q1]
    rw [congrArg BitVec.toNat hqEq, BitVec.toNat_udiv, hSub1, hAdd3]
  have hqPos : 1 ≤ q1.toNat := by
    rcases Nat.eq_zero_or_pos q1.toNat with h0 | hp
    · exact False.elim (hqNe (BitVec.eq_of_toNat_eq h0))
    · exact hp
  -- q1 * vh ≤ uh and uh - q1 * vh < vh
  have hq_vh_le : q1.toNat * vh.toNat ≤ uh.toNat := by
    have h1 : q1.toNat * (vh.toNat + c3.toNat) ≤ uh.toNat - c1.toNat := by
      rw [hq2_nat]; exact Nat.div_mul_le_self _ _
    rw [Nat.mul_add] at h1; omega
  have hq_vh_lt : uh.toNat < (q1.toNat + 1) * vh.toNat := by
    have hpos : 0 < vh.toNat - c2.toNat := by omega
    have hdm := Nat.div_add_mod' (uh.toNat + c0.toNat) (vh.toNat - c2.toNat)
    have hmod := Nat.mod_lt (uh.toNat + c0.toNat) hpos
    have h1 : uh.toNat + c0.toNat < (q1.toNat + 1) * (vh.toNat - c2.toNat) := by
      rw [hq1_nat, Nat.add_mul, Nat.one_mul]; omega
    have h2 : (q1.toNat + 1) * (vh.toNat - c2.toNat) ≤ (q1.toNat + 1) * vh.toNat :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hmul_vh : (q1 * vh).toNat = q1.toNat * vh.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hrem_nat : (uh - q1 * vh).toNat = uh.toNat - q1.toNat * vh.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hmul_vh]; exact hq_vh_le)), hmul_vh]
  have hrem_lt : (uh - q1 * vh).toNat < vh.toNat := by
    rw [hrem_nat]; rw [Nat.add_mul, Nat.one_mul] at hq_vh_lt; omega
  -- Pure Nat bounds on mA + q1 * mC and mB + q1 * mD via inverse uh0 / vh0 equations!
  have htB_inv : (mB.toNat + q1.toNat * mD.toNat) * vh.toNat +
      mD.toNat * (uh.toNat - q1.toNat * vh.toNat) = uh0.toNat := by
    rw [Nat.add_mul, Nat.mul_sub_left_distrib]
    have h1 : mD.toNat * (q1.toNat * vh.toNat) = q1.toNat * mD.toNat * vh.toNat := by ac_rfl
    have h2 : mD.toNat * (q1.toNat * vh.toNat) ≤ mD.toNat * uh.toNat :=
      Nat.mul_le_mul_left _ hq_vh_le
    omega
  have htA_inv : (mA.toNat + q1.toNat * mC.toNat) * vh.toNat +
      mC.toNat * (uh.toNat - q1.toNat * vh.toNat) = vh0.toNat := by
    rw [Nat.add_mul, Nat.mul_sub_left_distrib]
    have h1 : mC.toNat * (q1.toNat * vh.toNat) = q1.toNat * mC.toNat * vh.toNat := by ac_rfl
    have h2 : mC.toNat * (q1.toNat * vh.toNat) ≤ mC.toNat * uh.toNat :=
      Nat.mul_le_mul_left _ hq_vh_le
    omega
  have htB_le : mB.toNat + q1.toNat * mD.toNat ≤ uh0.toNat := by
    have h1 : (mB.toNat + q1.toNat * mD.toNat) * 1 ≤ (mB.toNat + q1.toNat * mD.toNat) * vh.toNat :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have htA_le : mA.toNat + q1.toNat * mC.toNat ≤ uh0.toNat := by
    have h1 : (mA.toNat + q1.toNat * mC.toNat) * 1 ≤ (mA.toNat + q1.toNat * mC.toNat) * vh.toNat :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have htA_nat : (mA + q1 * mC).toNat = mA.toNat + q1.toNat * mC.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have htB_nat : (mB + q1 * mD).toNat = mB.toNat + q1.toNat * mD.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have htB_pos : 1 ≤ (mB + q1 * mD).toNat := by
    rw [htB_nat]; have := Nat.mul_pos hqPos hmDpos; omega
  -- Exact Euclidean step: q1 * Vk ≤ Uk < (q1 + 1) * Vk
  have hqVk_le : q1.toNat * Vk ≤ Uk := by
    have h1 : q1.toNat * Vk < q1.toNat * ((vh.toNat + c3.toNat) * 2 ^ S) :=
      Nat.mul_lt_mul_of_pos_left hVhi hqPos
    have h2 : q1.toNat * (vh.toNat + c3.toNat) ≤ uh.toNat - c1.toNat := by
      rw [hq2_nat]; exact Nat.div_mul_le_self _ _
    have h3 : (uh.toNat - c1.toNat) * 2 ^ S ≤ Uk := by
      rw [Nat.sub_mul]; omega
    have h4 : q1.toNat * ((vh.toNat + c3.toNat) * 2 ^ S) ≤ (uh.toNat - c1.toNat) * 2 ^ S := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h2
    omega
  have hUk_lt : Uk < (q1.toNat + 1) * Vk := by
    have hpos : 0 < vh.toNat - c2.toNat := by omega
    have hdm := Nat.div_add_mod' (uh.toNat + c0.toNat) (vh.toNat - c2.toNat)
    have hmod := Nat.mod_lt (uh.toNat + c0.toNat) hpos
    have h1 : uh.toNat + c0.toNat < (q1.toNat + 1) * (vh.toNat - c2.toNat) := by
      rw [hq1_nat, Nat.add_mul, Nat.one_mul]; omega
    have h2 : (uh.toNat + c0.toNat) * 2 ^ S < ((q1.toNat + 1) * (vh.toNat - c2.toNat)) * 2 ^ S :=
      Nat.mul_lt_mul_of_pos_right h1 hMpos
    have h3 : (vh.toNat - c2.toNat) * 2 ^ S ≤ Vk := by
      rw [Nat.sub_mul]; omega
    have h4 : ((q1.toNat + 1) * (vh.toNat - c2.toNat)) * 2 ^ S ≤ (q1.toNat + 1) * Vk := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h3
    omega
  have hVk'_lt : Uk - q1.toNat * Vk < Vk := by
    rw [Nat.add_mul, Nat.one_mul] at hUk_lt; omega
  have hmodEq : Uk % Vk = Uk - q1.toNat * Vk := by
    have h1 : Uk = (Uk - q1.toNat * Vk) + q1.toNat * Vk := (Nat.sub_add_cancel hqVk_le).symm
    have h2 : Uk % Vk = ((Uk - q1.toNat * Vk) + q1.toNat * Vk) % Vk := congrArg (· % Vk) h1
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hVk'_lt]
  have hgcd' : Nat.gcd Vk (Uk - q1.toNat * Vk) = Nat.gcd u0 v0 := by
    rw [← hmodEq, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm, hgcd]
  have hu0' : u0 = (mB + q1 * mD).toNat * Vk + mD.toNat * (Uk - q1.toNat * Vk) := by
    rw [htB_nat, Nat.add_mul, Nat.mul_sub_left_distrib]
    have h1 : mD.toNat * (q1.toNat * Vk) = q1.toNat * mD.toNat * Vk := by ac_rfl
    have h2 : mD.toNat * (q1.toNat * Vk) ≤ mD.toNat * Uk := Nat.mul_le_mul_left _ hqVk_le
    omega
  have hv0' : v0 = (mA + q1 * mC).toNat * Vk + mC.toNat * (Uk - q1.toNat * Vk) := by
    rw [htA_nat, Nat.add_mul, Nat.mul_sub_left_distrib]
    have h1 : mC.toNat * (q1.toNat * Vk) = q1.toNat * mC.toNat * Vk := by ac_rfl
    have h2 : mC.toNat * (q1.toNat * Vk) ≤ mC.toNat * Uk := Nat.mul_le_mul_left _ hqVk_le
    omega
  have hVk'_lt_v0 : Uk - q1.toNat * Vk < v0 := Nat.lt_of_lt_of_le hVk'_lt hVkLeV0
  refine ⟨hAdd0, hSub1, hSub2, hAdd3, hqPos, hq1_nat, hq2_nat, hq_vh_le, hrem_nat, hrem_lt,
    htA_nat, htB_nat, by rw [htA_nat]; exact htA_le, by rw [htB_nat]; exact htB_le, htB_pos,
    hqVk_le, hVk'_lt, hgcd', hVk'_lt_v0,
    hu0', hv0', by rw [htB_nat, hrem_nat]; exact htB_inv.symm,
    by rw [htA_nat, hrem_nat]; exact htA_inv.symm,
    by rw [hrem_nat]; have := Nat.mul_pos hqPos (show 0 < vh.toNat by omega); omega⟩

/-- Even Lehmer step (`even = true` -> `even' = false`). -/
public theorem lehmer_step_even {u0 v0 S Uk Vk : Nat} {uh0 vh0 uh vh mA mB mC mD : BitVec 64}
    (huh0Lt : uh0.toNat < 2 ^ 63) (hvh0Le : vh0.toNat ≤ uh0.toNat)
    (hinv : LehmerInv u0 v0 S uh0 vh0 uh vh mA mB mC mD true Uk Vk)
    (hvhGt : mC.toNat < vh.toNat) (huhGe : mB.toNat ≤ uh.toNat)
    (hqEq : (uh + mA) / (vh - mC) = (uh - mB) / (vh + mD))
    (hqNe : (uh + mA) / (vh - mC) ≠ 0#64) :
    let q1 := (uh + mA) / (vh - mC)
    let tA := mA + q1 * mC
    let tB := mB + q1 * mD
    let rem := uh - q1 * vh
    let Vk' := Uk - q1.toNat * Vk
    LehmerInv u0 v0 S uh0 vh0 vh rem mC mD tA tB false Vk Vk' ∧
    vh.toNat + rem.toNat < uh.toNat + vh.toNat := by
  dsimp only
  obtain ⟨hVkLe, hgcd, hUkLe, hVkLeV0, huhLt, hvhLe, hmDpos, hmALe, hmBLe, hmCLe, hmDLe,
    hu0Eq, hv0Eq, huh0Eq, hvh0Eq, heven, _, _⟩ := hinv
  obtain ⟨hUeq, hVeq, hUlo, hUhi, hVlo, hVhi⟩ := heven rfl
  have hc := lehmer_step_core huh0Lt hvh0Le hVkLe hgcd hVkLeV0 huhLt hvhLe hmDpos
    hmDLe hu0Eq hv0Eq huh0Eq hvh0Eq
    hmALe hmBLe hmDLe hUlo hUhi hVlo hVhi hvhGt huhGe hqEq hqNe
  dsimp only at hc
  obtain ⟨hAdd0, hSub1, hSub2, hAdd3, hqPos, hq1_nat, hq2_nat, hq_vh_le, hrem_nat, hrem_lt,
    htA_nat, htB_nat, htA_le, htB_le, htB_pos, hqVk_le, hVk'_lt, hgcd', hVk'_v0,
    hu0', hv0', huh0', hvh0', hmeas⟩ := hc
  let q1 := (uh + mA) / (vh - mC)
  let tA := mA + q1 * mC
  let tB := mB + q1 * mD
  let rem := uh - q1 * vh
  let Vk' := Uk - q1.toNat * Vk
  refine ⟨⟨Nat.le_of_lt hVk'_lt, hgcd', Nat.le_trans hVkLe hUkLe, Nat.le_of_lt hVk'_v0,
    Nat.lt_of_le_of_lt hvhLe huhLt, Nat.le_of_lt hrem_lt, htB_pos,
    hmCLe, hmDLe, htA_le, htB_le, hu0', hv0', huh0', hvh0',
    (fun h => by cases h),
    (fun _ => ⟨hVeq, ?_, hVlo, hVhi, ?_, ?_⟩),
    (fun _ => hVk'_v0)⟩, hmeas⟩
  · -- Vk' + tB * v0 = tA * u0
    rw [htB_nat, htA_nat, Nat.add_mul, Nat.add_mul]
    have h1 := congrArg (q1.toNat * ·) hVeq
    rw [Nat.mul_add] at h1
    have ha1 : q1.toNat * mC.toNat * u0 = q1.toNat * (mC.toNat * u0) := by ac_rfl
    have ha2 : q1.toNat * mD.toNat * v0 = q1.toNat * (mD.toNat * v0) := by ac_rfl
    dsimp only [q1] at h1 ha1 ha2
    omega
  · -- rem * 2^S ≤ Vk' + tB * 2^S
    rw [hrem_nat, htB_nat, Nat.sub_mul, Nat.add_mul]
    have h1 : q1.toNat * Vk ≤ q1.toNat * ((vh.toNat + mD.toNat) * 2 ^ S) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hVhi)
    rw [Nat.add_mul, Nat.mul_add] at h1
    have ha1 : q1.toNat * vh.toNat * 2 ^ S = q1.toNat * (vh.toNat * 2 ^ S) := by ac_rfl
    have ha2 : q1.toNat * mD.toNat * 2 ^ S = q1.toNat * (mD.toNat * 2 ^ S) := by ac_rfl
    have hle1 : q1.toNat * vh.toNat * 2 ^ S ≤ uh.toNat * 2 ^ S := Nat.mul_le_mul_right _ hq_vh_le
    dsimp only [q1] at h1 ha1 ha2 hle1
    omega
  · -- Vk' < (rem + tA) * 2^S
    rw [hrem_nat, htA_nat, Nat.add_mul, Nat.sub_mul, Nat.add_mul]
    have h1 : q1.toNat * (vh.toNat * 2 ^ S) ≤ q1.toNat * (Vk + mC.toNat * 2 ^ S) :=
      Nat.mul_le_mul_left _ hVlo
    rw [Nat.mul_add] at h1
    have ha1 : q1.toNat * vh.toNat * 2 ^ S = q1.toNat * (vh.toNat * 2 ^ S) := by ac_rfl
    have ha2 : q1.toNat * mC.toNat * 2 ^ S = q1.toNat * (mC.toNat * 2 ^ S) := by ac_rfl
    have hle1 : q1.toNat * vh.toNat * 2 ^ S ≤ uh.toNat * 2 ^ S := Nat.mul_le_mul_right _ hq_vh_le
    rw [Nat.add_mul] at hUhi
    dsimp only [q1] at h1 ha1 ha2 hle1
    omega

/-- Odd Lehmer step (`even = false` -> `even' = true`). -/
public theorem lehmer_step_odd {u0 v0 S Uk Vk : Nat} {uh0 vh0 uh vh mA mB mC mD : BitVec 64}
    (huh0Lt : uh0.toNat < 2 ^ 63) (hvh0Le : vh0.toNat ≤ uh0.toNat)
    (hinv : LehmerInv u0 v0 S uh0 vh0 uh vh mA mB mC mD false Uk Vk)
    (hvhGt : mD.toNat < vh.toNat) (huhGe : mA.toNat ≤ uh.toNat)
    (hqEq : (uh + mB) / (vh - mD) = (uh - mA) / (vh + mC))
    (hqNe : (uh + mB) / (vh - mD) ≠ 0#64) :
    let q1 := (uh + mB) / (vh - mD)
    let tA := mA + q1 * mC
    let tB := mB + q1 * mD
    let rem := uh - q1 * vh
    let Vk' := Uk - q1.toNat * Vk
    LehmerInv u0 v0 S uh0 vh0 vh rem mC mD tA tB true Vk Vk' ∧
    vh.toNat + rem.toNat < uh.toNat + vh.toNat := by
  dsimp only
  obtain ⟨hVkLe, hgcd, hUkLe, hVkLeV0, huhLt, hvhLe, hmDpos, hmALe, hmBLe, hmCLe, hmDLe,
    hu0Eq, hv0Eq, huh0Eq, hvh0Eq, _, hodd, _⟩ := hinv
  obtain ⟨hUeq, hVeq, hUlo, hUhi, hVlo, hVhi⟩ := hodd rfl
  have hc := lehmer_step_core huh0Lt hvh0Le hVkLe hgcd hVkLeV0 huhLt hvhLe hmDpos
    hmDLe hu0Eq hv0Eq huh0Eq hvh0Eq
    hmBLe hmALe hmCLe hUlo hUhi hVlo hVhi hvhGt huhGe hqEq hqNe
  dsimp only at hc
  obtain ⟨hAdd0, hSub1, hSub2, hAdd3, hqPos, hq1_nat, hq2_nat, hq_vh_le, hrem_nat, hrem_lt,
    htA_nat, htB_nat, htA_le, htB_le, htB_pos, hqVk_le, hVk'_lt, hgcd', hVk'_v0,
    hu0', hv0', huh0', hvh0', hmeas⟩ := hc
  let q1 := (uh + mB) / (vh - mD)
  let tA := mA + q1 * mC
  let tB := mB + q1 * mD
  let rem := uh - q1 * vh
  let Vk' := Uk - q1.toNat * Vk
  refine ⟨⟨Nat.le_of_lt hVk'_lt, hgcd', Nat.le_trans hVkLe hUkLe, Nat.le_of_lt hVk'_v0,
    Nat.lt_of_le_of_lt hvhLe huhLt, Nat.le_of_lt hrem_lt, htB_pos,
    hmCLe, hmDLe, htA_le, htB_le, hu0', hv0', huh0', hvh0',
    (fun _ => ⟨hVeq, ?_, hVlo, hVhi, ?_, ?_⟩),
    (fun h => by cases h),
    (fun _ => hVk'_v0)⟩, hmeas⟩
  · -- Vk' + tA * u0 = tB * v0
    rw [htA_nat, htB_nat, Nat.add_mul, Nat.add_mul]
    have h1 := congrArg (q1.toNat * ·) hVeq
    rw [Nat.mul_add] at h1
    have ha1 : q1.toNat * mC.toNat * u0 = q1.toNat * (mC.toNat * u0) := by ac_rfl
    have ha2 : q1.toNat * mD.toNat * v0 = q1.toNat * (mD.toNat * v0) := by ac_rfl
    dsimp only [q1] at h1 ha1 ha2
    omega
  · -- rem * 2^S ≤ Vk' + tA * 2^S
    rw [hrem_nat, htA_nat, Nat.sub_mul, Nat.add_mul]
    have h1 : q1.toNat * Vk ≤ q1.toNat * ((vh.toNat + mC.toNat) * 2 ^ S) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hVhi)
    rw [Nat.add_mul, Nat.mul_add] at h1
    have ha1 : q1.toNat * vh.toNat * 2 ^ S = q1.toNat * (vh.toNat * 2 ^ S) := by ac_rfl
    have ha2 : q1.toNat * mC.toNat * 2 ^ S = q1.toNat * (mC.toNat * 2 ^ S) := by ac_rfl
    have hle1 : q1.toNat * vh.toNat * 2 ^ S ≤ uh.toNat * 2 ^ S := Nat.mul_le_mul_right _ hq_vh_le
    dsimp only [q1] at h1 ha1 ha2 hle1
    omega
  · -- Vk' < (rem + tB) * 2^S
    rw [hrem_nat, htB_nat, Nat.add_mul, Nat.sub_mul, Nat.add_mul]
    have h1 : q1.toNat * (vh.toNat * 2 ^ S) ≤ q1.toNat * (Vk + mD.toNat * 2 ^ S) :=
      Nat.mul_le_mul_left _ hVlo
    rw [Nat.mul_add] at h1
    have ha1 : q1.toNat * vh.toNat * 2 ^ S = q1.toNat * (vh.toNat * 2 ^ S) := by ac_rfl
    have ha2 : q1.toNat * mD.toNat * 2 ^ S = q1.toNat * (mD.toNat * 2 ^ S) := by ac_rfl
    have hle1 : q1.toNat * vh.toNat * 2 ^ S ≤ uh.toNat * 2 ^ S := Nat.mul_le_mul_right _ hq_vh_le
    rw [Nat.add_mul] at hUhi
    dsimp only [q1] at h1 ha1 ha2 hle1
    omega

/-! ## 4. Cofactor Linear-Combination Subtraction (`lincomb_sub`) Lemmas -/

/-- Exact 1-limb multiply-add-carry step: `l' + 2^64 * pc' = x * c + pc`,
with zero overflow in `pc'`. -/
private theorem mul_add_carry_nat (x c pc : BitVec 64) :
    let lo := x * c
    let hi := BitVec.ofNat 64 (x.toNat * c.toNat / 2 ^ 64)
    let lo' := lo + pc + BitVec.ofNat 64 false.toNat
    let c0 := decide (2 ^ 64 ≤ lo.toNat + pc.toNat + false.toNat)
    let pc' := hi + 0#64 + BitVec.ofNat 64 c0.toNat
    lo'.toNat + 2 ^ 64 * pc'.toNat = x.toNat * c.toNat + pc.toNat := by
  dsimp only
  have hmul := bv64_umulw_nat x c
  have hc := bv64_addc_eq (x * c) pc false
  let c0 := decide (2 ^ 64 ≤ (x * c).toNat + pc.toNat + false.toNat)
  let lo' := x * c + pc + BitVec.ofNat 64 false.toNat
  let hi := BitVec.ofNat 64 (x.toNat * c.toNat / 2 ^ 64)
  have hc' : c0.toNat * 2 ^ 64 + lo'.toNat = (x * c).toNat + pc.toNat := by
    change c0.toNat * 2 ^ 64 + lo'.toNat = (x * c).toNat + pc.toNat + false.toNat
    exact hc
  have hmul' : (x * c).toNat + 2 ^ 64 * hi.toNat = x.toNat * c.toNat := hmul
  have hsum : lo'.toNat + 2 ^ 64 * (hi.toNat + c0.toNat) = x.toNat * c.toNat + pc.toNat := by
    rw [Nat.mul_add, Nat.mul_comm (2 ^ 64) c0.toNat]; omega
  have hbound : hi.toNat + c0.toNat < 2 ^ 64 := by
    have hx := x.isLt; have hcl := c.isLt; have hpc := pc.isLt
    have hprod : x.toNat * c.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmax : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ 64 := by decide
    refine Classical.byContradiction fun hge => ?_
    have hbig : 2 ^ 64 * 2 ^ 64 ≤ 2 ^ 64 * (hi.toNat + c0.toNat) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hpc' : (hi + 0#64 + BitVec.ofNat 64 c0.toNat).toNat = hi.toNat + c0.toNat := by
    rw [BitVec.add_zero, BitVec.toNat_add, bv64_bool_toNat, Nat.mod_eq_of_lt hbound]
  rw [hpc']; exact hsum

/-- Single-limb step of `out[k] = (c1 * x[k] - c2 * y[k])`
with carries `p1_c, p2_c` and borrow `br`. -/
public theorem lincomb_sub_step_nat (xk yk c1 c2 p1c p2c : BitVec 64) (br : Bool) :
    let l1 := xk * c1 + p1c + BitVec.ofNat 64 false.toNat
    let c0 := decide (2 ^ 64 ≤ (xk * c1).toNat + p1c.toNat + false.toNat)
    let p1c' := BitVec.ofNat 64 (xk.toNat * c1.toNat / 2 ^ 64) + 0#64 + BitVec.ofNat 64 c0.toNat
    let l2 := yk * c2 + p2c + BitVec.ofNat 64 false.toNat
    let c1' := decide (2 ^ 64 ≤ (yk * c2).toNat + p2c.toNat + false.toNat)
    let p2c' := BitVec.ofNat 64 (yk.toNat * c2.toNat / 2 ^ 64) + 0#64 + BitVec.ofNat 64 c1'.toNat
    let diff := l1 - l2 - BitVec.ofNat 64 br.toNat
    let br' := decide (l1.toNat < l2.toNat + br.toNat)
    diff.toNat + c2.toNat * yk.toNat + p2c.toNat + br.toNat + 2 ^ 64 * p1c'.toNat =
      c1.toNat * xk.toNat + p1c.toNat + 2 ^ 64 * (p2c'.toNat + br'.toNat) := by
  dsimp only
  have hm1 := mul_add_carry_nat xk c1 p1c
  have hm2 := mul_add_carry_nat yk c2 p2c
  dsimp only at hm1 hm2
  have hsub := bv64_subb_eq
    (xk * c1 + p1c + BitVec.ofNat 64 false.toNat)
    (yk * c2 + p2c + BitVec.ofNat 64 false.toNat) br
  rw [Nat.mul_add, Nat.mul_comm (2 ^ 64) (decide _).toNat,
    Nat.mul_comm c1.toNat xk.toNat, Nat.mul_comm c2.toNat yk.toNat]
  omega

/-- Final exactness of `lincomb_sub`: given the loop-exit identity at `k = na` and
`Z + c2 * Y = c1 * X` with `Z < 2^(64 * na)`, we get `limbsVal (out.take na) = Z`! -/
public theorem lincomb_sub_finish_nat {outXs : List (BitVec 64)} {na c1 c2 X Y Z p1c p2c : Nat}
    {br : Bool}
    (hZeq : Z + c2 * Y = c1 * X)
    (hZlt : Z < 2 ^ (64 * na))
    (hloop : limbsVal (outXs.take na) + c2 * Y + 2 ^ (64 * na) * p1c =
      c1 * X + 2 ^ (64 * na) * (p2c + br.toNat)) :
    limbsVal (outXs.take na) = Z := by
  have houtLt : limbsVal (outXs.take na) < 2 ^ (64 * na) := limbsVal_take_lt_pow outXs na
  have heq : limbsVal (outXs.take na) + 2 ^ (64 * na) * p1c =
      Z + 2 ^ (64 * na) * (p2c + br.toNat) := by omega
  have hmod := congrArg (· % 2 ^ (64 * na)) heq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt houtLt, Nat.mod_eq_of_lt hZlt] at hmod
  exact hmod

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
