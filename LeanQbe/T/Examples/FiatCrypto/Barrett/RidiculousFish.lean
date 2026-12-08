/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas

/-!
# RidiculousFish Constant-Time Division-Free Barrett Reduction (`RidiculousFish`)

Arch-free (`0` Amd64/Arm64 imports, `<= std3`) port of Fiat-Crypto's `RidiculousFish.v`
(based on the RidiculousFish "Labor of Division" reciprocal Barrett reduction) and BoringSSL's
`mod_u16`, generalized to both 32-bit and full 64-bit constant-time division-free kernels:

1. Pure `Nat` reciprocal division theory (`clog2`, `pow2_clog2_bounds`, `barrettMagic_bounds`,
   `division_algorithm`, `barrettReduce_eq`, `modU16Pure_eq`) with zero Mathlib dependencies.
2. Division-free DOIT constant-time PHOAS IR kernels in `LeanQbe.T.Expr`:
   - `barrettReduce32Fn` (`barrett_reduce32(n, d, m, sh) -> l`): 32-bit CT Barrett reduction.
   - `barrettReduce64Fn` (`barrett_reduce64(n, d, m, sh) -> l`): full 64-bit CT Barrett reduction
     using `umulw` (`mulx`/`UMULH`) with zero 64-bit overflow across all `n < 2^64`, `1 < d < 2^64`.
3. BoringSSL `modU16Fn` (`mod_u16(n, d) -> l`): exact `n % d` for `n < 2^32`, `1 < d < 2^16`
   computing `p = 64 - clz(d - 1)` and `m = ((1 << (32 + p)) + d - 1) / d - 2^32` on the public
   divisor `d`, followed by division-free Barrett reduction (functionally verified; NOT claimed CT
   because of the public-divisor `udiv`).
4. Weakest-precondition correctness proofs (`barrettReduce32_wp`, `barrettReduce64_wp`,
   `modU16_wp`) and well-formedness (`*_wf`), all `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Barrett

open LeanQbe.T

/-! ## 1. Pure `Nat` RidiculousFish Reciprocal Barrett Theory -/

@[expose] public section

/-- Ceiling base-2 logarithm `⌈log₂ d⌉`: smallest `p` with `d ≤ 2^p`. -/
def clog2 (d : Nat) : Nat :=
  if d ≤ 1 then 0 else Nat.log2 (d - 1) + 1

/-- Shifted reciprocal multiplier `⌈2^(bits + clog2 d) / d⌉ - 2^bits`, fitting in `bits` bits. -/
def barrettMagic (bits d : Nat) : Nat :=
  (2 ^ (bits + clog2 d) + d - 1) / d - 2 ^ bits

/-- Shift parameter `clog2 d - 1` (`< bits` for `1 < d ≤ 2^bits`). -/
def barrettShift (d : Nat) : Nat :=
  clog2 d - 1

/-- Pure `Nat` model of shifted overflow-free RidiculousFish Barrett reduction. -/
def barrettReducePure (bits n d m sh : Nat) : Nat :=
  let q := (n * m) / 2 ^ bits
  let t := (n - q) / 2 + q
  let qf := t / 2 ^ sh
  n - d * qf

/-- Pure `Nat` model of BoringSSL `mod_u16(n, d)`. -/
def modU16Pure (n d : Nat) : Nat :=
  barrettReducePure 32 n d (barrettMagic 32 d) (barrettShift d)

end

public section

theorem clog2_pos {d : Nat} (hd : 1 < d) : 0 < clog2 d := by
  unfold clog2
  have h1 : ¬ d ≤ 1 := by omega
  simp [h1]

theorem pow2_clog2_bounds {d : Nat} (hd : 1 < d) :
    d ≤ 2 ^ clog2 d ∧ 2 ^ clog2 d < 2 * d := by
  unfold clog2
  have h1 : ¬ d ≤ 1 := by omega
  simp only [h1, ↓reduceIte]
  have hne : d - 1 ≠ 0 := by omega
  have hlo : 2 ^ Nat.log2 (d - 1) ≤ d - 1 := Nat.log2_self_le hne
  have hhi : d - 1 < 2 ^ (Nat.log2 (d - 1) + 1) := Nat.lt_log2_self
  have hpow : 2 ^ (Nat.log2 (d - 1) + 1) = 2 * 2 ^ Nat.log2 (d - 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

theorem clog2_le {d bits : Nat} (hd : 1 < d) (hlt : d ≤ 2 ^ bits) :
    clog2 d ≤ bits := by
  have hb := pow2_clog2_bounds hd
  apply Nat.le_of_not_gt
  intro hgt
  have hge : bits + 1 ≤ clog2 d := by omega
  have hpow : 2 ^ (bits + 1) ≤ 2 ^ clog2 d := Nat.pow_le_pow_right (by decide) hge
  rw [Nat.pow_succ, Nat.mul_comm] at hpow
  omega

theorem mul_div_ceil_ge {a d : Nat} (hd : 0 < d) :
    a ≤ d * ((a + d - 1) / d) := by
  have hdm := Nat.div_add_mod (a + d - 1) d
  have hmod : (a + d - 1) % d < d := Nat.mod_lt _ hd
  omega

theorem barrettMagic_full_bounds {bits d : Nat} (hd : 1 < d) (hd2 : d ≤ 2 ^ bits) :
    2 ^ bits ≤ (2 ^ (bits + clog2 d) + d - 1) / d ∧
      (2 ^ (bits + clog2 d) + d - 1) / d < 2 * 2 ^ bits := by
  have hd0 : 0 < d := by omega
  have hcb := pow2_clog2_bounds hd
  have hpow : 2 ^ (bits + clog2 d) = 2 ^ bits * 2 ^ clog2 d := Nat.pow_add 2 bits (clog2 d)
  constructor
  · rw [Nat.le_div_iff_mul_le hd0, hpow]
    have hmul : 2 ^ bits * d ≤ 2 ^ bits * 2 ^ clog2 d := Nat.mul_le_mul_left _ hcb.1
    omega
  · rw [Nat.div_lt_iff_lt_mul hd0, hpow]
    have hmul : 2 ^ bits * 2 ^ clog2 d ≤ 2 ^ bits * (2 * d - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsub : 2 ^ bits * (2 * d - 1) + 2 ^ bits = 2 * 2 ^ bits * d := by
      have h1 : 2 ^ bits * (2 * d - 1) + 2 ^ bits = 2 ^ bits * ((2 * d - 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [h1, show (2 * d - 1) + 1 = 2 * d by omega]
      ac_rfl
    omega

theorem barrettMagic_lt {bits d : Nat} (hd : 1 < d) (hd2 : d ≤ 2 ^ bits) :
    barrettMagic bits d < 2 ^ bits := by
  have hb := barrettMagic_full_bounds hd hd2
  unfold barrettMagic
  omega

theorem barrettMagic_add_pow {bits d : Nat} (hd : 1 < d) (hd2 : d ≤ 2 ^ bits) :
    2 ^ bits + barrettMagic bits d = (2 ^ (bits + clog2 d) + d - 1) / d := by
  have hb := barrettMagic_full_bounds hd hd2
  unfold barrettMagic
  omega

/-- Main RidiculousFish theorem (`RidiculousFish.v:229`): ceiling reciprocal multiplication
computes exact integer division `n / d` for all `n < 2^bits`, `1 < d`, `bits + clog2 d ≤ k`. -/
theorem division_algorithm {bits n d k : Nat} (hn : n < 2 ^ bits) (hd : 1 < d)
    (hk : bits + clog2 d ≤ k) :
    n * ((2 ^ k + d - 1) / d) / 2 ^ k = n / d := by
  have hd0 : 0 < d := by omega
  have h2k : 0 < 2 ^ k := Nat.pow_pos (by decide)
  let M := (2 ^ k + d - 1) / d
  change n * M / 2 ^ k = n / d
  apply Nat.le_antisymm
  · -- Upper bound: `n * M / 2^k ≤ n / d` via `d * (n * M) < d * ((n / d + 1) * 2^k)`.
    have hlt_q : n * M < (n / d + 1) * 2 ^ k := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      have hdm : d * M ≤ 2 ^ k + d - 1 := Nat.mul_div_le (2 ^ k + d - 1) d
      have h1 : d * (n * M) ≤ n * (2 ^ k + d - 1) := by
        rw [show d * (n * M) = n * (d * M) by ac_rfl]
        exact Nat.mul_le_mul_left n hdm
      have h2 : n * (2 ^ k + d - 1) = n * 2 ^ k + n * (d - 1) := by
        rw [show 2 ^ k + d - 1 = 2 ^ k + (d - 1) by omega, Nat.mul_add]
      have hcb := pow2_clog2_bounds hd
      have herr : n * (d - 1) < 2 ^ k := by
        have hdm1 : d - 1 < 2 ^ clog2 d := by omega
        have hm1 : n * (d - 1) ≤ (2 ^ bits - 1) * (2 ^ clog2 d - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hpos1 : 0 < 2 ^ bits := Nat.pow_pos (by decide)
        have hpos2 : 0 < 2 ^ clog2 d := Nat.pow_pos (by decide)
        have hm2 : (2 ^ bits - 1) * (2 ^ clog2 d - 1) < 2 ^ bits * 2 ^ clog2 d := by
          calc (2 ^ bits - 1) * (2 ^ clog2 d - 1)
              ≤ (2 ^ bits - 1) * 2 ^ clog2 d := Nat.mul_le_mul_left _ (by omega)
            _ < 2 ^ bits * 2 ^ clog2 d := Nat.mul_lt_mul_of_pos_right (by omega) hpos2
        have hm3 : 2 ^ bits * 2 ^ clog2 d ≤ 2 ^ k := by
          rw [← Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide) hk
        omega
      have hdivmod := Nat.div_add_mod n d
      have hmodlt : n % d < d := Nat.mod_lt n hd0
      have hn1 : n + 1 ≤ d * (n / d + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have h3 : (n + 1) * 2 ^ k ≤ d * ((n / d + 1) * 2 ^ k) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (2 ^ k) hn1
      have h4 : n * 2 ^ k + 2 ^ k = (n + 1) * 2 ^ k := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hdivlt : n * M / 2 ^ k < n / d + 1 := (Nat.div_lt_iff_lt_mul h2k).2 hlt_q
    omega
  · -- Lower bound: `n / d ≤ n * M / 2^k` via `(n / d) * 2^k ≤ n * M`.
    rw [Nat.le_div_iff_mul_le h2k]
    have hceil : 2 ^ k ≤ d * M := mul_div_ceil_ge hd0
    have h1 : (n / d) * 2 ^ k ≤ (n / d) * (d * M) := Nat.mul_le_mul_left _ hceil
    have h2 : (n / d) * (d * M) = (d * (n / d)) * M := by ac_rfl
    have h3 : (d * (n / d)) * M ≤ n * M := Nat.mul_le_mul_right M (Nat.mul_div_le n d)
    omega

theorem barrett_quot_eq {bits n d : Nat} (hn : n < 2 ^ bits) (hd : 1 < d) (hd2 : d ≤ 2 ^ bits) :
    let m := barrettMagic bits d
    let q := (n * m) / 2 ^ bits
    let t := (n - q) / 2 + q
    t / 2 ^ (clog2 d - 1) = n / d := by
  intro m q t
  have h2b : 0 < 2 ^ bits := Nat.pow_pos (by decide)
  have hm_lt : m < 2 ^ bits := barrettMagic_lt hd hd2
  have hq_le : q ≤ n := by
    dsimp only [q]
    have hmul : n * m ≤ 2 ^ bits * n := by
      rw [Nat.mul_comm (2 ^ bits) n]
      exact Nat.mul_le_mul_left n (by omega)
    exact Nat.div_le_of_le_mul hmul
  have ht_eq : t = (n + q) / 2 := by
    dsimp only [t]
    omega
  have hp_pos : 0 < clog2 d := clog2_pos hd
  have hdiv1 : t / 2 ^ (clog2 d - 1) = (n + q) / 2 ^ clog2 d := by
    rw [ht_eq, Nat.div_div_eq_div_mul, ← Nat.pow_succ', show (clog2 d - 1).succ = clog2 d by omega]
  have hnq : n + q = (n * (2 ^ bits + m)) / 2 ^ bits := by
    dsimp only [q]
    rw [Nat.mul_add, Nat.add_comm (n * 2 ^ bits), Nat.add_mul_div_right _ _ h2b, Nat.add_comm]
  rw [hdiv1, hnq, Nat.div_div_eq_div_mul, ← Nat.pow_add, barrettMagic_add_pow hd hd2]
  exact division_algorithm hn hd (Nat.le_refl _)

/-- Overflow-free RidiculousFish Barrett reduction equals `n % d` for any bit width `bits`. -/
theorem barrettReducePure_eq {bits n d : Nat} (hn : n < 2 ^ bits) (hd : 1 < d)
    (hd2 : d ≤ 2 ^ bits) :
    barrettReducePure bits n d (barrettMagic bits d) (barrettShift d) = n % d := by
  unfold barrettReducePure barrettShift
  have hq := barrett_quot_eq hn hd hd2
  dsimp only at hq ⊢
  rw [hq]
  have hdm := Nat.div_add_mod n d
  omega

/-- BoringSSL `mod_u16` pure model equals `n % d` (`RidiculousFish.v:287`). -/
theorem modU16Pure_eq {n d : Nat} (hn : n < 2 ^ 32) (hd : 1 < d) (hd16 : d < 2 ^ 16) :
    modU16Pure n d = n % d :=
  barrettReducePure_eq hn hd (by omega)

end

/-! ## 2. `BitVec.clz` Bridge for `clog2 d` -/

/-- For any nonzero `n`-bit vector `x` (`0 < x.toNat`), `n - x.clz.toNat = Nat.log2 x.toNat + 1`. -/
public theorem sub_clz_toNat_eq_log2_succ {n : Nat} {x : BitVec n} (hx : 0 < x.toNat) :
    n - x.clz.toNat = Nat.log2 x.toNat + 1 := by
  have hne : x ≠ 0 := by
    intro h; rw [h] at hx; simp at hx
  have hlt : Nat.log2 x.toNat + 1 ≤ n := by
    apply Nat.le_of_not_gt
    intro hgt
    have hpow : 2 ^ n ≤ 2 ^ Nat.log2 x.toNat := Nat.pow_le_pow_right (by decide) (by omega)
    have hle : 2 ^ Nat.log2 x.toNat ≤ x.toNat := Nat.log2_self_le (by omega)
    have hxis := x.isLt
    omega
  rw [BitVec.toNat_clz]
  simp only [hne, ↓reduceIte]
  omega

/-- `BitVec 64` realization of `clog2 d`: `64#64 - (d - 1#64).clz = BitVec.ofNat 64 (clog2 d)`. -/
public theorem bv64_clog2_eq {d : BitVec 64} (hd : 1 < d.toNat) :
    64#64 - (d - 1#64).clz = BitVec.ofNat 64 (clog2 d.toNat) := by
  have hdm1 : (d - 1#64).toNat = d.toNat - 1 := by
    rw [BitVec.toNat_sub]
    have hdlt : d.toNat < 2 ^ 64 := d.isLt
    have : (1#64 : BitVec 64).toNat = 1 := rfl
    omega
  have hpos : 0 < (d - 1#64).toNat := by omega
  have hclz := sub_clz_toNat_eq_log2_succ (x := d - 1#64) hpos
  have hclz_le : (d - 1#64).clz.toNat ≤ 64 := by
    rw [BitVec.toNat_clz]; split <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  have hclog : clog2 d.toNat = Nat.log2 (d.toNat - 1) + 1 := by
    unfold clog2
    have h1 : ¬ d.toNat ≤ 1 := by omega
    simp [h1]
  have hclog_le : clog2 d.toNat ≤ 64 := clog2_le hd (Nat.le_of_lt d.isLt)
  rw [hdm1] at hclz
  omega

/-! ## 3. LeanQbe PHOAS IR Kernels (`barrett_reduce32`, `barrett_reduce64`, `mod_u16`) -/

@[expose] public section

/-- Constant-time division-free 32-bit Barrett reduction: `barrett_reduce32(n, d, m, sh) -> n % d`.
Uses `mul`, `shr`, `sub`, `add` only (zero divisions, zero branches; 100% DOIT). -/
def barrettReduce32 : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%n:l, %d:l, %m:l, %sh:l) -> l {
    %prod:l = mul %n, %m
    %q:l    = shr %prod, 32
    %diff:l = sub %n, %q
    %half:l = shr %diff, 1
    %t:l    = add %half, %q
    %qf:l   = shr %t, %sh
    %dq:l   = mul %d, %qf
    %rem:l  = sub %n, %dq
    ret %rem
  }

/-- Constant-time division-free 64-bit Barrett reduction: `barrett_reduce64(n, d, m, sh) -> n % d`.
Uses `umulw` (`mulx`/`UMULH`), `sub`, `shr`, `add`, `mul` only (zero divisions, zero branches;
100% DOIT, overflow-free across all `n < 2^64`, `1 < d < 2^64`). -/
def barrettReduce64 : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%n:l, %d:l, %m:l, %sh:l) -> l {
    %_:l, %q:l = umulw %n, %m
    %diff:l    = sub %n, %q
    %half:l    = shr %diff, 1
    %t:l       = add %half, %q
    %qf:l      = shr %t, %sh
    %dq:l      = mul %d, %qf
    %rem:l     = sub %n, %dq
    ret %rem
  }

/-- BoringSSL `mod_u16(n, d) -> n % d` for `n < 2^32`, `1 < d < 2^16`.
Computes `p = 64 - clz(d - 1)` and `m = ((1 << (32 + p)) + d - 1) / d - 2^32` using `clz` and a
public-divisor `udiv`, then finishes with division-free Barrett reduction. -/
def modU16 : Func [i64, i64] [i64] :=
  tqbe(%n:l, %d:l) -> l {
    %dm1:l   = sub %d, 1
    %lz:l    = clz %dm1
    %p:l     = sub 64, %lz
    %sh1:l   = add 32, %p
    %one:l   = shl 1, %sh1
    %num0:l  = add %one, %d
    %num:l   = sub %num0, 1
    %mfull:l = udiv %num, %d
    %m:l     = sub %mfull, 4294967296
    %prod:l  = mul %n, %m
    %q:l     = shr %prod, 32
    %diff:l  = sub %n, %q
    %half:l  = shr %diff, 1
    %t:l     = add %half, %q
    %sh:l    = sub %p, 1
    %qf:l    = shr %t, %sh
    %dq:l    = mul %d, %qf
    %rem:l   = sub %n, %dq
    ret %rem
  }

def barrettReduce32Fn : Fn := ⟨"barrett_reduce32", [i64, i64, i64, i64], [i64], barrettReduce32⟩
def barrettReduce64Fn : Fn := ⟨"barrett_reduce64", [i64, i64, i64, i64], [i64], barrettReduce64⟩
def modU16Fn : Fn := ⟨"mod_u16", [i64, i64], [i64], modU16⟩

def barrettReduce32Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (n, d, m, sh, ()) m0 Q _ =>
    n.toNat < 2 ^ 32 ∧ 1 < d.toNat ∧ d.toNat < 2 ^ 32 ∧
      m.toNat = barrettMagic 32 d.toNat ∧ sh.toNat = barrettShift d.toNat ∧
      Q (BitVec.ofNat 64 (n.toNat % d.toNat), ()) m0

def barrettReduce64Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (n, d, m, sh, ()) m0 Q _ =>
    1 < d.toNat ∧ m.toNat = barrettMagic 64 d.toNat ∧ sh.toNat = barrettShift d.toNat ∧
      Q (BitVec.ofNat 64 (n.toNat % d.toNat), ()) m0

def modU16Spec : Spec [i64, i64] [i64] :=
  fun (n, d, ()) m0 Q _ =>
    n.toNat < 2 ^ 32 ∧ 1 < d.toNat ∧ d.toNat < 2 ^ 16 ∧
      Q (BitVec.ofNat 64 (n.toNat % d.toNat), ()) m0

end

/-! ## 4. Weakest-Precondition Correctness Proofs (`<= std3`) -/

private theorem bv64_barrett_tail_eq {bits : Nat} {n d q sh : BitVec 64}
    (hbits : bits ≤ 64) (hn : n.toNat < 2 ^ bits) (hd : 1 < d.toNat) (hd2 : d.toNat ≤ 2 ^ bits)
    (hq_eq : q.toNat = n.toNat * barrettMagic bits d.toNat / 2 ^ bits)
    (hsh_eq : sh.toNat = barrettShift d.toNat) :
    n - d * (((n - q) >>> ((1#64 : BitVec 64).toNat % 64) + q) >>> (sh.toNat % 64)) =
      BitVec.ofNat 64 (n.toNat % d.toNat) := by
  have h2b : 0 < 2 ^ bits := Nat.pow_pos (by decide)
  have h2b_le : 2 ^ bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hbits
  have hm_lt : barrettMagic bits d.toNat < 2 ^ bits := barrettMagic_lt hd hd2
  have hq_le : q.toNat ≤ n.toNat := by
    rw [hq_eq]
    have hmul : n.toNat * barrettMagic bits d.toNat ≤ 2 ^ bits * n.toNat := by
      rw [Nat.mul_comm (2 ^ bits) n.toNat]
      exact Nat.mul_le_mul_left n.toNat (by omega)
    exact Nat.div_le_of_le_mul hmul
  have hdiff : (n - q).toNat = n.toNat - q.toNat := by
    rw [BitVec.toNat_sub]; have := n.isLt; omega
  have hhalf : ((n - q) >>> 1).toNat = (n.toNat - q.toNat) / 2 := by
    rw [BitVec.toNat_ushiftRight, hdiff, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have ht_lt : (n.toNat - q.toNat) / 2 + q.toNat < 2 ^ 64 := by omega
  have ht : (((n - q) >>> 1) + q).toNat = (n.toNat - q.toNat) / 2 + q.toNat := by
    rw [BitVec.toNat_add, hhalf]; exact Nat.mod_eq_of_lt ht_lt
  have hsh_lt : sh.toNat < 64 := by
    rw [hsh_eq]; unfold barrettShift
    have hcle := clog2_le hd hd2
    have hcpos := clog2_pos hd
    omega
  have hqf : ((((n - q) >>> 1) + q) >>> (sh.toNat % 64)).toNat = n.toNat / d.toNat := by
    rw [Nat.mod_eq_of_lt hsh_lt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      ht, hsh_eq, hq_eq]
    unfold barrettShift
    exact barrett_quot_eq hn hd hd2
  have hdq_le : d.toNat * (n.toNat / d.toNat) ≤ n.toNat := Nat.mul_div_le n.toNat d.toNat
  have hdq : (d * ((((n - q) >>> 1) + q) >>> (sh.toNat % 64))).toNat =
      d.toNat * (n.toNat / d.toNat) := by
    rw [BitVec.toNat_mul, hqf]
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#64 : BitVec 64).toNat % 64 = 1 := by decide
  rw [h1, BitVec.toNat_sub, hdq, BitVec.toNat_ofNat]
  have hdm := Nat.div_add_mod n.toNat d.toNat
  have hmodlt : n.toNat % d.toNat < 2 ^ 64 := by omega
  omega

public section

theorem barrettReduce32_wp (Γ : Env) :
    ∀ args m Q X, barrettReduce32Spec args m Q X →
      Func.spec Γ barrettReduce32 args m Q X := by
  rintro ⟨n, d, m, sh, ⟨⟩⟩ m0 Q X ⟨hn, hd, hd32, hm, hsh, hQ⟩
  unfold Func.spec Func.wp barrettReduce32
  simp only [wp_let_mul_eq, wp_let_lshr_eq, wp_let_sub_eq, wp_let_add_eq, wp_ret,
    vals_cons, vals_nil, Arg.val, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2]
  have hprod : (n * m).toNat = n.toNat * m.toNat := by
    rw [BitVec.toNat_mul]
    have hmlt : m.toNat < 2 ^ 32 := hm ▸ barrettMagic_lt hd (by omega)
    have hlt : n.toNat * m.toNat < 2 ^ 64 := by
      calc n.toNat * m.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hn hmlt
        _ = 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt hlt
  have hq : ((n * m) >>> ((32#64 : BitVec 64).toNat % 64)).toNat =
      n.toNat * barrettMagic 32 d.toNat / 2 ^ 32 := by
    rw [show (32#64 : BitVec 64).toNat % 64 = 32 by decide, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hprod, hm]
  have hres := bv64_barrett_tail_eq (bits := 32) (by decide) hn hd (by omega) hq hsh
  simpa using (hres ▸ hQ)

theorem barrettReduce64_wp (Γ : Env) :
    ∀ args m Q X, barrettReduce64Spec args m Q X →
      Func.spec Γ barrettReduce64 args m Q X := by
  rintro ⟨n, d, m, sh, ⟨⟩⟩ m0 Q X ⟨hd, hm, hsh, hQ⟩
  unfold Func.spec Func.wp barrettReduce64
  simp only [wp_let_umulw_eq, wp_let_sub_eq, wp_let_lshr_eq, wp_let_add_eq, wp_let_mul_eq,
    wp_ret, vals_cons, vals_nil, Arg.val, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2]
  have hq : (BitVec.ofNat 64 (n.toNat * m.toNat / 2 ^ 64)).toNat =
      n.toNat * barrettMagic 64 d.toNat / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, hm]
    have hmlt : barrettMagic 64 d.toNat < 2 ^ 64 := barrettMagic_lt hd (Nat.le_of_lt d.isLt)
    have hlt : n.toNat * barrettMagic 64 d.toNat / 2 ^ 64 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)]
      exact Nat.mul_lt_mul_of_lt_of_lt n.isLt hmlt
    exact Nat.mod_eq_of_lt hlt
  have hres := bv64_barrett_tail_eq (bits := 64) (Nat.le_refl 64) n.isLt hd
    (Nat.le_of_lt d.isLt) hq hsh
  simpa using (hres ▸ hQ)

theorem modU16_wp (Γ : Env) :
    ∀ args m Q X, modU16Spec args m Q X →
      Func.spec Γ modU16 args m Q X := by
  rintro ⟨n, d, ⟨⟩⟩ m0 Q X ⟨hn, hd, hd16, hQ⟩
  unfold Func.spec Func.wp modU16
  simp only [wp_let_sub_eq, wp_let_clz_eq, wp_let_add_eq, wp_let_shl_eq, wp_let_udiv_eq,
    wp_let_mul_eq, wp_let_lshr_eq, wp_ret, vals_cons, vals_nil, Arg.val, Ty.hasFloat,
    Bool.false_eq_true, ↓reduceIte, lift2]
  have hd_ne : d ≠ 0#64 := by
    intro h
    rw [h] at hd
    simp at hd
  refine ⟨hd_ne, ?_⟩
  have hp_bv : 64#64 - (d - 1#64).clz = BitVec.ofNat 64 (clog2 d.toNat) := bv64_clog2_eq hd
  have hp_pos : 0 < clog2 d.toNat := clog2_pos hd
  have hp_le : clog2 d.toNat ≤ 16 := clog2_le hd (by omega)
  let p_bv := 64#64 - (d - 1#64).clz
  have hp_nat : p_bv.toNat = clog2 d.toNat := by
    dsimp only [p_bv]; rw [hp_bv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsh1_nat : (32#64 + p_bv).toNat = 32 + clog2 d.toNat := by
    rw [BitVec.toNat_add, hp_nat]
    have : (32#64 : BitVec 64).toNat = 32 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  have hsh1_lt : (32#64 + p_bv).toNat < 64 := by omega
  have hone_nat : ((1#64 : BitVec 64) <<< ((32#64 + p_bv).toNat % 64)).toNat =
      2 ^ (32 + clog2 d.toNat) := by
    rw [Nat.mod_eq_of_lt hsh1_lt, BitVec.toNat_shiftLeft, hsh1_nat]
    have hpow_lt : 2 ^ (32 + clog2 d.toNat) < 2 ^ 64 :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt hpow_lt
  have hpow48 : 2 ^ (32 + clog2 d.toNat) ≤ 2 ^ 48 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hnum0_nat : ((1#64 <<< ((32#64 + p_bv).toNat % 64)) + d).toNat =
      2 ^ (32 + clog2 d.toNat) + d.toNat := by
    rw [BitVec.toNat_add, hone_nat]
    exact Nat.mod_eq_of_lt (by omega)
  have hnum_nat : (((1#64 <<< ((32#64 + p_bv).toNat % 64)) + d) - 1#64).toNat =
      2 ^ (32 + clog2 d.toNat) + d.toNat - 1 := by
    rw [BitVec.toNat_sub, hnum0_nat]
    have : (1#64 : BitVec 64).toNat = 1 := rfl
    omega
  have hmfull_nat : ((((1#64 <<< ((32#64 + p_bv).toNat % 64)) + d) - 1#64) / d).toNat =
      (2 ^ (32 + clog2 d.toNat) + d.toNat - 1) / d.toNat := by
    rw [BitVec.toNat_udiv, hnum_nat]
  have hmb := barrettMagic_full_bounds (bits := 32) hd (by omega)
  let m_bv := ((((1#64 <<< ((32#64 + p_bv).toNat % 64)) + d) - 1#64) / d) - 4294967296#64
  have hm_nat : m_bv.toNat = barrettMagic 32 d.toNat := by
    dsimp only [m_bv, barrettMagic]
    rw [BitVec.toNat_sub, hmfull_nat]
    have : (4294967296#64 : BitVec 64).toNat = 2 ^ 32 := by decide
    omega
  have hsh_nat : (p_bv - 1#64).toNat = barrettShift d.toNat := by
    unfold barrettShift
    rw [BitVec.toNat_sub, hp_nat]
    have : (1#64 : BitVec 64).toNat = 1 := rfl
    omega
  have hprod : (n * m_bv).toNat = n.toNat * m_bv.toNat := by
    rw [BitVec.toNat_mul]
    have hmlt : m_bv.toNat < 2 ^ 32 := hm_nat ▸ barrettMagic_lt hd (by omega)
    have hlt : n.toNat * m_bv.toNat < 2 ^ 64 := by
      calc n.toNat * m_bv.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hn hmlt
        _ = 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt hlt
  have hq : ((n * m_bv) >>> ((32#64 : BitVec 64).toNat % 64)).toNat =
      n.toNat * barrettMagic 32 d.toNat / 2 ^ 32 := by
    rw [show (32#64 : BitVec 64).toNat % 64 = 32 by decide, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hprod, hm_nat]
  have hres := bv64_barrett_tail_eq (bits := 32) (by decide) hn hd (by omega) hq hsh_nat
  simpa only [p_bv, m_bv] using (hres ▸ hQ)

theorem barrettReduce32_wf : Func.Wf barrettReduce32 := by t_wf_reify
theorem barrettReduce64_wf : Func.Wf barrettReduce64 := by t_wf_reify
theorem modU16_wf : Func.Wf modU16 := by t_wf_reify

end

end LeanQbe.T.Examples.FiatCrypto.Barrett
