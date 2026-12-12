/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.UlongExtras
public import LeanQbe.T.Examples.Flint.Spec.UlongExtras
import Init.Omega

/-!
# Pure Arithmetic Lemmas for FLINT `ulong_extras` & `nmod` (`Flint/Proofs/UlongMath.lean`)

Proves (`<= std3`, `0` `sorry`):
1. `clz` normalization bounds (`clz64_eq_nmodNorm`, `nmodParamsOk_of_clz`)
2. Möller–Granlund reciprocal characterization (`mollerInv_bounds`, `mollerInv_unique`)
3. **Möller–Granlund Algorithm 4 (`udiv_qrnnd_preinv_correct`)**: exact 128-by-64 division without
   hardware division for ALL `2^63 ≤ d < 2^64`, `nh < d`, `nl < 2^64`
4. **Shoup's modular multiplication (`mulmod_shoup_correct`)**: exact `(w * t) % n` for ALL
   `0 < n ≤ 2^63`, `w < n`, `t < 2^64`
5. Pre-normalized 1-limb, 2-limb, and 3-limb modular reduction & `nmod_add`/`sub`/`neg`/`pow`
6. Parity-tracked unsigned extended Euclidean (`n_gcdinv`) invariant & bounds
   (`r0 * t1 + r1 * t0 = y`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

public section

/-! ## 1. `BitVec.clz` Normalization & `mollerInv` Bounds -/

theorem clz64_eq_nmodNorm {n : BitVec 64} (hn : 0 < n.toNat) :
    n.clz.toNat = nmodNorm n.toNat ∧
    n.clz.toNat < 64 ∧
    2 ^ 63 ≤ n.toNat * 2 ^ n.clz.toNat ∧
    n.toNat * 2 ^ n.clz.toNat < 2 ^ 64 := by
  have hne : n ≠ 0 := fun h => by rw [h] at hn; simp at hn
  have hlt64 : n.toNat < 2 ^ 64 := n.isLt
  have hlog_lt : Nat.log2 n.toNat < 64 := (Nat.log2_lt (by omega)).mpr hlt64
  have hclz : n.clz.toNat = 63 - Nat.log2 n.toNat := by
    rw [BitVec.toNat_clz, ite_eq_right (fun h => absurd h hne)]
    omega
  have hnorm : nmodNorm n.toNat = 63 - Nat.log2 n.toNat := by
    unfold nmodNorm; rw [ite_eq_right (fun h => by omega)]
  have hlo : 2 ^ Nat.log2 n.toNat ≤ n.toNat := Nat.log2_self_le (by omega)
  have hhi : n.toNat < 2 ^ (Nat.log2 n.toNat + 1) := Nat.lt_log2_self
  have hpow63 : 2 ^ Nat.log2 n.toNat * 2 ^ (63 - Nat.log2 n.toNat) = 2 ^ 63 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow64 : 2 ^ (Nat.log2 n.toNat + 1) * 2 ^ (63 - Nat.log2 n.toNat) = 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1; omega
  refine ⟨hclz.trans hnorm.symm, by omega, ?_, ?_⟩
  · rw [hclz, ← hpow63]; exact Nat.mul_le_mul_right _ hlo
  · rw [hclz, ← hpow64]; exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)

theorem nmodParamsOk_of_clz {n ninv : BitVec 64} (hn : 0 < n.toNat)
    (hinv : ninv.toNat = mollerInv (n.toNat * 2 ^ nmodNorm n.toNat)) :
    NmodParamsOk n ninv n.clz := by
  have hc := clz64_eq_nmodNorm hn
  refine ⟨hn, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_⟩
  rwa [hc.1]

theorem mollerInv_bounds {d : Nat} (hlo : 2 ^ 63 ≤ d) (hhi : d < 2 ^ 64) :
    mollerInv d < 2 ^ 64 ∧
    d * (2 ^ 64 + mollerInv d) ≤ 2 ^ 128 - 1 ∧
    2 ^ 128 - 1 < d * (2 ^ 64 + mollerInv d + 1) := by
  have hd0 : 0 < d := by omega
  have hq_ge : 2 ^ 64 ≤ (2 ^ 128 - 1) / d := by
    rw [Nat.le_div_iff_mul_le hd0]
    have : 2 ^ 64 * d ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hq_lt : (2 ^ 128 - 1) / d < 2 * 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul hd0]
    have : 2 * 2 ^ 64 * 2 ^ 63 ≤ 2 * 2 ^ 64 * d := Nat.mul_le_mul_left _ hlo
    omega
  have hadd : 2 ^ 64 + mollerInv d = (2 ^ 128 - 1) / d := by unfold mollerInv; omega
  have hdm := Nat.div_add_mod (2 ^ 128 - 1) d
  have hmod := Nat.mod_lt (2 ^ 128 - 1) hd0
  refine ⟨by unfold mollerInv; omega, ?_, ?_⟩
  · rw [hadd]; omega
  · rw [show 2 ^ 64 + mollerInv d + 1 = (2 ^ 128 - 1) / d + 1 by omega, Nat.mul_add, Nat.mul_one]
    omega

theorem mollerInv_unique {d v : Nat} (hlo : 2 ^ 63 ≤ d) (hhi : d < 2 ^ 64)
    (hle : d * (2 ^ 64 + v) ≤ 2 ^ 128 - 1)
    (hgt : 2 ^ 128 - 1 < d * (2 ^ 64 + v + 1)) :
    v = mollerInv d := by
  have hb := mollerInv_bounds hlo hhi
  rcases Nat.lt_trichotomy v (mollerInv d) with hlt | heq | hgt'
  · have : d * (2 ^ 64 + v + 1) ≤ d * (2 ^ 64 + mollerInv d) :=
      Nat.mul_le_mul_left d (by omega)
    omega
  · exact heq
  · have : d * (2 ^ 64 + mollerInv d + 1) ≤ d * (2 ^ 64 + v) :=
      Nat.mul_le_mul_left d (by omega)
    omega

theorem bv64_not_toNat (x : BitVec 64) : (~~~x).toNat = 2 ^ 64 - 1 - x.toNat := by
  have hadd : x + ~~~x = 0xFFFFFFFFFFFFFFFF#64 := by bv_omega
  have hto := congrArg BitVec.toNat hadd
  rw [BitVec.toNat_add,
    show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl] at hto
  have hx := x.isLt
  have hnx := (~~~x).isLt
  omega

theorem bv64_shl_toNat {x k : BitVec 64}
    (hfit : x.toNat * 2 ^ k.toNat < 2 ^ 64) :
    (x <<< k).toNat = x.toNat * 2 ^ k.toNat := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hfit]

theorem bv64_shr_toNat (x k : BitVec 64) :
    (x >>> k).toNat = x.toNat / 2 ^ k.toNat := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## 2. Möller–Granlund Algorithm 4 (`flint_udiv_qrnnd_preinv`) Exactness -/

private theorem bv64_sub_mul_eq_mod {nh nl d : BitVec 64} {qNat : Nat}
    (hq : qNat * d.toNat ≤ nh.toNat * 2 ^ 64 + nl.toNat)
    (hdiff : nh.toNat * 2 ^ 64 + nl.toNat - qNat * d.toNat < 2 ^ 64) :
    nl - BitVec.ofNat 64 qNat * d =
      BitVec.ofNat 64 (nh.toNat * 2 ^ 64 + nl.toNat - qNat * d.toNat) := by
  let r := nh.toNat * 2 ^ 64 + nl.toNat - qNat * d.toNat
  have hr : r + qNat * d.toNat = nh.toNat * 2 ^ 64 + nl.toNat := Nat.sub_add_cancel hq
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 r + BitVec.ofNat 64 qNat * d).toNat = nl.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hdiff, Nat.mod_mul_mod, Nat.add_mod_mod, hr,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt nl.isLt]
  have hbv : BitVec.ofNat 64 r + BitVec.ofNat 64 qNat * d = nl := BitVec.eq_of_toNat_eq h1
  have hsub : nl - BitVec.ofNat 64 qNat * d = BitVec.ofNat 64 r := by
    rw [← hbv, BitVec.add_sub_cancel]
  exact congrArg BitVec.toNat hsub

private theorem bv64_sub_mul_eq_wrap {nh nl d : BitVec 64} {qNat : Nat}
    (hgt : nh.toNat * 2 ^ 64 + nl.toNat < qNat * d.toNat)
    (hdiff : qNat * d.toNat - (nh.toNat * 2 ^ 64 + nl.toNat) ≤ d.toNat) :
    nl - BitVec.ofNat 64 qNat * d =
      BitVec.ofNat 64 (2 ^ 64 + (nh.toNat * 2 ^ 64 + nl.toNat) - qNat * d.toNat) := by
  let u := nh.toNat * 2 ^ 64 + nl.toNat
  let r := 2 ^ 64 + u - qNat * d.toNat
  have hdLt := d.isLt
  have hrLt : r < 2 ^ 64 := by omega
  have hr : r + qNat * d.toNat = (nh.toNat + 1) * 2 ^ 64 + nl.toNat := by
    dsimp only [r, u]; rw [Nat.add_mul, Nat.one_mul]; omega
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 r + BitVec.ofNat 64 qNat * d).toNat = nl.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrLt, Nat.mod_mul_mod, Nat.add_mod_mod, hr,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt nl.isLt]
  have hbv : BitVec.ofNat 64 r + BitVec.ofNat 64 qNat * d = nl := BitVec.eq_of_toNat_eq h1
  have hsub : nl - BitVec.ofNat 64 qNat * d = BitVec.ofNat 64 r := by
    rw [← hbv, BitVec.add_sub_cancel]
  exact congrArg BitVec.toNat hsub

private theorem div_mod_unique {u d q r : Nat} (hd : 0 < d) (hr : r < d) (heq : u = q * d + r) :
    u / d = q ∧ u % d = r := by
  have h1 : u = d * q + r := by rw [heq, Nat.mul_comm]
  constructor
  · calc u / d = (d * q + r) / d := by rw [h1]
      _ = q + r / d := Nat.mul_add_div hd q r
      _ = q := by rw [Nat.div_eq_of_lt hr, Nat.add_zero]
  · calc u % d = (d * q + r) % d := by rw [h1]
      _ = r % d := Nat.mul_add_mod d q r
      _ = r := Nat.mod_eq_of_lt hr

private theorem mul_sub_one_add {a b : Nat} (hb : 0 < b) : a * (b - 1) + a = a * b := by
  calc a * (b - 1) + a = a * (b - 1) + a * 1 := by rw [Nat.mul_one]
    _ = a * (b - 1 + 1) := by rw [← Nat.mul_add]
    _ = a * b := by congr 1; omega

private theorem sub_one_mul_add {a b : Nat} (ha : 0 < a) : (a - 1) * b + b = a * b := by
  calc (a - 1) * b + b = (a - 1) * b + 1 * b := by rw [Nat.one_mul]
    _ = (a - 1 + 1) * b := by rw [← Nat.add_mul]
    _ = a * b := by congr 1; omega

theorem udiv_qrnnd_preinv_correct {nh nl d di q0 q1 s0 : BitVec 64} {c0 : Bool}
    (hdLo : 2 ^ 63 ≤ d.toNat)
    (hdi : di.toNat = mollerInv d.toNat)
    (hnh : nh.toNat < d.toNat)
    (hmul : q1.toNat * 2 ^ 64 + q0.toNat = di.toNat * nh.toNat)
    (hadd : c0.toNat * 2 ^ 64 + s0.toNat = q0.toNat + nl.toNat + 0) :
    let qInit : BitVec 64 := q1 + nh + (if c0 then 1#64 else 0#64) + 1#64
    let rInit : BitVec 64 := nl - qInit * d
    let (q1', r1') := if s0 < rInit then (qInit - 1#64, rInit + d) else (qInit, rInit)
    let (qF, rF) := if d ≤ r1' then (q1' + 1#64, r1' - d) else (q1', r1')
    let u := nh.toNat * 2 ^ 64 + nl.toNat
    qF = BitVec.ofNat 64 (u / d.toNat) ∧ rF = BitVec.ofNat 64 (u % d.toNat) := by
  have hdLt : d.toNat < 2 ^ 64 := d.isLt
  have hnlLt : nl.toNat < 2 ^ 64 := nl.isLt
  have hs0Lt : s0.toNat < 2 ^ 64 := s0.isLt
  have hdPos : 0 < d.toNat := by omega
  have hb := mollerInv_bounds hdLo hdLt
  let B : Nat := 2 ^ 64
  have hBpos : 0 < B := Nat.two_pow_pos 64
  let V : Nat := B + di.toNat
  let u : Nat := nh.toNat * B + nl.toNat
  let qBase : Nat := q1.toNat + nh.toNat + c0.toNat
  have hVlo : B * B ≤ V * d.toNat + d.toNat := by
    have hBB : B * B = 2 ^ 128 := by change 2 ^ 64 * 2 ^ 64 = 2 ^ 128; rw [← Nat.pow_add]
    have h1 := hb.2.2; rw [← hdi] at h1
    have h2 : d.toNat * (2 ^ 64 + di.toNat + 1) = (2 ^ 64 + di.toNat) * d.toNat + d.toNat := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    rw [hBB]; dsimp only [V, B]; omega
  have hVhi : V * d.toNat ≤ B * B - 1 := by
    have hBB : B * B = 2 ^ 128 := by change 2 ^ 64 * 2 ^ 64 = 2 ^ 128; rw [← Nat.pow_add]
    rw [hBB]; dsimp only [V, B]; rw [hdi, Nat.mul_comm]; exact hb.2.1
  clear hb
  have hQeq : qBase * B + s0.toNat = V * nh.toNat + nl.toNat := by
    calc qBase * B + s0.toNat
        = (q1.toNat * B + q0.toNat) + nh.toNat * B + nl.toNat := by
          dsimp only [qBase]
          rw [Nat.add_mul (q1.toNat + nh.toNat), Nat.add_mul q1.toNat]
          have hadd' : c0.toNat * B + s0.toNat = q0.toNat + nl.toNat := by dsimp only [B]; omega
          rw [Nat.add_assoc, hadd']; ac_rfl
      _ = di.toNat * nh.toNat + nh.toNat * B + nl.toNat := by
          have hmul' : q1.toNat * B + q0.toNat = di.toNat * nh.toNat := hmul
          rw [hmul']
      _ = V * nh.toNat + nl.toNat := by
          dsimp only [V]; rw [Nat.add_mul, Nat.mul_comm B nh.toNat, Nat.add_comm (nh.toNat * B)]
  have hVnh_lt : V * nh.toNat + nl.toNat < B * B := by
    have h1 : V * nh.toNat ≤ V * (d.toNat - 1) := Nat.mul_le_mul_left V (by omega)
    have h2 : V * (d.toNat - 1) + V = V * d.toNat := mul_sub_one_add hdPos
    have hVge : B ≤ V := Nat.le_add_right B di.toNat
    omega
  have hqBase_lt : qBase < B := by
    apply Nat.lt_of_not_le; intro hge
    have : B * B ≤ qBase * B := Nat.mul_le_mul_right B hge
    omega
  have hqInit_eq : q1 + nh + (if c0 then 1#64 else 0#64) + 1#64 = BitVec.ofNat 64 (qBase + 1) := by
    apply BitVec.eq_of_toNat_eq
    have hc : (if c0 then 1#64 else 0#64).toNat = c0.toNat := by cases c0 <;> rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hc,
      show (1#64 : BitVec 64).toNat = 1 from rfl]
    dsimp only [qBase]
    have h1 : q1.toNat + nh.toNat + c0.toNat < 2 ^ 64 := hqBase_lt
    rw [Nat.mod_eq_of_lt (by omega : q1.toNat + nh.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : q1.toNat + nh.toNat + c0.toNat < 2 ^ 64)]
  have hS0d : qBase * B * d.toNat + s0.toNat * d.toNat =
      V * d.toNat * nh.toNat + nl.toNat * d.toNat := by
    have h1 := congrArg (· * d.toNat) hQeq
    rw [Nat.add_mul (qBase * B), Nat.add_mul (V * nh.toNat), Nat.mul_assoc V nh.toNat,
      Nat.mul_comm nh.toNat d.toNat, ← Nat.mul_assoc V d.toNat] at h1
    exact h1
  have hBu : B * u = B * B * nh.toNat + B * nl.toNat := by
    dsimp only [u]; rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm B nh.toNat, Nat.mul_assoc,
      Nat.mul_comm nh.toNat (B * B)]
  have hqBase_le_u : qBase * d.toNat ≤ u := by
    have h1 : V * d.toNat * nh.toNat ≤ B * B * nh.toNat :=
      Nat.mul_le_mul_right nh.toNat (by omega)
    have h2 : nl.toNat * d.toNat ≤ B * nl.toNat := by
      rw [Nat.mul_comm B]; exact Nat.mul_le_mul_left _ (by omega)
    have h3 : qBase * d.toNat * B ≤ u * B := by
      have hcomm1 : qBase * d.toNat * B = qBase * B * d.toNat := by
        rw [Nat.mul_assoc, Nat.mul_comm d.toNat B, ← Nat.mul_assoc]
      have hcomm2 : u * B = B * u := Nat.mul_comm u B
      have hsum := Nat.add_le_add h1 h2
      rw [← hS0d] at hsum
      rw [hcomm1, hcomm2, hBu]
      exact Nat.le_trans (Nat.le_add_right _ (s0.toNat * d.toNat)) hsum
    exact Nat.le_of_mul_le_mul_right h3 hBpos
  have hUpper : B * u < (qBase + 1) * B * d.toNat + B * B := by
    have h1 : B * B * nh.toNat ≤ V * d.toNat * nh.toNat + d.toNat * nh.toNat := by
      have := Nat.mul_le_mul_right nh.toNat hVlo; rwa [Nat.add_mul] at this
    have h2 : (B - d.toNat) * nl.toNat + d.toNat * nh.toNat < B * B := by
      have ha : (B - d.toNat) * nl.toNat ≤ (B - d.toNat) * (B - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hb' : d.toNat * nh.toNat ≤ d.toNat * (d.toNat - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hc : (B - d.toNat) * B + d.toNat * d.toNat ≤ B * B := by
        have : d.toNat * d.toNat ≤ d.toNat * B := Nat.mul_le_mul_left _ (by omega)
        have hmul' : (B - d.toNat) * B + d.toNat * B = B * B := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hnl1 : (B - d.toNat) * (B - 1) + (B - d.toNat) = (B - d.toNat) * B :=
        mul_sub_one_add hBpos
      have hnh1 : d.toNat * (d.toNat - 1) + d.toNat = d.toNat * d.toNat :=
        mul_sub_one_add hdPos
      omega
    have h3 : s0.toNat * d.toNat < B * d.toNat := Nat.mul_lt_mul_of_pos_right hs0Lt hdPos
    have h4 : B * nl.toNat = nl.toNat * d.toNat + (B - d.toNat) * nl.toNat := by
      have : d.toNat + (B - d.toNat) = B := by omega
      calc B * nl.toNat = (d.toNat + (B - d.toNat)) * nl.toNat := by rw [this]
        _ = nl.toNat * d.toNat + (B - d.toNat) * nl.toNat := by
              rw [Nat.add_mul, Nat.mul_comm d.toNat]
    have h5 : (qBase + 1) * B * d.toNat = qBase * B * d.toNat + B * d.toNat := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega
  dsimp only
  rw [hqInit_eq]
  by_cases hCase1 : u < (qBase + 1) * d.toNat
  · have hq1d : (qBase + 1) * d.toNat = qBase * d.toNat + d.toNat := by
      rw [Nat.add_mul, Nat.one_mul]
    have hrDef : u - qBase * d.toNat < d.toNat := by omega
    have hDivEq := div_mod_unique hdPos hrDef (Nat.add_sub_cancel' hqBase_le_u).symm
    have hRinit : nl - BitVec.ofNat 64 (qBase + 1) * d =
        BitVec.ofNat 64 (B + u - (qBase + 1) * d.toNat) :=
      bv64_sub_mul_eq_wrap hCase1 (by omega)
    have hRltB : B + u - (qBase + 1) * d.toNat < B := by omega
    have hs0_lt_r : s0.toNat < B + u - (qBase + 1) * d.toNat := by
      have hs0d_le : s0.toNat * d.toNat ≤ B * (u - qBase * d.toNat) := by
        have h1 : V * d.toNat * nh.toNat ≤ B * B * nh.toNat :=
          Nat.mul_le_mul_right nh.toNat (by omega)
        have h2 : nl.toNat * d.toNat ≤ B * nl.toNat := by
          rw [Nat.mul_comm B]; exact Nat.mul_le_mul_left _ (by omega)
        have h3 : B * (u - qBase * d.toNat) + qBase * B * d.toNat = B * u := by
          have : B * (u - qBase * d.toNat) + B * (qBase * d.toNat) = B * u := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hqBase_le_u]
          have hcomm : B * (qBase * d.toNat) = qBase * B * d.toNat := by
            rw [← Nat.mul_assoc, Nat.mul_comm B qBase]
          omega
        omega
      have hrEq : B + u - (qBase + 1) * d.toNat = (B - d.toNat) + (u - qBase * d.toNat) := by omega
      have hProd : s0.toNat * d.toNat < (B + u - (qBase + 1) * d.toNat) * d.toNat := by
        rw [hrEq, Nat.add_mul]
        have hrem : (B - d.toNat) * (u - qBase * d.toNat) < (B - d.toNat) * d.toNat :=
          Nat.mul_lt_mul_of_pos_left hrDef (by omega)
        have hsplit : B * (u - qBase * d.toNat) =
            (B - d.toNat) * (u - qBase * d.toNat) + (u - qBase * d.toNat) * d.toNat := by
          have : (B - d.toNat) + d.toNat = B := by omega
          calc B * (u - qBase * d.toNat) = ((B - d.toNat) + d.toNat) * (u - qBase * d.toNat) := by
                rw [this]
            _ = (B - d.toNat) * (u - qBase * d.toNat) + (u - qBase * d.toNat) * d.toNat := by
                rw [Nat.add_mul, Nat.mul_comm d.toNat]
        omega
      exact Nat.lt_of_mul_lt_mul_right hProd
    have hltBv : s0 < nl - BitVec.ofNat 64 (qBase + 1) * d := by
      rw [hRinit, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRltB]; exact hs0_lt_r
    have hRadd : BitVec.ofNat 64 (B + u - (qBase + 1) * d.toNat) + d =
        BitVec.ofNat 64 (u - qBase * d.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRltB,
        Nat.mod_eq_of_lt (by omega : u - qBase * d.toNat < 2 ^ 64)]
      have hsum : B + u - (qBase + 1) * d.toNat + d.toNat = B + (u - qBase * d.toNat) := by omega
      rw [hsum]; change (2 ^ 64 + (u - qBase * d.toNat)) % 2 ^ 64 = u - qBase * d.toNat
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hnotGe : ¬ (d ≤ BitVec.ofNat 64 (u - qBase * d.toNat)) := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hltBv, ↓reduceIte]
    rw [hRinit, hRadd]
    simp only [hnotGe, ↓reduceIte]
    refine ⟨?_, by rw [hDivEq.2]⟩
    rw [hDivEq.1]
    have : BitVec.ofNat 64 qBase + 1#64 = BitVec.ofNat 64 (qBase + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_add_mod]
    rw [← this, BitVec.add_sub_cancel]
  · have hge : (qBase + 1) * d.toNat ≤ u := Nat.le_of_not_lt hCase1
    have hrLtB : u - (qBase + 1) * d.toNat < B := by
      have : B * (u - (qBase + 1) * d.toNat) + (qBase + 1) * B * d.toNat = B * u := by
        have h1 : B * (u - (qBase + 1) * d.toNat) + B * ((qBase + 1) * d.toNat) = B * u := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hge]
        have hcomm : B * ((qBase + 1) * d.toNat) = (qBase + 1) * B * d.toNat := by
          rw [← Nat.mul_assoc, Nat.mul_comm B (qBase + 1)]
        omega
      have hlt : B * (u - (qBase + 1) * d.toNat) < B * B := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hRinit : nl - BitVec.ofNat 64 (qBase + 1) * d =
        BitVec.ofNat 64 (u - (qBase + 1) * d.toNat) :=
      bv64_sub_mul_eq_mod hge hrLtB
    let r0 := u - (qBase + 1) * d.toNat
    by_cases hs0LtR : s0 < nl - BitVec.ofNat 64 (qBase + 1) * d
    · -- Möller-Granlund Theorem 4: if r0 > s0, then r0 + d < B (hence r0 < d and both ifs fire!)
      have hs0LtR0 : s0.toNat < r0 := by
        rwa [hRinit, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLtB] at hs0LtR
      have hr0dLtB : r0 + d.toNat < B := by
        apply Nat.lt_of_not_le; intro hgeB
        have hq1d : (qBase + 1) * d.toNat = qBase * d.toNat + d.toNat := by
          rw [Nat.add_mul, Nat.one_mul]
        have huSub : B * (r0 + d.toNat) + qBase * B * d.toNat = B * u := by
          have h1 : B * (r0 + d.toNat) + B * (qBase * d.toNat) = B * u := by
            rw [← Nat.mul_add]; congr 1; dsimp only [r0]; omega
          have hcomm : B * (qBase * d.toNat) = qBase * B * d.toNat := by
            rw [← Nat.mul_assoc, Nat.mul_comm B qBase]
          omega
        have h1 : B * B * nh.toNat ≤ V * d.toNat * nh.toNat + d.toNat * nh.toNat := by
          have := Nat.mul_le_mul_right nh.toNat hVlo; rwa [Nat.add_mul] at this
        have h2 : B * nl.toNat = nl.toNat * d.toNat + (B - d.toNat) * nl.toNat := by
          have : d.toNat + (B - d.toNat) = B := by omega
          calc B * nl.toNat = (d.toNat + (B - d.toNat)) * nl.toNat := by rw [this]
            _ = nl.toNat * d.toNat + (B - d.toNat) * nl.toNat := by
                  rw [Nat.add_mul, Nat.mul_comm d.toNat]
        have hs0dGe : B * (r0 + d.toNat) ≤ s0.toNat * d.toNat + d.toNat * nh.toNat +
            (B - d.toNat) * nl.toNat := by omega
        have hs0dLt : s0.toNat * d.toNat < r0 * d.toNat :=
          Nat.mul_lt_mul_of_pos_right hs0LtR0 hdPos
        have hRhs : (B - d.toNat) * (B - d.toNat) + B * d.toNat ≤
            (B - d.toNat) * r0 + B * d.toNat := by
          have : (B - d.toNat) * (B - d.toNat) ≤ (B - d.toNat) * r0 :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have hBr0 : B * (r0 + d.toNat) = (B - d.toNat) * r0 + r0 * d.toNat + B * d.toNat := by
          have : (B - d.toNat) + d.toNat = B := by omega
          calc B * (r0 + d.toNat) = B * r0 + B * d.toNat := Nat.mul_add _ _ _
            _ = ((B - d.toNat) + d.toNat) * r0 + B * d.toNat := by rw [this]
            _ = (B - d.toNat) * r0 + r0 * d.toNat + B * d.toNat := by
                  rw [Nat.add_mul, Nat.mul_comm d.toNat r0]
        -- LHS upper bound: d * nh + (B - d) * nl ≤ d*(d-1) + (B-d)*(B-1) < (B-d)^2 + B*d
        have hLhs : d.toNat * nh.toNat + (B - d.toNat) * nl.toNat ≤
            (B - d.toNat) * (B - d.toNat) + B * d.toNat := by
          have ha : d.toNat * nh.toNat ≤ d.toNat * (d.toNat - 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have hb' : (B - d.toNat) * nl.toNat ≤ (B - d.toNat) * (B - 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have hnh1 : d.toNat * (d.toNat - 1) + d.toNat = d.toNat * d.toNat :=
            mul_sub_one_add hdPos
          have hnl1 : (B - d.toNat) * (B - 1) + (B - d.toNat) = (B - d.toNat) * B :=
            mul_sub_one_add hBpos
          have hid : d.toNat * d.toNat + (B - d.toNat) * B =
              (B - d.toNat) * (B - d.toNat) + B * d.toNat := by
            have h1' : (B - d.toNat) * B =
                (B - d.toNat) * (B - d.toNat) + (B - d.toNat) * d.toNat := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            have h2' : d.toNat * d.toNat + (B - d.toNat) * d.toNat = B * d.toNat := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
            omega
          omega
        omega
      have hr0LtD : r0 < d.toNat := by omega
      have hDivEq := div_mod_unique hdPos hr0LtD (Nat.add_sub_cancel' hge).symm
      have hRadd : BitVec.ofNat 64 r0 + d = BitVec.ofNat 64 (r0 + d.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hrLtB, Nat.mod_eq_of_lt hr0dLtB]
      have hGe2 : d ≤ BitVec.ofNat 64 (r0 + d.toNat) := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0dLtB]; omega
      simp only [hs0LtR, ↓reduceIte]
      rw [hRinit, hRadd]
      simp only [hGe2, ↓reduceIte]
      rw [hDivEq.1, hDivEq.2]
      constructor
      · exact BitVec.sub_add_cancel _ _
      · rw [← hRadd]; exact BitVec.add_sub_cancel _ _
    · simp only [hs0LtR, ↓reduceIte]
      rw [hRinit]
      by_cases hCase3 : d ≤ BitVec.ofNat 64 r0
      · have hd_le_r : d.toNat ≤ r0 := by
          rwa [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLtB] at hCase3
        have hq2d : (qBase + 2) * d.toNat = (qBase + 1) * d.toNat + d.toNat := by
          rw [show qBase + 2 = qBase + 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
        have hr2_lt : u - (qBase + 2) * d.toNat < d.toNat := by dsimp only [r0] at *; omega
        have hge2 : (qBase + 2) * d.toNat ≤ u := by dsimp only [r0] at *; omega
        have hDivEq := div_mod_unique hdPos hr2_lt (Nat.add_sub_cancel' hge2).symm
        simp only [show d ≤ BitVec.ofNat 64 (u - (qBase + 1) * d.toNat) from hCase3, ↓reduceIte]
        rw [hDivEq.1, hDivEq.2]
        constructor
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_add_mod]
        · apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le hCase3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hrLtB, Nat.mod_eq_of_lt (by omega)]
          omega
      · have hr_lt_d : r0 < d.toNat := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLtB] at hCase3; omega
        have hDivEq := div_mod_unique hdPos hr_lt_d (Nat.add_sub_cancel' hge).symm
        simp only [show ¬ d ≤ BitVec.ofNat 64 (u - (qBase + 1) * d.toNat) from hCase3, ↓reduceIte]
        rw [hDivEq.1, hDivEq.2]
        exact ⟨rfl, rfl⟩

/-! ## 3. Shoup's Modular Multiplication (`n_mulmod_shoup`) Exactness -/

theorem mulmod_shoup_correct {w t wPre n lo q : BitVec 64}
    (hnPos : 0 < n.toNat) (hnLe : n.toNat ≤ 2 ^ 63) (hw : w.toNat < n.toNat)
    (hpre : wPre.toNat = shoupPrecomp w.toNat n.toNat)
    (hmul : q.toNat * 2 ^ 64 + lo.toNat = wPre.toNat * t.toNat) :
    let r0 : BitVec 64 := w * t - q * n
    let rF : BitVec 64 := if n ≤ r0 then r0 - n else r0
    rF = BitVec.ofNat 64 ((w.toNat * t.toNat) % n.toNat) := by
  let B : Nat := 2 ^ 64
  have hBpos : 0 < B := Nat.two_pow_pos 64
  have htLt : t.toNat < B := t.isLt
  have hloLt : lo.toNat < B := lo.isLt
  have hpreBounds : w.toNat * B < wPre.toNat * n.toNat + n.toNat ∧
      wPre.toNat * n.toNat ≤ w.toNat * B := by
    rw [hpre]; unfold shoupPrecomp
    have hdm := Nat.div_add_mod (w.toNat * 2 ^ 64) n.toNat
    have hmod := Nat.mod_lt (w.toNat * 2 ^ 64) hnPos
    rw [Nat.mul_comm] at hdm; dsimp only [B]; omega
  have hqn_le : q.toNat * n.toNat ≤ w.toNat * t.toNat := by
    have h1 : q.toNat * B * n.toNat ≤ wPre.toNat * t.toNat * n.toNat :=
      Nat.mul_le_mul_right n.toNat (by omega)
    have h2 : wPre.toNat * t.toNat * n.toNat ≤ w.toNat * B * t.toNat := by
      have hcomm : wPre.toNat * t.toNat * n.toNat = wPre.toNat * n.toNat * t.toNat := by
        rw [Nat.mul_assoc, Nat.mul_comm t.toNat n.toNat, ← Nat.mul_assoc]
      rw [hcomm]; exact Nat.mul_le_mul_right t.toNat hpreBounds.2
    have h3 : q.toNat * n.toNat * B ≤ w.toNat * t.toNat * B := by
      have hc1 : q.toNat * n.toNat * B = q.toNat * B * n.toNat := by
        rw [Nat.mul_assoc, Nat.mul_comm n.toNat B, ← Nat.mul_assoc]
      have hc2 : w.toNat * t.toNat * B = w.toNat * B * t.toNat := by
        rw [Nat.mul_assoc, Nat.mul_comm t.toNat B, ← Nat.mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_right h3 hBpos
  have hqn_gt : w.toNat * t.toNat < (q.toNat + 2) * n.toNat := by
    have h1 : wPre.toNat * t.toNat < (q.toNat + 1) * B := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : wPre.toNat * t.toNat * n.toNat < (q.toNat + 1) * B * n.toNat :=
      Nat.mul_lt_mul_of_pos_right h1 hnPos
    have h4 : n.toNat * t.toNat < n.toNat * B := Nat.mul_lt_mul_of_pos_left htLt hnPos
    have h5 : w.toNat * t.toNat * B < (q.toNat + 2) * n.toNat * B := by
      have hc1 : w.toNat * t.toNat * B = w.toNat * B * t.toNat := by
        rw [Nat.mul_assoc, Nat.mul_comm t.toNat B, ← Nat.mul_assoc]
      have hc2 : (q.toNat + 2) * n.toNat * B = (q.toNat + 1) * B * n.toNat + n.toNat * B := by
        rw [show q.toNat + 2 = q.toNat + 1 + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_mul,
          Nat.mul_assoc (q.toNat + 1), Nat.mul_comm n.toNat B, ← Nat.mul_assoc (q.toNat + 1)]
      have hcomm : wPre.toNat * t.toNat * n.toNat = wPre.toNat * n.toNat * t.toNat := by
        rw [Nat.mul_assoc, Nat.mul_comm t.toNat n.toNat, ← Nat.mul_assoc]
      by_cases ht0 : t.toNat = 0
      · rw [ht0, Nat.mul_zero, Nat.zero_mul, hc2]; omega
      · have h3 : w.toNat * B * t.toNat < wPre.toNat * n.toNat * t.toNat + n.toNat * t.toNat := by
          have := Nat.mul_lt_mul_of_pos_right hpreBounds.1 (by omega : 0 < t.toNat)
          rwa [Nat.add_mul] at this
        omega
    exact Nat.lt_of_mul_lt_mul_right h5
  let rNat := w.toNat * t.toNat - q.toNat * n.toNat
  have hrLt2n : rNat < 2 * n.toNat := by
    have : (q.toNat + 2) * n.toNat = q.toNat * n.toNat + 2 * n.toNat := Nat.add_mul _ _ _
    omega
  have hrLtB : rNat < B := by omega
  have hr0Eq : w * t - q * n = BitVec.ofNat 64 rNat := by
    have hadd : BitVec.ofNat 64 rNat + q * n = w * t := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_mul,
        Nat.mod_eq_of_lt hrLtB, Nat.add_mod_mod, Nat.sub_add_cancel hqn_le]
    rw [← hadd, BitVec.add_sub_cancel]
  dsimp only
  rw [hr0Eq]
  by_cases hge : n ≤ BitVec.ofNat 64 rNat
  · have hn_le_r : n.toNat ≤ rNat := by
      rwa [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLtB] at hge
    have hq1 : (q.toNat + 1) * n.toNat = q.toNat * n.toNat + n.toNat := by
      rw [Nat.add_mul, Nat.one_mul]
    have hMod := (div_mod_unique (u := w.toNat * t.toNat) (d := n.toNat) (q := q.toNat + 1)
      (r := rNat - n.toNat) hnPos (by omega) (by omega)).2
    simp only [hge, ↓reduceIte, hMod]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hge, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrLtB, Nat.mod_eq_of_lt (by omega)]
  · have hr_lt_n : rNat < n.toNat := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLtB] at hge; omega
    have hMod := (div_mod_unique (u := w.toNat * t.toNat) (d := n.toNat) (q := q.toNat)
      (r := rNat) hnPos hr_lt_n (Nat.add_sub_cancel' hqn_le).symm).2
    simp only [hge, ↓reduceIte, hMod]

/-! ## 4. Normalized Reductions, `nmod_{add,sub,neg,pow}`, & `n_gcdinv` Helpers -/

theorem scaled_mod_div (u n s : Nat) (hs : 0 < s) :
    ((u * s) % (n * s)) / s = u % n := by
  rw [Nat.mul_mod_mul_right, Nat.mul_div_cancel _ hs]

theorem scaled_div_eq (u n s : Nat) (hs : 0 < s) :
    (u * s) / (n * s) = u / n :=
  Nat.mul_div_mul_right u n hs

theorem shl_or_shr_128 {hi lo norm : BitVec 64}
    (_hnormPos : 0 < norm.toNat) (hnormLt : norm.toNat < 64)
    (hhiFit : hi.toNat * 2 ^ norm.toNat < 2 ^ 64) :
    let hN := (hi <<< norm) ||| (lo >>> (64#64 - norm))
    let lN := lo <<< norm
    hN.toNat = hi.toNat * 2 ^ norm.toNat + lo.toNat / 2 ^ (64 - norm.toNat) ∧
    hN.toNat * 2 ^ 64 + lN.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ norm.toNat := by
  have hsub : (64#64 - norm).toNat = 64 - norm.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change norm.toNat ≤ 64; omega)]; rfl
  have hshlHi : (hi <<< norm).toNat = hi.toNat * 2 ^ norm.toNat := bv64_shl_toNat hhiFit
  have hshrLo : (lo >>> (64#64 - norm)).toNat = lo.toNat / 2 ^ (64 - norm.toNat) := by
    rw [bv64_shr_toNat, hsub]
  have hpow : 2 ^ norm.toNat * 2 ^ (64 - norm.toNat) = 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hloDivLt : lo.toNat / 2 ^ (64 - norm.toNat) < 2 ^ norm.toNat := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hpow]; exact lo.isLt
  have hdisj : ((hi <<< norm) &&& (lo >>> (64#64 - norm))) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi_i : i < norm.toNat
    · rw [BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]; simp [hi_i]
    · have hf : (lo >>> (64#64 - norm)).getLsbD i = false := by
        rw [BitVec.getLsbD, hshrLo]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hloDivLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf, Bool.and_false]
  have horEq : (hi <<< norm) ||| (lo >>> (64#64 - norm)) =
      (hi <<< norm) + (lo >>> (64#64 - norm)) :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  have hNfit : hi.toNat * 2 ^ norm.toNat + lo.toNat / 2 ^ (64 - norm.toNat) < 2 ^ 64 := by
    have hhi_lt : hi.toNat < 2 ^ (64 - norm.toNat) := by
      have : hi.toNat * 2 ^ norm.toNat < 2 ^ (64 - norm.toNat) * 2 ^ norm.toNat := by
        rw [Nat.mul_comm (2 ^ (64 - norm.toNat)), hpow]; exact hhiFit
      exact Nat.lt_of_mul_lt_mul_right this
    have : hi.toNat * 2 ^ norm.toNat + 2 ^ norm.toNat ≤ 2 ^ 64 := by
      calc hi.toNat * 2 ^ norm.toNat + 2 ^ norm.toNat
          = (hi.toNat + 1) * 2 ^ norm.toNat := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ (64 - norm.toNat) * 2 ^ norm.toNat := Nat.mul_le_mul_right _ hhi_lt
        _ = 2 ^ 64 := by rw [Nat.mul_comm, hpow]
    omega
  have hhN : ((hi <<< norm) ||| (lo >>> (64#64 - norm))).toNat =
      hi.toNat * 2 ^ norm.toNat + lo.toNat / 2 ^ (64 - norm.toNat) := by
    rw [horEq, BitVec.toNat_add, hshlHi, hshrLo, Nat.mod_eq_of_lt hNfit]
  have hlN : (lo <<< norm).toNat = (lo.toNat % 2 ^ (64 - norm.toNat)) * 2 ^ norm.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hpow,
      Nat.mul_comm (2 ^ norm.toNat), Nat.mul_mod_mul_right]
  refine ⟨hhN, ?_⟩
  rw [hhN, hlN]
  have hdm := Nat.div_add_mod lo.toNat (2 ^ (64 - norm.toNat))
  have ht1 : hi.toNat * 2 ^ norm.toNat * 2 ^ 64 = hi.toNat * 2 ^ 64 * 2 ^ norm.toNat := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ norm.toNat), ← Nat.mul_assoc]
  have ht2 : lo.toNat / 2 ^ (64 - norm.toNat) * 2 ^ 64 =
      2 ^ (64 - norm.toNat) * (lo.toNat / 2 ^ (64 - norm.toNat)) * 2 ^ norm.toNat := by
    rw [← hpow, Nat.mul_comm (2 ^ norm.toNat), ← Nat.mul_assoc,
      Nat.mul_comm (lo.toNat / 2 ^ (64 - norm.toNat))]
  calc (hi.toNat * 2 ^ norm.toNat + lo.toNat / 2 ^ (64 - norm.toNat)) * 2 ^ 64 +
        lo.toNat % 2 ^ (64 - norm.toNat) * 2 ^ norm.toNat
      = hi.toNat * 2 ^ 64 * 2 ^ norm.toNat +
          (2 ^ (64 - norm.toNat) * (lo.toNat / 2 ^ (64 - norm.toNat)) +
            lo.toNat % 2 ^ (64 - norm.toNat)) * 2 ^ norm.toNat := by
        rw [Nat.add_mul, ht1, ht2, Nat.add_mul, Nat.add_assoc]
    _ = (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ norm.toNat := by rw [hdm, ← Nat.add_mul]

private theorem add_mod_sub_of_ge {a b n : Nat} (hle : n ≤ a + b) (hlt : a + b < 2 * n) :
    (a + b) % n = a + b - n := by
  let d := a + b - n
  have h1 : a + b = n + d := by dsimp only [d]; omega
  calc (a + b) % n = (n + d) % n := by rw [h1]
    _ = d % n := Nat.add_mod_left n d
    _ = d := Nat.mod_eq_of_lt (by dsimp only [d]; omega)

theorem nmod_add_bv64 {a b n : BitVec 64} (ha : a.toNat < n.toNat) (hb : b.toNat < n.toNat) :
    (if n - b ≤ a then a - (n - b) else a + b) =
      BitVec.ofNat 64 ((a.toNat + b.toNat) % n.toNat) := by
  have hnb : (n - b).toNat = n.toNat - b.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  have hnLt := n.isLt
  by_cases hge : n - b ≤ a
  · have hgeN : n.toNat - b.toNat ≤ a.toNat := by rwa [BitVec.le_def, hnb] at hge
    simp only [hge, ↓reduceIte]
    have hmod := add_mod_sub_of_ge (a := a.toNat) (b := b.toNat) (n := n.toNat)
      (by omega) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hge, hnb, BitVec.toNat_ofNat, hmod, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hltN : a.toNat < n.toNat - b.toNat := by rw [BitVec.le_def, hnb] at hge; omega
    simp only [hge, ↓reduceIte]
    have hmod : (a.toNat + b.toNat) % n.toNat = a.toNat + b.toNat := Nat.mod_eq_of_lt (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hmod,
      Nat.mod_eq_of_lt (by omega)]

theorem nmod_sub_bv64 {a b n : BitVec 64} (ha : a.toNat < n.toNat) (hb : b.toNat < n.toNat) :
    (if b ≤ a then a - b else a + (n - b)) =
      BitVec.ofNat 64 ((a.toNat + n.toNat - b.toNat) % n.toNat) := by
  have hnLt := n.isLt
  by_cases hge : b ≤ a
  · have hgeN : b.toNat ≤ a.toNat := by rwa [BitVec.le_def] at hge
    simp only [hge, ↓reduceIte]
    have hmod : (a.toNat + n.toNat - b.toNat) % n.toNat = a.toNat - b.toNat := by
      let d := a.toNat - b.toNat
      have h1 : a.toNat + n.toNat - b.toNat = n.toNat + d := by dsimp only [d]; omega
      calc (a.toNat + n.toNat - b.toNat) % n.toNat
          = (n.toNat + d) % n.toNat := by rw [h1]
        _ = d % n.toNat := Nat.add_mod_left n.toNat d
        _ = d := Nat.mod_eq_of_lt (by dsimp only [d]; omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hge, BitVec.toNat_ofNat, hmod, Nat.mod_eq_of_lt (by omega)]
  · have hltN : a.toNat < b.toNat := by rw [BitVec.le_def] at hge; omega
    have hnb : (n - b).toNat = n.toNat - b.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    simp only [hge, ↓reduceIte]
    have hmod : (a.toNat + n.toNat - b.toNat) % n.toNat = a.toNat + (n.toNat - b.toNat) := by
      rw [show a.toNat + n.toNat - b.toNat = a.toNat + (n.toNat - b.toNat) by omega]
      exact Nat.mod_eq_of_lt (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hnb, BitVec.toNat_ofNat, hmod,
      Nat.mod_eq_of_lt (by omega)]

theorem nmod_neg_bv64 {a n : BitVec 64} (ha : a.toNat < n.toNat) :
    (if a = 0#64 then 0#64 else n - a) =
      BitVec.ofNat 64 (nmodNegRef a.toNat n.toNat) := by
  have hnLt := n.isLt
  unfold nmodNegRef
  by_cases hz : a = 0#64
  · subst hz; simp
  · have hnz : a.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
    simp only [hz, hnz, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]

/-- 3-limb modular reduction identity for `_nmod_vec_dot`. -/
theorem mod_3limb_chain (s2 s1 s0 n : Nat) :
    (((((s2 % n) * 2 ^ 64 + s1) % n) * 2 ^ 64 + s0) % n) =
      (s2 * 2 ^ 128 + s1 * 2 ^ 64 + s0) % n := by
  have hpow : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
  have h1 : (((s2 % n) * 2 ^ 64 + s1) % n) = (s2 * 2 ^ 64 + s1) % n := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [h1, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
    Nat.add_mul, Nat.mul_assoc, ← hpow]

theorem mod_add_cancel_right {a b c y : Nat} (hy : 0 < y)
    (h : (a % y + c % y) % y = (b % y + c % y) % y) : a % y = b % y := by
  have ha := Nat.mod_lt a hy
  have hb := Nat.mod_lt b hy
  have hc := Nat.mod_lt c hy
  by_cases h1 : a % y + c % y < y <;> by_cases h2 : b % y + c % y < y
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, add_mod_sub_of_ge (by omega) (by omega)] at h; omega
  · rw [add_mod_sub_of_ge (by omega) (by omega), Nat.mod_eq_of_lt h2] at h; omega
  · rw [add_mod_sub_of_ge (by omega) (by omega), add_mod_sub_of_ge (by omega) (by omega)] at h
    omega

/-- Parity-tracked unsigned extended Euclidean invariant for `n_gcdinv`. -/
theorem gcdinv_step_inv {y x r0 r1 t0 t1 parity : Nat}
    (hr1Pos : 0 < r1)
    (hdet : r0 * t1 + r1 * t0 = y)
    (hgcd : Nat.gcd r0 r1 = Nat.gcd x y)
    (hpar : parity = 0 ∨ parity = 1)
    (hbez0 : if parity = 0 then (t0 * x + r0) % y = 0 else r0 % y = (t0 * x) % y)
    (hbez1 : if parity = 0 then r1 % y = (t1 * x) % y else (t1 * x + r1) % y = 0) :
    let q := r0 / r1
    let r2 := r0 - q * r1
    let t2 := t0 + q * t1
    let parity' := if parity = 0 then 1 else 0
    r2 < r1 ∧
    r1 * t2 + r2 * t1 = y ∧
    t2 ≤ y ∧
    Nat.gcd r1 r2 = Nat.gcd x y ∧
    (parity' = 0 ∨ parity' = 1) ∧
    (if parity' = 0 then (t1 * x + r1) % y = 0 else r1 % y = (t1 * x) % y) ∧
    (if parity' = 0 then r2 % y = (t2 * x) % y else (t2 * x + r2) % y = 0) := by
  intro q r2 t2 parity'
  have hdm : r0 = q * r1 + r2 := by
    have h1 := Nat.div_add_mod r0 r1
    dsimp only [r2, q]; rw [Nat.mul_comm] at h1; omega
  have hr2Lt : r2 < r1 := by
    have h1 := Nat.div_add_mod r0 r1
    have h2 := Nat.mod_lt r0 hr1Pos
    dsimp only [r2, q]; rw [Nat.mul_comm] at h1; omega
  have hdet' : r1 * t2 + r2 * t1 = y := by
    dsimp only [t2]; rw [Nat.mul_add, ← hdet, hdm, Nat.add_mul,
      Nat.mul_comm r1 (q * t1), Nat.mul_assoc q t1 r1, Nat.mul_comm t1 r1, ← Nat.mul_assoc q]
    omega
  have ht2Le : t2 ≤ y := by
    have : 1 * t2 ≤ r1 * t2 := Nat.mul_le_mul_right t2 hr1Pos
    omega
  have hgcd' : Nat.gcd r1 r2 = Nat.gcd x y := by
    rw [← hgcd]
    have hr2Mod : r2 = r0 % r1 := by
      have h1 := Nat.div_add_mod r0 r1; dsimp only [r2, q]; rw [Nat.mul_comm] at h1; omega
    rw [hr2Mod, Nat.gcd_comm r1 (r0 % r1), ← Nat.gcd_rec, Nat.gcd_comm]
  refine ⟨hr2Lt, hdet', ht2Le, hgcd', ?_, ?_, ?_⟩
  · rcases hpar with rfl | rfl <;> simp [parity']
  · rcases hpar with rfl | rfl <;> simpa [parity'] using hbez1
  · rcases hpar with rfl | rfl
    · simp only [parity', show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      simp only [↓reduceIte] at hbez0 hbez1
      have h1 : (q * (t1 * x)) % y = (q * r1) % y := by
        rw [Nat.mul_mod, ← hbez1, ← Nat.mul_mod]
      have h2 : (t2 * x + r2) % y = (t0 * x + r2 + q * (t1 * x)) % y := by
        dsimp only [t2]; rw [Nat.add_mul, Nat.mul_assoc]; congr 1; omega
      rw [h2, Nat.add_mod, h1, ← Nat.add_mod]
      have h3 : t0 * x + r2 + q * r1 = t0 * x + r0 := by rw [hdm]; omega
      rwa [h3]
    · simp only [parity', show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hbez0 hbez1
      have h1 : (q * (t1 * x + r1)) % y = 0 := by
        rw [Nat.mul_mod, hbez1, Nat.mul_zero, Nat.zero_mod]
      have h2 : (t2 * x + q * r1) % y = (t0 * x + q * (t1 * x + r1)) % y := by
        dsimp only [t2]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; congr 1; omega
      have h3 : (t2 * x + q * r1) % y = r0 % y := by
        rw [h2, Nat.add_mod, h1, Nat.add_zero, Nat.mod_mod, ← hbez0]
      have h4 : (r2 + q * r1) % y = r0 % y := by rw [hdm, Nat.add_comm]
      have h5 : (r2 % y + (q * r1) % y) % y = (t2 * x % y + (q * r1) % y) % y := by
        rw [← Nat.add_mod, ← Nat.add_mod, h4, h3]
      by_cases hy0 : y = 0
      · subst hy0; simp at h5 ⊢; exact h5
      · exact mod_add_cancel_right (Nat.pos_of_ne_zero hy0) h5

end

end LeanQbe.T.Examples.Flint.Proofs
