/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.ImageDataEd25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Curve25519Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.MultiBioEd25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.MultiBioX25519

/-!
# `.rodata` Table Certificates & Twisted-Edwards Comb Algebra (`Ed25519_1Bio.RodataCert`)

Kernel-checked (`<= std3`, zero `native_decide`, zero `sorry`) mathematical certificates for the
linked `.rodata` tables and algorithms of BOTH Baochip-1x 1-BIO Ed25519 firmware binaries:
1. **`ed25519_4core_scalar_s` `.rodata` & Barrett-508 reduction:**
   - `const_L` (`0x0ea4`, 8 words) equals `edL`.
   - `const_mu_L` (`0x0ec4`, 8 words) equals `edMu508Lo` with `⌊2^508 / edL⌋ = 2^256 - 2^129 +
   edMu508Lo`.
   - Exact Barrett-508 theorem: for all `T < 2^508` (covering all Ed25519 signing inputs
     `r < 2^256, h < edL, a < 2^255`), `csubL (csubL (T - q * edL)) = T % edL`.
2. **`ed25519_1core` `.rodata` & inline constant pool:**
   - `const_L` (`0x08f8`, 8 words) equals `edL`.
   - `safeGcdE0Words` (inline pool) equals `inv2_590` (`2^590 * inv2_590 ≡ 1 (mod p25519)`).
   - `comb_table_0` (`0x0918`, 192 words) & `comb_table_1` (`0x0c18`, 192 words): all 16
     precomputed Niels triples `(y - x, y + x, 2*d*x*y) mod p25519` match the exact twisted-Edwards
     multiples `edCombPoint c idx` of the RFC 8032 base point `B`.
3. **Signed `2×4`-comb scalar reconstruction identity:**
   - Exact equivalence between the 32-round signed `2×4`-comb scalar sum and `edOddAdjust r ≡ r (mod
   edL)`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val words32ToBytes wordToBytesLE inv2_590 safeGcdSteps590 inv2_590_exact
   SafeGcd590Assumptions)

@[expose] public section

/-! ## 1. `ed25519_4core_scalar_s` `.rodata` & Barrett-508 Reduction -/

/-- Exact 508-bit Barrett reciprocal `μ_508 = ⌊2^508 / edL⌋`. -/
def edMu508 : Nat := 2 ^ 508 / edL

/-- Low 128-bit slice `μ_lo = μ_508 - (2^256 - 2^129)` stored in `const_mu_L`. -/
def edMu508Lo : Nat := 0xb2106215d086329a7ed9ce5a30a2c131

/-- Constant-time conditional subtraction of `edL`. -/
def csubL (x : Nat) : Nat := if edL ≤ x then x - edL else x

/-- Exact 8-word `const_L` slice from `ed25519_4core_scalar_s.rodataWords`. -/
def scalarSConstLWords : List (BitVec 32) := ed25519_4core_scalar_s.rodataWords.take 8

/-- Exact 8-word `const_mu_L` slice from `ed25519_4core_scalar_s.rodataWords`. -/
def scalarSConstMuWords : List (BitVec 32) := ed25519_4core_scalar_s.rodataWords.drop 8

theorem scalarS_rodata_constL_eq : limbs32Val scalarSConstLWords = edL := by decide +kernel

theorem scalarS_rodata_constMu_eq : limbs32Val scalarSConstMuWords = edMu508Lo := by decide +kernel

theorem edMu508_algebraic_eq : edMu508 = 2 ^ 256 - 2 ^ 129 + edMu508Lo := by decide +kernel

theorem edMu508_mul_edL_le : edMu508 * edL ≤ 2 ^ 508 := by decide +kernel

theorem edMu508_plus1_mul_edL_gt : 2 ^ 508 < (edMu508 + 1) * edL := by decide +kernel

theorem ed25519_sign_inputs_lt_pow508 {r h a : Nat}
    (hr : r < 2 ^ 256) (hh : h < edL) (ha : a < 2 ^ 255) :
    r + h * a < 2 ^ 508 := by
  have h1 : h * a ≤ (edL - 1) * (2 ^ 255 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt hh) (Nat.le_sub_one_of_lt ha)
  have h2 : (2 ^ 256 - 1) + (edL - 1) * (2 ^ 255 - 1) < 2 ^ 508 := by decide +kernel
  have hr1 : r ≤ 2 ^ 256 - 1 := Nat.le_sub_one_of_lt hr
  exact Nat.lt_of_le_of_lt (Nat.add_le_add hr1 h1) h2

/-- Exact algebraic equivalence of the sparse Barrett quotient formula in `ed25519_4core_scalar_s`.
-/
theorem barrett508_q_sparse_eq (q1 : Nat) :
    (q1 * 2 ^ 256 + q1 * edMu508Lo - q1 * 2 ^ 129) / 2 ^ 256 =
      (q1 * edMu508) / 2 ^ 256 := by
  have hmul : q1 * 2 ^ 256 + q1 * edMu508Lo - q1 * 2 ^ 129 = q1 * edMu508 := by
    rw [edMu508_algebraic_eq]
    have hge : 2 ^ 129 ≤ 2 ^ 256 := by decide +kernel
    have h1 : q1 * (2 ^ 256 - 2 ^ 129 + edMu508Lo) =
        q1 * 2 ^ 256 - q1 * 2 ^ 129 + q1 * edMu508Lo := by
      rw [Nat.mul_add, Nat.mul_sub]
    rw [h1]
    have hle : q1 * 2 ^ 129 ≤ q1 * 2 ^ 256 := Nat.mul_le_mul_left q1 hge
    omega
  rw [hmul]

/-- **Exact Barrett-508 Reduction Theorem (`barrett508_exact`):**
For EVERY `T < 2 ^ 508`, letting `q1 = T / 2^252` and `q = (q1 * edMu508) / 2^256`:
1. `q1 < 2^256` and `q < 2^256` (both fit in 8 32-bit words with zero overflow),
2. `q * edL ≤ T` and `T - q * edL < 3 * edL < 2^256` (so `(T - q*edL) mod 2^256 = T - q*edL`),
3. Two conditional subtractions `csubL (csubL (T - q * edL))` yield exact `T % edL`. -/
theorem barrett508_exact (T : Nat) (hT : T < 2 ^ 508) :
    let q1 := T / 2 ^ 252
    let q := (q1 * edMu508) / 2 ^ 256
    q1 < 2 ^ 256 ∧
    q < 2 ^ 256 ∧
    q * edL ≤ T ∧
    T - q * edL < 3 * edL ∧
    T - q * edL < 2 ^ 256 ∧
    csubL (csubL (T - q * edL)) = T % edL := by
  dsimp only
  let q1 := T / 2 ^ 252
  let q := (q1 * edMu508) / 2 ^ 256
  have h508 : 2 ^ 252 * 2 ^ 256 = 2 ^ 508 := by decide +kernel
  have h252pos : 0 < 2 ^ 252 := by decide +kernel
  have h256pos : 0 < 2 ^ 256 := by decide +kernel
  have h508pos : 0 < 2 ^ 508 := by decide +kernel
  have hq1 : q1 < 2 ^ 256 := Nat.div_lt_of_lt_mul (h508.symm ▸ hT)
  have hmuLt : edMu508 < 2 ^ 256 := by decide +kernel
  have hq : q < 2 ^ 256 := by
    have hmuPos : 0 < edMu508 := by decide +kernel
    have hprod : q1 * edMu508 < 2 ^ 256 * 2 ^ 256 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hq1 hmuPos)
        (Nat.mul_le_mul_left _ (Nat.le_of_lt hmuLt))
    exact Nat.div_lt_of_lt_mul hprod
  have hqL_le : q * edL ≤ T := by
    have h1 : q * 2 ^ 256 ≤ q1 * edMu508 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    have h2 : q1 * 2 ^ 252 ≤ T := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    have h3 : q * edL * 2 ^ 508 ≤ T * 2 ^ 508 := by
      calc q * edL * 2 ^ 508
          = (q * 2 ^ 256) * edL * 2 ^ 252 := by rw [← h508]; ac_rfl
        _ ≤ (q1 * edMu508) * edL * 2 ^ 252 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        _ = (q1 * 2 ^ 252) * (edMu508 * edL) := by ac_rfl
        _ ≤ T * 2 ^ 508 := Nat.mul_le_mul h2 edMu508_mul_edL_le
    exact Nat.le_of_mul_le_mul_right h3 h508pos
  have hrem_lt : T - q * edL < 3 * edL := by
    have hT_lt : T < (q1 + 1) * 2 ^ 252 := by
      have hdm := Nat.div_add_mod T (2 ^ 252)
      have hml := Nat.mod_lt T h252pos
      have : (q1 + 1) * 2 ^ 252 = 2 ^ 252 * q1 + 2 ^ 252 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have hq1mu_lt : q1 * edMu508 < (q + 1) * 2 ^ 256 := by
      have hdm := Nat.div_add_mod (q1 * edMu508) (2 ^ 256)
      have hml := Nat.mod_lt (q1 * edMu508) h256pos
      have : (q + 1) * 2 ^ 256 = 2 ^ 256 * q + 2 ^ 256 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have hA : T * 2 ^ 508 < (q1 + 1) * 2 ^ 252 * (edMu508 + 1) * edL := by
      have hpos : 0 < (q1 + 1) * 2 ^ 252 := Nat.mul_pos (Nat.succ_pos _) h252pos
      calc T * 2 ^ 508
          < ((q1 + 1) * 2 ^ 252) * 2 ^ 508 := Nat.mul_lt_mul_of_pos_right hT_lt h508pos
        _ < ((q1 + 1) * 2 ^ 252) * ((edMu508 + 1) * edL) :=
            Nat.mul_lt_mul_of_pos_left edMu508_plus1_mul_edL_gt hpos
        _ = (q1 + 1) * 2 ^ 252 * (edMu508 + 1) * edL := by ac_rfl
    have hB : (q1 + 1) * (edMu508 + 1) * 2 ^ 252 < (q + 3) * 2 ^ 508 := by
      have hexp : (q1 + 1) * (edMu508 + 1) = q1 * edMu508 + q1 + edMu508 + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      rw [hexp, ← h508]
      have hsum : q1 * edMu508 + q1 + edMu508 + 1 < (q + 3) * 2 ^ 256 := by
        have hq3 : (q + 3) * 2 ^ 256 = (q + 1) * 2 ^ 256 + 2 ^ 256 + 2 ^ 256 := by
          rw [show q + 3 = q + 1 + 1 + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      calc (q1 * edMu508 + q1 + edMu508 + 1) * 2 ^ 252
          < ((q + 3) * 2 ^ 256) * 2 ^ 252 := Nat.mul_lt_mul_of_pos_right hsum h252pos
        _ = (q + 3) * (2 ^ 252 * 2 ^ 256) := by ac_rfl
    have hB' : (q1 + 1) * 2 ^ 252 * (edMu508 + 1) * edL < (q + 3) * edL * 2 ^ 508 := by
      calc (q1 + 1) * 2 ^ 252 * (edMu508 + 1) * edL
          = ((q1 + 1) * (edMu508 + 1) * 2 ^ 252) * edL := by ac_rfl
        _ < ((q + 3) * 2 ^ 508) * edL := Nat.mul_lt_mul_of_pos_right hB edL_pos
        _ = (q + 3) * edL * 2 ^ 508 := by ac_rfl
    have hT_lt3 : T < (q + 3) * edL := Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hA hB')
    have : (q + 3) * edL = q * edL + 3 * edL := Nat.add_mul q 3 edL
    omega
  have hrem_256 : T - q * edL < 2 ^ 256 := Nat.lt_trans hrem_lt edL_mul3_lt
  have hmod : (T - q * edL) % edL = T % edL := by
    have h1 : T = (T - q * edL) + q * edL := (Nat.sub_add_cancel hqL_le).symm
    have h2 : ((T - q * edL) + q * edL) % edL = (T - q * edL) % edL :=
      Nat.add_mul_mod_self_right _ _ _
    rw [← h2, ← h1]
  have hcsub : csubL (csubL (T - q * edL)) = T % edL := by
    unfold csubL
    have hsubMod : ∀ x, edL ≤ x → (x - edL) % edL = x % edL := fun x hx => by
      rw [← Nat.add_mod_right (x - edL) edL, Nat.sub_add_cancel hx]
    by_cases h1 : edL ≤ T - q * edL
    · simp only [h1, ↓reduceIte]
      by_cases h2 : edL ≤ T - q * edL - edL
      · simp only [h2, ↓reduceIte]
        rw [← Nat.mod_eq_of_lt (by omega : T - q * edL - edL - edL < edL),
          hsubMod _ h2, hsubMod _ h1, hmod]
      · simp only [h2, ↓reduceIte]
        rw [← Nat.mod_eq_of_lt (by omega : T - q * edL - edL < edL), hsubMod _ h1, hmod]
    · simp only [h1, ↓reduceIte]
      rw [← Nat.mod_eq_of_lt (by omega : T - q * edL < edL), hmod]
  exact ⟨hq1, hq, hqL_le, hrem_lt, hrem_256, hcsub⟩

/-! ## 2. `ed25519_1core` `.rodata` (`const_L`, `safeGcdE0Words`, `comb_table_0/1`) -/

/-- Exact 8-word `const_L` slice from `ed25519_1core.rodataWords`. -/
def oneCoreConstLWords : List (BitVec 32) := ed25519_1core.rodataWords.take 8

theorem oneCore_rodata_constL_eq : limbs32Val oneCoreConstLWords = edL := by decide +kernel

theorem safeGcdE0Words_val : limbs32Val safeGcdE0Words = inv2_590 := by decide +kernel

/-- Extract field element `(c, field, idx)` from `ed25519_1core.rodataWords` starting right after
`const_L`. -/
def combRodataFe (c : Fin 2) (field : Fin 3) (idx : Fin 8) : Nat :=
  let base := 8 + (c.val * 24 + field.val * 8 + idx.val) * 8
  limbs32Val ((ed25519_1core.rodataWords.drop base).take 8)

/-- Niels triple `(y - x, y + x, 2*d*x*y)` stored in `ed25519_1core.rodata` for comb `c`,
entry `idx`. -/
def combRodataNiels (c : Fin 2) (idx : Fin 8) : Nat × Nat × Nat :=
  (combRodataFe c ⟨0, by decide⟩ idx,
   combRodataFe c ⟨1, by decide⟩ idx,
   combRodataFe c ⟨2, by decide⟩ idx)

/-- Single-pass 8-word chunker converting a flat `List (BitVec 32)` into `List Nat` in O(N). -/
private def chunk8Limbs : List (BitVec 32) → List Nat
  | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: rest =>
      limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7] :: chunk8Limbs rest
  | _ => []

private theorem chunk8Limbs_getD :
    ∀ (ws : List (BitVec 32)) (k : Nat), 8 * (k + 1) ≤ ws.length →
      (chunk8Limbs ws).getD k 0 = limbs32Val ((ws.drop (8 * k)).take 8) := by
  intro ws k
  induction k generalizing ws with
  | zero =>
    intro hlen
    match ws with
    | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: _ => rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      simp only [List.length_cons, List.length_nil] at hlen; omega
  | succ k ih =>
    intro hlen
    match ws with
    | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: rest =>
      simp only [chunk8Limbs, List.getD_cons_succ]
      have hdrop : (w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: rest).drop (8 * (k + 1)) =
          rest.drop (8 * k) := by
        rw [show 8 * (k + 1) = 8 * k + 8 by omega]
        simp only [List.drop_succ_cons]
      rw [hdrop]
      exact ih rest (by simp only [List.length_cons] at hlen; omega)
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      simp only [List.length_cons, List.length_nil] at hlen; omega

/-- Precomputed table of `2^i * B` for `i = 0..255` via repeated `edPointDouble`. -/
def edBasePow2 : Nat → ExtPoint
  | 0 => edPointBase
  | n + 1 => edPointDouble (edBasePow2 n)

/-- Projective point negation `-(X : Y : Z : T) = (-X : Y : Z : -T)`. -/
def edPointNeg (P : ExtPoint) : ExtPoint :=
  ⟨feNeg P.X, P.Y, P.Z, feNeg P.T⟩

/-- Signed tooth contribution `±[2^e] B` for bit `b ∈ {0, 1}` (`+` if `b = 1`, `-` if `b = 0`). -/
def edSignedTooth (e : Nat) (b : Bool) : ExtPoint :=
  if b then edBasePow2 e else edPointNeg (edBasePow2 e)

/-- Exact twisted-Edwards point for comb `c ∈ {0, 1}`, table index `idx ∈ 0..7`
(`b3 = true`, `b2 = bit 2`, `b1 = bit 1`, `b0 = bit 0`):
`P(c, idx) = +[2^(192+32c)]B ± [2^(128+32c)]B ± [2^(64+32c)]B ± [2^(32c)]B`. -/
def edCombPoint (c : Fin 2) (idx : Fin 8) : ExtPoint :=
  let sh := 32 * c.val
  let p0 := edSignedTooth sh ((idx.val &&& 1) == 1)
  let p1 := edSignedTooth (64 + sh) (((idx.val >>> 1) &&& 1) == 1)
  let p2 := edSignedTooth (128 + sh) (((idx.val >>> 2) &&& 1) == 1)
  let p3 := edBasePow2 (192 + sh)
  edPointAdd (edPointAdd p3 p2) (edPointAdd p1 p0)

/-- Signed integer scalar coefficient represented by comb entry `(c, idx)`:
`+2^(192+32c) + (2*b2 - 1)*2^(128+32c) + (2*b1 - 1)*2^(64+32c) + (2*b0 - 1)*2^(32c)`. -/
def edCombCoeffInt (c : Fin 2) (idx : Fin 8) : Int :=
  let sh := 32 * c.val
  let s (b : Bool) : Int := if b then 1 else -1
  (2 : Int) ^ (192 + sh) +
  s (((idx.val >>> 2) &&& 1) == 1) * (2 : Int) ^ (128 + sh) +
  s (((idx.val >>> 1) &&& 1) == 1) * (2 : Int) ^ (64 + sh) +
  s ((idx.val &&& 1) == 1) * (2 : Int) ^ sh

/-- Cleared-denominator verification predicate that Niels triple `(ymx, ypx, dxy)` matches
extended point `P = (X : Y : Z : T)`. -/
def nielsMatchesPointB (n : Nat × Nat × Nat) (P : ExtPoint) : Bool :=
  let (ymx, ypx, dxy) := n
  (ymx < p25519) && (ypx < p25519) && (dxy < p25519) && (P.Z != 0) &&
  ((ymx * P.Z) % p25519 == feSub P.Y P.X) &&
  ((ypx * P.Z) % p25519 == feAdd P.Y P.X) &&
  ((dxy * (P.Z * P.Z)) % p25519 == (ed2D * P.X * P.Y) % p25519)

/-- Helper iterating `edPointDouble` `n` times. -/
def edDoubleN (P : ExtPoint) : Nat → ExtPoint
  | 0 => P
  | n + 1 => edDoubleN (edPointDouble P) n

private def edTooth0 : ExtPoint := edPointBase
private def edTooth1 : ExtPoint :=
  ⟨0x59131c2d608ee0b7425d095a888f029d4d20bfa79f7b61fc39e9a4cb346500bc,
   0x652822e9d284f037fd3810c376ee5b262cfbce350c9612782117dfa8a354137b,
   0x777c7b4a5533c75030ec9b04734cfb7388aa6dcf493cb479341751bc6336361a,
   0x048a727704012d02343e2a0bd7bbb446b6fdc4fadee9fcd061ef1b13891e9c1d⟩
private def edTooth2 : ExtPoint :=
  ⟨0x5a8a5a58bef144743ef0a14ef1bad8b169be613a4f82d2c418c00c5507edf10d,
   0x1ad2dd576455f6786b43640245cf64fae933ffc7ecabc74b63ce54790e453f73,
   0x424da3d215aef3b7967274a7d81d8d30e7a51756922ebd07058c9d04ac8405e0,
   0x75e4cec7f1c8417c2268c6cff4e4f9d94dd599649b949e8e19cf23c11f401586⟩
private def edTooth3 : ExtPoint :=
  ⟨0x65a47f50ff6a0c46d412d0a4ae338dbfe12307870b6706119464c47c3bf8a25f,
   0x605beb78d6e51f878743b83a26eb32778fc5458ececedec6de6a1564ad6bc4b7,
   0x030242e3fd4b0ed8fd8cdc8987eea2c1a9a9494e5a0abbb9e3cf30caf147f6c4,
   0x2b5ae2f96d39461841dc994a039bda815fd73f9a42a3bbb2d2cccb457689bed2⟩
private def edTooth4 : ExtPoint :=
  ⟨0x38569441a1f5cd408a120bf398c05f4d98921fc59796c50c2af9fb1690e8727e,
   0x0a97dfad58fa26197529d9296502368db1c0513ba4c45512f239db96f78d2e7c,
   0x78d98ebac33bd94604a2ce24527eb73c2cba4d3b1e5f55b8444bb5e513a54540,
   0x3dc4d80a0c809ab67253c9cae46b0a2fdbfca8ca0f515475b21d1e95fb8d9add⟩
private def edTooth5 : ExtPoint :=
  ⟨0x27106e78c268c1cc5c91ae87ac1dfcd541689a987ba4447c80806ba2ee45214b,
   0x6d1025aaaab13e6d84543166741a3d2c7a6d9cd060fb40dddeebf64a17b3f152,
   0x6594a248c8d39670540e4197185f770f553ab4e5986ea8559b382d1ae37f261f,
   0x0dfdf5ce54338b6fe9fe21fff379a51e24b84d7e64b345332993cdbdc9808110⟩
private def edTooth6 : ExtPoint :=
  ⟨0x59a2726d1a927e56005542ff7c0dded153e9146340a7ba261e0403afbd77ba7d,
   0x09344b8ad2982520f18314ea851cebe018a16987ad52191e466d5c1d19f5096d,
   0x7d0300628a3869589b68ed3d9c968775e69a9e2a7c7913184c5af18b60a3effb,
   0x4ba921103721bfbb5070816bf7abc2fcb5fb2e653f32d7188e21c4170e2d4e01⟩
private def edTooth7 : ExtPoint :=
  ⟨0x7e35450888aabad994069785a297cf0d25272904f50a905413f86dee26299326,
   0x545e01ea28a6d9da20bb04c25386bacc046e338172aa5c25b7b170a3dfd81f75,
   0x374b0a07c2caf80d7f32793eddf1ae4e72d20935a574882e090a2ad23375d130,
   0x28c74a3e4f7e5914912c02323717ae77be73bbab04d128db156771dad8b8d13a⟩

private theorem edTooth1_eq : edDoubleN edTooth0 32 = edTooth1 := by decide +kernel
private theorem edTooth2_eq : edDoubleN edTooth1 32 = edTooth2 := by decide +kernel
private theorem edTooth3_eq : edDoubleN edTooth2 32 = edTooth3 := by decide +kernel
private theorem edTooth4_eq : edDoubleN edTooth3 32 = edTooth4 := by decide +kernel
private theorem edTooth5_eq : edDoubleN edTooth4 32 = edTooth5 := by decide +kernel
private theorem edTooth6_eq : edDoubleN edTooth5 32 = edTooth6 := by decide +kernel
private theorem edTooth7_eq : edDoubleN edTooth6 32 = edTooth7 := by decide +kernel

private def edToothList : List ExtPoint :=
  [edTooth0, edTooth1, edTooth2, edTooth3, edTooth4, edTooth5, edTooth6, edTooth7]

private def combRodataFeVals : List Nat := [
  0x4005b7aec464396dc6715425551e2bd26f40b13d5bb14dc1e3e2a813db88d0ad,
  0x664f358f89bc80a75ebc65f0027344fbe7bcb593547b0a0de9ded2759d7134b0,
  0x135073907743d45c399789b3157378330b545f61c9862bd31f331b655a0dd5c9,
  0x7c185a8865425f137852ec34c1385592e87e6e541ed87dcb124246f7bf235b3e,
  0x11aadda447e059c078a349df2fc0acee6154aead9782300482638f9184944a2d,
  0x43d2feb3f8a8fb6e46e97c82d4291bd1450b91b09102063a63f880c42f9a71ab,
  0x6ae6a096fb9c8a8beedc839d0d2b648f67c0e0270b0e1f42087e74b0271a119d,
  0x409b4adce5c6cf2fd4ebeb1b0664e3a596b5c6fa5f93c226a2a8cb4bdc7ef83c,
  0x4bce9446480868276483c2eeaa458b518b93d91cd39a48544bb0a2c82473383e,
  0x43a8fdcf6ff38a66b9891f54962908756fc562735847acbd16d2b559ae3e68e7,
  0x1d9d9c1e48ce26573ef484d90c15bcd25580fda6c672865299143e05ac044781,
  0x7b2511f3fce9148a093a94d404445bfd8bd87741c94488eeadcfce6a255f8c9c,
  0x6e688754f2d9c85c08261739accde233b352278b9f0baec9f7891b1fd8bf0c8d,
  0x5e44695748248c1adec4f49fe497c37482776efe43759e42ccd2fd6877fdd933,
  0x27b7969d079bb32ee30d8d20bd10ddd50dacb426f2fd9129057b2ec8156053a2,
  0x09952a563bc8ffc25a2ba76f71f8c89a79df5c7560811a8b137eeb6747fbb842,
  0x1c77bb7663a643da614d357d2fbb2e98e0b4a9d0af6d7625cc80e1825bec791c,
  0x51b57c9c7cef6c85e1438b6757d4c159114d92f13be4a3f13dd439646715ebb4,
  0x0a56e7b14a5d055ad8376693f3828cebfefa63b99071d17a13e0862ff5ad1eab,
  0x596404a0141857b5447c9adda165f0a5033339016b067c19974f818e9ed9afef,
  0x42ccb2234b77adbb8e96f8c3f56fcaa2bef83c540defc3daa36333d9f254cfb9,
  0x154efbef9f1412bcfb37d31a5f00ed94702995d09d4ba70828bd167497091ffe,
  0x70d13dbabd8f7b3cf2e3e83b1f8ddcac72e18cda8f518cd1a7243e5a908d8281,
  0x69b968a704657d64fb22faa25949ff2f89299305a5f505b444d53db9834350c4,
  0x6b454b96576a4960921f91403ca22422f416407c03085e763bb73c0bb7c21720,
  0x6f158f16fe5d539267d7d0697d5a1de050d82ea7ce1f1f08a9b24bf606795b24,
  0x68329fbaf27bdaee43acc5215447f2e1771779bf625545a48ca72a631d47acd4,
  0x1499a70fd7e7b8944a5e5d5f326335a555ee8ce7aef184da479bb61c27eccfba,
  0x29db3ea3a9fd8c08db9e844e5de827e88c4430c7fff7fcae048b5082cdbf78b4,
  0x3b0521de4507113274e7e214e2f6b8305fc08058d05854ca150465aff095345e,
  0x6a762ca66aa06742f651df8af62d60b74f9462e08244f936ddebd6a60c771f68,
  0x2c63df06adb3d562a94247e46dbbbaef6ddfb9ed18c4f6823ecadb0a72684fb0,
  0x7afd8bf360577b465f3e2c2660c2bbf8319f93b8bd3987f70b80b5944212a2e9,
  0x427d63cb4e3317b5a0ff4aa219db880e8cf117ed0698dd847c96c758edbafa5d,
  0x171b767fdc013e33ccea342290d6be78107e05e1a07b20b3869e9351ff8cf4cd,
  0x3f49ef0f7787202fb81c004131bcb174d1d28daad482b67bafed9f4cbb1dbe2f,
  0x6e567bdb7c35d0bb6b7037f905d9cdd6ba70bd10110839922ce35b5e4eaaa29c,
  0x65af1fa2d969f7a379eded8812b90fcb19bd453e05810f4a0ad01123c83457c9,
  0x03d25d273f5160ecbf297e0b3e8c549f1b9e05fafac0680c681419333279c1dc,
  0x03d2a9b125c80dff908063db6f45b448f301bddb39292b8f2e9b3e1c2c8cdc4a,
  0x35de5c5d19538a2c824791e5c858a30cd6a8ca5fbbd4f4f7566116b9ca43e286,
  0x0d2ad11ab10e734b8eae5b855dfa34ed68057c0afc612de9a3d1505c32a272ca,
  0x1a2858a1c0289e1b8971fc364697e883856f45fffc17c1a17aa09ead795bb18c,
  0x15409ae571ee96d01a209b1618b1fee79d6e09feca08c37a10099aedc7ae63c8,
  0x438cd771a7b9f3dfbb20f4922f461d068b762d2b4f8cb00b36fd5871a830954a,
  0x6fe1d685c1e4960ed3b6c90aa850bb04062d695149d4c0718422ad2e21a4d420,
  0x42fda3c8f743ef8baeb2f04b1ba440a27ee9026362f399a0b7d2174ec82322b7,
  0x066f5248f35c4364bd60c01e0056855130fae1c25eb4e217fd788e43ba8dd8fc
]

private theorem combRodataFeVals_eq :
    chunk8Limbs (ed25519_1core.rodataWords.drop 8) = combRodataFeVals := by decide +kernel

/-- Fast single-pass checker computing all 16 comb points from the 8 checkpointed tooth points
and verifying all 48 `.rodata` field elements (384 words). -/
private def checkAllCombRodata : Bool :=
  let tooth (k : Nat) (b : Bool) : ExtPoint :=
    let P := edToothList.getD k edPointNeutral
    if b then P else edPointNeg P
  (List.finRange 2).all fun c =>
    (List.finRange 8).all fun idx =>
      let p0 := tooth (0 + c.val) ((idx.val &&& 1) == 1)
      let p1 := tooth (2 + c.val) (((idx.val >>> 1) &&& 1) == 1)
      let p2 := tooth (4 + c.val) (((idx.val >>> 2) &&& 1) == 1)
      let p3 := tooth (6 + c.val) true
      let base := c.val * 24 + idx.val
      nielsMatchesPointB
        (combRodataFeVals.getD base 0,
         combRodataFeVals.getD (base + 8) 0,
         combRodataFeVals.getD (base + 16) 0)
        (edPointAdd (edPointAdd p3 p2) (edPointAdd p1 p0))

private theorem checkAllCombRodata_true : checkAllCombRodata = true := by decide +kernel

private theorem edDoubleN_eq_edBasePow2 (m : Nat) :
    ∀ k, edDoubleN (edBasePow2 m) k = edBasePow2 (m + k) := by
  intro k
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    dsimp only [edDoubleN]
    have h1 := ih (m + 1)
    dsimp only [edBasePow2] at h1
    rw [show m + 1 + k = m + (k + 1) by omega] at h1
    exact h1

private theorem edToothList_getD (k : Nat) (hk : k < 8) :
    edToothList.getD k edPointNeutral = edBasePow2 (32 * k) := by
  have step (m : Nat) (P Q : ExtPoint) (hP : P = edBasePow2 m) (hQ : edDoubleN P 32 = Q) :
      Q = edBasePow2 (m + 32) := by
    rw [← hQ, hP, edDoubleN_eq_edBasePow2]
  have t0 : edTooth0 = edBasePow2 0 := rfl
  have t1 : edTooth1 = edBasePow2 32 :=
    (step 0 _ _ t0 edTooth1_eq).trans (congrArg edBasePow2 (by decide))
  have t2 : edTooth2 = edBasePow2 64 :=
    (step 32 _ _ t1 edTooth2_eq).trans (congrArg edBasePow2 (by decide))
  have t3 : edTooth3 = edBasePow2 96 :=
    (step 64 _ _ t2 edTooth3_eq).trans (congrArg edBasePow2 (by decide))
  have t4 : edTooth4 = edBasePow2 128 :=
    (step 96 _ _ t3 edTooth4_eq).trans (congrArg edBasePow2 (by decide))
  have t5 : edTooth5 = edBasePow2 160 :=
    (step 128 _ _ t4 edTooth5_eq).trans (congrArg edBasePow2 (by decide))
  have t6 : edTooth6 = edBasePow2 192 :=
    (step 160 _ _ t5 edTooth6_eq).trans (congrArg edBasePow2 (by decide))
  have t7 : edTooth7 = edBasePow2 224 :=
    (step 192 _ _ t6 edTooth7_eq).trans (congrArg edBasePow2 (by decide))
  match k, hk with
  | 0, _ => exact t0.trans (congrArg edBasePow2 (by decide))
  | 1, _ => exact t1.trans (congrArg edBasePow2 (by decide))
  | 2, _ => exact t2.trans (congrArg edBasePow2 (by decide))
  | 3, _ => exact t3.trans (congrArg edBasePow2 (by decide))
  | 4, _ => exact t4.trans (congrArg edBasePow2 (by decide))
  | 5, _ => exact t5.trans (congrArg edBasePow2 (by decide))
  | 6, _ => exact t6.trans (congrArg edBasePow2 (by decide))
  | 7, _ => exact t7.trans (congrArg edBasePow2 (by decide))

/-- **Headline `.rodata` Comb Table Certificate (`ed25519_1core_comb_rodata_cert`):**
Every entry `(c, idx)` (`c ∈ {0, 1}`, `idx ∈ 0..7`) of `comb_table_0` and `comb_table_1` in the
linked `ed25519_1core` binary satisfies the exact cleared-denominator Niels equations for the
twisted-Edwards precomputed multiple `edCombPoint c idx`. -/
theorem ed25519_1core_comb_rodata_cert (c : Fin 2) (idx : Fin 8) :
    let (ymx, ypx, dxy) := combRodataNiels c idx
    let P := edCombPoint c idx
    ymx < p25519 ∧ ypx < p25519 ∧ dxy < p25519 ∧ P.Z ≠ 0 ∧
    (ymx * P.Z) % p25519 = feSub P.Y P.X ∧
    (ypx * P.Z) % p25519 = feAdd P.Y P.X ∧
    (dxy * (P.Z * P.Z)) % p25519 = (ed2D * P.X * P.Y) % p25519 := by
  have hall := List.all_eq_true.mp checkAllCombRodata_true c (List.mem_finRange c)
  have h1 := List.all_eq_true.mp hall idx (List.mem_finRange idx)
  have hlen : (ed25519_1core.rodataWords.drop 8).length = 384 := by decide +kernel
  have hfe : ∀ (f : Fin 3),
      combRodataFeVals.getD (c.val * 24 + f.val * 8 + idx.val) 0 = combRodataFe c f idx :=
        fun f => by
    rw [← combRodataFeVals_eq, chunk8Limbs_getD _ _ (by omega), List.drop_drop]
    unfold combRodataFe
    congr 3; omega
  have h00 := hfe ⟨0, by decide⟩
  have h01 := hfe ⟨1, by decide⟩
  have h02 := hfe ⟨2, by decide⟩
  have h0 : edToothList.getD (0 + c.val) edPointNeutral = edBasePow2 (32 * c.val) :=
    (edToothList_getD (0 + c.val) (by omega)).trans (congrArg edBasePow2 (by omega))
  have h2 : edToothList.getD (2 + c.val) edPointNeutral = edBasePow2 (64 + 32 * c.val) :=
    (edToothList_getD (2 + c.val) (by omega)).trans (congrArg edBasePow2 (by omega))
  have h4 : edToothList.getD (4 + c.val) edPointNeutral = edBasePow2 (128 + 32 * c.val) :=
    (edToothList_getD (4 + c.val) (by omega)).trans (congrArg edBasePow2 (by omega))
  have h6 : edToothList.getD (6 + c.val) edPointNeutral = edBasePow2 (192 + 32 * c.val) :=
    (edToothList_getD (6 + c.val) (by omega)).trans (congrArg edBasePow2 (by omega))
  dsimp only [edCombPoint, edSignedTooth, combRodataNiels]
  dsimp only [nielsMatchesPointB] at h1
  rw [show c.val * 24 + idx.val = c.val * 24 + 0 * 8 + idx.val by omega, h00,
      show c.val * 24 + 0 * 8 + idx.val + 8 = c.val * 24 + 1 * 8 + idx.val by omega, h01,
      show c.val * 24 + 0 * 8 + idx.val + 16 = c.val * 24 + 2 * 8 + idx.val by omega, h02,
      h0, h2, h4, h6] at h1
  simp only [↓reduceIte, Bool.and_eq_true] at h1
  rcases h1 with ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩
  exact ⟨decide_eq_true_eq.mp ha, decide_eq_true_eq.mp hb, decide_eq_true_eq.mp hc,
    bne_iff_ne.mp hd, beq_iff_eq.mp he, beq_iff_eq.mp hf, beq_iff_eq.mp hg⟩

/-! ## 3. Signed `2×4`-Comb Scalar Reconstruction Identity -/

/-- Odd-adjusted scalar `r_odd = if r % 2 = 1 then r else r + edL`. -/
def edOddAdjust (r : Nat) : Nat :=
  if r % 2 = 1 then r else r + edL

/-- Precondition for `ed25519_1core`'s odd-adjustment to stay strictly within 256 bits
(holds for all `r < edL`, all RFC 8032 clamped scalars `a < 2^255`, and all odd `r < 2^256`). -/
def ValidCombScalar (r : Nat) : Prop :=
  (r % 2 = 1 ∧ r < 2 ^ 256) ∨ r + edL < 2 ^ 256

theorem validCombScalar_of_lt_edL {r : Nat} (hr : r < edL) : ValidCombScalar r :=
  Or.inr (by
    have h2L : 2 * edL < 2 ^ 256 := by decide +kernel
    omega)

theorem validCombScalar_of_lt_pow255 {r : Nat} (hr : r < 2 ^ 255) : ValidCombScalar r :=
  Or.inr (by
    have h255 : 2 ^ 255 + edL < 2 ^ 256 := by decide +kernel
    omega)

/-- Shifted comb scalar `k = (edOddAdjust r + 2^256) / 2` (256-bit, bit 255 = 1). -/
def edCombKey (r : Nat) : Nat :=
  (edOddAdjust r + 2 ^ 256) / 2

/-- Extract the 4-bit comb digit at column `j ∈ 0..31` for comb `c ∈ {0, 1}` from `k`. -/
def combDigit (k : Nat) (c : Fin 2) (j : Nat) : Nat :=
  let sh := 32 * c.val + j
  let b0 := (k / 2 ^ sh) % 2
  let b1 := (k / 2 ^ (64 + sh)) % 2
  let b2 := (k / 2 ^ (128 + sh)) % 2
  let b3 := (k / 2 ^ (192 + sh)) % 2
  b3 * 8 + b2 * 4 + b1 * 2 + b0

/-- Signed value contributed by comb `(c, j)` with digit `d = combDigit k c j` (scaled by `2^j`). -/
def combStepScalar (c : Fin 2) (d : Nat) : Int :=
  let neg := d < 8
  let idx : Fin 8 := ⟨(if neg then 7 - d else d - 8) % 8, Nat.mod_lt _ (by decide)⟩
  if neg then -edCombCoeffInt c idx else edCombCoeffInt c idx

theorem edOddAdjust_props {r : Nat} (hr : ValidCombScalar r) :
    edOddAdjust r < 2 ^ 256 ∧ edOddAdjust r % 2 = 1 ∧ edOddAdjust r % edL = r % edL := by
  have hLodd : edL % 2 = 1 := by decide +kernel
  unfold edOddAdjust
  by_cases hodd : r % 2 = 1
  · simp only [hodd, ↓reduceIte]
    rcases hr with ⟨_, hlt⟩ | hlt
    · exact ⟨hlt, trivial, trivial⟩
    · exact ⟨by omega, trivial, trivial⟩
  · simp only [hodd, ↓reduceIte]
    rcases hr with ⟨h1, _⟩ | hlt
    · exact absurd h1 hodd
    · exact ⟨hlt, by omega, Nat.add_mod_right r edL⟩

theorem edCombKey_props {r : Nat} (hr : ValidCombScalar r) :
    edCombKey r < 2 ^ 256 ∧
    (edCombKey r / 2 ^ 255) % 2 = 1 ∧
    2 * edCombKey r + 1 = edOddAdjust r + 2 ^ 256 := by
  have ⟨hlt, hodd, _⟩ := edOddAdjust_props hr
  unfold edCombKey
  have h256 : 2 ^ 256 = 2 * 2 ^ 255 := by decide +kernel
  refine ⟨by omega, ?_, by omega⟩
  have hdiv : (edOddAdjust r + 2 ^ 256) / 2 / 2 ^ 255 = 1 := by omega
  rw [hdiv]

private theorem signedBitSum_eq (k : Nat) :
    ∀ n : Nat,
      (List.range n).foldl (fun (acc : Int) i =>
        acc + (if (k / 2 ^ i) % 2 = 1 then (1 : Int) else -1) * (2 : Int) ^ i) 0 =
      2 * ((k % 2 ^ n : Nat) : Int) - ((2 ^ n : Nat) : Int) + 1 := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    have hmod : k % 2 ^ (m + 1) = k % 2 ^ m + ((k / 2 ^ m) % 2) * 2 ^ m := by
      rw [Nat.pow_succ]
      have hdiv := Nat.div_add_mod (k % (2 ^ m * 2)) (2 ^ m)
      rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)] at hdiv
      rw [Nat.mul_comm (2 ^ m)] at hdiv
      omega
    have hpow : ((2 ^ (m + 1) : Nat) : Int) = 2 * ((2 ^ m : Nat) : Int) := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this, Int.natCast_mul]; rfl
    have hpowI : (2 : Int) ^ m = ((2 ^ m : Nat) : Int) := by
      rw [Int.natCast_pow]; rfl
    by_cases hb : (k / 2 ^ m) % 2 = 1
    · simp only [hb, ↓reduceIte, Nat.one_mul] at hmod ⊢
      rw [hmod, Int.natCast_add, hpow, hpowI]; omega
    · have hb0 : (k / 2 ^ m) % 2 = 0 := by omega
      simp only [hb, ↓reduceIte]
      simp only [hb0, Nat.zero_mul, Nat.add_zero] at hmod
      rw [hmod, hpow, hpowI]; omega

private theorem combStepScalar_bits (c : Fin 2) (b0 b1 b2 b3 : Nat)
    (hb0 : b0 < 2) (hb1 : b1 < 2) (hb2 : b2 < 2) (hb3 : b3 < 2) :
    let s (b : Nat) : Int := if b = 1 then 1 else -1
    let sh := 32 * c.val
    combStepScalar c (b3 * 8 + b2 * 4 + b1 * 2 + b0) =
      s b3 * (2 : Int) ^ (192 + sh) +
      s b2 * (2 : Int) ^ (128 + sh) +
      s b1 * (2 : Int) ^ (64 + sh) +
      s b0 * (2 : Int) ^ sh := by
  dsimp only [combStepScalar, edCombCoeffInt]
  generalize (2 : Int) ^ (192 + 32 * c.val) = p3
  generalize (2 : Int) ^ (128 + 32 * c.val) = p2
  generalize (2 : Int) ^ (64 + 32 * c.val) = p1
  generalize (2 : Int) ^ (32 * c.val) = p0
  match b0, hb0, b1, hb1, b2, hb2, b3, hb3 with
  | 0, _, 0, _, 0, _, 0, _ | 0, _, 0, _, 0, _, 1, _
  | 0, _, 0, _, 1, _, 0, _ | 0, _, 0, _, 1, _, 1, _
  | 0, _, 1, _, 0, _, 0, _ | 0, _, 1, _, 0, _, 1, _
  | 0, _, 1, _, 1, _, 0, _ | 0, _, 1, _, 1, _, 1, _
  | 1, _, 0, _, 0, _, 0, _ | 1, _, 0, _, 0, _, 1, _
  | 1, _, 0, _, 1, _, 0, _ | 1, _, 0, _, 1, _, 1, _
  | 1, _, 1, _, 0, _, 0, _ | 1, _, 1, _, 0, _, 1, _
  | 1, _, 1, _, 1, _, 0, _ | 1, _, 1, _, 1, _, 1, _ =>
    simp; try omega

private theorem combStepScalar_eq (k : Nat) (c : Fin 2) (j : Nat) :
    let sh := 32 * c.val + j
    let s (pos : Nat) : Int := if (k / 2 ^ pos) % 2 = 1 then 1 else -1
    combStepScalar c (combDigit k c j) * (2 : Int) ^ j =
      s (192 + sh) * (2 : Int) ^ (192 + sh) +
      s (128 + sh) * (2 : Int) ^ (128 + sh) +
      s (64 + sh) * (2 : Int) ^ (64 + sh) +
      s sh * (2 : Int) ^ sh := by
  dsimp only [combDigit]
  rw [combStepScalar_bits c _ _ _ _
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  have hp0 : (2 : Int) ^ (32 * c.val) * (2 : Int) ^ j = (2 : Int) ^ (32 * c.val + j) :=
    (Int.pow_add ..).symm
  have hp1 : (2 : Int) ^ (64 + 32 * c.val) * (2 : Int) ^ j = (2 : Int) ^ (64 + (32 * c.val + j)) :=
    by
    rw [← Int.pow_add, Nat.add_assoc]
  have hp2 : (2 : Int) ^ (128 + 32 * c.val) * (2 : Int) ^ j =
    (2 : Int) ^ (128 + (32 * c.val + j)) := by
    rw [← Int.pow_add, Nat.add_assoc]
  have hp3 : (2 : Int) ^ (192 + 32 * c.val) * (2 : Int) ^ j =
    (2 : Int) ^ (192 + (32 * c.val + j)) := by
    rw [← Int.pow_add, Nat.add_assoc]
  simp only [Int.add_mul, Int.mul_assoc, hp0, hp1, hp2, hp3]

/-- **Signed `2×4`-Comb Total Scalar Identity (`combScalarAccum`):**
Accumulating the 32 rounds `j = 31` down to `0` (`acc := 2 * acc + comb1(j) + comb0(j)`, starting
from `0`) yields the exact integer `edOddAdjust r` (which is `≡ r (mod edL)`). -/
def combScalarAccum (k : Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
      let j := 31 - n
      2 * combScalarAccum k n +
        combStepScalar ⟨1, by decide⟩ (combDigit k ⟨1, by decide⟩ j) +
        combStepScalar ⟨0, by decide⟩ (combDigit k ⟨0, by decide⟩ j)

private theorem combScalarAccum_eq_sum (k : Nat) (m : Nat) (hm : m ≤ 32) :
    combScalarAccum k m * (2 : Int) ^ (32 - m) =
      (List.range m).foldl (fun (acc : Int) t =>
        let j := 31 - t
        acc + (combStepScalar ⟨1, by decide⟩ (combDigit k ⟨1, by decide⟩ j) +
               combStepScalar ⟨0, by decide⟩ (combDigit k ⟨0, by decide⟩ j)) * (2 : Int) ^ j) 0 :=
                 by
  induction m with
  | zero => simp [combScalarAccum]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hpow : (2 : Int) ^ (32 - n) = 2 * (2 : Int) ^ (32 - (n + 1)) := by
      have : 32 - n = (32 - (n + 1)) + 1 := by omega
      rw [this, Int.pow_succ, Int.mul_comm]
    have hj : 31 - n = 32 - (n + 1) := by omega
    dsimp only [combScalarAccum]
    rw [← ih (by omega), hpow, hj]
    grind

private theorem foldl_add_init (f : Nat → Int) (l : List Nat) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f x), ih (0 + f x)]
    omega

private theorem foldl_range_shift_sum (f : Nat → Int) (a b : Nat) :
    (List.range (a + b)).foldl (fun acc i => acc + f i) 0 =
      (List.range a).foldl (fun acc i => acc + f i) 0 +
      (List.range b).foldl (fun acc i => acc + f (a + i)) 0 := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    omega

private theorem foldl_range_shift_eq (g : Nat → Int) (a b c : Nat) (h : c = a + b) :
    (List.range c).foldl (fun acc i => acc + g i) 0 =
      (List.range a).foldl (fun acc i => acc + g i) 0 +
      (List.range b).foldl (fun acc i => acc + g (a + i)) 0 := by
  subst h; exact foldl_range_shift_sum g a b

private theorem foldl_range_rev_sum (f : Nat → Int) (n : Nat) :
    (List.range n).foldl (fun acc t => acc + f (n - 1 - t)) 0 =
      (List.range n).foldl (fun acc i => acc + f i) 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
    have hL : (List.range (m + 1)).foldl (fun acc t => acc + f (m - t)) 0 =
        f m + (List.range m).foldl (fun acc t => acc + f (m - 1 - t)) 0 := by
      rw [h1, List.foldl_cons, List.foldl_map]
      have hcongr : (List.range m).foldl (fun acc x => acc + f (m - (x + 1))) (0 + f (m - 0)) =
          (List.range m).foldl (fun acc x => acc + f (m - 1 - x)) (0 + f m) := by
        congr 1; funext acc x
        rw [show m - (x + 1) = m - 1 - x by omega]
      rw [hcongr, foldl_add_init]; omega
    simp only [Nat.add_sub_cancel]
    rw [hL, ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    omega

private theorem foldl_range_8blocks (g : Nat → Int) (m : Nat) :
    (List.range m).foldl (fun acc j => acc +
      (g (7 * m + j) + g (5 * m + j) + g (3 * m + j) + g (1 * m + j) +
       g (6 * m + j) + g (4 * m + j) + g (2 * m + j) + g j)) 0 =
    (List.range (8 * m)).foldl (fun acc i => acc + g i) 0 := by
  have hsplit : ∀ (l : List Nat) (a b : Nat → Int),
      l.foldl (fun acc i => acc + (a i + b i)) 0 =
      l.foldl (fun acc i => acc + a i) 0 + l.foldl (fun acc i => acc + b i) 0 := by
    intro l a b
    have aux : ∀ (init1 init2 : Int),
        l.foldl (fun acc i => acc + (a i + b i)) (init1 + init2) =
        l.foldl (fun acc i => acc + a i) init1 + l.foldl (fun acc i => acc + b i) init2 := by
      induction l with
      | nil => intros; rfl
      | cons x xs ih =>
        intro init1 init2
        simp only [List.foldl_cons]
        have heq : init1 + init2 + (a x + b x) = (init1 + a x) + (init2 + b x) := by omega
        rw [heq, ih]
    simpa using aux 0 0
  rw [hsplit (List.range m) (fun j => g (7 * m + j) + g (5 * m + j) + g (3 * m + j) +
      g (1 * m + j) + g (6 * m + j) + g (4 * m + j) + g (2 * m + j)) (fun j => g j)]
  rw [hsplit (List.range m) (fun j => g (7 * m + j) + g (5 * m + j) + g (3 * m + j) +
      g (1 * m + j) + g (6 * m + j) + g (4 * m + j)) (fun j => g (2 * m + j))]
  rw [hsplit (List.range m) (fun j => g (7 * m + j) + g (5 * m + j) + g (3 * m + j) +
      g (1 * m + j) + g (6 * m + j)) (fun j => g (4 * m + j))]
  rw [hsplit (List.range m) (fun j => g (7 * m + j) + g (5 * m + j) + g (3 * m + j) +
      g (1 * m + j)) (fun j => g (6 * m + j))]
  rw [hsplit (List.range m) (fun j => g (7 * m + j) + g (5 * m + j) + g (3 * m + j))
      (fun j => g (1 * m + j))]
  rw [hsplit (List.range m) (fun j => g (7 * m + j) + g (5 * m + j)) (fun j => g (3 * m + j))]
  rw [hsplit (List.range m) (fun j => g (7 * m + j)) (fun j => g (5 * m + j))]
  rw [foldl_range_shift_eq g (7 * m) m (8 * m) (by omega),
      foldl_range_shift_eq g (6 * m) m (7 * m) (by omega),
      foldl_range_shift_eq g (5 * m) m (6 * m) (by omega),
      foldl_range_shift_eq g (4 * m) m (5 * m) (by omega),
      foldl_range_shift_eq g (3 * m) m (4 * m) (by omega),
      foldl_range_shift_eq g (2 * m) m (3 * m) (by omega),
      foldl_range_shift_eq g (1 * m) m (2 * m) (by omega),
      show 1 * m = m by omega]
  generalize (List.range m).foldl (fun acc i => acc + g i) 0 = s0
  generalize (List.range m).foldl (fun acc i => acc + g (m + i)) 0 = s1
  generalize (List.range m).foldl (fun acc i => acc + g (2 * m + i)) 0 = s2
  generalize (List.range m).foldl (fun acc i => acc + g (3 * m + i)) 0 = s3
  generalize (List.range m).foldl (fun acc i => acc + g (4 * m + i)) 0 = s4
  generalize (List.range m).foldl (fun acc i => acc + g (5 * m + i)) 0 = s5
  generalize (List.range m).foldl (fun acc i => acc + g (6 * m + i)) 0 = s6
  generalize (List.range m).foldl (fun acc i => acc + g (7 * m + i)) 0 = s7
  omega

theorem combScalarAccum_32_eq {r : Nat} (hr : ValidCombScalar r) :
    combScalarAccum (edCombKey r) 32 = (edOddAdjust r : Int) := by
  have ⟨hkLt, _, hkEq⟩ := edCombKey_props hr
  generalize edCombKey r = k at hkLt hkEq ⊢
  have h1 := combScalarAccum_eq_sum k 32 (Nat.le_refl 32)
  rw [Nat.sub_self, Int.pow_zero, Int.mul_one] at h1
  rw [h1]
  let g : Nat → Int := fun i =>
    (if (k / 2 ^ i) % 2 = 1 then (1 : Int) else -1) * (2 : Int) ^ i
  have hstep : ∀ j : Nat,
      (combStepScalar ⟨1, by decide⟩ (combDigit k ⟨1, by decide⟩ j) +
       combStepScalar ⟨0, by decide⟩ (combDigit k ⟨0, by decide⟩ j)) * (2 : Int) ^ j =
      g (7 * 32 + j) + g (5 * 32 + j) + g (3 * 32 + j) + g (1 * 32 + j) +
      g (6 * 32 + j) + g (4 * 32 + j) + g (2 * 32 + j) + g j := by
    intro j
    rw [Int.add_mul]
    have hc1 := combStepScalar_eq k ⟨1, by decide⟩ j
    have hc0 := combStepScalar_eq k ⟨0, by decide⟩ j
    dsimp only [g] at hc1 hc0 ⊢
    rw [hc1, hc0]
    rw [show 192 + (32 * 1 + j) = 7 * 32 + j by omega,
        show 128 + (32 * 1 + j) = 5 * 32 + j by omega,
        show 64 + (32 * 1 + j) = 3 * 32 + j by omega,
        show 32 * 1 + j = 1 * 32 + j by omega,
        show 192 + (32 * 0 + j) = 6 * 32 + j by omega,
        show 128 + (32 * 0 + j) = 4 * 32 + j by omega,
        show 64 + (32 * 0 + j) = 2 * 32 + j by omega,
        show 32 * 0 + j = j by omega]
    generalize g (7 * 32 + j) = a7
    generalize g (5 * 32 + j) = a5
    generalize g (3 * 32 + j) = a3
    generalize g (1 * 32 + j) = a1
    generalize g (6 * 32 + j) = a6
    generalize g (4 * 32 + j) = a4
    generalize g (2 * 32 + j) = a2
    generalize g j = a0
    omega
  have hrev := foldl_range_rev_sum (fun j =>
      (combStepScalar ⟨1, by decide⟩ (combDigit k ⟨1, by decide⟩ j) +
       combStepScalar ⟨0, by decide⟩ (combDigit k ⟨0, by decide⟩ j)) * (2 : Int) ^ j) 32
  dsimp only [Nat.reduceSub] at hrev
  rw [show (List.range 32).foldl (fun (acc : Int) t =>
      let j := 31 - t
      acc + (combStepScalar ⟨1, by decide⟩ (combDigit k ⟨1, by decide⟩ j) +
             combStepScalar ⟨0, by decide⟩ (combDigit k ⟨0, by decide⟩ j)) * (2 : Int) ^ j) 0 =
      (List.range 32).foldl (fun (acc : Int) t =>
      acc + (combStepScalar ⟨1, by decide⟩ (combDigit k ⟨1, by decide⟩ (31 - t)) +
             combStepScalar ⟨0, by decide⟩ (combDigit k ⟨0, by decide⟩ (31 - t))) *
        (2 : Int) ^ (31 - t)) 0 from rfl, hrev]
  have hcongr : (List.range 32).foldl (fun acc j => acc +
      (combStepScalar ⟨1, by decide⟩ (combDigit k ⟨1, by decide⟩ j) +
       combStepScalar ⟨0, by decide⟩ (combDigit k ⟨0, by decide⟩ j)) * (2 : Int) ^ j) 0 =
      (List.range 32).foldl (fun acc j => acc +
        (g (7 * 32 + j) + g (5 * 32 + j) + g (3 * 32 + j) + g (1 * 32 + j) +
         g (6 * 32 + j) + g (4 * 32 + j) + g (2 * 32 + j) + g j)) 0 :=
    congrArg (fun f => (List.range 32).foldl f 0)
      (funext fun acc => funext fun j => congrArg (acc + ·) (hstep j))
  rw [hcongr, foldl_range_8blocks g 32]
  have h256' : (List.range (8 * 32)).foldl (fun acc i => acc + g i) 0 =
      2 * (k : Int) - ((2 ^ 256 : Nat) : Int) + 1 := by
    have := signedBitSum_eq k (8 * 32)
    rw [show 2 ^ (8 * 32) = 2 ^ 256 from rfl, Nat.mod_eq_of_lt hkLt] at this
    exact this
  rw [h256']
  have hEqI : (2 : Int) * (k : Int) + 1 = (edOddAdjust r : Int) + ((2 ^ 256 : Nat) : Int) := by
    exact_mod_cast hkEq
  omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
