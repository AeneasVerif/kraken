/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.StepKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.MathBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256CurveMath

/-!
# Certified `.rodata` Constants & Signed 2×4 Comb Tables (`XyzzKg1Bio.TablesCert`)

Kernel-certified verification of all 264 words (`0x0adc..0x0efc`) in `p256_1core_xyzz_kg.rodata`:
1. **`const_N`** (`0x0adc..0x0afc`, words `0..7`): exact little-endian encoding of NIST P-256
   group order `n256`.
2. **`tbl_2x4_lo`** (`0x0afc..0x0cfc`, words `8..135`, 8 entries × 16w) and **`tbl_2x4_hi`**
   (`0x0cfc..0x0efc`, words `136..263`, 8 entries × 16w): every entry `(xM, yM)` is canonical
   (`< p256`) Montgomery-encoded and equals `p256AffZMul (tbl2x4ScalarNat isHi idx) G_aff` on
   NIST P-256 (verified inversion-free via Jacobian projection equations in kernel).
3. Signed comb lookup correspondence (`tbl2x4_lookup_spec`): conditionally negating `yM` when
   `neg = 1` recovers the exact signed tooth point `p256AffZMul (combSliceLo/Hi B 0 32 j) G_aff`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `const_N` Certificate (`0x0adc..0x0afc`) -/

/-- The 8 words of `const_N` at `.rodata` offset `0..7` (`0x0adc..0x0afc`). -/
noncomputable def rodataConstNWords : List (BitVec 32) :=
  xyzzKgRodataWords.take 8

theorem rodataConstNWords_length : rodataConstNWords.length = 8 := by decide

theorem rodataConstNWords_val : evalWords32 rodataConstNWords = n256 := by decide

theorem rodataConstNWords_get (i : Fin 8) :
    xyzzKgRodataWords[i.val]'(by rw [xyzzKgRodataWords_length]; omega) =
      rodataConstNWords[i.val]'(by rw [rodataConstNWords_length]; exact i.isLt) := by
  simp [rodataConstNWords]

/-! ## 2. `tbl_2x4_lo` & `tbl_2x4_hi` Exact Scalar & Montgomery Certificates -/

/-- Exact positive scalar represented by `tbl_2x4_lo[idx]` (`isHi = false`) or
`tbl_2x4_hi[idx]` (`isHi = true`):
`(2^192 + s2·2^128 + s1·2^64 + s0) · (if isHi then 2^32 else 1)` where `s_k = ±1`. -/
noncomputable def tbl2x4ScalarNat (isHi : Bool) (idx : Fin 8) : Nat :=
  let s0 : Int := if (idx.val >>> 0) % 2 == 1 then 1 else -1
  let s1 : Int := if (idx.val >>> 1) % 2 == 1 then 1 else -1
  let s2 : Int := if (idx.val >>> 2) % 2 == 1 then 1 else -1
  let base : Int := (2 ^ 192 : Int) + s2 * (2 ^ 128 : Int) + s1 * (2 ^ 64 : Int) + s0
  let mul : Int := if isHi then (2 ^ 32 : Int) else 1
  (base * mul).toNat

/-- Word offset inside `xyzzKgRodataWords` of `tbl_2x4` entry `(isHi, idx)`. -/
noncomputable def tbl2x4WordOff (isHi : Bool) (idx : Fin 8) : Nat :=
  8 + (if isHi then 128 else 0) + 16 * idx.val

/-- 8-word Montgomery X-coordinate of `tbl_2x4` entry `(isHi, idx)`. -/
noncomputable def tbl2x4XWords (isHi : Bool) (idx : Fin 8) : List (BitVec 32) :=
  (xyzzKgRodataWords.drop (tbl2x4WordOff isHi idx)).take 8

/-- 8-word Montgomery Y-coordinate of `tbl_2x4` entry `(isHi, idx)`. -/
noncomputable def tbl2x4YWords (isHi : Bool) (idx : Fin 8) : List (BitVec 32) :=
  (xyzzKgRodataWords.drop (tbl2x4WordOff isHi idx + 8)).take 8

theorem tbl2x4XWords_length (isHi : Bool) (idx : Fin 8) :
    (tbl2x4XWords isHi idx).length = 8 := by
  have hi := idx.isLt
  have hle : tbl2x4WordOff isHi idx + 8 ≤ 264 := by
    unfold tbl2x4WordOff; cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  simp only [tbl2x4XWords, List.length_take, List.length_drop, xyzzKgRodataWords_length]
  omega

theorem tbl2x4YWords_length (isHi : Bool) (idx : Fin 8) :
    (tbl2x4YWords isHi idx).length = 8 := by
  have hi := idx.isLt
  have hle : tbl2x4WordOff isHi idx + 8 + 8 ≤ 264 := by
    unfold tbl2x4WordOff; cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  simp only [tbl2x4YWords, List.length_take, List.length_drop, xyzzKgRodataWords_length]
  omega

private instance : NeZero p256 := ⟨by decide⟩
private abbrev Fp' := Fin p256
private noncomputable def toFpT (x : Nat) : Fp' := ⟨x % p256, Nat.mod_lt x p256_pos⟩

private theorem toFpT_eq_iff {a b : Nat} : toFpT a = toFpT b ↔ a % p256 = b % p256 := by
  simp [toFpT, Fin.ext_iff]

private theorem toFpT_mul (a b : Nat) : toFpT (fpMul a b) = toFpT a * toFpT b := by
  apply Fin.ext; simp [toFpT, fpMul, Fin.val_mul, Nat.mul_mod]

private theorem toFpT_sqr (a : Nat) : toFpT (fpSqr a) = toFpT a * toFpT a := toFpT_mul a a

private theorem toFpT_opp (a : Nat) : toFpT (fpOpp a) = -toFpT a := by
  apply Fin.ext; unfold toFpT fpOpp
  have hmod : a % p256 < p256 := Nat.mod_lt _ p256_pos
  simp only [Nat.mod_mod, Fin.val_neg]
  by_cases h0 : a % p256 = 0
  · simp [h0]
  · have hnz : (⟨a % p256, hmod⟩ : Fp') ≠ 0 := fun h => h0 (congrArg Fin.val h)
    simp only [hnz, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

private theorem toFpT_fpInv_mul {a : Nat} (ha : a % p256 ≠ 0) :
    toFpT (fpInv a) * toFpT a = 1 := by
  have hnd : ¬ p256 ∣ a := fun hd => ha (Nat.mod_eq_zero_of_dvd hd)
  have hflt := Boot0.fermat_little p256_isPrime hnd
  apply Fin.ext
  simp only [toFpT, fpInv, Fin.val_mul]
  rw [Nat.mod_mod]
  calc (a ^ (p256 - 2) % p256 * (a % p256)) % p256
      = (a ^ (p256 - 2) * a) % p256 := (Nat.mul_mod ..).symm
    _ = a ^ (p256 - 1) % p256 := by rw [← Nat.pow_succ, show (p256 - 2).succ = p256 - 1 by decide]
    _ = 1 := hflt
    _ = (1 : Fp').val := by decide

/-- Iterate `jacDouble` `n` times. -/
private noncomputable def jacDoubleN : Nat → JacPt → JacPt
  | 0, P => P
  | n + 1, P => jacDoubleN n (jacDouble P)

private noncomputable def jacNeg (P : JacPt) : JacPt :=
  ⟨P.X, fpOpp P.Y, P.Z⟩

private theorem fpOpp_lt (a : Nat) : fpOpp a < p256 :=
  Nat.mod_lt _ p256_pos

private theorem jacNeg_onCurve {P : JacPt} (hP : P.onCurve) : (jacNeg P).onCurve := by
  rcases hP with ⟨⟨hX, _, hZ⟩, hC⟩
  refine ⟨⟨hX, fpOpp_lt P.Y, hZ⟩, ?_⟩
  rcases hC with h0 | hEq
  · exact Or.inl h0
  · right
    dsimp only [jacNeg]
    have hneg : fpSqr (fpOpp P.Y) = fpSqr P.Y := by
      have hm := toFpT_eq_iff.mp (by rw [toFpT_sqr, toFpT_opp, toFpT_sqr]; grobner :
        toFpT (fpSqr (fpOpp P.Y)) = toFpT (fpSqr P.Y))
      rwa [Nat.mod_eq_of_lt (fpSqr_lt _), Nat.mod_eq_of_lt (fpSqr_lt _)] at hm
    rwa [hneg]

private theorem jacToAff_jacNeg {P : JacPt} (_hP : P.onCurve) :
    jacToAff (jacNeg P) = p256AffNeg (jacToAff P) := by
  unfold jacToAff jacNeg
  by_cases hZ : P.Z % p256 = 0
  · simp [hZ, p256AffNeg]
  · simp only [hZ, ↓reduceIte, p256AffNeg, jacToAffPair_eq_fpInv]
    have hxlt : fpMul P.X (fpSqr (fpInv P.Z)) < p256 := fpMul_lt _ _
    have hylt' : fpMul (fpOpp P.Y) (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z)) < p256 := fpMul_lt _ _
    have hyeq : fpMul (fpOpp P.Y) (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z)) =
        fpOpp (fpMul P.Y (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z))) := by
      have hm := toFpT_eq_iff.mp (by
        simp only [toFpT_mul, toFpT_opp]; grobner :
        toFpT (fpMul (fpOpp P.Y) (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z))) =
          toFpT (fpOpp (fpMul P.Y (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z)))))
      rwa [Nat.mod_eq_of_lt hylt', Nat.mod_eq_of_lt (fpOpp_lt _)] at hm
    rw [Nat.mod_eq_of_lt hxlt, hyeq]

private theorem jacDoubleN_onCurve (n : Nat) {P : JacPt} (hP : P.onCurve) :
    (jacDoubleN n P).onCurve := by
  induction n generalizing P with
  | zero => exact hP
  | succ k ih => exact ih (jacDouble_onCurve hP)

private theorem jacToAff_jacDoubleN (n : Nat) {P : JacPt} (hP : P.onCurve) :
    jacToAff (jacDoubleN n P) = p256AffNMul (2 ^ n) (jacToAff P) := by
  induction n generalizing P with
  | zero =>
    simp [jacDoubleN, p256AffNMul, p256AffAdd_inf_left]
  | succ k ih =>
    have hD := jacDouble_onCurve hP
    have h2P : p256AffAdd (jacToAff P) (jacToAff P) = p256AffNMul 2 (jacToAff P) := by
      simp [p256AffNMul, p256AffAdd_inf_left]
    rw [jacDoubleN, ih hD, jacToAff_double hP, h2P]
    have h1 := p256AffZMul_mul (jacToAff_onCurve hP) ((2 ^ k : Nat) : Int) (2 : Int)
    have hpos1 : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
    have hpos2 : (0 : Int) ≤ (2 : Int) := by decide
    have hpos12 : (0 : Int) ≤ ((2 ^ k : Nat) : Int) * 2 := Int.mul_nonneg hpos1 hpos2
    simp only [p256AffZMul, hpos1, hpos2, hpos12, ↓reduceIte] at h1
    have hcast : (((2 ^ k : Nat) : Int) * 2).toNat = 2 ^ (k + 1) := by
      have hmul : ((2 ^ k : Nat) : Int) * 2 = ((2 ^ k * 2 : Nat) : Int) := by
        rw [Int.natCast_mul]; rfl
      rw [hmul, Int.toNat_natCast, Nat.pow_succ]
    rw [Int.toNat_natCast, hcast] at h1
    exact h1.symm

/-- Inversion-free Jacobian projection equality: if `Z % p ≠ 0`, `X ≡ x·Z²`, `Y ≡ y·Z³ (mod p)`,
and `x, y < p`, then `jacToAff P = .pt x y`! -/
private theorem jacToAff_of_proj {P : JacPt} {x y : Nat}
    (hZ : P.Z % p256 ≠ 0) (hx : x < p256) (hy : y < p256)
    (hX : P.X % p256 = (x * (P.Z * P.Z % p256)) % p256)
    (hY : P.Y % p256 = (y * (P.Z * (P.Z * P.Z % p256) % p256)) % p256) :
    jacToAff P = .pt x y := by
  have hinv := toFpT_fpInv_mul hZ
  have hXfp : toFpT P.X = toFpT x * (toFpT P.Z * toFpT P.Z) := by
    have h1 : toFpT P.X = toFpT (fpMul x (fpSqr P.Z)) :=
      toFpT_eq_iff.mpr (by rw [Nat.mod_eq_of_lt (fpMul_lt _ _)]; exact hX)
    rw [h1, toFpT_mul, toFpT_sqr]
  have hYfp : toFpT P.Y = toFpT y * (toFpT P.Z * (toFpT P.Z * toFpT P.Z)) := by
    have h1 : toFpT P.Y = toFpT (fpMul y (fpMul P.Z (fpSqr P.Z))) :=
      toFpT_eq_iff.mpr (by rw [Nat.mod_eq_of_lt (fpMul_lt _ _)]; exact hY)
    rw [h1, toFpT_mul, toFpT_mul, toFpT_sqr]
  have hpx : fpMul P.X (fpSqr (fpInv P.Z)) = x := by
    have hm := toFpT_eq_iff.mp (by rw [toFpT_mul, toFpT_sqr, hXfp]; grobner :
      toFpT (fpMul P.X (fpSqr (fpInv P.Z))) = toFpT x)
    rwa [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt hx] at hm
  have hpy : fpMul P.Y (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z)) = y := by
    have hm := toFpT_eq_iff.mp (by rw [toFpT_mul, toFpT_mul, toFpT_sqr, hYfp]; grobner :
      toFpT (fpMul P.Y (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z))) = toFpT y)
    rwa [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt hy] at hm
  unfold jacToAff
  simp only [hZ, ↓reduceIte, jacToAffPair_eq_fpInv, hpx, hpy]

/-- Concrete `Z = 1` affine checkpoints for `[2^(32*k)] G` (`k = 0..7`) so each 32-doubling step
is certified independently with zero kernel call-by-name re-evaluation. -/
private noncomputable def pow32G : Fin 8 → JacPt
  | ⟨0, _⟩ => ⟨Gx, Gy, 1⟩
  | ⟨1, _⟩ => ⟨0x7fe36b40af22af8921656b32262c71da1ab919365c65dfb63a5a9e22185a5943,
               0xe697d45825b636249f09f40407dca6f174b3d5867b8af212d50d152c699ca101, 1⟩
  | ⟨2, _⟩ => ⟨0x0fa822bc2811aaa58492592e326e25de29493baaad651f7e90e75cb48e14db63,
               0xbff44ae8f5dba80d6f4ad4bcb3df188b34b1a65050fe82f5e41124545f462ee7, 1⟩
  | ⟨3, _⟩ => ⟨0x4a5b506612a677a657880b3a18a2e902e9a521b074ca0141a84aa9397512218e,
               0xeb13461ceac089f1c42604fbe1627d40626db15419e26d9d0beada7a4c4f3840, 1⟩
  | ⟨4, _⟩ => ⟨0x447d739beedb5e67fb982fd588c6766efc35ff7dc297eac357c84fc9d789bd85,
               0x2d4825ab834131eee12e9d953a4aaff73d349b95a7fae5000c7e33c972e25b32, 1⟩
  | ⟨5, _⟩ => ⟨0x8a535f566ec73617f5622df4373713269e4c35874afdf43aaee9c75df7f82f2a,
               0x0455c08468b08bd737e02819085a92bfcde533864c8c7669c5f9a0ac223094b7, 1⟩
  | ⟨6, _⟩ => ⟨0xa6d39677a78492762736ff8344315fc596439591a3c6b94a6cf20ffb313728be,
               0x674f84749b0b881666b8babd2d27ecdf824a920c2284059bf2bab833c357f5f4, 1⟩
  | ⟨7, _⟩ => ⟨0x68f6b8542783dfeeeb5b06e70ce08ffefd75f3fa01876bd86a703f10e895df07,
               0xcbe1feba92e40ce6fbc8044dfda45028cf5293d2f310bf7f90c76f8a78712655, 1⟩

private noncomputable def checkJacProj (P Q : JacPt) : Bool :=
  let z2 := (P.Z * P.Z) % p256
  let z3 := (P.Z * z2) % p256
  decide (P.Z % p256 ≠ 0) && decide (Q.X < p256) && decide (Q.Y < p256) &&
  decide (Q.Z = 1) &&
  decide (P.X % p256 = (Q.X * z2) % p256) &&
  decide (P.Y % p256 = (Q.Y * z3) % p256)

private theorem pow32G_onCurve_all :
    (List.finRange 8).all (fun k =>
      let P := pow32G k
      let Z2 := fpSqr P.Z
      let Z4 := fpSqr Z2
      let Z6 := fpMul Z4 Z2
      decide (P.X < p256 ∧ P.Y < p256 ∧ P.Z = 1 ∧
        fpSqr P.Y = fpAdd (fpAdd (fpMul (fpSqr P.X) P.X) (fpMul a256 (fpMul P.X Z4)))
          (fpMul b256 Z6))) = true := by
  decide +kernel

private theorem pow32G_step_all :
    ([0, 1, 2, 3, 4, 5, 6].all fun k =>
      if h : k + 1 < 8 then
        checkJacProj (jacDoubleN 32 (pow32G ⟨k, by omega⟩)) (pow32G ⟨k + 1, h⟩)
      else false) = true := by
  decide +kernel

private theorem pow32G_onCurve (k : Fin 8) : (pow32G k).onCurve := by
  have h := of_decide_eq_true (List.all_eq_true.mp pow32G_onCurve_all k (List.mem_finRange k))
  rcases h with ⟨hX, hY, hZ, hEq⟩
  exact ⟨⟨hX, hY, hZ ▸ (by decide : 1 < p256)⟩, Or.inr hEq⟩

private theorem jacToAff_pow32G (k : Fin 8) :
    jacToAff (pow32G k) = p256AffZMul (2 ^ (32 * k.val) : Int) G_aff := by
  have hZ1 : ∀ i : Fin 8, jacToAff (pow32G i) = .pt (pow32G i).X (pow32G i).Y := fun i => by
    have h := of_decide_eq_true (List.all_eq_true.mp pow32G_onCurve_all i (List.mem_finRange i))
    exact jacToAff_of_proj (by rw [h.2.2.1]; decide) h.1 h.2.1
      (by rw [h.2.2.1]; simp [Nat.mod_eq_of_lt h.1])
      (by rw [h.2.2.1]; simp [Nat.mod_eq_of_lt h.2.1])
  have hStep : ∀ (m : Nat) (hm : m + 1 < 8),
      jacToAff (jacDoubleN 32 (pow32G ⟨m, by omega⟩)) = jacToAff (pow32G ⟨m + 1, hm⟩) :=
    fun m hm => by
      have hmem : m ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat) := by
        have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hchk := List.all_eq_true.mp pow32G_step_all m hmem
      simp only [hm, ↓reduceDIte, checkJacProj, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rw [hZ1 ⟨m + 1, hm⟩]
      exact jacToAff_of_proj hchk.1.1.1.1.1 hchk.1.1.1.1.2 hchk.1.1.1.2 hchk.1.2 hchk.2
  rcases k with ⟨v, hv⟩
  induction v with
  | zero =>
    simp [pow32G, jacToAff_G_jac, p256AffZMul, p256AffNMul, p256AffAdd_inf_left]
  | succ m ih =>
    rw [← hStep m hv, jacToAff_jacDoubleN 32 (pow32G_onCurve ⟨m, by omega⟩), ih (by omega)]
    dsimp only
    have hmul := p256AffZMul_mul G_onCurve (2 ^ 32 : Int) (2 ^ (32 * m) : Int)
    have hpos : (0 : Int) ≤ (2 ^ 32 : Int) := by decide
    have hpow : (2 ^ 32 : Int) * (2 ^ (32 * m) : Int) = (2 ^ (32 * (m + 1)) : Int) := by
      rw [show 32 * (m + 1) = 32 + 32 * m by omega, Int.pow_add]
    rw [hpow] at hmul
    rw [hmul]
    unfold p256AffZMul
    simp only [hpos, ↓reduceIte]
    have h2 : ((2 ^ 32 : Int)).toNat = 2 ^ 32 := by decide
    rw [h2]

/-- Expected Jacobian point for `tbl_2x4` entry `(isHi, idx)` built directly from `pow32G`. -/
private noncomputable def tbl2x4ExpectedJac (isHi : Bool) (idx : Fin 8) : JacPt :=
  let o := if isHi then 1 else 0
  let p3 := pow32G ⟨6 + o, by cases isHi <;> decide⟩
  let g2 := pow32G ⟨4 + o, by cases isHi <;> decide⟩
  let g1 := pow32G ⟨2 + o, by cases isHi <;> decide⟩
  let g0 := pow32G ⟨0 + o, by cases isHi <;> decide⟩
  let p2 := if (idx.val >>> 2) % 2 == 1 then g2 else jacNeg g2
  let p1 := if (idx.val >>> 1) % 2 == 1 then g1 else jacNeg g1
  let p0 := if (idx.val >>> 0) % 2 == 1 then g0 else jacNeg g0
  jacAdd (jacAdd (jacAdd p3 p2) p1) p0

private theorem tbl2x4ExpectedJac_spec (isHi : Bool) (idx : Fin 8) :
    jacToAff (tbl2x4ExpectedJac isHi idx) = p256AffZMul (tbl2x4ScalarNat isHi idx : Int) G_aff := by
  have htermOC (k : Fin 8) (b : Bool) :
      (if b then pow32G k else jacNeg (pow32G k)).onCurve := by
    cases b
    · exact jacNeg_onCurve (pow32G_onCurve k)
    · exact pow32G_onCurve k
  have hterm (k : Fin 8) (b : Bool) :
      jacToAff (if b then pow32G k else jacNeg (pow32G k)) =
      p256AffZMul ((if b then (1 : Int) else -1) * (2 ^ (32 * k.val) : Int)) G_aff := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_one_mul]
      rw [jacToAff_jacNeg (pow32G_onCurve k), jacToAff_pow32G k]
      exact (p256AffZMul_neg G_onCurve _).symm
    · simp only [↓reduceIte, Int.one_mul]
      exact jacToAff_pow32G k
  unfold tbl2x4ExpectedJac
  have h3 := pow32G_onCurve ⟨6 + if isHi then 1 else 0, by cases isHi <;> decide⟩
  have h2 :=
    htermOC ⟨4 + if isHi then 1 else 0, by cases isHi <;> decide⟩ ((idx.val >>> 2) % 2 == 1)
  have h1 :=
    htermOC ⟨2 + if isHi then 1 else 0, by cases isHi <;> decide⟩ ((idx.val >>> 1) % 2 == 1)
  have h0 :=
    htermOC ⟨0 + if isHi then 1 else 0, by cases isHi <;> decide⟩ ((idx.val >>> 0) % 2 == 1)
  have h32 := jacAdd_onCurve h3 h2
  have h321 := jacAdd_onCurve h32 h1
  rw [jacToAff_add h321 h0, jacToAff_add h32 h1, jacToAff_add h3 h2,
    jacToAff_pow32G, hterm, hterm, hterm,
    ← p256AffZMul_add G_onCurve, ← p256AffZMul_add G_onCurve, ← p256AffZMul_add G_onCurve]
  congr 1
  have hchk : ([false, true].all fun hi => (List.finRange 8).all fun i =>
      decide ((2 ^ (32 * (6 + if hi then 1 else 0)) : Int) +
        (if ((i.val >>> 2) % 2 == 1) = true then 1 else -1) *
          (2 ^ (32 * (4 + if hi then 1 else 0)) : Int) +
        (if ((i.val >>> 1) % 2 == 1) = true then 1 else -1) *
          (2 ^ (32 * (2 + if hi then 1 else 0)) : Int) +
        (if ((i.val >>> 0) % 2 == 1) = true then 1 else -1) *
          (2 ^ (32 * (0 + if hi then 1 else 0)) : Int) =
      (tbl2x4ScalarNat hi i : Int))) = true := by decide +kernel
  have h1' := List.all_eq_true.mp hchk isHi (by cases isHi <;> simp)
  exact of_decide_eq_true (List.all_eq_true.mp h1' idx (List.mem_finRange idx))

/-- Inversion-free kernel checker for one `tbl_2x4` entry `(isHi, idx)`. -/
private noncomputable def checkTbl2x4Entry (isHi : Bool) (idx : Fin 8) : Bool :=
  let xM := evalWords32 (tbl2x4XWords isHi idx)
  let yM := evalWords32 (tbl2x4YWords isHi idx)
  let x := fromMont xM
  let y := fromMont yM
  let P := tbl2x4ExpectedJac isHi idx
  let z2 := (P.Z * P.Z) % p256
  let z3 := (P.Z * z2) % p256
  decide (xM < p256) && decide (0 < yM) && decide (yM < p256) &&
  decide (P.Z % p256 ≠ 0) &&
  decide (P.X % p256 = (x * z2) % p256) &&
  decide (P.Y % p256 = (y * z3) % p256)

private theorem checkTbl2x4_all :
    ([false, true].all fun isHi =>
      (List.finRange 8).all fun idx => checkTbl2x4Entry isHi idx) = true := by
  decide +kernel

/-- **Certified `tbl_2x4` Table Specification (`tbl2x4_entry_spec`):**
Every entry `(isHi, idx)` of `tbl_2x4_lo` (`0x0afc..0x0cfc`) and `tbl_2x4_hi`
(`0x0cfc..0x0efc`) in `p256_1core_xyzz_kg.rodata` holds canonical `< p256` Montgomery
coordinates `(xM, yM)` with `0 < yM` representing the exact affine NIST P-256 point
`[tbl2x4ScalarNat isHi idx] G`. -/
theorem tbl2x4_entry_spec (isHi : Bool) (idx : Fin 8) :
    let xM := evalWords32 (tbl2x4XWords isHi idx)
    let yM := evalWords32 (tbl2x4YWords isHi idx)
    xM < p256 ∧ 0 < yM ∧ yM < p256 ∧
    ∃ x y, x < p256 ∧ y < p256 ∧
      xM = toMont x ∧ yM = toMont y ∧
      p256AffZMul (tbl2x4ScalarNat isHi idx : Int) G_aff = .pt x y := by
  have h1 := List.all_eq_true.mp checkTbl2x4_all isHi (by cases isHi <;> simp)
  have h2 := List.all_eq_true.mp h1 idx (List.mem_finRange idx)
  unfold checkTbl2x4Entry at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ⟨⟨⟨⟨⟨hxM, hyMpos⟩, hyM⟩, hZ⟩, hX⟩, hY⟩
  let xM := evalWords32 (tbl2x4XWords isHi idx)
  let yM := evalWords32 (tbl2x4YWords isHi idx)
  have hxlt : fromMont xM < p256 := Nat.mod_lt _ p256_pos
  have hylt : fromMont yM < p256 := Nat.mod_lt _ p256_pos
  have hToX : xM = toMont (fromMont xM) := by
    rw [toMont_fromMont, Nat.mod_eq_of_lt hxM]
  have hToY : yM = toMont (fromMont yM) := by
    rw [toMont_fromMont, Nat.mod_eq_of_lt hyM]
  have hAff := jacToAff_of_proj (P := tbl2x4ExpectedJac isHi idx) hZ hxlt hylt hX hY
  rw [tbl2x4ExpectedJac_spec] at hAff
  exact ⟨hxM, hyMpos, hyM, fromMont xM, fromMont yM, hxlt, hylt, hToX, hToY, hAff⟩

/-! ## 3. Signed Comb Lookup Bridge (`combTooth4` ↔ `tbl2x4_entry_spec`) -/

/-- Exact 4-bit column value `(b3, b2, b1, b0)` extracted by `get_col` from `B` at bit `j`. -/
noncomputable def combColBits (B : Nat) (isHi : Bool) (j : Nat) : Nat :=
  let o := if isHi then 32 else 0
  let b3 := (B >>> (192 + o + j)) % 2
  let b2 := (B >>> (128 + o + j)) % 2
  let b1 := (B >>> (64 + o + j)) % 2
  let b0 := (B >>> (o + j)) % 2
  8 * b3 + 4 * b2 + 2 * b1 + b0

/-- Table index `idx ∈ Fin 8` and sign flag `neg ∈ Bool` produced by `get_col`. -/
noncomputable def combColIdx (bits : Nat) : Fin 8 :=
  let b3 := (bits >>> 3) % 2
  let mask := if b3 == 0 then 7 else 0
  ⟨(bits ^^^ mask) % 8, Nat.mod_lt _ (by decide)⟩

noncomputable def combColNeg (bits : Nat) : Bool :=
  (bits >>> 3) % 2 == 0

private theorem combCol_scalar_bits_all :
    ([false, true].all fun isHi =>
      (List.finRange 16).all fun m =>
        let b3 := (m.val >>> 3) % 2
        let b2 := (m.val >>> 2) % 2
        let b1 := (m.val >>> 1) % 2
        let b0 := m.val % 2
        let bits := 8 * b3 + 4 * b2 + 2 * b1 + b0
        let s : Int := tbl2x4ScalarNat isHi (combColIdx bits)
        let o : Nat := if isHi then 32 else 0
        decide ((if combColNeg bits then -s else s) =
          (if b0 = 1 then (1 : Int) else -1) * (2 ^ o : Int) +
          (if b1 = 1 then (1 : Int) else -1) * (2 ^ (64 + o) : Int) +
          (if b2 = 1 then (1 : Int) else -1) * (2 ^ (128 + o) : Int) +
          (if b3 = 1 then (1 : Int) else -1) * (2 ^ (192 + o) : Int))) = true := by
  decide +kernel

/-- Exact signed scalar arithmetic: `(-1)^neg · tbl2x4ScalarNat isHi idx` equals
`combSliceLo B 0 32 j` (when `isHi = false`) or `combSliceHi B 0 32 j` (when `isHi = true`). -/
theorem combCol_scalar_eq (B : Nat) (isHi : Bool) (j : Nat) :
    let bits := combColBits B isHi j
    let s : Int := tbl2x4ScalarNat isHi (combColIdx bits)
    (if combColNeg bits then -s else s) =
      if isHi then combSliceHi B 0 32 j else combSliceLo B 0 32 j := by
  let o := if isHi then 32 else 0
  let b3 := (B >>> (192 + o + j)) % 2
  let b2 := (B >>> (128 + o + j)) % 2
  let b1 := (B >>> (64 + o + j)) % 2
  let b0 := (B >>> (o + j)) % 2
  have hmLt : 8 * b3 + 4 * b2 + 2 * b1 + b0 < 16 := by omega
  let m : Fin 16 := ⟨8 * b3 + 4 * b2 + 2 * b1 + b0, hmLt⟩
  have h1 := List.all_eq_true.mp combCol_scalar_bits_all isHi (by cases isHi <;> simp)
  have h2 := of_decide_eq_true (List.all_eq_true.mp h1 m (List.mem_finRange m))
  have hb3 : (m.val >>> 3) % 2 = b3 := by dsimp only [m]; omega
  have hb2 : (m.val >>> 2) % 2 = b2 := by dsimp only [m]; omega
  have hb1 : (m.val >>> 1) % 2 = b1 := by dsimp only [m]; omega
  have hb0 : m.val % 2 = b0 := by dsimp only [m]; omega
  simp only [hb3, hb2, hb1, hb0] at h2
  dsimp only [combColBits]
  rw [h2]
  have hsb (k : Nat) : (if (B >>> k) % 2 = 1 then (1 : Int) else -1) = signedBit B k := by
    unfold signedBit natBit
    rw [Nat.shiftRight_eq_div_pow]
    have : (B / 2 ^ k) % 2 = 0 ∨ (B / 2 ^ k) % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  cases isHi
  · simp only [o, Bool.false_eq_true, ↓reduceIte, combSliceLo, combTooth4, b3, b2, b1, b0, hsb,
      show 0 + j = j by omega,
      show 2 * 32 = 64 by decide, show 2 * 64 = 128 by decide, show 3 * 64 = 192 by decide,
      show (2 ^ 0 : Int) = 1 by decide,
      show (64 + 0 : Nat) = 64 by decide, show (128 + 0 : Nat) = 128 by decide,
      show (192 + 0 : Nat) = 192 by decide,
      show j + 64 = 64 + j by omega, show j + 128 = 128 + j by omega,
      show j + 192 = 192 + j by omega]
    grobner
  · simp only [o, ↓reduceIte, combSliceHi, combTooth4, b3, b2, b1, b0, hsb,
      show 2 * 32 = 64 by decide, show 2 * 64 = 128 by decide, show 3 * 64 = 192 by decide,
      show (0 + 32 : Nat) = 32 by decide,
      show (64 + 32 : Nat) = 96 by decide, show (128 + 32 : Nat) = 160 by decide,
      show (192 + 32 : Nat) = 224 by decide,
      show 32 + j + 64 = 96 + j by omega, show 32 + j + 128 = 160 + j by omega,
      show 32 + j + 192 = 224 + j by omega]
    have hpow1 : (2 ^ 64 : Int) * (2 ^ 32 : Int) = (2 ^ 96 : Int) := by decide +kernel
    have hpow2 : (2 ^ 128 : Int) * (2 ^ 32 : Int) = (2 ^ 160 : Int) := by decide +kernel
    have hpow3 : (2 ^ 192 : Int) * (2 ^ 32 : Int) = (2 ^ 224 : Int) := by decide +kernel
    grobner

/-- Signed comb lookup point theorem: reading `(xM, feCnegP yM neg)` from `tbl_2x4` at
`(isHi, combColIdx bits)` yields canonical Montgomery coordinates of the exact signed tooth point
`p256AffZMul (if isHi then combSliceHi B 0 32 j else combSliceLo B 0 32 j) G_aff`! -/
theorem tbl2x4_lookup_spec (B : Nat) (isHi : Bool) (j : Nat) :
    let bits := combColBits B isHi j
    let idx := combColIdx bits
    let neg := combColNeg bits
    let xM := evalWords32 (tbl2x4XWords isHi idx)
    let yM := feCnegP (evalWords32 (tbl2x4YWords isHi idx)) neg
    xM < p256 ∧ yM < p256 ∧
    ∃ x y, x < p256 ∧ y < p256 ∧
      xM = toMont x ∧ yM = toMont y ∧
      p256AffZMul (if isHi then combSliceHi B 0 32 j else combSliceLo B 0 32 j) G_aff = .pt x y :=
        by
  dsimp only
  let bits := combColBits B isHi j
  let idx := combColIdx bits
  let neg := combColNeg bits
  obtain ⟨hxMlt, hyMpos, hyMlt, x, y, hxlt, hylt, hxEq, hyEq, hPt⟩ := tbl2x4_entry_spec isHi idx
  have hsc := combCol_scalar_eq B isHi j
  dsimp only at hsc
  rw [← hsc]
  change evalWords32 (tbl2x4XWords isHi idx) < p256 ∧
    feCnegP (evalWords32 (tbl2x4YWords isHi idx)) neg < p256 ∧
    ∃ x y, x < p256 ∧ y < p256 ∧
      evalWords32 (tbl2x4XWords isHi idx) = toMont x ∧
      feCnegP (evalWords32 (tbl2x4YWords isHi idx)) neg = toMont y ∧
      p256AffZMul (if neg = true then -(tbl2x4ScalarNat isHi idx : Int)
        else (tbl2x4ScalarNat isHi idx : Int)) G_aff = .pt x y
  cases hneg : neg
  · simp only [feCnegP, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hxMlt, hyMlt, x, y, hxlt, hylt, hxEq, hyEq, hPt⟩
  · simp only [↓reduceIte]
    have hNegPt : p256AffZMul (-(tbl2x4ScalarNat isHi idx : Int)) G_aff =
        .pt x (fpOpp y) := by
      rw [p256AffZMul_neg G_onCurve, hPt]; simp [p256AffNeg, Nat.mod_eq_of_lt hxlt]
    have hy'lt : fpOpp y < p256 := fpOpp_lt y
    have hCneg := feCnegP_spec hyMlt true
    have hltP : feCnegP (evalWords32 (tbl2x4YWords isHi idx)) true < p256 := (hCneg.2.1 hyMpos).2
    have hmodZ := hCneg.2.2
    simp only [↓reduceIte] at hmodZ
    have hfpEq : toFpT (feCnegP (evalWords32 (tbl2x4YWords isHi idx)) true) =
        toFpT (toMont (fpOpp y)) := by
      have h1 : toFpT (feCnegP (evalWords32 (tbl2x4YWords isHi idx)) true) =
          -toFpT (evalWords32 (tbl2x4YWords isHi idx)) := by
        apply Fin.ext
        have hlt1 := hltP
        have hlt2 := hyMlt
        have hnegI : (-(evalWords32 (tbl2x4YWords isHi idx) : Int)) % (p256 : Int) =
            ((p256 - evalWords32 (tbl2x4YWords isHi idx) : Nat) : Int) := by
          have : (-(evalWords32 (tbl2x4YWords isHi idx) : Int) + (p256 : Int)) % (p256 : Int) =
              (-(evalWords32 (tbl2x4YWords isHi idx) : Int)) % (p256 : Int) :=
            Int.add_emod_right _ _
          rw [← this, Int.emod_eq_of_lt (by omega) (by omega)]; omega
        rw [hnegI, Int.emod_eq_of_lt (by omega) (by omega)] at hmodZ
        have hNat : feCnegP (evalWords32 (tbl2x4YWords isHi idx)) true =
            p256 - evalWords32 (tbl2x4YWords isHi idx) := by omega
        simp only [toFpT, Fin.val_neg, hNat, Nat.mod_eq_of_lt hlt2,
          Nat.mod_eq_of_lt (by omega : p256 - evalWords32 (tbl2x4YWords isHi idx) < p256)]
        have hne0 : (⟨evalWords32 (tbl2x4YWords isHi idx), hlt2⟩ : Fp') ≠ 0 := by
          intro h0; have := congrArg Fin.val h0; simp at this; omega
        simp [hne0]
      have h2 : toFpT (toMont (fpOpp y)) = -toFpT (toMont y) := by
        have hR : ∀ a : Nat, toFpT (toMont a) = toFpT a * toFpT p256R := fun a => by
          unfold toMont; exact toFpT_mul a p256R
        rw [hR, hR, toFpT_opp]; grobner
      rw [h1, hyEq, h2]
    have hyMEq : feCnegP (evalWords32 (tbl2x4YWords isHi idx)) true = toMont (fpOpp y) := by
      have hm := toFpT_eq_iff.mp hfpEq
      have htmLt : toMont (fpOpp y) < p256 := Nat.mod_lt _ p256_pos
      rwa [Nat.mod_eq_of_lt hltP, Nat.mod_eq_of_lt htmLt] at hm
    exact ⟨hxMlt, hltP, x, fpOpp y, hxlt, hy'lt, hxEq, hyMEq, hNegPt⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
