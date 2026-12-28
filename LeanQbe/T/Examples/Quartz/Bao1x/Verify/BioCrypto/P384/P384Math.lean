/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.P384Ecc.CurveMath

/-!
# Pure Mathematical Specification of 12×`u32` NIST P-384 Field, Scalar, & CIOS Montgomery Arithmetic
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384Math`)

Strictly `<= std3`, zero `sorry`, zero Kraken imports. Reuses `FiatCrypto.P384Ecc.CurveMath`
(`p384`, `n384`, `b384`, `Gx`, `Gy`, `R384`, `p384RInv`, `p384RMod`, `p384R2`, `fpAdd`, `fpSub`,
`fpMul`, `fpSqr`, `fpInv`, `toMont`, `fromMont`, `montMul`, `montSqr`) and proves exact soundness
for BaoWeb `p384_verify.rs`'s 12×`u32` limb arithmetic:
1. Scalar field `n384` Montgomery isomorphism (`n384RInv`, `scToMont`, `scFromMont`, `scMontMul`).
2. 12×`u32` little-endian limb encoding (`Fe12`, `fe12Val`, `fe12OfNat`) and all 14 constants.
3. Exact `is_zero`, `ge`, `add_raw`, `sub_raw`, `fe_from_be_bytes`, `reduce_mod_n`, `fe_add`,
   `fe_sub`, `fe_dbl`.
4. Generic 12×`u32` CIOS Montgomery multiplication (`ciosMontMul`) for ANY odd 384-bit modulus
   `m < 2^384`, instantiated for BOTH `m = p384` (`P0INV = 1`) and `m = n384`
   (`N0INV = 0xe88fdc45`).
5. Generic 384-bit binary Montgomery exponentiation (`montPowSpec`) instantiated for Fermat
   `fe_inv` (`p - 2`), Fermat `sc_inv` (`n - 2`), and `p ≡ 3 (mod 4)` square root `(p + 1) / 4`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Scalar-Field `n384` Montgomery Constants & Isomorphism -/

/-- `R384 mod n384` (`2^384 mod n384`, Montgomery representation of `1 mod n384`). -/
def n384RMod : Nat :=
  0x000000000000000000000000000000000000000000000000389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d

/-- `R384^2 mod n384` (converts standard form to Montgomery form mod `n384`). -/
def n384R2 : Nat :=
  0x0c84ee012b39bf213fb05b7a28266895d40d49174aab1cc5bc3e483afcb82947ff3d81e5df1aa4192d319b2419b409a9

/-- Multiplicative inverse `R384^-1 mod n384`. -/
def n384RInv : Nat :=
  0x355ca87de39dbb1fa150206ce4f194ac78d4ba5866d61787e29f9fb70a9da219d26d4aeba664edb0610ae855f2c0d911

/-- `-p384^-1 mod 2^32 = 1`. -/
abbrev P0INV : Nat := 0x00000001

/-- `-n384^-1 mod 2^32 = 0xe88fdc45`. -/
abbrev N0INV : Nat := 0xe88fdc45

/-- `(p384 + 1) / 4` for `p384 ≡ 3 (mod 4)` square roots. -/
def p384Plus1Div4 : Nat := (p384 + 1) / 4

theorem p384_pos : 0 < p384 := by decide
theorem n384_pos : 0 < n384 := by decide
theorem R384_pos : 0 < R384 := by decide
theorem p384_lt_R384 : p384 < R384 := by decide
theorem n384_lt_R384 : n384 < R384 := by decide
theorem R384_lt_two_n384 : R384 < 2 * n384 := by decide
theorem p384_lt_two_n384 : p384 < 2 * n384 := by decide
theorem p384_mod4 : p384 % 4 = 3 := by decide
theorem p384_p0inv : (p384 * P0INV + 1) % 2 ^ 32 = 0 := by decide
theorem n384_n0inv : (n384 * N0INV + 1) % 2 ^ 32 = 0 := by decide
theorem n384R_mod_eq : R384 % n384 = n384RMod := by decide
theorem n384R2_mod_eq : (R384 * R384) % n384 = n384R2 := by decide
theorem n384RMod_lt : n384RMod < n384 := by decide
theorem n384R2_lt : n384R2 < n384 := by decide
theorem p384_odd : p384 % 2 = 1 := by decide
theorem n384_odd : n384 % 2 = 1 := by decide
theorem n384R_mul_RInv : (R384 * n384RInv) % n384 = 1 := by decide

/-- Scalar Montgomery conversion `a * R384 mod n384`. -/
def scToMont (a : Nat) : Nat := (a * R384) % n384

/-- Scalar Montgomery reduction `a * R384^-1 mod n384`. -/
def scFromMont (a : Nat) : Nat := (a * n384RInv) % n384

/-- Scalar Montgomery multiplication `a * b * R384^-1 mod n384`. -/
def scMontMul (a b : Nat) : Nat := (a * b * n384RInv) % n384

/-- Scalar Fermat inversion `a^(n384 - 2) mod n384`. -/
def scInv (a : Nat) : Nat := (a ^ (n384 - 2)) % n384

theorem scFromMont_scToMont (a : Nat) : scFromMont (scToMont a) = a % n384 := by
  unfold scFromMont scToMont
  rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, n384R_mul_RInv, Nat.mul_one, Nat.mod_mod]

theorem scToMont_scFromMont (a : Nat) : scToMont (scFromMont a) = a % n384 := by
  unfold scFromMont scToMont
  rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm n384RInv R384, Nat.mul_mod,
    n384R_mul_RInv, Nat.mul_one, Nat.mod_mod]

theorem scMontMul_R2 (a : Nat) : scMontMul a n384R2 = scToMont a := by
  unfold scMontMul scToMont
  have h1 : (n384R2 * n384RInv) % n384 = R384 % n384 := by decide
  rw [Nat.mul_assoc, Nat.mul_mod, h1, ← Nat.mul_mod]

theorem scMontMul_one (a : Nat) : scMontMul a 1 = scFromMont a := by
  simp [scMontMul, scFromMont]

theorem scFromMont_scMontMul (a b : Nat) :
    scFromMont (scMontMul a b) = (scFromMont a * scFromMont b) % n384 := by
  unfold scFromMont scMontMul
  rw [Nat.mod_mul_mod]
  have hEq : a * b * n384RInv * n384RInv = (a * n384RInv) * (b * n384RInv) := by ac_rfl
  rw [hEq, Nat.mul_mod]

theorem scMontMul_normal_mont (a b : Nat) :
    scMontMul a (scToMont b) = (a * b) % n384 := by
  unfold scMontMul scToMont
  have h1 : (a * ((b * R384) % n384) * n384RInv) % n384 =
      (a * (b * R384) * n384RInv) % n384 := by
    rw [Nat.mul_assoc a, Nat.mul_mod a, Nat.mod_mul_mod (b * R384) n384RInv n384,
      ← Nat.mul_mod a, ← Nat.mul_assoc]
  rw [h1]
  have hEq : a * (b * R384) * n384RInv = (a * b) * (R384 * n384RInv) := by ac_rfl
  rw [hEq, Nat.mul_mod (a * b), n384R_mul_RInv, Nat.mul_one, Nat.mod_mod]

/-! ## 2. 12×`u32` Little-Endian Limbs (`Fe12`) & Exact Constants -/

/-- 384-bit unsigned integer stored as 12 little-endian `BitVec 32` limbs (`[u32; 12]`). -/
abbrev Fe12 := Fin 12 → BitVec 32

/-- Value of the first `k` limbs of `f : Nat → BitVec 32` in base `2^32`. -/
def limbsVal (f : Nat → BitVec 32) : Nat → Nat
  | 0 => 0
  | k + 1 => limbsVal f k + (f k).toNat * 2 ^ (32 * k)

/-- Integer value of a 12-limb `Fe12` in `[0, 2^384)`. -/
def fe12Val (a : Fe12) : Nat :=
  limbsVal (fun i => if h : i < 12 then a ⟨i, h⟩ else 0#32) 12

/-- Canonical 12-limb little-endian decomposition of `x : Nat` modulo `2^384`. -/
def fe12OfNat (x : Nat) : Fe12 :=
  fun i => BitVec.ofNat 32 (x / 2 ^ (32 * i.val))

theorem limbsVal_lt (f : Nat → BitVec 32) : ∀ k, limbsVal f k < 2 ^ (32 * k)
  | 0 => by simp [limbsVal]
  | k + 1 => by
    have ih := limbsVal_lt f k
    have hfk : (f k).toNat < 2 ^ 32 := (f k).isLt
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    simp only [limbsVal]
    rw [hpow]
    have h2 : ((f k).toNat + 1) * 2 ^ (32 * k) ≤ 2 ^ 32 * 2 ^ (32 * k) :=
      Nat.mul_le_mul_right _ hfk
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega

theorem fe12Val_lt (a : Fe12) : fe12Val a < R384 := by
  simpa [fe12Val, R384] using limbsVal_lt (fun i => if h : i < 12 then a ⟨i, h⟩ else 0#32) 12

theorem limbsVal_ofNat (x : Nat) : ∀ k,
    limbsVal (fun i => BitVec.ofNat 32 (x / 2 ^ (32 * i))) k = x % 2 ^ (32 * k)
  | 0 => by simp [limbsVal, Nat.mod_one]
  | k + 1 => by
    have ih := limbsVal_ofNat x k
    simp only [limbsVal, ih, BitVec.toNat_ofNat]
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ (32 * k) * 2 ^ 32 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow, Nat.mod_mul, Nat.mul_comm ((x / 2 ^ (32 * k)) % 2 ^ 32)]

theorem limbsVal_congr {f g : Nat → BitVec 32} {k : Nat}
    (h : ∀ i < k, f i = g i) : limbsVal f k = limbsVal g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [limbsVal, h k (Nat.lt_succ_self k), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem fe12Val_fe12OfNat (x : Nat) : fe12Val (fe12OfNat x) = x % R384 := by
  unfold fe12Val fe12OfNat R384
  rw [limbsVal_congr (g := fun i => BitVec.ofNat 32 (x / 2 ^ (32 * i))) (fun i hi => by simp [hi])]
  exact limbsVal_ofNat x 12

theorem fe12Val_fe12OfNat_of_lt {x : Nat} (hx : x < R384) : fe12Val (fe12OfNat x) = x := by
  rw [fe12Val_fe12OfNat, Nat.mod_eq_of_lt hx]

theorem limbsVal_div_pow (f : Nat → BitVec 32) :
    ∀ k i, i < k → (limbsVal f k / 2 ^ (32 * i)) % 2 ^ 32 = (f i).toNat
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    have hlt := limbsVal_lt f k
    have hpos : 0 < 2 ^ (32 * i) := Nat.two_pow_pos (32 * i)
    by_cases heq : i = k
    · subst heq
      simp only [limbsVal]
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add,
        Nat.mod_eq_of_lt (f i).isLt]
    · have hik : i < k := by omega
      have hpow : 2 ^ (32 * k) = 2 ^ (32 * (k - i)) * 2 ^ (32 * i) := by
        rw [← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hik)]
      have hpow2 : 2 ^ (32 * (k - i)) = 2 ^ (32 * (k - i - 1)) * 2 ^ 32 := by
        rw [← Nat.pow_add]
        congr 1
        omega
      simp only [limbsVal]
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ hpos, hpow2,
        ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      exact limbsVal_div_pow f k i hik

theorem fe12OfNat_fe12Val (a : Fe12) : fe12OfNat (fe12Val a) = a := by
  funext i
  unfold fe12OfNat fe12Val
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have h := limbsVal_div_pow (fun j => if h : j < 12 then a ⟨j, h⟩ else 0#32) 12 i.val i.isLt
  simpa [i.isLt] using h

theorem fe12Val_injective {a b : Fe12} (h : fe12Val a = fe12Val b) : a = b := by
  rw [← fe12OfNat_fe12Val a, ← fe12OfNat_fe12Val b, h]

/-- Construct a `Fe12` from a 12-element list of `BitVec 32` words. -/
def fe12OfList (xs : List (BitVec 32)) : Fe12 :=
  fun i => xs.getD i.val 0#32

def ZERO_FE : Fe12 := fe12OfNat 0
def ONE_FE : Fe12 := fe12OfNat 1
def P_FE : Fe12 := fe12OfNat p384
def N_FE : Fe12 := fe12OfNat n384
def R_MOD_P_FE : Fe12 := fe12OfNat p384RMod
def R2_MOD_P_FE : Fe12 := fe12OfNat p384R2
def R_MOD_N_FE : Fe12 := fe12OfNat n384RMod
def R2_MOD_N_FE : Fe12 := fe12OfNat n384R2
def B_MONT_FE : Fe12 := fe12OfNat (toMont b384)
def GX_MONT_FE : Fe12 := fe12OfNat (toMont Gx)
def GY_MONT_FE : Fe12 := fe12OfNat (toMont Gy)
def P_MINUS_2_FE : Fe12 := fe12OfNat (p384 - 2)
def P_PLUS_1_DIV_4_FE : Fe12 := fe12OfNat p384Plus1Div4
def N_MINUS_2_FE : Fe12 := fe12OfNat (n384 - 2)

theorem fe12Val_ZERO : fe12Val ZERO_FE = 0 := fe12Val_fe12OfNat_of_lt (by decide)
theorem fe12Val_ONE : fe12Val ONE_FE = 1 := fe12Val_fe12OfNat_of_lt (by decide)
theorem fe12Val_P : fe12Val P_FE = p384 := fe12Val_fe12OfNat_of_lt p384_lt_R384
theorem fe12Val_N : fe12Val N_FE = n384 := fe12Val_fe12OfNat_of_lt n384_lt_R384
theorem fe12Val_R_MOD_P : fe12Val R_MOD_P_FE = p384RMod :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_trans p384RMod_lt p384_lt_R384)
theorem fe12Val_R2_MOD_P : fe12Val R2_MOD_P_FE = p384R2 :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_trans p384R2_lt p384_lt_R384)
theorem fe12Val_R_MOD_N : fe12Val R_MOD_N_FE = n384RMod :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_trans n384RMod_lt n384_lt_R384)
theorem fe12Val_R2_MOD_N : fe12Val R2_MOD_N_FE = n384R2 :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_trans n384R2_lt n384_lt_R384)
theorem fe12Val_B_MONT : fe12Val B_MONT_FE = toMont b384 :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_trans (Nat.mod_lt _ p384_pos) p384_lt_R384)
theorem fe12Val_GX_MONT : fe12Val GX_MONT_FE = toMont Gx :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_trans (Nat.mod_lt _ p384_pos) p384_lt_R384)
theorem fe12Val_GY_MONT : fe12Val GY_MONT_FE = toMont Gy :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_trans (Nat.mod_lt _ p384_pos) p384_lt_R384)
theorem fe12Val_P_MINUS_2 : fe12Val P_MINUS_2_FE = p384 - 2 :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p384_lt_R384)
theorem fe12Val_P_PLUS_1_DIV_4 : fe12Val P_PLUS_1_DIV_4_FE = p384Plus1Div4 :=
  fe12Val_fe12OfNat_of_lt (by decide)
theorem fe12Val_N_MINUS_2 : fe12Val N_MINUS_2_FE = n384 - 2 :=
  fe12Val_fe12OfNat_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) n384_lt_R384)

/-! ## 3. 384-Bit Big-Endian Byte Parsing & Basic Limb Operations -/

/-- Big-endian value of a byte slice `bs : List UInt8`. -/
def beBytesVal (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

theorem beBytesVal_lt (bs : List UInt8) : beBytesVal bs < 256 ^ bs.length := by
  have hGo : ∀ (xs : List UInt8) (acc : Nat),
      xs.foldl (fun a b => a * 256 + b.toNat) acc < (acc + 1) * 256 ^ xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
      have h1 := ih (acc * 256 + b.toNat)
      have hb : b.toNat < 256 := b.toBitVec.isLt
      have hle : acc * 256 + b.toNat + 1 ≤ (acc + 1) * 256 := by omega
      have hmul := Nat.mul_le_mul_right (256 ^ bs.length) hle
      have hr : (acc + 1) * (256 ^ bs.length * 256) = (acc + 1) * 256 * 256 ^ bs.length := by
        ac_rfl
      omega
  simpa [beBytesVal] using hGo bs 0

/-- Exact `add_raw` specification: `(out, carry)` with `out + carry * R384 = a + b`. -/
def addRawSpec (a b : Nat) : Nat × Nat :=
  ((a + b) % R384, (a + b) / R384)

/-- Exact `sub_raw` specification: `(out, borrow)` with `out + b = a + borrow * R384`. -/
def subRawSpec (a b : Nat) : Nat × Nat :=
  if b ≤ a then (a - b, 0) else (R384 + a - b, 1)

theorem addRawSpec_eq {a b : Nat} (ha : a < R384) (hb : b < R384) :
    let (s, c) := addRawSpec a b
    s < R384 ∧ c ≤ 1 ∧ s + c * R384 = a + b := by
  dsimp only [addRawSpec]
  refine ⟨Nat.mod_lt _ R384_pos, ?_, ?_⟩
  · have hlt : (a + b) / R384 < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  · rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]

theorem subRawSpec_eq {a b : Nat} (ha : a < R384) (hb : b < R384) :
    let (d, bw) := subRawSpec a b
    d < R384 ∧ bw ≤ 1 ∧ d + b = a + bw * R384 := by
  unfold subRawSpec
  by_cases h : b ≤ a <;> simp only [h, ↓reduceIte] <;> omega

/-- Exact `fe_add` specification matching `p384_verify.rs`. -/
def feAddSpec (a b : Nat) : Nat :=
  let (s, c) := addRawSpec a b
  if c ≠ 0 ∨ p384 ≤ s then (subRawSpec s p384).1 else s

/-- Exact `fe_sub` specification matching `p384_verify.rs`. -/
def feSubSpec (a b : Nat) : Nat :=
  let (d, bw) := subRawSpec a b
  if bw ≠ 0 then (addRawSpec d p384).1 else d

/-- Exact `reduce_mod_n` specification matching `p384_verify.rs`. -/
def reduceModNSpec (x : Nat) : Nat :=
  if n384 ≤ x then (subRawSpec x n384).1 else x

theorem feAddSpec_eq_fpAdd {a b : Nat} (ha : a < p384) (hb : b < p384) :
    feAddSpec a b = fpAdd a b := by
  have haR : a < R384 := Nat.lt_trans ha p384_lt_R384
  have hbR : b < R384 := Nat.lt_trans hb p384_lt_R384
  have hAdd := addRawSpec_eq haR hbR
  unfold feAddSpec fpAdd
  dsimp only at hAdd ⊢
  rcases hAdd with ⟨hsR, hc1, hsum⟩
  have hpR := p384_lt_R384
  by_cases hge : p384 ≤ a + b
  · have hcond : (addRawSpec a b).2 ≠ 0 ∨ p384 ≤ (addRawSpec a b).1 := by
      by_cases hc : (addRawSpec a b).2 = 0
      · right; rw [hc, Nat.zero_mul, Nat.add_zero] at hsum; omega
      · exact Or.inl hc
    simp only [hcond, ↓reduceIte]
    have hmod : (a + b) % p384 = a + b - p384 := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    unfold subRawSpec
    by_cases hsp : p384 ≤ (addRawSpec a b).1
    · simp only [hsp, ↓reduceIte]
      have hc0 : (addRawSpec a b).2 = 0 := by
        cases hc : (addRawSpec a b).2 with
        | zero => rfl
        | succ k =>
          rw [hc] at hsum hc1
          have hk0 : k = 0 := by omega
          subst hk0; rw [Nat.one_mul] at hsum; omega
      rw [hc0, Nat.zero_mul, Nat.add_zero] at hsum
      omega
    · simp only [hsp, ↓reduceIte]
      have hcEq : (addRawSpec a b).2 = 1 := by
        rcases hcond with h1 | h2
        · omega
        · exact absurd h2 hsp
      rw [hcEq, Nat.one_mul] at hsum
      omega
  · have hc0 : (addRawSpec a b).2 = 0 := by
      cases hc : (addRawSpec a b).2 with
      | zero => rfl
      | succ k =>
        rw [hc] at hsum hc1
        have hk0 : k = 0 := by omega
        subst hk0; rw [Nat.one_mul] at hsum; omega
    have hsEq : (addRawSpec a b).1 = a + b := by
      rw [hc0, Nat.zero_mul, Nat.add_zero] at hsum; exact hsum
    have hnot : ¬((addRawSpec a b).2 ≠ 0 ∨ p384 ≤ (addRawSpec a b).1) := by omega
    simp only [hnot, ↓reduceIte]
    rw [hsEq, Nat.mod_eq_of_lt (by omega)]

theorem feSubSpec_eq_fpSub {a b : Nat} (ha : a < p384) (hb : b < p384) :
    feSubSpec a b = fpSub a b := by
  unfold feSubSpec fpSub subRawSpec addRawSpec
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hpR := p384_lt_R384
  by_cases hba : b ≤ a
  · simp only [hba, ↓reduceIte, ne_eq, not_true_eq_false]
    have h1 : a + (p384 - b) = (a - b) + p384 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hba, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
    have h1 : R384 + a - b + p384 = (a + (p384 - b)) + R384 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem reduceModNSpec_eq {x : Nat} (hx : x < R384) :
    reduceModNSpec x = x % n384 := by
  unfold reduceModNSpec subRawSpec
  by_cases hge : n384 ≤ x
  · simp only [hge, ↓reduceIte]
    have hlt2 : x < 2 * n384 := Nat.lt_trans hx R384_lt_two_n384
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  · simp only [hge, ↓reduceIte]
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-! ## 4. Generic 12×`u32` CIOS Montgomery Multiplication Soundness -/

/-- One outer iteration of CIOS Montgomery multiplication:
given accumulator `t`, multiplier limb `ai < 2^32`, multiplicand `b`, odd modulus `m`, and
`m0inv` with `(m * m0inv + 1) % 2^32 = 0`, computes `(t + ai * b + u * m) / 2^32` where
`u = ((t + ai * b) * m0inv) % 2^32`. -/
def ciosOuterStep (t ai b m m0inv : Nat) : Nat :=
  let s := t + ai * b
  let u := (s * m0inv) % 2 ^ 32
  (s + u * m) / 2 ^ 32

/-- 12-iteration CIOS outer loop over limbs `0..k-1` of `a`. -/
def ciosLoop (a b m m0inv : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let ai := (a / 2 ^ (32 * k)) % 2 ^ 32
    ciosOuterStep (ciosLoop a b m m0inv k) ai b m m0inv

/-- Complete 12-limb CIOS Montgomery multiplication with final conditional subtraction. -/
def ciosMontMul (a b m m0inv : Nat) : Nat :=
  let t := ciosLoop a b m m0inv 12
  if m ≤ t then t - m else t

theorem ciosOuterStep_exact {t ai b m m0inv : Nat}
    (hmInv : (m * m0inv + 1) % 2 ^ 32 = 0)
    (hai : ai < 2 ^ 32) (hb : b < m) (ht : t < 2 * m) :
    let s := t + ai * b
    let u := (s * m0inv) % 2 ^ 32
    let t' := ciosOuterStep t ai b m m0inv
    (s + u * m) % 2 ^ 32 = 0 ∧
    t' * 2 ^ 32 = s + u * m ∧
    t' < 2 * m := by
  dsimp only [ciosOuterStep]
  generalize hs : t + ai * b = s
  generalize hu : (s * m0inv) % 2 ^ 32 = u
  have hDiv : (s + u * m) % 2 ^ 32 = 0 := by
    have h1 : (s + u * m) % 2 ^ 32 = (s + (s * m0inv) * m) % 2 ^ 32 := by
      rw [← hu, Nat.add_mod, Nat.mul_mod (s * m0inv % 2 ^ 32), Nat.mod_mod,
        ← Nat.mul_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : s + s * m0inv * m = s * (m * m0inv + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      congr 1; ac_rfl
    rw [h2, Nat.mul_mod, hmInv, Nat.mul_zero, Nat.zero_mod]
  have hMul : ((s + u * m) / 2 ^ 32) * 2 ^ 32 = s + u * m := by
    have h := Nat.div_add_mod (s + u * m) (2 ^ 32)
    rw [hDiv, Nat.add_zero, Nat.mul_comm] at h
    exact h
  have hLt : (s + u * m) / 2 ^ 32 < 2 * m := by
    have huLt : u < 2 ^ 32 := by rw [← hu]; exact Nat.mod_lt _ (by decide)
    have h1 : ai * b ≤ (2 ^ 32 - 1) * m :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt hai) (Nat.le_of_lt hb)
    have h2 : u * m ≤ (2 ^ 32 - 1) * m :=
      Nat.mul_le_mul_right m (Nat.le_sub_one_of_lt huLt)
    have hSum : s + u * m < 2 * m * 2 ^ 32 := by
      have h3 : (2 ^ 32 - 1) * m + (2 ^ 32 - 1) * m + 2 * m = 2 * m * 2 ^ 32 := by omega
      omega
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ 32) (2 * m)]; exact hSum)
  exact ⟨hDiv, hMul, hLt⟩

theorem ciosLoop_inv {a b m m0inv : Nat}
    (hmInv : (m * m0inv + 1) % 2 ^ 32 = 0) (hb : b < m) (k : Nat) :
    ciosLoop a b m m0inv k < 2 * m ∧
      (ciosLoop a b m m0inv k * 2 ^ (32 * k)) % m = ((a % 2 ^ (32 * k)) * b) % m := by
  induction k with
  | zero =>
    have hmPos : 0 < m := by omega
    simp [ciosLoop, Nat.mod_one, hmPos]
  | succ k ih =>
    obtain ⟨ht, hmod⟩ := ih
    let ai := (a / 2 ^ (32 * k)) % 2 ^ 32
    have hai : ai < 2 ^ 32 := Nat.mod_lt _ (by decide)
    obtain ⟨_, hMul, hLt⟩ := ciosOuterStep_exact hmInv hai hb ht
    refine ⟨hLt, ?_⟩
    have hStep : ciosLoop a b m m0inv (k + 1) =
        ciosOuterStep (ciosLoop a b m m0inv k) ai b m m0inv := rfl
    rw [hStep]
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc, hMul]
    generalize htDef : ciosLoop a b m m0inv k = t at hmod ⊢
    generalize huDef : (t + ai * b) * m0inv % 2 ^ 32 = u
    have hDrop : ((t + ai * b + u * m) * 2 ^ (32 * k)) % m =
        ((t + ai * b) * 2 ^ (32 * k)) % m := by
      rw [Nat.add_mul,
        show u * m * 2 ^ (32 * k) = (u * 2 ^ (32 * k)) * m by
          rw [Nat.mul_assoc, Nat.mul_comm m (2 ^ (32 * k)), ← Nat.mul_assoc],
        Nat.add_mul_mod_self_right]
    rw [hDrop, Nat.add_mul, Nat.add_mod, hmod, ← Nat.add_mod]
    have hSplit : a % (2 ^ 32 * 2 ^ (32 * k)) = a % 2 ^ (32 * k) + ai * 2 ^ (32 * k) := by
      rw [Nat.mul_comm (2 ^ 32), Nat.mod_mul, Nat.mul_comm (2 ^ (32 * k))]
    have hRearr : ai * b * 2 ^ (32 * k) = ai * 2 ^ (32 * k) * b := by
      rw [Nat.mul_assoc, Nat.mul_comm b (2 ^ (32 * k)), ← Nat.mul_assoc]
    rw [hSplit, Nat.add_mul, hRearr]

/-- **Generic CIOS Montgomery Multiplication Soundness Theorem:**
For ANY odd 384-bit modulus `m < 2^384`, `m0inv` with `(m * m0inv + 1) % 2^32 = 0`, `mRInv` with
`(2^384 * mRInv) % m = 1`, and inputs `a < m`, `b < m`:
`ciosMontMul a b m m0inv = (a * b * mRInv) % m` (and strictly `< m`). -/
theorem ciosMontMul_eq {a b m m0inv mRInv : Nat}
    (hmLt : m < R384) (hmInv : (m * m0inv + 1) % 2 ^ 32 = 0)
    (hmRInv : (R384 * mRInv) % m = 1) (ha : a < m) (hb : b < m) :
    ciosMontMul a b m m0inv = (a * b * mRInv) % m := by
  obtain ⟨htLt, htMod⟩ := ciosLoop_inv (a := a) hmInv hb 12
  have haMod : a % 2 ^ (32 * 12) = a := Nat.mod_eq_of_lt (Nat.lt_trans ha hmLt)
  rw [haMod] at htMod
  have hMod : ciosLoop a b m m0inv 12 % m = (a * b * mRInv) % m := by
    calc ciosLoop a b m m0inv 12 % m
        = (ciosLoop a b m m0inv 12 * 1) % m := by simp
      _ = (ciosLoop a b m m0inv 12 * (R384 * mRInv)) % m := by
          rw [Nat.mul_one, Nat.mul_mod (ciosLoop a b m m0inv 12) (R384 * mRInv), hmRInv,
            Nat.mul_one, Nat.mod_mod]
      _ = ((ciosLoop a b m m0inv 12 * 2 ^ (32 * 12)) * mRInv) % m := by
          rw [show R384 = 2 ^ (32 * 12) by rfl, Nat.mul_assoc]
      _ = (((ciosLoop a b m m0inv 12 * 2 ^ (32 * 12)) % m) * mRInv) % m := by
          rw [Nat.mod_mul_mod]
      _ = (((a * b) % m) * mRInv) % m := by rw [htMod]
      _ = (a * b * mRInv) % m := by rw [Nat.mod_mul_mod]
  unfold ciosMontMul
  by_cases hge : m ≤ ciosLoop a b m m0inv 12
  · simp only [hge, ↓reduceIte]
    have hlt : ciosLoop a b m m0inv 12 - m < m := by omega
    rw [← hMod, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
  · simp only [hge, ↓reduceIte]
    rw [← hMod, Nat.mod_eq_of_lt (by omega)]

theorem ciosMontMul_p384 {a b : Nat} (ha : a < p384) (hb : b < p384) :
    ciosMontMul a b p384 P0INV = montMul a b :=
  ciosMontMul_eq p384_lt_R384 p384_p0inv p384R_mul_RInv ha hb

theorem ciosMontMul_n384 {a b : Nat} (ha : a < n384) (hb : b < n384) :
    ciosMontMul a b n384 N0INV = scMontMul a b :=
  ciosMontMul_eq n384_lt_R384 n384_n0inv n384R_mul_RInv ha hb

/-! ## 5. Generic 384-Bit Binary Montgomery Exponentiation (`mont_pow`) Soundness -/

/-- Exact binary square-and-multiply loop over the top `k` bits (MSB-first) of `exp` in Montgomery
domain modulo `m`: starts with `acc` and processes bit indices `k-1, k-2, ..., 0`. -/
def montPowLoop (mul : Nat → Nat → Nat) (base exp : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let sq := mul acc acc
    let acc' := if (exp / 2 ^ k) % 2 = 1 then mul sq base else sq
    montPowLoop mul base exp k acc'

/-- Full 384-bit Montgomery exponentiation matching `p384_verify.rs::mont_pow`. -/
def montPowSpec (mul : Nat → Nat → Nat) (base exp oneMont : Nat) : Nat :=
  montPowLoop mul base exp 384 oneMont

theorem montPowLoop_sound {m mRInv : Nat} (hmPos : 0 < m)
    (hmRInv : (R384 * mRInv) % m = 1)
    {mul : Nat → Nat → Nat}
    (hMul : ∀ x y, x < m → y < m → mul x y = (x * y * mRInv) % m)
    {base : Nat} (hBase : base < m) (exp : Nat) :
    ∀ k acc, acc < m →
      montPowLoop mul base exp k acc < m ∧
      (montPowLoop mul base exp k acc * mRInv) % m =
        (((acc * mRInv) % m) ^ (2 ^ k) * ((base * mRInv) % m) ^ (exp % 2 ^ k)) % m
  | 0, acc, hAcc => by
    simp [montPowLoop, hAcc, Nat.mod_one]
  | k + 1, acc, hAcc => by
    have hSqEq : mul acc acc = (acc * acc * mRInv) % m := hMul acc acc hAcc hAcc
    have hSqLt : mul acc acc < m := by rw [hSqEq]; exact Nat.mod_lt _ hmPos
    have hSqFrom : (mul acc acc * mRInv) % m = ((acc * mRInv) % m) ^ 2 % m := by
      rw [hSqEq, Nat.mod_mul_mod, Nat.pow_two,
        Nat.mul_mod (acc * mRInv % m) (acc * mRInv % m), Nat.mod_mod, ← Nat.mul_mod]
      congr 1; ac_rfl
    let bit := (exp / 2 ^ k) % 2
    have hBitLt : bit < 2 := Nat.mod_lt _ (by decide)
    let acc' := if bit = 1 then mul (mul acc acc) base else mul acc acc
    have hAcc'Lt : acc' < m := by
      dsimp only [acc']
      split
      · rw [hMul _ _ hSqLt hBase]; exact Nat.mod_lt _ hmPos
      · exact hSqLt
    have hAcc'From : (acc' * mRInv) % m =
        (((acc * mRInv) % m) ^ 2 * ((base * mRInv) % m) ^ bit) % m := by
      dsimp only [acc']
      split
      · rename_i hb1
        rw [hb1, Nat.pow_one, hMul _ _ hSqLt hBase, Nat.mod_mul_mod]
        have hRearr : mul acc acc * base * mRInv * mRInv =
            (mul acc acc * mRInv) * (base * mRInv) := by ac_rfl
        rw [hRearr, Nat.mul_mod, hSqFrom, Nat.mod_mul_mod]
      · rename_i hne
        have hb0 : bit = 0 := by omega
        rw [hb0, Nat.pow_zero, Nat.mul_one, hSqFrom]
    obtain ⟨hResLt, hResMod⟩ := montPowLoop_sound hmPos hmRInv hMul hBase exp k acc' hAcc'Lt
    refine ⟨hResLt, ?_⟩
    show (montPowLoop mul base exp k acc' * mRInv) % m = _
    rw [hResMod, hAcc'From]
    have hPowMod : ∀ (x e : Nat), ((x % m) ^ e) % m = (x ^ e) % m := fun x e => by
      induction e with
      | zero => simp
      | succ e ihe =>
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihe, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.mul_mod, hPowMod, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_mod,
      Nat.mul_assoc, ← Nat.pow_add]
    have hExpSplit : bit * 2 ^ k + exp % 2 ^ k = exp % 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mod_mul, Nat.add_comm]
      dsimp only [bit]
      rw [Nat.mul_comm]
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm], hExpSplit]

theorem montPowSpec_fromMont {m mRInv : Nat} (hmPos : 0 < m)
    (hmRInv : (R384 * mRInv) % m = 1)
    {mul : Nat → Nat → Nat}
    (hMul : ∀ x y, x < m → y < m → mul x y = (x * y * mRInv) % m)
    {base exp : Nat} (hBase : base < m) (hExp : exp < R384) :
    montPowSpec mul base exp (R384 % m) < m ∧
    (montPowSpec mul base exp (R384 % m) * mRInv) % m =
      ((base * mRInv) % m) ^ exp % m := by
  have hOneLt : R384 % m < m := Nat.mod_lt _ hmPos
  obtain ⟨hLt, hMod⟩ := montPowLoop_sound hmPos hmRInv hMul hBase exp 384 (R384 % m) hOneLt
  refine ⟨hLt, ?_⟩
  unfold montPowSpec
  rw [hMod, Nat.mod_mul_mod, hmRInv]
  have h1p : ∀ e : Nat, (1 : Nat) ^ e = 1 := Nat.one_pow
  generalize hE : (2 : Nat) ^ 384 = E
  rw [h1p E, Nat.one_mul, ← hE, show 2 ^ 384 = R384 by rfl, Nat.mod_eq_of_lt hExp]

theorem montPowSpec_p384 {base exp : Nat} (hBase : base < p384) (hExp : exp < R384) :
    fromMont (montPowSpec montMul base exp p384RMod) = (fromMont base) ^ exp % p384 := by
  have h := (montPowSpec_fromMont (mul := montMul) p384_pos p384R_mul_RInv
    (fun _ _ _ _ => rfl) hBase hExp).2
  simpa [fromMont, p384R_mod_eq] using h

theorem montPowSpec_n384 {base exp : Nat} (hBase : base < n384) (hExp : exp < R384) :
    scFromMont (montPowSpec scMontMul base exp n384RMod) = (scFromMont base) ^ exp % n384 := by
  have h := (montPowSpec_fromMont (mul := scMontMul) n384_pos n384R_mul_RInv
    (fun _ _ _ _ => rfl) hBase hExp).2
  simpa [scFromMont, n384R_mod_eq] using h

/-- Exact Fermat field inversion in Montgomery domain: `fe_inv(a)` computes
`toMont (fpInv (fromMont a))`. -/
theorem montPowSpec_feInv {a : Nat} (ha : a < p384) :
    montPowSpec montMul a (p384 - 2) p384RMod = toMont (fpInv (fromMont a)) := by
  have hExpLt : p384 - 2 < R384 := Nat.lt_of_le_of_lt (Nat.sub_le p384 2) p384_lt_R384
  have hLt : montPowSpec montMul a (p384 - 2) p384RMod < p384 := by
    have h := (montPowSpec_fromMont (mul := montMul) p384_pos p384R_mul_RInv
      (fun _ _ _ _ => rfl) ha hExpLt).1
    simpa [p384R_mod_eq] using h
  have hF := montPowSpec_p384 ha hExpLt
  have hTo := congrArg toMont hF
  rw [toMont_fromMont, Nat.mod_eq_of_lt hLt] at hTo
  exact hTo

/-- Exact Fermat scalar inversion in Montgomery domain: `sc_inv(s)` computes
`scToMont (scInv (scFromMont s))`. -/
theorem montPowSpec_scInv {s : Nat} (hs : s < n384) :
    montPowSpec scMontMul s (n384 - 2) n384RMod = scToMont (scInv (scFromMont s)) := by
  have hExpLt : n384 - 2 < R384 := Nat.lt_of_le_of_lt (Nat.sub_le n384 2) n384_lt_R384
  have hLt : montPowSpec scMontMul s (n384 - 2) n384RMod < n384 := by
    have h := (montPowSpec_fromMont (mul := scMontMul) n384_pos n384R_mul_RInv
      (fun _ _ _ _ => rfl) hs hExpLt).1
    simpa [n384R_mod_eq] using h
  have hF := montPowSpec_n384 hs hExpLt
  have hTo := congrArg scToMont hF
  rw [scToMont_scFromMont, Nat.mod_eq_of_lt hLt] at hTo
  exact hTo

/-- Exact `p ≡ 3 (mod 4)` square-root exponentiation in Montgomery domain:
`mont_pow(rhs, (p+1)/4)` computes `toMont ((fromMont rhs) ^ ((p+1)/4) mod p)`. -/
theorem montPowSpec_sqrt {rhs : Nat} (hRhs : rhs < p384) :
    montPowSpec montMul rhs p384Plus1Div4 p384RMod =
      toMont ((fromMont rhs) ^ p384Plus1Div4 % p384) := by
  have hExpLt : p384Plus1Div4 < R384 := by decide
  have hLt : montPowSpec montMul rhs p384Plus1Div4 p384RMod < p384 := by
    have h := (montPowSpec_fromMont (mul := montMul) p384_pos p384R_mul_RInv
      (fun _ _ _ _ => rfl) hRhs hExpLt).1
    simpa [p384R_mod_eq] using h
  have hF := montPowSpec_p384 hRhs hExpLt
  have hTo := congrArg toMont hF
  rw [toMont_fromMont, Nat.mod_eq_of_lt hLt] at hTo
  exact hTo

/-- Fundamental identity for `p ≡ 3 (mod 4)` square roots:
`2 * ((p384 + 1) / 4) = (p384 - 1) / 2 + 1`. -/
theorem p384Plus1Div4_double : 2 * p384Plus1Div4 = (p384 - 1) / 2 + 1 := by decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
