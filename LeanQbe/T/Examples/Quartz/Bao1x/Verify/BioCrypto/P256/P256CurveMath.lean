/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.CombAndScalarSMath

/-!
# NIST P-256 XYZZ Curve Arithmetic, Signed `2×4` Comb & Exception-Freedom (`P256CurveMath`)

Pure mathematical specification and formal proofs (`<= std3`, zero `sorry`, zero Kraken TCB types)
for Layer 2 (`P256_BIO_INVARIANTS.md` §2) of the Baochip-1x BIO NIST P-256 zero-overlay firmware:
1. XYZZ coordinate representation (`XyzzPt`), invariant `ZZ³ ≡ ZZZ² (mod p256)`, Montgomery-domain
   commutation, and all 5 `a = -3` zero-halve kernels:
   - `xyzzDbl` (`7M+2S`, `bc_dbl` / `xyzz_dbl`) — affine doubling equivalence & curve preservation,
   - `xyzzDblXzz` (`3M+2S`, `bc_dbl_xzz`) — exact `(X, ZZ)` doubling guard equivalence,
   - `xyzzMadd` (`8M+2S`, `sl_xyzz_madd`) — mixed affine chord-addition equivalence & preservation,
   - `xyzzMmadd` (`4M+2S`, `bc_mmadd`) — Step-0 affine+affine specialization of `xyzzMadd`,
   - `xyzzAdd` (`12M+2S`, `bc_xyzz_add`) — full XYZZ chord-addition equivalence &
     exact zero-discriminant criterion `(xyzzAdd P1 P2).ZZ % p256 = 0 ↔ x1 % p256 = x2 % p256`.
2. Constant-time odd scalar adjustment `k' ∈ {k, n256 - k}` and `hi`-first signed `2×4` comb
   Horner reconstruction across all three firmware geometries:
   - 4-core `(0,8), (64,8), (128,8), (192,8)`,
   - 3-core `(0,11), (88,11), (176,10)`,
   - 1-core `(0,32)`.
3. **Theorem 2.1 (Complete Inner & Level-1 Exception Freedom):** exact 2-adic valuation `v₂`
   and modular non-wrap proofs showing every Step-0 `mmadd`, every inner `madd`, and every L1
   merge (`Q0+Q1`, `Q2+Q3` on 4-core; `Q0+Q1` on 3-core) satisfies `P1 ≠ O`, `P2 ≠ O`, and
   `P1 ≠ ±P2` (including the 1-core `j = 0, lo(0)` bit-193 borrow contradiction!).
4. **Section 2.4 (Unique Root-Merge Doubling Collision & Parallel Guard Completeness):**
   exact characterization of the unique odd collision scalar `k'_coll = n256 - 2*(n256 % 2^s)`
   for both 4-core (`s = 128`) and 3-core (`s = 176`), proof that `P1 ≠ -P2` always, and
   completeness of `feFreeze (xyzzAdd P1 P2).ZZ = 0 ↔ P1 = +P2` selecting `xyzzDblXzz P2`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## 1. Prime-Field `𝔽_{p256}` Integer Congruence Helpers -/

private theorem fp_int_dvd_of_mod_eq {x y : Int} (h : x % (p256 : Int) = y % (p256 : Int)) :
    (p256 : Int) ∣ x - y := by
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]

private theorem fp_dvd_iff_mod_eq {a b : Nat} :
    ((p256 : Int) ∣ (a : Int) - (b : Int)) ↔ a % p256 = b % p256 := by
  constructor
  · intro ⟨k, hk⟩
    have h1 : (a : Int) % (p256 : Int) = (b : Int) % (p256 : Int) := by
      have : (a : Int) = (b : Int) + (p256 : Int) * k := by omega
      rw [this, Int.add_mul_emod_self_left]
    exact_mod_cast h1
  · intro h
    exact fp_int_dvd_of_mod_eq (by exact_mod_cast h)

private theorem fpAdd_int (a b : Nat) :
    (p256 : Int) ∣ (fpAdd a b : Int) - ((a : Int) + (b : Int)) :=
  fp_int_dvd_of_mod_eq (fpAdd_int_cast a b)

private theorem fpSub_int (a b : Nat) :
    (p256 : Int) ∣ (fpSub a b : Int) - ((a : Int) - (b : Int)) :=
  fp_int_dvd_of_mod_eq (fpSub_int_cast a b)

private theorem fpMul_int (a b : Nat) :
    (p256 : Int) ∣ (fpMul a b : Int) - ((a : Int) * (b : Int)) :=
  fp_int_dvd_of_mod_eq (fpMul_int_cast a b)

private theorem fpSqr_int (a : Nat) :
    (p256 : Int) ∣ (fpSqr a : Int) - ((a : Int) * (a : Int)) :=
  fp_int_dvd_of_mod_eq (fpSqr_int_cast a)

private theorem a256_int : (p256 : Int) ∣ (a256 : Int) - (-3 : Int) := by
  refine ⟨1, ?_⟩
  have h : a256 + 3 = p256 := by
    unfold a256
    decide
  omega

private theorem p256_dvd_mul_iff {a b : Nat} :
    (a * b) % p256 = 0 ↔ a % p256 = 0 ∨ b % p256 = 0 := by
  constructor
  · intro h
    have hd : p256 ∣ a * b := Nat.dvd_of_mod_eq_zero h
    rcases p256_isPrime.2 (Nat.gcd p256 a) (Nat.gcd_dvd_left p256 a) with h1 | h2
    · exact Or.inr
        (Nat.mod_eq_zero_of_dvd ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left hd))
    · exact Or.inl (Nat.mod_eq_zero_of_dvd (h2 ▸ Nat.gcd_dvd_right p256 a))
  · rintro (ha | hb)
    · rw [Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod]
    · rw [Nat.mul_mod, hb, Nat.mul_zero, Nat.zero_mod]

private theorem p256_mul_ne_zero {a b : Nat} (ha : a % p256 ≠ 0) (hb : b % p256 ≠ 0) :
    (a * b) % p256 ≠ 0 := by
  intro h
  rcases p256_dvd_mul_iff.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem toMont_fpAdd (a b : Nat) : toMont (fpAdd a b) = fpAdd (toMont a) (toMont b) := by
  have h1 := toMont_fromMont (fpAdd (toMont a) (toMont b))
  rw [Nat.mod_eq_of_lt (fpAdd_lt _ _), fromMont_fpAdd, fromMont_toMont, fromMont_toMont] at h1
  have h2 : fpAdd (a % p256) (b % p256) = fpAdd a b := by simp [fpAdd]
  rw [h2] at h1
  exact h1

private theorem toMont_fpSub (a b : Nat) : toMont (fpSub a b) = fpSub (toMont a) (toMont b) := by
  have h1 := toMont_fromMont (fpSub (toMont a) (toMont b))
  rw [Nat.mod_eq_of_lt (fpSub_lt _ _), fromMont_fpSub, fromMont_toMont, fromMont_toMont] at h1
  have h2 : fpSub (a % p256) (b % p256) = fpSub a b := by simp [fpSub]
  rw [h2] at h1
  exact h1

private theorem toMont_fpMul (a b : Nat) : toMont (fpMul a b) = montMul (toMont a) (toMont b) := by
  have h1 := toMont_fromMont (montMul (toMont a) (toMont b))
  rw [Nat.mod_eq_of_lt (montMul_lt _ _), fromMont_montMul, fromMont_toMont, fromMont_toMont] at h1
  have h2 : fpMul (a % p256) (b % p256) = fpMul a b := by simp [fpMul]
  rw [h2] at h1
  exact h1

private theorem toMont_fpSqr (a : Nat) : toMont (fpSqr a) = montSqr (toMont a) :=
  toMont_fpMul a a

@[expose] public section

/-! ## 2. XYZZ Coordinate Representation & All 5 `a = -3` Kernels (§2.1) -/

/-- NIST P-256 point in XYZZ coordinates `(X, Y, ZZ, ZZZ)` representing affine `(X/ZZ, Y/ZZZ)`
with `ZZ³ ≡ ZZZ² (mod p256)`. -/
structure XyzzPt where
  X : Nat
  Y : Nat
  ZZ : Nat
  ZZZ : Nat
  deriving DecidableEq, Repr

/-- Standard-domain XYZZ affine representation invariant (`P256_BIO_INVARIANTS.md` §2.1). -/
def XyzzPt.representsAff (P : XyzzPt) (x y : Nat) : Prop :=
  P.ZZ % p256 ≠ 0 ∧
  fpMul (fpSqr P.ZZ) P.ZZ = fpSqr P.ZZZ ∧
  P.X % p256 = fpMul x P.ZZ ∧
  P.Y % p256 = fpMul y P.ZZZ

/-- XYZZ curve equation `Y² ≡ X³ - 3·X·ZZ² + b·ZZZ² (mod p256)` with `ZZ³ ≡ ZZZ²` and `ZZ ≢ 0`. -/
def XyzzPt.onCurve (P : XyzzPt) : Prop :=
  P.ZZ % p256 ≠ 0 ∧
  fpMul (fpSqr P.ZZ) P.ZZ = fpSqr P.ZZZ ∧
  fpSqr P.Y = fpAdd (fpAdd (fpMul (fpSqr P.X) P.X) (fpMul a256 (fpMul P.X (fpSqr P.ZZ))))
    (fpMul b256 (fpSqr P.ZZZ))

/-- Convert a standard-domain XYZZ point into Montgomery domain. -/
def xyzzToMont (P : XyzzPt) : XyzzPt :=
  ⟨toMont P.X, toMont P.Y, toMont P.ZZ, toMont P.ZZZ⟩

/-- XYZZ `a = -3` 0-halve point doubling (`7M+2S`, `bc_dbl` / `xyzz_dbl`). -/
def xyzzDbl (P : XyzzPt) : XyzzPt :=
  let u := fpAdd P.Y P.Y
  let v := fpSqr u
  let w := fpMul u v
  let zz3 := fpMul v P.ZZ
  let zzz3 := fpMul w P.ZZZ
  let s := fpMul P.X v
  let m1 := fpMul (fpAdd P.X P.ZZ) (fpSub P.X P.ZZ)
  let m := fpAdd (fpAdd m1 m1) m1
  let x3 := fpSub (fpSqr m) (fpAdd s s)
  let y3 := fpSub (fpMul m (fpSub s x3)) (fpMul w P.Y)
  ⟨x3, y3, zz3, zzz3⟩

/-- Montgomery-domain `xyzzDbl` (`bc_dbl` / `xyzz_dbl` firmware kernel). -/
def xyzzDblMont (P : XyzzPt) : XyzzPt :=
  let u := fpAdd P.Y P.Y
  let v := montSqr u
  let w := montMul u v
  let zz3 := montMul v P.ZZ
  let zzz3 := montMul w P.ZZZ
  let s := montMul P.X v
  let m1 := montMul (fpAdd P.X P.ZZ) (fpSub P.X P.ZZ)
  let m := fpAdd (fpAdd m1 m1) m1
  let x3 := fpSub (montSqr m) (fpAdd s s)
  let y3 := fpSub (montMul m (fpSub s x3)) (montMul w P.Y)
  ⟨x3, y3, zz3, zzz3⟩

/-- XYZZ `(X, ZZ)`-only doubling guard (`3M+2S`, `bc_dbl_xzz`). -/
def xyzzDblXzz (P : XyzzPt) : Nat × Nat :=
  let u := fpAdd P.Y P.Y
  let v := fpSqr u
  let zz3 := fpMul v P.ZZ
  let s := fpMul P.X v
  let m1 := fpMul (fpAdd P.X P.ZZ) (fpSub P.X P.ZZ)
  let m := fpAdd (fpAdd m1 m1) m1
  let x3 := fpSub (fpSqr m) (fpAdd s s)
  (x3, zz3)

/-- XYZZ mixed addition `P + (x2, y2)` (`8M+2S`, `sl_xyzz_madd` / `xyzz_madd`). -/
def xyzzMadd (P : XyzzPt) (x2 y2 : Nat) : XyzzPt :=
  let u2 := fpMul x2 P.ZZ
  let s2 := fpMul y2 P.ZZZ
  let h := fpSub u2 P.X
  let r := fpSub s2 P.Y
  let hh := fpSqr h
  let hhh := fpMul h hh
  let q := fpMul P.X hh
  let zz3 := fpMul P.ZZ hh
  let zzz3 := fpMul P.ZZZ hhh
  let x3 := fpSub (fpSub (fpSqr r) hhh) (fpAdd q q)
  let y3 := fpSub (fpMul r (fpSub q x3)) (fpMul P.Y hhh)
  ⟨x3, y3, zz3, zzz3⟩

/-- Montgomery-domain `xyzzMadd` (`sl_xyzz_madd` / `xyzz_madd` firmware kernel). -/
def xyzzMaddMont (P : XyzzPt) (x2 y2 : Nat) : XyzzPt :=
  let u2 := montMul x2 P.ZZ
  let s2 := montMul y2 P.ZZZ
  let h := fpSub u2 P.X
  let r := fpSub s2 P.Y
  let hh := montSqr h
  let hhh := montMul h hh
  let q := montMul P.X hh
  let zz3 := montMul P.ZZ hh
  let zzz3 := montMul P.ZZZ hhh
  let x3 := fpSub (fpSub (montSqr r) hhh) (fpAdd q q)
  let y3 := fpSub (montMul r (fpSub q x3)) (montMul P.Y hhh)
  ⟨x3, y3, zz3, zzz3⟩

/-- XYZZ affine+affine addition `(x1, y1) + (x2, y2)` (`4M+2S`, `bc_mmadd`, Step 0). -/
def xyzzMmadd (x1 y1 x2 y2 : Nat) : XyzzPt :=
  let h := fpSub x2 x1
  let r := fpSub y2 y1
  let hh := fpSqr h
  let hhh := fpMul h hh
  let q := fpMul x1 hh
  let x3 := fpSub (fpSub (fpSqr r) hhh) (fpAdd q q)
  let y3 := fpSub (fpMul r (fpSub q x3)) (fpMul y1 hhh)
  ⟨x3, y3, hh, hhh⟩

/-- Full XYZZ addition `P1 + P2` (`12M+2S`, `bc_xyzz_add`, L1/L2 merge). -/
def xyzzAdd (P1 P2 : XyzzPt) : XyzzPt :=
  let u1 := fpMul P1.X P2.ZZ
  let u2 := fpMul P2.X P1.ZZ
  let s1 := fpMul P1.Y P2.ZZZ
  let s2 := fpMul P2.Y P1.ZZZ
  let h := fpSub u2 u1
  let r := fpSub s2 s1
  let hh := fpSqr h
  let hhh := fpMul h hh
  let q := fpMul u1 hh
  let zz3 := fpMul (fpMul P1.ZZ P2.ZZ) hh
  let zzz3 := fpMul (fpMul P1.ZZZ P2.ZZZ) hhh
  let x3 := fpSub (fpSub (fpSqr r) hhh) (fpAdd q q)
  let y3 := fpSub (fpMul r (fpSub q x3)) (fpMul s1 hhh)
  ⟨x3, y3, zz3, zzz3⟩

/-- Montgomery-domain `xyzzAdd` (`bc_xyzz_add` firmware kernel). -/
def xyzzAddMont (P1 P2 : XyzzPt) : XyzzPt :=
  let u1 := montMul P1.X P2.ZZ
  let u2 := montMul P2.X P1.ZZ
  let s1 := montMul P1.Y P2.ZZZ
  let s2 := montMul P2.Y P1.ZZZ
  let h := fpSub u2 u1
  let r := fpSub s2 s1
  let hh := montSqr h
  let hhh := montMul h hh
  let q := montMul u1 hh
  let zz3 := montMul (montMul P1.ZZ P2.ZZ) hh
  let zzz3 := montMul (montMul P1.ZZZ P2.ZZZ) hhh
  let x3 := fpSub (fpSub (montSqr r) hhh) (fpAdd q q)
  let y3 := fpSub (montMul r (fpSub q x3)) (montMul s1 hhh)
  ⟨x3, y3, zz3, zzz3⟩

/-- `xyzzDblXzz` computes the exact `(X, ZZ)` components of `xyzzDbl`. -/
theorem xyzzDblXzz_eq (P : XyzzPt) :
    xyzzDblXzz P = ((xyzzDbl P).X, (xyzzDbl P).ZZ) := rfl

/-- Montgomery commutation for `xyzzDbl`, `xyzzMadd`, and `xyzzAdd`. -/
theorem xyzzDblMont_comm (P : XyzzPt) :
    xyzzDblMont (xyzzToMont P) = xyzzToMont (xyzzDbl P) := by
  simp only [xyzzDblMont, xyzzDbl, xyzzToMont,
    ← toMont_fpAdd, ← toMont_fpSub, ← toMont_fpMul, ← toMont_fpSqr]

theorem xyzzMaddMont_comm (P : XyzzPt) (x2 y2 : Nat) :
    xyzzMaddMont (xyzzToMont P) (toMont x2) (toMont y2) = xyzzToMont (xyzzMadd P x2 y2) := by
  simp only [xyzzMaddMont, xyzzMadd, xyzzToMont,
    ← toMont_fpAdd, ← toMont_fpSub, ← toMont_fpMul, ← toMont_fpSqr]

theorem xyzzAddMont_comm (P1 P2 : XyzzPt) :
    xyzzAddMont (xyzzToMont P1) (xyzzToMont P2) = xyzzToMont (xyzzAdd P1 P2) := by
  simp only [xyzzAddMont, xyzzAdd, xyzzToMont,
    ← toMont_fpAdd, ← toMont_fpSub, ← toMont_fpMul, ← toMont_fpSqr]

/-- `xyzzMmadd` is the exact `ZZ = ZZZ = 1` specialization of `xyzzMadd`. -/
theorem xyzzMmadd_eq_madd (x1 y1 x2 y2 : Nat) :
    xyzzMmadd x1 y1 x2 y2 = xyzzMadd ⟨x1, y1, 1, 1⟩ x2 y2 := by
  have hm1 : ∀ a, fpMul a 1 = a % p256 := fun a => by simp [fpMul]
  have hm1l : ∀ a, fpMul 1 a = a % p256 := fun a => by simp [fpMul]
  have hsub_mod : ∀ a b, fpSub (a % p256) b = fpSub a b := fun a b => by
    simp [fpSub]
  have hlt_sqr : ∀ a, fpSqr a % p256 = fpSqr a := fun a => Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)
  have hlt_mul : ∀ a b, fpMul a b % p256 = fpMul a b := fun a b =>
    Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)
  simp only [xyzzMmadd, xyzzMadd, hm1, hm1l, hsub_mod, hlt_sqr, hlt_mul]

private def Cong (a b : Int) : Prop := (p256 : Int) ∣ a - b

private theorem cong_refl (a : Int) : Cong a a := ⟨0, by omega⟩

private theorem cong_symm {a b : Int} (h : Cong a b) : Cong b a := by
  rcases h with ⟨k, hk⟩
  exact ⟨-k, by grind⟩

private theorem cong_trans {a b c : Int} (h1 : Cong a b) (h2 : Cong b c) : Cong a c := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by grind⟩

private theorem cong_of_eq {a b : Int} (h : a = b) : Cong a b := h ▸ cong_refl a

private theorem cong_add {a b c d : Int} (h1 : Cong a b) (h2 : Cong c d) :
    Cong (a + c) (b + d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by grind⟩

private theorem cong_sub {a b c d : Int} (h1 : Cong a b) (h2 : Cong c d) :
    Cong (a - c) (b - d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 - k2, by grind⟩

private theorem cong_mul {a b c d : Int} (h1 : Cong a b) (h2 : Cong c d) :
    Cong (a * c) (b * d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 * c + b * k2, by grind⟩

private theorem cong_nat_iff {a b : Nat} : Cong (a : Int) (b : Int) ↔ a % p256 = b % p256 :=
  fp_dvd_iff_mod_eq

private theorem fpAdd_cong (a b : Nat) : Cong (fpAdd a b : Int) ((a : Int) + (b : Int)) :=
  fpAdd_int a b

private theorem fpSub_cong (a b : Nat) : Cong (fpSub a b : Int) ((a : Int) - (b : Int)) :=
  fpSub_int a b

private theorem fpMul_cong (a b : Nat) : Cong (fpMul a b : Int) ((a : Int) * (b : Int)) :=
  fpMul_int a b

private theorem fpSqr_cong (a : Nat) : Cong (fpSqr a : Int) ((a : Int) * (a : Int)) :=
  fpSqr_int a

/-- Affine curve equation implies XYZZ curve equation under `XyzzPt.representsAff`. -/
theorem xyzz_onCurve_of_representsAff {P : XyzzPt} {x y : Nat}
    (hrep : P.representsAff x y)
    (hcur : fpSqr y = fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256) :
    P.onCurve := by
  rcases hrep with ⟨hzz, hrel, hx, hy⟩
  refine ⟨hzz, hrel, ?_⟩
  have hrelC : Cong ((P.ZZ : Int) ^ 3) ((P.ZZZ : Int) ^ 2) := by
    have h0 : Cong (fpMul (fpSqr P.ZZ) P.ZZ : Int) (fpSqr P.ZZZ : Int) :=
      cong_nat_iff.mpr (by rw [hrel])
    have hL := cong_trans (fpMul_cong (fpSqr P.ZZ) P.ZZ) (cong_mul (fpSqr_cong P.ZZ) (cong_refl _))
    have hL' : Cong (fpMul (fpSqr P.ZZ) P.ZZ : Int) ((P.ZZ : Int) ^ 3) :=
      cong_trans hL (cong_of_eq (by grobner))
    have hR : Cong (fpSqr P.ZZZ : Int) ((P.ZZZ : Int) ^ 2) :=
      cong_trans (fpSqr_cong P.ZZZ) (cong_of_eq (by grobner))
    exact cong_trans (cong_symm hL') (cong_trans h0 hR)
  have hxC : Cong (P.X : Int) ((x : Int) * (P.ZZ : Int)) :=
    cong_trans (cong_nat_iff.mpr (by simpa [fpMul] using hx)) (fpMul_cong x P.ZZ)
  have hyC : Cong (P.Y : Int) ((y : Int) * (P.ZZZ : Int)) :=
    cong_trans (cong_nat_iff.mpr (by simpa [fpMul] using hy)) (fpMul_cong y P.ZZZ)
  have hcurC : Cong ((y : Int) ^ 2) ((x : Int) ^ 3 + (a256 : Int) * (x : Int) + (b256 : Int)) := by
    have h0 : Cong (fpSqr y : Int) (fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256 : Int) :=
      cong_nat_iff.mpr (by rw [hcur])
    have hL : Cong (fpSqr y : Int) ((y : Int) ^ 2) :=
      cong_trans (fpSqr_cong y) (cong_of_eq (by grobner))
    have hR1 := cong_trans (fpAdd_cong (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256)
      (cong_add (cong_trans (fpAdd_cong _ _)
        (cong_add (cong_trans (fpMul_cong _ _) (cong_mul (fpSqr_cong x) (cong_refl _)))
          (fpMul_cong a256 x))) (cong_refl _))
    exact cong_trans (cong_symm hL) (cong_trans h0 (cong_trans hR1 (cong_of_eq (by grobner))))
  have hL : Cong (fpSqr P.Y : Int) ((y : Int) ^ 2 * (P.ZZZ : Int) ^ 2) :=
    cong_trans (fpSqr_cong P.Y) (cong_trans (cong_mul hyC hyC) (cong_of_eq (by grobner)))
  have hR_poly : Cong (fpAdd (fpAdd (fpMul (fpSqr P.X) P.X) (fpMul a256 (fpMul P.X (fpSqr P.ZZ))))
      (fpMul b256 (fpSqr P.ZZZ)) : Int)
      (((x : Int) ^ 3 + (a256 : Int) * (x : Int)) * (P.ZZ : Int) ^ 3 +
        (b256 : Int) * (P.ZZZ : Int) ^ 2) := by
    have ha := cong_trans (fpMul_cong (fpSqr P.X) P.X)
      (cong_mul (cong_trans (fpSqr_cong P.X) (cong_mul hxC hxC)) hxC)
    have hb := cong_trans (fpMul_cong a256 (fpMul P.X (fpSqr P.ZZ)))
      (cong_mul (cong_refl _) (cong_trans (fpMul_cong P.X (fpSqr P.ZZ))
        (cong_mul hxC (fpSqr_cong P.ZZ))))
    have hc := cong_trans (fpMul_cong b256 (fpSqr P.ZZZ))
      (cong_mul (cong_refl _) (fpSqr_cong P.ZZZ))
    have hall := cong_trans (fpAdd_cong _ _)
      (cong_add (cong_trans (fpAdd_cong _ _) (cong_add ha hb)) hc)
    exact cong_trans hall (cong_of_eq (by grobner))
  have hR : Cong (fpAdd (fpAdd (fpMul (fpSqr P.X) P.X) (fpMul a256 (fpMul P.X (fpSqr P.ZZ))))
      (fpMul b256 (fpSqr P.ZZZ)) : Int) ((y : Int) ^ 2 * (P.ZZZ : Int) ^ 2) := by
    have h1 := cong_add (cong_mul (cong_refl ((x : Int) ^ 3 + (a256 : Int) * (x : Int))) hrelC)
      (cong_refl ((b256 : Int) * (P.ZZZ : Int) ^ 2))
    have h2 : Cong (((x : Int) ^ 3 + (a256 : Int) * (x : Int)) * (P.ZZZ : Int) ^ 2 +
        (b256 : Int) * (P.ZZZ : Int) ^ 2) ((y : Int) ^ 2 * (P.ZZZ : Int) ^ 2) :=
      cong_trans (cong_of_eq (by grobner)) (cong_mul (cong_symm hcurC) (cong_refl _))
    exact cong_trans hR_poly (cong_trans h1 h2)
  have hMod := cong_nat_iff.mp (cong_trans hL (cong_symm hR))
  rw [Nat.mod_eq_of_lt (fpSqr_lt _), Nat.mod_eq_of_lt (fpAdd_lt _ _)] at hMod
  exact hMod

/-- **Headline Theorem (`xyzzDbl` Affine Equivalence, `7M+2S` `a = -3` Zero-Halve):**
If `P` represents affine `(x1, y1)` with `y1 ≢ 0 (mod p256)`, and `(x3, y3)` satisfies the
Weierstrass doubling tangent equations with slope `λ` (`2*y1*λ ≡ 3*x1² - 3`, `x3 ≡ λ² - 2*x1`,
`y3 ≡ λ*(x1 - x3) - y1`), then `xyzzDbl P` represents `(x3, y3)` (`ZZ3 ≢ 0`, `ZZ3³ ≡ ZZZ3²`). -/
theorem xyzzDbl_representsAff {P : XyzzPt} {x1 y1 lam x3 y3 : Nat}
    (hrep : P.representsAff x1 y1) (hy1 : y1 % p256 ≠ 0)
    (hlam : (2 * y1 * lam) % p256 = (3 * (x1 * x1) + p256 - 3 % p256) % p256)
    (hx3 : x3 % p256 = fpSub (fpSqr lam) (fpAdd x1 x1))
    (hy3 : y3 % p256 = fpSub (fpMul lam (fpSub x1 x3)) y1) :
    (xyzzDbl P).representsAff x3 y3 := by
  rcases hrep with ⟨hzz, hrel, hx, hy⟩
  have h2nz : 2 % p256 ≠ 0 := by decide
  have hYnz : P.Y % p256 ≠ 0 := by
    have hzzznz : P.ZZZ % p256 ≠ 0 := by
      intro h0
      have hsq : fpSqr P.ZZZ = 0 := by
        unfold fpSqr
        rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
      rw [hsq] at hrel
      have h3 : (P.ZZ * P.ZZ * P.ZZ) % p256 = 0 := by
        unfold fpMul fpSqr at hrel
        rw [Nat.mul_mod (P.ZZ * P.ZZ % p256), Nat.mod_mod, ← Nat.mul_mod] at hrel
        exact hrel
      exact p256_mul_ne_zero (p256_mul_ne_zero hzz hzz) hzz h3
    rw [hy]
    exact p256_mul_ne_zero hy1 hzzznz
  have hUnz : fpAdd P.Y P.Y % p256 ≠ 0 := by
    unfold fpAdd
    rw [Nat.mod_mod, ← Nat.two_mul]
    exact p256_mul_ne_zero h2nz hYnz
  have hVnz : fpSqr (fpAdd P.Y P.Y) % p256 ≠ 0 := by
    unfold fpSqr
    rw [Nat.mod_mod]
    exact p256_mul_ne_zero hUnz hUnz
  have hZZ3nz : (xyzzDbl P).ZZ % p256 ≠ 0 := by
    dsimp only [xyzzDbl, fpMul]
    rw [Nat.mod_mod]
    exact p256_mul_ne_zero hVnz hzz
  let u := fpAdd P.Y P.Y
  let v := fpSqr u
  let w := fpMul u v
  let zz3 := fpMul v P.ZZ
  let zzz3 := fpMul w P.ZZZ
  let s := fpMul P.X v
  let m1 := fpMul (fpAdd P.X P.ZZ) (fpSub P.X P.ZZ)
  let m := fpAdd (fpAdd m1 m1) m1
  let x3_p := fpSub (fpSqr m) (fpAdd s s)
  let y3_p := fpSub (fpMul m (fpSub s x3_p)) (fpMul w P.Y)
  have hrelC : Cong ((P.ZZ : Int) ^ 3) ((P.ZZZ : Int) ^ 2) := by
    have h0 : Cong (fpMul (fpSqr P.ZZ) P.ZZ : Int) (fpSqr P.ZZZ : Int) :=
      cong_nat_iff.mpr (by rw [hrel])
    have hL : Cong (fpMul (fpSqr P.ZZ) P.ZZ : Int) ((P.ZZ : Int) ^ 3) :=
      cong_trans (fpMul_cong (fpSqr P.ZZ) P.ZZ)
        (cong_trans (cong_mul (fpSqr_cong P.ZZ) (cong_refl _)) (cong_of_eq (by grobner)))
    have hR : Cong (fpSqr P.ZZZ : Int) ((P.ZZZ : Int) ^ 2) :=
      cong_trans (fpSqr_cong P.ZZZ) (cong_of_eq (by grobner))
    exact cong_trans (cong_symm hL) (cong_trans h0 hR)
  have hxC : Cong (P.X : Int) ((x1 : Int) * (P.ZZ : Int)) :=
    cong_trans (cong_nat_iff.mpr (by rw [hx, Nat.mod_eq_of_lt (fpMul_lt _ _)])) (fpMul_cong x1 P.ZZ)
  have hyC : Cong (P.Y : Int) ((y1 : Int) * (P.ZZZ : Int)) :=
    cong_trans (cong_nat_iff.mpr (by rw [hy, Nat.mod_eq_of_lt (fpMul_lt _ _)]))
      (fpMul_cong y1 P.ZZZ)
  have hlamC : Cong (2 * (y1 : Int) * (lam : Int)) (3 * (x1 : Int) ^ 2 - 3) := by
    have h0 := cong_nat_iff.mpr hlam
    have h3lt : 3 % p256 = 3 := by decide
    have hle : 3 ≤ 3 * (x1 * x1) + p256 := Nat.le_add_left_of_le (by decide : 3 ≤ p256)
    have hsub : ((3 * (x1 * x1) + p256 - 3 : Nat) : Int) =
        3 * (x1 : Int) ^ 2 + (p256 : Int) - 3 := by
      rw [Int.natCast_sub hle]
      push_cast
      grobner
    rcases h0 with ⟨c0, hc0⟩
    rw [h3lt, hsub] at hc0
    refine ⟨c0 + 1, ?_⟩
    push_cast at hc0
    grobner
  have hx3C : Cong (x3 : Int) ((lam : Int) ^ 2 - 2 * (x1 : Int)) := by
    have h0 : Cong (x3 : Int) (fpSub (fpSqr lam) (fpAdd x1 x1) : Int) :=
      cong_nat_iff.mpr (by rw [hx3, Nat.mod_eq_of_lt (fpSub_lt _ _)])
    have h1 := cong_trans (fpSub_cong (fpSqr lam) (fpAdd x1 x1))
      (cong_sub (fpSqr_cong lam) (fpAdd_cong x1 x1))
    exact cong_trans h0 (cong_trans h1 (cong_of_eq (by grobner)))
  have hy3C : Cong (y3 : Int) ((lam : Int) * ((x1 : Int) - (x3 : Int)) - (y1 : Int)) := by
    have h0 : Cong (y3 : Int) (fpSub (fpMul lam (fpSub x1 x3)) y1 : Int) :=
      cong_nat_iff.mpr (by rw [hy3, Nat.mod_eq_of_lt (fpSub_lt _ _)])
    have h1 := cong_trans (fpSub_cong (fpMul lam (fpSub x1 x3)) y1)
      (cong_sub (cong_trans (fpMul_cong lam (fpSub x1 x3))
        (cong_mul (cong_refl _) (fpSub_cong x1 x3))) (cong_refl _))
    exact cong_trans h0 h1
  have huC : Cong (u : Int) (2 * (y1 : Int) * (P.ZZZ : Int)) :=
    cong_trans (fpAdd_cong P.Y P.Y) (cong_trans (cong_add hyC hyC) (cong_of_eq (by grobner)))
  have hvC : Cong (v : Int) (4 * (y1 : Int) ^ 2 * (P.ZZ : Int) ^ 3) :=
    cong_trans (fpSqr_cong u) (cong_trans (cong_mul huC huC)
      (cong_trans (cong_of_eq (by grobner))
        (cong_mul (cong_refl (4 * (y1 : Int) ^ 2)) (cong_symm hrelC))))
  have hwC : Cong (w : Int) (8 * (y1 : Int) ^ 3 * (P.ZZ : Int) ^ 3 * (P.ZZZ : Int)) :=
    cong_trans (fpMul_cong u v) (cong_trans (cong_mul huC hvC) (cong_of_eq (by grobner)))
  have hzz3C : Cong (zz3 : Int) (4 * (y1 : Int) ^ 2 * (P.ZZ : Int) ^ 4) :=
    cong_trans (fpMul_cong v P.ZZ)
      (cong_trans (cong_mul hvC (cong_refl _)) (cong_of_eq (by grobner)))
  have hzzz3C : Cong (zzz3 : Int) (8 * (y1 : Int) ^ 3 * (P.ZZ : Int) ^ 6) :=
    cong_trans (fpMul_cong w P.ZZZ) (cong_trans (cong_mul hwC (cong_refl _))
      (cong_trans (cong_of_eq (by grobner))
        (cong_trans (cong_mul (cong_refl (8 * (y1 : Int) ^ 3 * (P.ZZ : Int) ^ 3)) (cong_symm hrelC))
          (cong_of_eq (by grobner)))))
  have hsC : Cong (s : Int) (4 * (x1 : Int) * (y1 : Int) ^ 2 * (P.ZZ : Int) ^ 4) :=
    cong_trans (fpMul_cong P.X v) (cong_trans (cong_mul hxC hvC) (cong_of_eq (by grobner)))
  have hmC : Cong (m : Int) (2 * (y1 : Int) * (lam : Int) * (P.ZZ : Int) ^ 2) := by
    have hm1C : Cong (m1 : Int) (((x1 : Int) ^ 2 - 1) * (P.ZZ : Int) ^ 2) :=
      cong_trans (fpMul_cong (fpAdd P.X P.ZZ) (fpSub P.X P.ZZ))
        (cong_trans (cong_mul (cong_trans (fpAdd_cong _ _) (cong_add hxC (cong_refl _)))
          (cong_trans (fpSub_cong _ _) (cong_sub hxC (cong_refl _)))) (cong_of_eq (by grobner)))
    have hm_raw : Cong (m : Int) ((3 * (x1 : Int) ^ 2 - 3) * (P.ZZ : Int) ^ 2) :=
      cong_trans (fpAdd_cong (fpAdd m1 m1) m1)
        (cong_trans (cong_add (cong_trans (fpAdd_cong m1 m1) (cong_add hm1C hm1C)) hm1C)
          (cong_of_eq (by grobner)))
    exact cong_trans hm_raw (cong_mul (cong_symm hlamC) (cong_refl _))
  have hx3pC : Cong (x3_p : Int)
      (4 * (y1 : Int) ^ 2 * ((lam : Int) ^ 2 - 2 * (x1 : Int)) * (P.ZZ : Int) ^ 4) :=
    cong_trans (fpSub_cong (fpSqr m) (fpAdd s s))
      (cong_trans (cong_sub (cong_trans (fpSqr_cong m) (cong_mul hmC hmC))
        (cong_trans (fpAdd_cong s s) (cong_add hsC hsC))) (cong_of_eq (by grobner)))
  refine ⟨hZZ3nz, ?_, ?_, ?_⟩
  · have hL : Cong (fpMul (fpSqr zz3) zz3 : Int) (64 * (y1 : Int) ^ 6 * (P.ZZ : Int) ^ 12) :=
      cong_trans (fpMul_cong (fpSqr zz3) zz3)
        (cong_trans (cong_mul (cong_trans (fpSqr_cong zz3) (cong_mul hzz3C hzz3C)) hzz3C)
          (cong_of_eq (by grobner)))
    have hR : Cong (fpSqr zzz3 : Int) (64 * (y1 : Int) ^ 6 * (P.ZZ : Int) ^ 12) :=
      cong_trans (fpSqr_cong zzz3) (cong_trans (cong_mul hzzz3C hzzz3C)
        (cong_of_eq (by grobner)))
    have hMod := cong_nat_iff.mp (cong_trans hL (cong_symm hR))
    rw [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt (fpSqr_lt _)] at hMod
    exact hMod
  · have hR : Cong (fpMul x3 zz3 : Int)
        (4 * (y1 : Int) ^ 2 * ((lam : Int) ^ 2 - 2 * (x1 : Int)) * (P.ZZ : Int) ^ 4) :=
      cong_trans (fpMul_cong x3 zz3) (cong_trans (cong_mul hx3C hzz3C)
        (cong_of_eq (by grobner)))
    have hMod := cong_nat_iff.mp (cong_trans hx3pC (cong_symm hR))
    rw [Nat.mod_eq_of_lt (fpMul_lt _ _)] at hMod
    exact hMod
  · have h_sx : Cong ((s : Int) - (x3_p : Int))
        (4 * (y1 : Int) ^ 2 * ((x1 : Int) - (x3 : Int)) * (P.ZZ : Int) ^ 4) :=
      cong_trans (cong_sub hsC (cong_trans hx3pC
        (cong_trans (cong_of_eq (by grobner))
          (cong_mul (cong_refl (4 * (y1 : Int) ^ 2 * (P.ZZ : Int) ^ 4)) (cong_symm hx3C)))))
        (cong_of_eq (by grobner))
    have h_wy : Cong (fpMul w P.Y : Int) (8 * (y1 : Int) ^ 4 * (P.ZZ : Int) ^ 6) :=
      cong_trans (fpMul_cong w P.Y) (cong_trans (cong_mul hwC hyC)
        (cong_trans (cong_of_eq (by grobner))
          (cong_trans (cong_mul (cong_refl (8 * (y1 : Int) ^ 4 * (P.ZZ : Int) ^ 3))
            (cong_symm hrelC)) (cong_of_eq (by grobner)))))
    have hL : Cong (y3_p : Int) (8 * (y1 : Int) ^ 3 *
        ((lam : Int) * ((x1 : Int) - (x3 : Int)) - (y1 : Int)) * (P.ZZ : Int) ^ 6) :=
      cong_trans (fpSub_cong (fpMul m (fpSub s x3_p)) (fpMul w P.Y))
        (cong_trans (cong_sub (cong_trans (fpMul_cong m (fpSub s x3_p))
          (cong_mul hmC (cong_trans (fpSub_cong s x3_p) h_sx))) h_wy)
          (cong_of_eq (by grobner)))
    have hR : Cong (fpMul y3 zzz3 : Int) (8 * (y1 : Int) ^ 3 *
        ((lam : Int) * ((x1 : Int) - (x3 : Int)) - (y1 : Int)) * (P.ZZ : Int) ^ 6) :=
      cong_trans (fpMul_cong y3 zzz3) (cong_trans (cong_mul hy3C hzzz3C)
        (cong_of_eq (by grobner)))
    have hMod := cong_nat_iff.mp (cong_trans hL (cong_symm hR))
    rw [Nat.mod_eq_of_lt (fpMul_lt _ _)] at hMod
    exact hMod

/-- **Headline Theorem (`xyzzAdd` Zero-Discriminant Criterion, `12M+2S`):**
For any `P1` representing `(x1, y1)` and `P2` representing `(x2, y2)`,
`(xyzzAdd P1 P2).ZZ % p256 = 0 ↔ x1 % p256 = x2 % p256`. -/
theorem xyzzAdd_zz_zero_iff {P1 P2 : XyzzPt} {x1 y1 x2 y2 : Nat}
    (h1 : P1.representsAff x1 y1) (h2 : P2.representsAff x2 y2) :
    (xyzzAdd P1 P2).ZZ % p256 = 0 ↔ x1 % p256 = x2 % p256 := by
  rcases h1 with ⟨hzz1, _, hx1, _⟩
  rcases h2 with ⟨hzz2, _, hx2, _⟩
  have hzz12 : (P1.ZZ * P2.ZZ) % p256 ≠ 0 := p256_mul_ne_zero hzz1 hzz2
  let u1 := fpMul P1.X P2.ZZ
  let u2 := fpMul P2.X P1.ZZ
  let h := fpSub u2 u1
  have hzz_eq : (xyzzAdd P1 P2).ZZ % p256 = 0 ↔ h % p256 = 0 := by
    change fpMul (fpMul P1.ZZ P2.ZZ) (fpSqr h) % p256 = 0 ↔ h % p256 = 0
    unfold fpMul fpSqr
    rw [Nat.mod_mod, p256_dvd_mul_iff, Nat.mod_mod, Nat.mod_mod, p256_dvd_mul_iff (a := h)]
    refine ⟨fun hc => ?_, fun h0 => Or.inr (Or.inl h0)⟩
    rcases hc with h0 | h0 | h0
    · exact absurd h0 hzz12
    · exact h0
    · exact h0
  rw [hzz_eq]
  have hx1C : Cong (P1.X : Int) ((x1 : Int) * (P1.ZZ : Int)) :=
    cong_trans (cong_nat_iff.mpr (by simpa [fpMul] using hx1)) (fpMul_cong x1 P1.ZZ)
  have hx2C : Cong (P2.X : Int) ((x2 : Int) * (P2.ZZ : Int)) :=
    cong_trans (cong_nat_iff.mpr (by simpa [fpMul] using hx2)) (fpMul_cong x2 P2.ZZ)
  have hhC : Cong (h : Int) (((x2 : Int) - (x1 : Int)) * (P1.ZZ : Int) * (P2.ZZ : Int)) :=
    cong_trans (fpSub_cong u2 u1)
      (cong_trans (cong_sub (cong_trans (fpMul_cong P2.X P1.ZZ) (cong_mul hx2C (cong_refl _)))
        (cong_trans (fpMul_cong P1.X P2.ZZ) (cong_mul hx1C (cong_refl _))))
        (cong_of_eq (by grobner)))
  constructor
  · intro hh0
    have h0 : (p256 : Int) ∣ ((x2 : Int) - (x1 : Int)) * ((P1.ZZ : Int) * (P2.ZZ : Int)) := by
      have hhd : Cong (h : Int) 0 := by
        have : p256 ∣ h := Nat.dvd_of_mod_eq_zero hh0
        rcases this with ⟨q, hq⟩
        exact ⟨(q : Int), by omega⟩
      have hdiff := cong_trans (cong_symm hhC) hhd
      rcases hdiff with ⟨q, hq⟩
      exact ⟨q, by grind⟩
    have h0n : p256 ∣ (if x1 ≤ x2 then x2 - x1 else x1 - x2) * (P1.ZZ * P2.ZZ) := by
      rcases h0 with ⟨q, hq⟩
      have hnat : ((if x1 ≤ x2 then x2 - x1 else x1 - x2) * (P1.ZZ * P2.ZZ) : Nat) =
          (((x2 : Int) - (x1 : Int)) * ((P1.ZZ : Int) * (P2.ZZ : Int))).natAbs := by
        rw [Int.natAbs_mul]
        congr 1
        · split <;> omega
      rw [hnat, hq, Int.natAbs_mul, Int.natAbs_natCast]
      exact ⟨q.natAbs, rfl⟩
    rcases p256_dvd_mul_iff.mp (Nat.mod_eq_zero_of_dvd h0n) with hdiff | hzz0
    · have hdvd : (p256 : Int) ∣ (x1 : Int) - (x2 : Int) := by
        rcases Nat.dvd_of_mod_eq_zero hdiff with ⟨k, hk⟩
        split at hk
        · refine ⟨-(k : Int), ?_⟩
          rw [Int.mul_neg]
          omega
        · exact ⟨(k : Int), by omega⟩
      exact fp_dvd_iff_mod_eq.mp hdvd
    · exact absurd hzz0 hzz12
  · intro hxEq
    have hxC : Cong ((x2 : Int) - (x1 : Int)) 0 := by
      have := cong_nat_iff.mpr hxEq.symm
      rcases this with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have h0 : Cong (h : Int) 0 :=
      cong_trans hhC (cong_trans (cong_mul (cong_mul hxC (cong_refl _)) (cong_refl _))
        (cong_of_eq (by grobner)))
    rcases h0 with ⟨q, hq⟩
    have h0n : p256 ∣ h := by
      have h1 : (h : Int) = (p256 : Int) * q := by omega
      have h2 := congrArg Int.natAbs h1
      rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h2
      exact ⟨q.natAbs, h2⟩
    exact Nat.mod_eq_zero_of_dvd h0n

/-- **Headline Theorem (`xyzzAdd` Affine Equivalence, `12M+2S`):**
For distinct `x`-coordinates (`x1 % p256 ≠ x2 % p256`), `xyzzAdd P1 P2` represents the affine
chord sum `(x3, y3)`. -/
theorem xyzzAdd_representsAff {P1 P2 : XyzzPt} {x1 y1 x2 y2 lam x3 y3 : Nat}
    (h1 : P1.representsAff x1 y1) (h2 : P2.representsAff x2 y2)
    (hne : x1 % p256 ≠ x2 % p256)
    (hlam : (p256 : Int) ∣ ((x2 : Int) - (x1 : Int)) * (lam : Int) - ((y2 : Int) - (y1 : Int)))
    (hx3 : (p256 : Int) ∣ (x3 : Int) - ((lam : Int) ^ 2 - (x1 : Int) - (x2 : Int)))
    (hy3 : (p256 : Int) ∣ (y3 : Int) - ((lam : Int) * ((x1 : Int) - (x3 : Int)) - (y1 : Int))) :
    (xyzzAdd P1 P2).representsAff x3 y3 := by
  have hZZ3nz : (xyzzAdd P1 P2).ZZ % p256 ≠ 0 := fun h0 => hne ((xyzzAdd_zz_zero_iff h1 h2).mp h0)
  rcases h1 with ⟨_, hrel1, hx1, hy1⟩
  rcases h2 with ⟨_, hrel2, hx2, hy2⟩
  let u1 := fpMul P1.X P2.ZZ
  let u2 := fpMul P2.X P1.ZZ
  let s1 := fpMul P1.Y P2.ZZZ
  let s2 := fpMul P2.Y P1.ZZZ
  let h := fpSub u2 u1
  let r := fpSub s2 s1
  let hh := fpSqr h
  let hhh := fpMul h hh
  let q := fpMul u1 hh
  let zz3 := fpMul (fpMul P1.ZZ P2.ZZ) hh
  let zzz3 := fpMul (fpMul P1.ZZZ P2.ZZZ) hhh
  let x3_p := fpSub (fpSub (fpSqr r) hhh) (fpAdd q q)
  let y3_p := fpSub (fpMul r (fpSub q x3_p)) (fpMul s1 hhh)
  let Z12 := (P1.ZZ : Int) * (P2.ZZ : Int)
  let ZZZ12 := (P1.ZZZ : Int) * (P2.ZZZ : Int)
  let dx := (x2 : Int) - (x1 : Int)
  have hrel1C : Cong ((P1.ZZ : Int) ^ 3) ((P1.ZZZ : Int) ^ 2) := by
    have h0 : Cong (fpMul (fpSqr P1.ZZ) P1.ZZ : Int) (fpSqr P1.ZZZ : Int) :=
      cong_nat_iff.mpr (by rw [hrel1])
    have hL : Cong (fpMul (fpSqr P1.ZZ) P1.ZZ : Int) ((P1.ZZ : Int) ^ 3) :=
      cong_trans (fpMul_cong (fpSqr P1.ZZ) P1.ZZ)
        (cong_trans (cong_mul (fpSqr_cong P1.ZZ) (cong_refl _)) (cong_of_eq (by grobner)))
    exact cong_trans (cong_symm hL)
      (cong_trans h0 (cong_trans (fpSqr_cong P1.ZZZ) (cong_of_eq (by grobner))))
  have hrel2C : Cong ((P2.ZZ : Int) ^ 3) ((P2.ZZZ : Int) ^ 2) := by
    have h0 : Cong (fpMul (fpSqr P2.ZZ) P2.ZZ : Int) (fpSqr P2.ZZZ : Int) :=
      cong_nat_iff.mpr (by rw [hrel2])
    have hL : Cong (fpMul (fpSqr P2.ZZ) P2.ZZ : Int) ((P2.ZZ : Int) ^ 3) :=
      cong_trans (fpMul_cong (fpSqr P2.ZZ) P2.ZZ)
        (cong_trans (cong_mul (fpSqr_cong P2.ZZ) (cong_refl _)) (cong_of_eq (by grobner)))
    exact cong_trans (cong_symm hL)
      (cong_trans h0 (cong_trans (fpSqr_cong P2.ZZZ) (cong_of_eq (by grobner))))
  have hrel12 : Cong (Z12 ^ 3) (ZZZ12 ^ 2) :=
    cong_trans (cong_of_eq (by grobner))
      (cong_trans (cong_mul hrel1C hrel2C) (cong_of_eq (by grobner)))
  have hx1C : Cong (P1.X : Int) ((x1 : Int) * (P1.ZZ : Int)) :=
    cong_trans (cong_nat_iff.mpr (by simpa [fpMul] using hx1)) (fpMul_cong x1 P1.ZZ)
  have hx2C : Cong (P2.X : Int) ((x2 : Int) * (P2.ZZ : Int)) :=
    cong_trans (cong_nat_iff.mpr (by simpa [fpMul] using hx2)) (fpMul_cong x2 P2.ZZ)
  have hy1C : Cong (P1.Y : Int) ((y1 : Int) * (P1.ZZZ : Int)) :=
    cong_trans (cong_nat_iff.mpr (by simpa [fpMul] using hy1)) (fpMul_cong y1 P1.ZZZ)
  have hy2C : Cong (P2.Y : Int) ((y2 : Int) * (P2.ZZZ : Int)) :=
    cong_trans (cong_nat_iff.mpr (by simpa [fpMul] using hy2)) (fpMul_cong y2 P2.ZZZ)
  have hu1C : Cong (u1 : Int) ((x1 : Int) * Z12) :=
    cong_trans (fpMul_cong P1.X P2.ZZ)
      (cong_trans (cong_mul hx1C (cong_refl _)) (cong_of_eq (by grobner)))
  have hu2C : Cong (u2 : Int) ((x2 : Int) * Z12) :=
    cong_trans (fpMul_cong P2.X P1.ZZ)
      (cong_trans (cong_mul hx2C (cong_refl _)) (cong_of_eq (by grobner)))
  have hs1C : Cong (s1 : Int) ((y1 : Int) * ZZZ12) :=
    cong_trans (fpMul_cong P1.Y P2.ZZZ)
      (cong_trans (cong_mul hy1C (cong_refl _)) (cong_of_eq (by grobner)))
  have hs2C : Cong (s2 : Int) ((y2 : Int) * ZZZ12) :=
    cong_trans (fpMul_cong P2.Y P1.ZZZ)
      (cong_trans (cong_mul hy2C (cong_refl _)) (cong_of_eq (by grobner)))
  have hhC : Cong (h : Int) (dx * Z12) :=
    cong_trans (fpSub_cong u2 u1) (cong_trans (cong_sub hu2C hu1C) (cong_of_eq (by grobner)))
  have hrC : Cong (r : Int) (dx * (lam : Int) * ZZZ12) :=
    cong_trans (fpSub_cong s2 s1) (cong_trans (cong_sub hs2C hs1C)
      (cong_trans (cong_of_eq (by grobner)) (cong_mul (cong_symm hlam) (cong_refl ZZZ12))))
  have hhhC : Cong (hh : Int) (dx ^ 2 * Z12 ^ 2) :=
    cong_trans (fpSqr_cong h) (cong_trans (cong_mul hhC hhC) (cong_of_eq (by grobner)))
  have hhhhC : Cong (hhh : Int) (dx ^ 3 * Z12 ^ 3) :=
    cong_trans (fpMul_cong h hh) (cong_trans (cong_mul hhC hhhC) (cong_of_eq (by grobner)))
  have hqC : Cong (q : Int) ((x1 : Int) * dx ^ 2 * Z12 ^ 3) :=
    cong_trans (fpMul_cong u1 hh) (cong_trans (cong_mul hu1C hhhC) (cong_of_eq (by grobner)))
  have hzz3C : Cong (zz3 : Int) (dx ^ 2 * Z12 ^ 3) :=
    cong_trans (fpMul_cong (fpMul P1.ZZ P2.ZZ) hh)
      (cong_trans (cong_mul (fpMul_cong P1.ZZ P2.ZZ) hhhC) (cong_of_eq (by grobner)))
  have hzzz3C : Cong (zzz3 : Int) (dx ^ 3 * Z12 ^ 3 * ZZZ12) :=
    cong_trans (fpMul_cong (fpMul P1.ZZZ P2.ZZZ) hhh)
      (cong_trans (cong_mul (fpMul_cong P1.ZZZ P2.ZZZ) hhhhC) (cong_of_eq (by grobner)))
  have hr2C : Cong (fpSqr r : Int) (dx ^ 2 * (lam : Int) ^ 2 * Z12 ^ 3) :=
    cong_trans (fpSqr_cong r) (cong_trans (cong_mul hrC hrC)
      (cong_trans (cong_of_eq (by grobner))
        (cong_mul (cong_refl (dx ^ 2 * (lam : Int) ^ 2)) (cong_symm hrel12))))
  have hx3pC : Cong (x3_p : Int) (((lam : Int) ^ 2 - (x1 : Int) - (x2 : Int)) * dx ^ 2 * Z12 ^ 3) :=
    cong_trans (fpSub_cong (fpSub (fpSqr r) hhh) (fpAdd q q))
      (cong_trans (cong_sub (cong_trans (fpSub_cong (fpSqr r) hhh) (cong_sub hr2C hhhhC))
        (cong_trans (fpAdd_cong q q) (cong_add hqC hqC))) (cong_of_eq (by grobner)))
  refine ⟨hZZ3nz, ?_, ?_, ?_⟩
  · have hL : Cong (fpMul (fpSqr zz3) zz3 : Int) (dx ^ 6 * Z12 ^ 9) :=
      cong_trans (fpMul_cong (fpSqr zz3) zz3)
        (cong_trans (cong_mul (cong_trans (fpSqr_cong zz3) (cong_mul hzz3C hzz3C)) hzz3C)
          (cong_of_eq (by grobner)))
    have hR : Cong (fpSqr zzz3 : Int) (dx ^ 6 * Z12 ^ 9) :=
      cong_trans (fpSqr_cong zzz3) (cong_trans (cong_mul hzzz3C hzzz3C)
        (cong_trans (cong_of_eq (by grobner))
          (cong_trans (cong_mul (cong_refl (dx ^ 6 * Z12 ^ 6)) (cong_symm hrel12))
            (cong_of_eq (by grobner)))))
    have hMod := cong_nat_iff.mp (cong_trans hL (cong_symm hR))
    rw [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt (fpSqr_lt _)] at hMod
    exact hMod
  · have hR : Cong (fpMul x3 zz3 : Int)
        (((lam : Int) ^ 2 - (x1 : Int) - (x2 : Int)) * dx ^ 2 * Z12 ^ 3) :=
      cong_trans (fpMul_cong x3 zz3) (cong_trans (cong_mul hx3 hzz3C)
        (cong_of_eq (by grobner)))
    have hMod := cong_nat_iff.mp (cong_trans hx3pC (cong_symm hR))
    rw [Nat.mod_eq_of_lt (fpMul_lt _ _)] at hMod
    exact hMod
  · have hqx : Cong ((q : Int) - (x3_p : Int)) (((x1 : Int) - (x3 : Int)) * dx ^ 2 * Z12 ^ 3) :=
      cong_trans (cong_sub hqC (cong_trans hx3pC
        (cong_trans (cong_of_eq (by grobner))
          (cong_mul (cong_symm hx3) (cong_refl (dx ^ 2 * Z12 ^ 3))))))
        (cong_of_eq (by grobner))
    have hL : Cong (y3_p : Int)
        (((lam : Int) * ((x1 : Int) - (x3 : Int)) - (y1 : Int)) * dx ^ 3 * Z12 ^ 3 * ZZZ12) :=
      cong_trans (fpSub_cong (fpMul r (fpSub q x3_p)) (fpMul s1 hhh))
        (cong_trans (cong_sub (cong_trans (fpMul_cong r (fpSub q x3_p))
          (cong_mul hrC (cong_trans (fpSub_cong q x3_p) hqx)))
          (cong_trans (fpMul_cong s1 hhh) (cong_mul hs1C hhhhC))) (cong_of_eq (by grobner)))
    have hR : Cong (fpMul y3 zzz3 : Int)
        (((lam : Int) * ((x1 : Int) - (x3 : Int)) - (y1 : Int)) * dx ^ 3 * Z12 ^ 3 * ZZZ12) :=
      cong_trans (fpMul_cong y3 zzz3) (cong_trans (cong_mul hy3 hzzz3C)
        (cong_of_eq (by grobner)))
    have hMod := cong_nat_iff.mp (cong_trans hL (cong_symm hR))
    rw [Nat.mod_eq_of_lt (fpMul_lt _ _)] at hMod
    exact hMod

/-- `xyzzMadd` equals `xyzzAdd P ⟨x2, y2, 1, 1⟩`, hence inherits affine equivalence (`8M+2S`). -/
theorem xyzzMadd_eq_add_aff (P : XyzzPt) (x2 y2 : Nat) :
    xyzzMadd P x2 y2 = xyzzAdd P ⟨x2, y2, 1, 1⟩ := by
  have hm1 : ∀ a, fpMul a 1 = a % p256 := fun a => by simp [fpMul]
  have hsub_mod : ∀ a b, fpSub a (b % p256) = fpSub a b := fun a b => by
    simp [fpSub]
  have hmul_mod : ∀ a b, fpMul (a % p256) b = fpMul a b := fun a b => by
    simp [fpMul, Nat.mul_mod]
  simp only [xyzzMadd, xyzzAdd, hm1, hsub_mod, hmul_mod]

private theorem aff_representsAff (x y : Nat) : (⟨x, y, 1, 1⟩ : XyzzPt).representsAff x y :=
  ⟨(by decide : 1 % p256 ≠ 0), (by decide : fpMul (fpSqr 1) 1 = fpSqr 1),
    by simp [fpMul], by simp [fpMul]⟩

theorem xyzzMadd_representsAff {P : XyzzPt} {x1 y1 x2 y2 lam x3 y3 : Nat}
    (h1 : P.representsAff x1 y1) (hne : x1 % p256 ≠ x2 % p256)
    (hlam : (p256 : Int) ∣ ((x2 : Int) - (x1 : Int)) * (lam : Int) - ((y2 : Int) - (y1 : Int)))
    (hx3 : (p256 : Int) ∣ (x3 : Int) - ((lam : Int) ^ 2 - (x1 : Int) - (x2 : Int)))
    (hy3 : (p256 : Int) ∣ (y3 : Int) - ((lam : Int) * ((x1 : Int) - (x3 : Int)) - (y1 : Int))) :
    (xyzzMadd P x2 y2).representsAff x3 y3 := by
  rw [xyzzMadd_eq_add_aff]
  exact xyzzAdd_representsAff h1 (aff_representsAff x2 y2) hne hlam hx3 hy3

theorem xyzzMmadd_representsAff {x1 y1 x2 y2 lam x3 y3 : Nat}
    (hne : x1 % p256 ≠ x2 % p256)
    (hlam : (p256 : Int) ∣ ((x2 : Int) - (x1 : Int)) * (lam : Int) - ((y2 : Int) - (y1 : Int)))
    (hx3 : (p256 : Int) ∣ (x3 : Int) - ((lam : Int) ^ 2 - (x1 : Int) - (x2 : Int)))
    (hy3 : (p256 : Int) ∣ (y3 : Int) - ((lam : Int) * ((x1 : Int) - (x3 : Int)) - (y1 : Int))) :
    (xyzzMmadd x1 y1 x2 y2).representsAff x3 y3 := by
  rw [xyzzMmadd_eq_madd]
  exact xyzzMadd_representsAff (aff_representsAff x1 y1) hne hlam hx3 hy3

/-! ## 3. Odd-Adjusted `k' ∈ {k, n256 - k}` & Signed `2×4` Comb Reconstruction (§2.2) -/

/-- Constant-time odd scalar adjustment modulo `n256`: `k' = k` if `k` is odd, else `n256 - k`. -/
def oddAdjustN256 (k : Nat) : Nat :=
  if k % 2 = 1 then k else n256 - k

theorem oddAdjustN256_spec {k : Nat} (hk1 : 1 ≤ k) (hk_lt : k < n256) :
    oddAdjustN256 k % 2 = 1 ∧
    1 ≤ oddAdjustN256 k ∧
    oddAdjustN256 k < n256 ∧
    ((oddAdjustN256 k : Int) % (n256 : Int) = (k : Int) % (n256 : Int) ∨
     (oddAdjustN256 k : Int) % (n256 : Int) = (-(k : Int)) % (n256 : Int)) := by
  unfold oddAdjustN256
  have hn := n256_odd
  split
  · rename_i hodd
    exact ⟨hodd, hk1, hk_lt, Or.inl rfl⟩
  · rename_i hodd
    refine ⟨by omega, by omega, by omega, Or.inr ?_⟩
    have hz : ((n256 - k : Nat) : Int) = -(k : Int) + 1 * (n256 : Int) := by omega
    rw [hz, Int.add_mul_emod_self_right]

/-- 4-tooth signed comb coefficient `∑_{a=0}^3 s_{B + j + a * stride} · 2^(a * stride)`. -/
def combTooth4 (b B stride j : Nat) : Int :=
  signedBit b (B + j) +
  signedBit b (B + j + stride) * (2 ^ stride : Int) +
  signedBit b (B + j + 2 * stride) * (2 ^ (2 * stride) : Int) +
  signedBit b (B + j + 3 * stride) * (2 ^ (3 * stride) : Int)

/-- `lo` lookup value `T_lo(j) = c_lo(j) · 2^B` for slice `(B, d)` and column `j`. -/
def combSliceLo (b B d j : Nat) : Int :=
  combTooth4 b B (2 * d) j * (2 ^ B : Int)

/-- `hi` lookup value `T_hi(j) = c_hi(j) · 2^(B + d)` for slice `(B, d)` and column `j`. -/
def combSliceHi (b B d j : Nat) : Int :=
  combTooth4 b (B + d) (2 * d) j * (2 ^ (B + d) : Int)

/-- `hi`-first Horner accumulator for slice `(B, d)` after columns `d - 1` down to `j`. -/
def combSliceAccAux (b B d : Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
    let j := d - 1 - n
    (2 * combSliceAccAux b B d n + combSliceHi b B d j) + combSliceLo b B d j

/-- Final slice scalar `S(B, d) = combSliceAccAux b B d d`. -/
def combSliceScalar (b B d : Nat) : Int := combSliceAccAux b B d d

private theorem combSliceAccAux_succ (b B d n : Nat) :
    combSliceAccAux b B d (n + 1) =
      (2 * combSliceAccAux b B d n + combSliceHi b B d (d - 1 - n)) +
        combSliceLo b B d (d - 1 - n) :=
  rfl

private theorem combTooth4_odd (b B stride j : Nat) (hs : 1 ≤ stride) :
    combTooth4 b B stride j % 2 = 1 := by
  have h2s : (2 : Int) ∣ (2 ^ stride : Int) := by
    cases stride with
    | zero => omega
    | succ s =>
      rw [Int.pow_succ]
      exact ⟨(2 ^ s : Int), by omega⟩
  have h2s2 : (2 : Int) ∣ (2 ^ (2 * stride) : Int) := by
    rw [show 2 * stride = stride + stride by omega, Int.pow_add]
    exact Int.dvd_mul_of_dvd_left h2s
  have h2s3 : (2 : Int) ∣ (2 ^ (3 * stride) : Int) := by
    rw [show 3 * stride = stride + 2 * stride by omega, Int.pow_add]
    exact Int.dvd_mul_of_dvd_left h2s
  rcases h2s with ⟨a1, ha1⟩
  rcases h2s2 with ⟨a2, ha2⟩
  rcases h2s3 with ⟨a3, ha3⟩
  have hsb : signedBit b (B + j) = 1 ∨ signedBit b (B + j) = -1 := by
    unfold signedBit natBit
    omega
  unfold combTooth4
  rw [ha1, ha2, ha3]
  have hfact : signedBit b (B + j) + signedBit b (B + j + stride) * (2 * a1) +
      signedBit b (B + j + 2 * stride) * (2 * a2) +
      signedBit b (B + j + 3 * stride) * (2 * a3) =
      signedBit b (B + j) + 2 * (signedBit b (B + j + stride) * a1 +
        signedBit b (B + j + 2 * stride) * a2 + signedBit b (B + j + 3 * stride) * a3) := by
    grobner
  rw [hfact, Int.add_mul_emod_self_left]
  rcases hsb with h | h <;> rw [h] <;> decide

private theorem combTooth4_abs_le (b B stride j : Nat) :
    ((combTooth4 b B stride j).natAbs : Int) ≤
      1 + (2 ^ stride : Int) + (2 ^ (2 * stride) : Int) + (2 ^ (3 * stride) : Int) := by
  have hsb : ∀ i, -1 ≤ signedBit b i ∧ signedBit b i ≤ 1 := fun i => by
    unfold signedBit natBit
    omega
  have hmul : ∀ i (p : Int), 0 ≤ p → -p ≤ signedBit b i * p ∧ signedBit b i * p ≤ p :=
    fun i p hp => by
      have h1 := Int.mul_le_mul_of_nonneg_right (hsb i).1 hp
      have h2 := Int.mul_le_mul_of_nonneg_right (hsb i).2 hp
      omega
  have h0 := hsb (B + j)
  have ha1 := hmul (B + j + stride) (2 ^ stride : Int) (Int.le_of_lt (Int.pow_pos (by decide)))
  have ha2 := hmul (B + j + 2 * stride) (2 ^ (2 * stride) : Int)
    (Int.le_of_lt (Int.pow_pos (by decide)))
  have ha3 := hmul (B + j + 3 * stride) (2 ^ (3 * stride) : Int)
    (Int.le_of_lt (Int.pow_pos (by decide)))
  unfold combTooth4
  omega

private theorem sumSignedRange_add_aux (b off m n : Nat) :
    sumSignedRange b off (m + n) = sumSignedRange b off m + sumSignedRange b (off + m) n := by
  induction n with
  | zero => simp [sumSignedRange]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    simp only [sumSignedRange, ih, show off + (m + n) = off + m + n by omega]
    omega

private theorem sumSignedRange_cons (b off len : Nat) :
    sumSignedRange b off (len + 1) =
      signedBit b off * (2 ^ off : Int) + sumSignedRange b (off + 1) len := by
  have h := sumSignedRange_add_aux b off 1 len
  rw [Nat.add_comm 1 len] at h
  simpa [sumSignedRange] using h

private theorem sumSignedRange_zero_eq (b len : Nat) :
    sumSignedRange b 0 len = sumSignedBits len b := by
  induction len with
  | zero => rfl
  | succ len ih => simp [sumSignedRange, sumSignedBits, ih]

private noncomputable def slice8Ranges (b B d j n : Nat) : Int :=
  sumSignedRange b (B + j) n +
  sumSignedRange b (B + d + j) n +
  sumSignedRange b (B + 2 * d + j) n +
  sumSignedRange b (B + 3 * d + j) n +
  sumSignedRange b (B + 4 * d + j) n +
  sumSignedRange b (B + 5 * d + j) n +
  sumSignedRange b (B + 6 * d + j) n +
  sumSignedRange b (B + 7 * d + j) n

private theorem combSliceAccAux_eq_8ranges (b B d : Nat) :
    ∀ n ≤ d, combSliceAccAux b B d n * (2 ^ (d - n) : Int) = slice8Ranges b B d (d - n) n := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [combSliceAccAux, slice8Ranges, sumSignedRange]
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    let j := d - 1 - n
    have hdn : d - n = j + 1 := by omega
    have hdn1 : d - (n + 1) = j := by omega
    rw [hdn1]
    simp only [combSliceAccAux]
    have hstep : (2 * combSliceAccAux b B d n + combSliceHi b B d j + combSliceLo b B d j) *
        (2 ^ j : Int) =
        combSliceAccAux b B d n * (2 ^ (d - n) : Int) +
          (combSliceHi b B d j + combSliceLo b B d j) * (2 ^ j : Int) := by
      rw [hdn, Int.pow_succ]
      grobner
    rw [hstep, hprev]
    unfold slice8Ranges combSliceHi combSliceLo combTooth4
    simp only [sumSignedRange_cons]
    have h0 : B + j + 1 = B + (d - n) := by omega
    have h1 : B + d + j + 1 = B + d + (d - n) := by omega
    have h2 : B + 2 * d + j + 1 = B + 2 * d + (d - n) := by omega
    have h3 : B + 3 * d + j + 1 = B + 3 * d + (d - n) := by omega
    have h4 : B + 4 * d + j + 1 = B + 4 * d + (d - n) := by omega
    have h5 : B + 5 * d + j + 1 = B + 5 * d + (d - n) := by omega
    have h6 : B + 6 * d + j + 1 = B + 6 * d + (d - n) := by omega
    have h7 : B + 7 * d + j + 1 = B + 7 * d + (d - n) := by omega
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    have hi2 : B + j + 2 * d = B + 2 * d + j := by omega
    have hi4 : B + j + 2 * (2 * d) = B + 4 * d + j := by omega
    have hi6 : B + j + 3 * (2 * d) = B + 6 * d + j := by omega
    have hi3 : B + d + j + 2 * d = B + 3 * d + j := by omega
    have hi5 : B + d + j + 2 * (2 * d) = B + 5 * d + j := by omega
    have hi7 : B + d + j + 3 * (2 * d) = B + 7 * d + j := by omega
    rw [hi2, hi4, hi6, hi3, hi5, hi7]
    have hp0 : (2 ^ (B + j) : Int) = (2 ^ B : Int) * (2 ^ j : Int) := Int.pow_add 2 B j
    have hp1 : (2 ^ (B + d + j) : Int) = (2 ^ (B + d) : Int) * (2 ^ j : Int) :=
      Int.pow_add 2 (B + d) j
    have hp2 : (2 ^ (B + 2 * d + j) : Int) =
        (2 ^ (2 * d) : Int) * (2 ^ B : Int) * (2 ^ j : Int) := by
      rw [Int.pow_add, Int.pow_add]
      grobner
    have hp3 : (2 ^ (B + 3 * d + j) : Int) =
        (2 ^ (2 * d) : Int) * (2 ^ (B + d) : Int) * (2 ^ j : Int) := by
      rw [show B + 3 * d + j = (B + d) + 2 * d + j by omega, Int.pow_add, Int.pow_add]
      grobner
    have hp4 : (2 ^ (B + 4 * d + j) : Int) =
        (2 ^ (2 * (2 * d)) : Int) * (2 ^ B : Int) * (2 ^ j : Int) := by
      rw [show B + 4 * d + j = B + 2 * (2 * d) + j by omega, Int.pow_add, Int.pow_add]
      grobner
    have hp5 : (2 ^ (B + 5 * d + j) : Int) =
        (2 ^ (2 * (2 * d)) : Int) * (2 ^ (B + d) : Int) * (2 ^ j : Int) := by
      rw [show B + 5 * d + j = (B + d) + 2 * (2 * d) + j by omega, Int.pow_add, Int.pow_add]
      grobner
    have hp6 : (2 ^ (B + 6 * d + j) : Int) =
        (2 ^ (3 * (2 * d)) : Int) * (2 ^ B : Int) * (2 ^ j : Int) := by
      rw [show B + 6 * d + j = B + 3 * (2 * d) + j by omega, Int.pow_add, Int.pow_add]
      grobner
    have hp7 : (2 ^ (B + 7 * d + j) : Int) =
        (2 ^ (3 * (2 * d)) : Int) * (2 ^ (B + d) : Int) * (2 ^ j : Int) := by
      rw [show B + 7 * d + j = (B + d) + 3 * (2 * d) + j by omega, Int.pow_add, Int.pow_add]
      grobner
    rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
    grobner

/-- Exact slice scalar identity: `combSliceScalar b B d = sumSignedRange b B (8 * d)`. -/
theorem combSliceScalar_eq_range (b B d : Nat) :
    combSliceScalar b B d = sumSignedRange b B (8 * d) := by
  have h := combSliceAccAux_eq_8ranges b B d d (Nat.le_refl d)
  simp only [Nat.sub_self, Int.pow_zero, Int.mul_one] at h
  unfold combSliceScalar
  rw [h]
  unfold slice8Ranges
  simp only [Nat.add_zero]
  have h2 := sumSignedRange_add_aux b B d d
  have h3 := sumSignedRange_add_aux b B (2 * d) d
  have h4 := sumSignedRange_add_aux b B (3 * d) d
  have h5 := sumSignedRange_add_aux b B (4 * d) d
  have h6 := sumSignedRange_add_aux b B (5 * d) d
  have h7 := sumSignedRange_add_aux b B (6 * d) d
  have h8 := sumSignedRange_add_aux b B (7 * d) d
  rw [show 7 * d + d = 8 * d by omega] at h8
  rw [show 6 * d + d = 7 * d by omega] at h7
  rw [show 5 * d + d = 6 * d by omega] at h6
  rw [show 4 * d + d = 5 * d by omega] at h5
  rw [show 3 * d + d = 4 * d by omega] at h4
  rw [show 2 * d + d = 3 * d by omega] at h3
  rw [show d + d = 2 * d by omega] at h2
  omega

/-- **4-Core Signed `2×4` Comb Reconstruction (`(0,8),(64,8),(128,8),(192,8)`):** -/
theorem comb4Core_reconstruct {k : Nat} (hk1 : 1 ≤ k) (hk_lt : k < n256) :
    let k' := oddAdjustN256 k
    let b := combBits 256 k'
    combSliceScalar b 0 8 + combSliceScalar b 64 8 +
      combSliceScalar b 128 8 + combSliceScalar b 192 8 = (k' : Int) := by
  dsimp only
  have ⟨hodd, _, hlt, _⟩ := oddAdjustN256_spec hk1 hk_lt
  have hlt256 : oddAdjustN256 k < 2 ^ 256 := Nat.lt_trans hlt n256_lt_pow256
  have hrec : sumSignedRange (combBits 256 (oddAdjustN256 k)) 0 256 = (oddAdjustN256 k : Int) := by
    rw [sumSignedRange_zero_eq]
    exact signedBit_reconstruct 256 (oddAdjustN256 k) (by decide) hodd hlt256
  have h3 := sumSignedRange_add_aux (combBits 256 (oddAdjustN256 k)) 0 192 64
  have h2 := sumSignedRange_add_aux (combBits 256 (oddAdjustN256 k)) 0 128 64
  have h1 := sumSignedRange_add_aux (combBits 256 (oddAdjustN256 k)) 0 64 64
  change sumSignedRange _ 0 256 = sumSignedRange _ 0 192 + sumSignedRange _ 192 64 at h3
  change sumSignedRange _ 0 192 = sumSignedRange _ 0 128 + sumSignedRange _ 128 64 at h2
  change sumSignedRange _ 0 128 = sumSignedRange _ 0 64 + sumSignedRange _ 64 64 at h1
  simp only [combSliceScalar_eq_range]
  change sumSignedRange _ 0 64 + sumSignedRange _ 64 64 +
    sumSignedRange _ 128 64 + sumSignedRange _ 192 64 = _
  rw [← hrec, h3, h2, h1]

/-- **3-Core Signed `2×4` Comb Reconstruction (`(0,11),(88,11),(176,10)`):** -/
theorem comb3Core_reconstruct {k : Nat} (hk1 : 1 ≤ k) (hk_lt : k < n256) :
    let k' := oddAdjustN256 k
    let b := combBits 256 k'
    combSliceScalar b 0 11 + combSliceScalar b 88 11 + combSliceScalar b 176 10 = (k' : Int) := by
  dsimp only
  have ⟨hodd, _, hlt, _⟩ := oddAdjustN256_spec hk1 hk_lt
  have hlt256 : oddAdjustN256 k < 2 ^ 256 := Nat.lt_trans hlt n256_lt_pow256
  have hrec : sumSignedRange (combBits 256 (oddAdjustN256 k)) 0 256 = (oddAdjustN256 k : Int) := by
    rw [sumSignedRange_zero_eq]
    exact signedBit_reconstruct 256 (oddAdjustN256 k) (by decide) hodd hlt256
  have h2 := sumSignedRange_add_aux (combBits 256 (oddAdjustN256 k)) 0 176 80
  have h1 := sumSignedRange_add_aux (combBits 256 (oddAdjustN256 k)) 0 88 88
  change sumSignedRange _ 0 256 = sumSignedRange _ 0 176 + sumSignedRange _ 176 80 at h2
  change sumSignedRange _ 0 176 = sumSignedRange _ 0 88 + sumSignedRange _ 88 88 at h1
  simp only [combSliceScalar_eq_range]
  change sumSignedRange _ 0 88 + sumSignedRange _ 88 88 + sumSignedRange _ 176 80 = _
  rw [← hrec, h2, h1]

/-- **1-Core Signed `2×4` Comb Reconstruction (`(0,32)`):** -/
theorem comb1Core_reconstruct {k : Nat} (hk1 : 1 ≤ k) (hk_lt : k < n256) :
    let k' := oddAdjustN256 k
    let b := combBits 256 k'
    combSliceScalar b 0 32 = (k' : Int) := by
  dsimp only
  have ⟨hodd, _, hlt, _⟩ := oddAdjustN256_spec hk1 hk_lt
  have hlt256 : oddAdjustN256 k < 2 ^ 256 := Nat.lt_trans hlt n256_lt_pow256
  rw [combSliceScalar_eq_range]
  change sumSignedRange (combBits 256 (oddAdjustN256 k)) 0 256 = _
  rw [sumSignedRange_zero_eq]
  exact signedBit_reconstruct 256 (oddAdjustN256 k) (by decide) hodd hlt256

/-! ## 4. Theorem 2.1 — Exact 2-adic Valuation Exception Freedom (§2.3) -/

/-- Exact 2-adic valuation predicate `v₂(x) = v`: `x = q · 2^v` with `q` odd. -/
def hasVal2 (x : Int) (v : Nat) : Prop :=
  ∃ q : Int, q % 2 = 1 ∧ x = q * (2 ^ v : Int)

theorem hasVal2_ne_zero {x : Int} {v : Nat} (h : hasVal2 x v) : x ≠ 0 := by
  rcases h with ⟨q, hq, rfl⟩
  intro h0
  have hpow : (2 ^ v : Int) ≠ 0 := by
    have : (0 : Int) < 2 ^ v := Int.pow_pos (by decide)
    omega
  rcases Int.mul_eq_zero.mp h0 with hq0 | hp0
  · omega
  · exact hpow hp0

theorem hasVal2_mul2 {x : Int} {v : Nat} (h : hasVal2 x v) : hasVal2 (2 * x) (v + 1) := by
  rcases h with ⟨q, hq, rfl⟩
  refine ⟨q, hq, ?_⟩
  rw [Int.pow_succ]
  grind

theorem hasVal2_add_sub_lt {x y : Int} {a c : Nat}
    (hx : hasVal2 x a) (hy : hasVal2 y c) (hlt : a < c) :
    hasVal2 (x + y) a ∧ hasVal2 (x - y) a := by
  rcases hx with ⟨qx, hqx, rfl⟩
  rcases hy with ⟨qy, hqy, rfl⟩
  have hpow : (2 ^ c : Int) = (2 ^ (c - a) : Int) * (2 ^ a : Int) := by
    rw [← Int.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
  have h2dvd : (2 : Int) ∣ (2 ^ (c - a) : Int) := by
    cases hd : c - a with
    | zero => omega
    | succ k =>
      rw [Int.pow_succ]
      exact ⟨(2 ^ k : Int), by omega⟩
  rcases h2dvd with ⟨m, hm⟩
  rw [hpow, hm]
  have h2m : qy * (2 * m) = 2 * (qy * m) := by grind
  exact ⟨⟨qx + qy * (2 * m), by omega, by grind⟩, ⟨qx - qy * (2 * m), by omega, by grind⟩⟩

theorem hasVal2_add_sub_gt {x y : Int} {a c : Nat}
    (hx : hasVal2 x a) (hy : hasVal2 y c) (hgt : c < a) :
    hasVal2 (x + y) c ∧ hasVal2 (x - y) c := by
  have ⟨h1, h2⟩ := hasVal2_add_sub_lt hy hx hgt
  refine ⟨Int.add_comm y x ▸ h1, ?_⟩
  rcases h2 with ⟨q, hq, hqeq⟩
  exact ⟨-q, by omega, by grind⟩

/-- **Core Non-Wrap Lemma (`P256_BIO_INVARIANTS.md` §2.3):**
If `v₂(x) = v` and `|x| < 2^v · n256`, then `x ≢ 0 (mod n256)`. -/
theorem hasVal2_not_dvd_n256 {x : Int} {v : Nat}
    (hv : hasVal2 x v) (habs : (x.natAbs : Int) < (2 ^ v : Int) * (n256 : Int)) :
    x % (n256 : Int) ≠ 0 := by
  intro hmod
  have hxne : x ≠ 0 := hasVal2_ne_zero hv
  rcases hv with ⟨q, _, hxq⟩
  have hdvd_n : (n256 : Int) ∣ x := Int.dvd_of_emod_eq_zero hmod
  rcases hdvd_n with ⟨m, hm⟩
  have hmne : m ≠ 0 := fun h0 => by
    subst h0
    simp at hm
    exact hxne hm
  have h2dvd_x : 2 ^ v ∣ x.natAbs := by
    rw [hxq, Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 from rfl]
    exact Nat.dvd_mul_left (2 ^ v) q.natAbs
  have h2dvd_mn : 2 ^ v ∣ n256 * m.natAbs := by
    rw [hm, Int.natAbs_mul, Int.natAbs_natCast] at h2dvd_x
    exact h2dvd_x
  have hcop : Nat.Coprime (2 ^ v) n256 := by
    have h2n : Nat.Coprime 2 n256 := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, n256_odd]
      rfl
    exact h2n.pow_left v
  have h2dvd_m : 2 ^ v ∣ m.natAbs := hcop.dvd_of_dvd_mul_left h2dvd_mn
  have hm_ge : 2 ^ v ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hmne) h2dvd_m
  have hge : 2 ^ v * n256 ≤ x.natAbs := by
    rw [hm, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm (2 ^ v) n256]
    exact Nat.mul_le_mul_left n256 hm_ge
  have hgeI : (2 ^ v : Int) * (n256 : Int) ≤ (x.natAbs : Int) := by
    have h1 : ((2 ^ v * n256 : Nat) : Int) ≤ (x.natAbs : Int) := Int.ofNat_le.mpr hge
    simpa [Int.natCast_mul, Int.natCast_pow] using h1
  omega

/-- Exact 2-adic valuations of every `combSliceLo`, `combSliceHi`, and intermediate accumulator. -/
theorem combSlice_val2 (b B d : Nat) (hd : 2 ≤ d) :
    (∀ j, hasVal2 (combSliceLo b B d j) B) ∧
    (∀ j, hasVal2 (combSliceHi b B d j) (B + d)) ∧
    (∀ n, 1 ≤ n → n ≤ d → hasVal2 (combSliceAccAux b B d n) B) := by
  have hlo : ∀ j, hasVal2 (combSliceLo b B d j) B := fun j =>
    ⟨combTooth4 b B (2 * d) j, combTooth4_odd b B (2 * d) j (by omega), rfl⟩
  have hhi : ∀ j, hasVal2 (combSliceHi b B d j) (B + d) := fun j =>
    ⟨combTooth4 b (B + d) (2 * d) j, combTooth4_odd b (B + d) (2 * d) j (by omega), rfl⟩
  refine ⟨hlo, hhi, ?_⟩
  intro n hn1 hnd
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [combSliceAccAux, Int.mul_zero, Int.zero_add]
      exact (hasVal2_add_sub_gt (hhi (d - 1)) (hlo (d - 1)) (by omega)).1
    | succ n' =>
      simp only [combSliceAccAux]
      have hprev := ih (by omega) (by omega)
      have hdbl := hasVal2_mul2 hprev
      have hmid := (hasVal2_add_sub_lt hdbl (hhi (d - 1 - (n' + 1))) (by omega)).1
      exact (hasVal2_add_sub_gt hmid (hlo (d - 1 - (n' + 1))) (by omega)).1

/-- Exact magnitude bound `|sumSignedRange b off len| < 2^(off + len)`. -/
theorem sumSignedRange_abs_lt (b off len : Nat) :
    ((sumSignedRange b off len).natAbs : Int) < (2 ^ (off + len) : Int) := by
  induction len with
  | zero =>
    simp only [sumSignedRange, Nat.add_zero]
    have : (0 : Int) < 2 ^ off := Int.pow_pos (by decide)
    omega
  | succ len ih =>
    simp only [sumSignedRange]
    have hsb : signedBit b (off + len) = 1 ∨ signedBit b (off + len) = -1 := by
      unfold signedBit natBit
      omega
    have hpow : (2 ^ (off + (len + 1)) : Int) = 2 * (2 ^ (off + len) : Int) := by
      rw [show off + (len + 1) = (off + len) + 1 by omega, Int.pow_succ]
      omega
    have hpos : (0 : Int) ≤ 2 ^ off := Int.le_of_lt (Int.pow_pos (by decide))
    rcases hsb with h | h <;> rw [h] <;> simp only [Int.one_mul, Int.neg_one_mul] <;> omega

/-- Exact tight magnitude bound `|sumSignedRange b off len| ≤ 2^(off+len) - 2^off`. -/
theorem sumSignedRange_abs_le_diff (b off len : Nat) :
    ((sumSignedRange b off len).natAbs : Int) ≤ (2 ^ (off + len) : Int) - (2 ^ off : Int) := by
  induction len with
  | zero => simp [sumSignedRange]
  | succ len ih =>
    simp only [sumSignedRange]
    have hsb : signedBit b (off + len) = 1 ∨ signedBit b (off + len) = -1 := by
      unfold signedBit natBit
      omega
    have hpow : (2 ^ (off + (len + 1)) : Int) = 2 * (2 ^ (off + len) : Int) := by
      rw [show off + (len + 1) = (off + len) + 1 by omega, Int.pow_succ]
      omega
    have hpos : (0 : Int) ≤ 2 ^ off := Int.le_of_lt (Int.pow_pos (by decide))
    rcases hsb with h | h <;> rw [h] <;> simp only [Int.one_mul, Int.neg_one_mul] <;> omega

private theorem pow2_mono {a c : Nat} (h : a ≤ c) : (2 ^ a : Int) ≤ (2 ^ c : Int) := by
  have h1 : 2 ^ a ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) h
  exact_mod_cast h1

private theorem natAbs_mul_nonneg {x c : Int} (hc : 0 ≤ c) :
    ((x * c).natAbs : Int) = (x.natAbs : Int) * c := by
  rw [Int.natAbs_mul, Int.natCast_mul, show (c.natAbs : Int) = c by omega]

private theorem telescope_step {p0 A a p q p' : Int}
    (hA : A ≤ p - p0) (ha : a + p ≤ q - p) (hm : q ≤ p') :
    A + (a + p) ≤ p' - p0 := by omega

private theorem combTooth4_scaled_abs_le (b off d j : Nat) :
    ((combTooth4 b off (2 * d) j * (2 ^ off : Int)).natAbs : Int) * (2 ^ j : Int) ≤
      (2 ^ (off + j) : Int) + (2 ^ (off + 2 * d + j) : Int) +
      (2 ^ (off + 4 * d + j) : Int) + (2 ^ (off + 6 * d + j) : Int) := by
  have ht := combTooth4_abs_le b off (2 * d) j
  have hnn : (0 : Int) ≤ (2 ^ off : Int) := Int.le_of_lt (Int.pow_pos (by decide))
  have hnn_j : (0 : Int) ≤ (2 ^ j : Int) := Int.le_of_lt (Int.pow_pos (by decide))
  have h2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right ht hnn) hnn_j
  rw [natAbs_mul_nonneg hnn]
  have hpow :
      (1 + (2 ^ (2 * d) : Int) + (2 ^ (2 * (2 * d)) : Int) + (2 ^ (3 * (2 * d)) : Int)) *
        (2 ^ off : Int) * (2 ^ j : Int) =
      (2 ^ (off + j) : Int) + (2 ^ (off + 2 * d + j) : Int) +
        (2 ^ (off + 4 * d + j) : Int) + (2 ^ (off + 6 * d + j) : Int) := by
    have p0 : (2 ^ (off + j) : Int) = (2 ^ off : Int) * (2 ^ j : Int) := Int.pow_add 2 off j
    have p2 : (2 ^ (off + 2 * d + j) : Int) =
        (2 ^ (2 * d) : Int) * (2 ^ off : Int) * (2 ^ j : Int) := by
      rw [Int.pow_add, Int.pow_add]
      grobner
    have p4 : (2 ^ (off + 4 * d + j) : Int) =
        (2 ^ (2 * (2 * d)) : Int) * (2 ^ off : Int) * (2 ^ j : Int) := by
      rw [show off + 4 * d + j = off + 2 * (2 * d) + j by omega, Int.pow_add, Int.pow_add]
      grobner
    have p6 : (2 ^ (off + 6 * d + j) : Int) =
        (2 ^ (3 * (2 * d)) : Int) * (2 ^ off : Int) * (2 ^ j : Int) := by
      rw [show off + 6 * d + j = off + 3 * (2 * d) + j by omega, Int.pow_add, Int.pow_add]
      grobner
    rw [p0, p2, p4, p6]
    grobner
  exact hpow ▸ h2

private theorem combSlice_step_abs_le (b B d n : Nat) (hn : n < d) :
    let j := d - 1 - n
    ((2 * combSliceAccAux b B d n).natAbs : Int) +
      ((combSliceHi b B d j).natAbs : Int) +
      ((combSliceLo b B d j).natAbs : Int) ≤
      (2 ^ (B + 8 * d - j) : Int) - (2 ^ B : Int) := by
  dsimp only
  let j := d - 1 - n
  have hdn : d - n = j + 1 := by omega
  have hjle : j ≤ B + 8 * d := by omega
  have hpos_j : (0 : Int) < 2 ^ j := Int.pow_pos (by decide)
  have hnn_j : (0 : Int) ≤ 2 ^ j := Int.le_of_lt hpos_j
  have heq := combSliceAccAux_eq_8ranges b B d n (by omega)
  have h2acc : ((2 * combSliceAccAux b B d n).natAbs : Int) * (2 ^ j : Int) =
      ((slice8Ranges b B d (j + 1) n).natAbs : Int) := by
    rw [← hdn, ← heq, ← natAbs_mul_nonneg hnn_j]
    have hmul : 2 * combSliceAccAux b B d n * (2 ^ j : Int) =
        combSliceAccAux b B d n * (2 ^ (d - n) : Int) := by
      rw [hdn, Int.pow_succ]
      grobner
    rw [hmul]
  have hhi_le : ((combSliceHi b B d j).natAbs : Int) * (2 ^ j : Int) ≤
      (2 ^ (B + d + j) : Int) + (2 ^ (B + 3 * d + j) : Int) +
      (2 ^ (B + 5 * d + j) : Int) + (2 ^ (B + 7 * d + j) : Int) := by
    have h := combTooth4_scaled_abs_le b (B + d) d j
    rw [show B + d + 2 * d + j = B + 3 * d + j by omega,
        show B + d + 4 * d + j = B + 5 * d + j by omega,
        show B + d + 6 * d + j = B + 7 * d + j by omega] at h
    exact h
  have hlo_le : ((combSliceLo b B d j).natAbs : Int) * (2 ^ j : Int) ≤
      (2 ^ (B + j) : Int) + (2 ^ (B + 2 * d + j) : Int) +
      (2 ^ (B + 4 * d + j) : Int) + (2 ^ (B + 6 * d + j) : Int) :=
    combTooth4_scaled_abs_le b B d j
  have hr : ∀ a : Nat,
      ((sumSignedRange b (B + a * d + (j + 1)) n).natAbs : Int) + (2 ^ (B + a * d + j) : Int) ≤
        (2 ^ (B + (a + 1) * d) : Int) - (2 ^ (B + a * d + j) : Int) := by
    intro a
    have h1 := sumSignedRange_abs_le_diff b (B + a * d + (j + 1)) n
    have h2 : B + a * d + (j + 1) + n = B + (a + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h3 : (2 ^ (B + a * d + (j + 1)) : Int) = 2 * (2 ^ (B + a * d + j) : Int) := by
      rw [show B + a * d + (j + 1) = (B + a * d + j) + 1 by omega, Int.pow_succ]
      omega
    rw [h2, h3] at h1
    omega
  have hr0 := hr 0
  have hr1 := hr 1
  have hr2 := hr 2
  have hr3 := hr 3
  have hr4 := hr 4
  have hr5 := hr 5
  have hr6 := hr 6
  have hr7 := hr 7
  have hm1 := pow2_mono (show B + 1 * d ≤ B + 1 * d + j by omega)
  have hm2 := pow2_mono (show B + 2 * d ≤ B + 2 * d + j by omega)
  have hm3 := pow2_mono (show B + 3 * d ≤ B + 3 * d + j by omega)
  have hm4 := pow2_mono (show B + 4 * d ≤ B + 4 * d + j by omega)
  have hm5 := pow2_mono (show B + 5 * d ≤ B + 5 * d + j by omega)
  have hm6 := pow2_mono (show B + 6 * d ≤ B + 6 * d + j by omega)
  have hm7 := pow2_mono (show B + 7 * d ≤ B + 7 * d + j by omega)
  have htot :
      (((2 * combSliceAccAux b B d n).natAbs : Int) +
        ((combSliceHi b B d j).natAbs : Int) +
        ((combSliceLo b B d j).natAbs : Int)) * (2 ^ j : Int) ≤
      ((2 ^ (B + 8 * d - j) : Int) - (2 ^ B : Int)) * (2 ^ j : Int) := by
    have hpow_end : ((2 ^ (B + 8 * d - j) : Int) - (2 ^ B : Int)) * (2 ^ j : Int) =
        (2 ^ (B + 8 * d) : Int) - (2 ^ (B + j) : Int) := by
      rw [Int.sub_mul, ← Int.pow_add, ← Int.pow_add, Nat.sub_add_cancel hjle]
    rw [hpow_end, Int.add_mul, Int.add_mul, h2acc]
    unfold slice8Ranges
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.reduceAdd] at hr0 hr1 hr2 hr3
    simp only [Nat.reduceAdd] at hr4 hr5 hr6 hr7
    simp only [Nat.one_mul] at hm1
    have htri2 : ∀ x y : Int, ((x + y).natAbs : Int) ≤ (x.natAbs : Int) + (y.natAbs : Int) :=
      fun x y => by exact_mod_cast Int.natAbs_add_le x y
    have htri8 :
        ((sumSignedRange b (B + (j + 1)) n + sumSignedRange b (B + d + (j + 1)) n +
          sumSignedRange b (B + 2 * d + (j + 1)) n + sumSignedRange b (B + 3 * d + (j + 1)) n +
          sumSignedRange b (B + 4 * d + (j + 1)) n + sumSignedRange b (B + 5 * d + (j + 1)) n +
          sumSignedRange b (B + 6 * d + (j + 1)) n +
          sumSignedRange b (B + 7 * d + (j + 1)) n).natAbs : Int) ≤
        ((sumSignedRange b (B + (j + 1)) n).natAbs : Int) +
        ((sumSignedRange b (B + d + (j + 1)) n).natAbs : Int) +
        ((sumSignedRange b (B + 2 * d + (j + 1)) n).natAbs : Int) +
        ((sumSignedRange b (B + 3 * d + (j + 1)) n).natAbs : Int) +
        ((sumSignedRange b (B + 4 * d + (j + 1)) n).natAbs : Int) +
        ((sumSignedRange b (B + 5 * d + (j + 1)) n).natAbs : Int) +
        ((sumSignedRange b (B + 6 * d + (j + 1)) n).natAbs : Int) +
        ((sumSignedRange b (B + 7 * d + (j + 1)) n).natAbs : Int) := by
      refine Int.le_trans (htri2 _ _) (Int.add_le_add_right ?_ _)
      refine Int.le_trans (htri2 _ _) (Int.add_le_add_right ?_ _)
      refine Int.le_trans (htri2 _ _) (Int.add_le_add_right ?_ _)
      refine Int.le_trans (htri2 _ _) (Int.add_le_add_right ?_ _)
      refine Int.le_trans (htri2 _ _) (Int.add_le_add_right ?_ _)
      refine Int.le_trans (htri2 _ _) (Int.add_le_add_right ?_ _)
      exact htri2 _ _
    have hlin : ∀ {S a0 a1 a2 a3 a4 a5 a6 a7 hi lo p0 p1 p2 p3 p4 p5 p6 p7
        q1 q2 q3 q4 q5 q6 q7 q8 : Int},
        S ≤ a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 →
        hi ≤ p1 + p3 + p5 + p7 →
        lo ≤ p0 + p2 + p4 + p6 →
        a0 + p0 ≤ q1 - p0 → a1 + p1 ≤ q2 - p1 → a2 + p2 ≤ q3 - p2 → a3 + p3 ≤ q4 - p3 →
        a4 + p4 ≤ q5 - p4 → a5 + p5 ≤ q6 - p5 → a6 + p6 ≤ q7 - p6 → a7 + p7 ≤ q8 - p7 →
        q1 ≤ p1 → q2 ≤ p2 → q3 ≤ p3 → q4 ≤ p4 → q5 ≤ p5 → q6 ≤ p6 → q7 ≤ p7 →
        S + hi + lo ≤ q8 - p0 := by
      intro S a0 a1 a2 a3 a4 a5 a6 a7 hi lo p0 p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q8
        hS hhi hlo h0 h1 h2 h3 h4 h5 h6 h7 m1 m2 m3 m4 m5 m6 m7
      have t1 : a0 + p0 ≤ p1 - p0 := Int.le_trans h0 (Int.sub_le_sub_right m1 p0)
      have t2 := telescope_step t1 h1 m2
      have t3 := telescope_step t2 h2 m3
      have t4 := telescope_step t3 h3 m4
      have t5 := telescope_step t4 h4 m5
      have t6 := telescope_step t5 h5 m6
      have t7 := telescope_step t6 h6 m7
      have t8 := telescope_step t7 h7 (Int.le_refl q8)
      have hsum : (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) +
          (p1 + p3 + p5 + p7) + (p0 + p2 + p4 + p6) =
          (((((((a0 + p0) + (a1 + p1)) + (a2 + p2)) + (a3 + p3)) + (a4 + p4)) + (a5 + p5)) +
          (a6 + p6)) + (a7 + p7) := by ac_rfl
      exact Int.le_trans (hsum ▸ Int.add_le_add (Int.add_le_add hS hhi) hlo) t8
    exact hlin htri8 hhi_le hlo_le hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hm1 hm2 hm3 hm4 hm5 hm6 hm7
  exact Int.le_of_mul_le_mul_right htot hpos_j

private theorem natAbs_add_sub_lt {a b B : Int}
    (h : (a.natAbs : Int) + (b.natAbs : Int) < B) :
    ((a + b).natAbs : Int) < B ∧ ((a - b).natAbs : Int) < B := by omega

private theorem natAbs_add3_lt {a b c B : Int}
    (h : (a.natAbs : Int) + (b.natAbs : Int) + (c.natAbs : Int) < B) :
    ((a + b).natAbs : Int) < B ∧ ((a - b).natAbs : Int) < B ∧
    ((a + b + c).natAbs : Int) < B ∧ ((a + b - c).natAbs : Int) < B := by omega

/-- **Theorem 2.1(a) — Inner Comb Exception Freedom (Every Slice with `B ≥ 1` OR `B + 8*d ≤ 255`):**
For any slice `(B, d)` with `2 ≤ d` and `B + 8 * d ≤ 256` where either `1 ≤ B` (all worker cores
4c C1/C2/C3 and 3c C1/C2) or `B + 8 * d < 256` (all multi-core C0 slices: 4c `B=0,d=8` and 3c
`B=0,d=11`), EVERY Step-0 `mmadd`, EVERY inner `hi(j)` `madd`, and EVERY inner `lo(j)` `madd`
satisfies `P1 ≠ ±P2` modulo `n256` (zero exceptions!). -/
theorem combSlice_inner_exception_free (b B d : Nat) (hd : 2 ≤ d) (hfit : B + 8 * d ≤ 256)
    (hcase : 1 ≤ B ∨ B + 8 * d ≤ 255) :
    -- Step 0 `mmadd`: `T_hi(d-1) ± T_lo(d-1) ≢ 0 (mod n256)`
    ((combSliceHi b B d (d - 1) + combSliceLo b B d (d - 1)) % (n256 : Int) ≠ 0 ∧
     (combSliceHi b B d (d - 1) - combSliceLo b B d (d - 1)) % (n256 : Int) ≠ 0) ∧
    -- Every inner loop step `n ∈ {1..d-1}` (`j = d - 1 - n`): `hi(j)` and `lo(j)` `madd`
    ∀ n, 1 ≤ n → n < d →
      let j := d - 1 - n
      let accDbl := 2 * combSliceAccAux b B d n
      let accMid := accDbl + combSliceHi b B d j
      (accDbl + combSliceHi b B d j) % (n256 : Int) ≠ 0 ∧
      (accDbl - combSliceHi b B d j) % (n256 : Int) ≠ 0 ∧
      (accMid + combSliceLo b B d j) % (n256 : Int) ≠ 0 ∧
      (accMid - combSliceLo b B d j) % (n256 : Int) ≠ 0 := by
  have ⟨hloV, hhiV, haccV⟩ := combSlice_val2 b B d hd
  have hbound : ∀ x : Int, ∀ v, B ≤ v → hasVal2 x v →
      (x.natAbs : Int) < (2 ^ (B + 8 * d) : Int) →
      x % (n256 : Int) ≠ 0 := by
    intro x v hBv hv hx
    apply hasVal2_not_dvd_n256 hv
    rcases hcase with hB1 | h255
    · have h1 : (2 ^ (B + 8 * d) : Int) ≤ (2 ^ 256 : Int) := pow2_mono hfit
      have h2 : (2 ^ 256 : Int) < 2 * (n256 : Int) := by exact_mod_cast pow256_lt_two_n256
      have h3 : (2 : Int) ≤ (2 ^ v : Int) := pow2_mono (by omega : 1 ≤ v)
      have h4 := Int.mul_le_mul_of_nonneg_right h3 (by decide : (0 : Int) ≤ (n256 : Int))
      omega
    · have h1 : (2 ^ (B + 8 * d) : Int) ≤ (2 ^ 255 : Int) := pow2_mono h255
      have h2 : (2 ^ 255 : Int) < (n256 : Int) := by exact_mod_cast (by decide : 2 ^ 255 < n256)
      have h3 : (1 : Int) ≤ (2 ^ v : Int) := Int.pow_pos (by decide)
      have h4 := Int.mul_le_mul_of_nonneg_right h3 (by decide : (0 : Int) ≤ (n256 : Int))
      omega
  have hstep0_abs : ((combSliceHi b B d (d - 1)).natAbs : Int) +
      ((combSliceLo b B d (d - 1)).natAbs : Int) < (2 ^ (B + 8 * d) : Int) := by
    have h0 := combSlice_step_abs_le b B d 0 (by omega)
    simp only [combSliceAccAux, Int.mul_zero, Int.natAbs_zero, Int.natCast_zero,
      Int.zero_add, Nat.sub_zero] at h0
    have hmon := pow2_mono (show B + 8 * d - (d - 1) ≤ B + 8 * d by omega)
    have hpos : (0 : Int) < (2 ^ B : Int) := Int.pow_pos (by decide)
    omega
  have hv0 := hasVal2_add_sub_gt (hhiV (d - 1)) (hloV (d - 1)) (by omega)
  have h0b := natAbs_add_sub_lt hstep0_abs
  refine ⟨⟨hbound _ B (Nat.le_refl B) hv0.1 h0b.1,
           hbound _ B (Nat.le_refl B) hv0.2 h0b.2⟩, ?_⟩
  intro n hn1 hnd
  dsimp only
  have habs := combSlice_step_abs_le b B d n hnd
  dsimp only at habs
  have hmon := pow2_mono (show B + 8 * d - (d - 1 - n) ≤ B + 8 * d by omega)
  have hpos : (0 : Int) < (2 ^ B : Int) := Int.pow_pos (by decide)
  have hlt : ((2 * combSliceAccAux b B d n).natAbs : Int) +
      ((combSliceHi b B d (d - 1 - n)).natAbs : Int) +
      ((combSliceLo b B d (d - 1 - n)).natAbs : Int) < (2 ^ (B + 8 * d) : Int) :=
    Int.lt_of_le_of_lt habs (Int.lt_of_lt_of_le (Int.sub_lt_self _ hpos) hmon)
  have h3b := natAbs_add3_lt hlt
  have hdblV := hasVal2_mul2 (haccV n hn1 (by omega))
  have hhi_res := hasVal2_add_sub_lt hdblV (hhiV (d - 1 - n)) (by omega)
  have hlo_res := hasVal2_add_sub_gt hhi_res.1 (hloV (d - 1 - n)) (by omega)
  exact ⟨hbound _ (B + 1) (by omega) hhi_res.1 h3b.1,
         hbound _ (B + 1) (by omega) hhi_res.2 h3b.2.1,
         hbound _ B (Nat.le_refl B) hlo_res.1 h3b.2.2.1,
         hbound _ B (Nat.le_refl B) hlo_res.2 h3b.2.2.2⟩

private theorem eq_one_of_odd_sub_even_eq_mul_n256 {k' : Nat} {x m : Int}
    (hodd : k' % 2 = 1) (hk_lt : k' < n256)
    (hsmall : 2 * (x.natAbs : Int) < (n256 : Int))
    (hm : (k' : Int) - 2 * x = (n256 : Int) * m) : m = 1 := by
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    simp at hm
    omega
  have hm_pos : 0 < m := by
    by_cases hneg : m ≤ -1
    · have := Int.mul_le_mul_of_nonneg_left hneg (by decide : (0 : Int) ≤ (n256 : Int))
      omega
    · omega
  have hm_le : m ≤ 1 := by
    by_cases hge2 : 2 ≤ m
    · have := Int.mul_le_mul_of_nonneg_left hge2 (by decide : (0 : Int) ≤ (n256 : Int))
      omega
    · omega
  omega

private theorem signed_lin3_bounds {s0 s1 s2 p1 p2 : Int}
    (h0 : -1 ≤ s0 ∧ s0 ≤ 1) (h1 : -1 ≤ s1 ∧ s1 ≤ 1) (h2 : -1 ≤ s2 ∧ s2 ≤ 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) :
    -(1 + p1 + p2) ≤ s0 + s1 * p1 + s2 * p2 ∧ s0 + s1 * p1 + s2 * p2 ≤ 1 + p1 + p2 := by
  have a1 := Int.mul_le_mul_of_nonneg_right h1.1 hp1
  have b1 := Int.mul_le_mul_of_nonneg_right h1.2 hp1
  have a2 := Int.mul_le_mul_of_nonneg_right h2.1 hp2
  have b2 := Int.mul_le_mul_of_nonneg_right h2.2 hp2
  omega

/-- **Theorem 2.1(b) — 1-Core `(B = 0, d = 32)` Complete Exception Freedom (Including `j = 0, lo(0)`
Bit-193 Borrow Contradiction, `P256_BIO_INVARIANTS.md` §2.3):**
For every `k ∈ [1, n256 - 1]` with odd-adjusted `k' = oddAdjustN256 k` and `b = combBits 256 k'`,
EVERY Step-0 `mmadd` and EVERY inner `hi(j)` and `lo(j)` `madd` for all `j ∈ {30, ..., 0}`
satisfies `P1 ≠ ±P2` modulo `n256`. -/
theorem comb1Core_exception_free {k : Nat} (hk1 : 1 ≤ k) (hk_lt : k < n256) :
    let k' := oddAdjustN256 k
    let b := combBits 256 k'
    ((combSliceHi b 0 32 31 + combSliceLo b 0 32 31) % (n256 : Int) ≠ 0 ∧
     (combSliceHi b 0 32 31 - combSliceLo b 0 32 31) % (n256 : Int) ≠ 0) ∧
    ∀ n, 1 ≤ n → n < 32 →
      let j := 31 - n
      let accDbl := 2 * combSliceAccAux b 0 32 n
      let accMid := accDbl + combSliceHi b 0 32 j
      (accDbl + combSliceHi b 0 32 j) % (n256 : Int) ≠ 0 ∧
      (accDbl - combSliceHi b 0 32 j) % (n256 : Int) ≠ 0 ∧
      (accMid + combSliceLo b 0 32 j) % (n256 : Int) ≠ 0 ∧
      (accMid - combSliceLo b 0 32 j) % (n256 : Int) ≠ 0 := by
  intro k' b
  have ⟨hodd, hk'1, hk'_lt, _⟩ := oddAdjustN256_spec hk1 hk_lt
  have ⟨hloV, hhiV, haccV⟩ := combSlice_val2 b 0 32 (by decide)
  have h255_lt_n : (2 ^ 255 : Int) < (n256 : Int) := by exact_mod_cast (by decide : 2 ^ 255 < n256)
  have h256_lt_2n : (2 ^ 256 : Int) < 2 * (n256 : Int) := by exact_mod_cast pow256_lt_two_n256
  have hstep0 : ((combSliceHi b 0 32 31).natAbs : Int) +
      ((combSliceLo b 0 32 31).natAbs : Int) < (2 ^ 255 : Int) := by
    have h0 : ((2 * combSliceAccAux b 0 32 0).natAbs : Int) +
        ((combSliceHi b 0 32 31).natAbs : Int) +
        ((combSliceLo b 0 32 31).natAbs : Int) ≤
        (2 ^ (0 + 8 * 32 - 31) : Int) - (2 ^ 0 : Int) :=
      combSlice_step_abs_le b 0 32 0 (by decide)
    simp only [combSliceAccAux, Int.mul_zero, Int.natAbs_zero, Int.natCast_zero,
      Int.zero_add] at h0
    have hmon := pow2_mono (show 0 + 8 * 32 - 31 ≤ 255 by decide)
    exact Int.lt_of_le_of_lt h0 (Int.lt_of_lt_of_le (Int.sub_lt_self _ Int.zero_lt_one) hmon)
  have hv0 := hasVal2_add_sub_gt (hhiV 31) (hloV 31) (by decide)
  have h0b := natAbs_add_sub_lt (Int.lt_trans hstep0 h255_lt_n)
  have hz0 : (n256 : Int) ≤ (2 ^ 0 : Int) * (n256 : Int) := Int.le_of_eq (Int.one_mul _).symm
  have hz1 : 2 * (n256 : Int) ≤ (2 ^ (0 + 1) : Int) * (n256 : Int) :=
    Int.le_of_eq (by rw [Int.pow_one])
  refine ⟨⟨hasVal2_not_dvd_n256 hv0.1 (Int.lt_of_lt_of_le h0b.1 hz0),
           hasVal2_not_dvd_n256 hv0.2 (Int.lt_of_lt_of_le h0b.2 hz0)⟩, ?_⟩
  intro n hn1 hnd
  dsimp only
  have habs := combSlice_step_abs_le b 0 32 n hnd
  dsimp only at habs
  have hdblV := hasVal2_mul2 (haccV n hn1 (Nat.le_of_lt hnd))
  have hhi_res := hasVal2_add_sub_lt hdblV (hhiV (31 - n)) (by decide)
  have hlo_res := hasVal2_add_sub_gt hhi_res.1 (hloV (31 - n)) (by decide)
  by_cases hlast : n = 31
  · subst hlast
    have habs256 : ((2 * combSliceAccAux b 0 32 31).natAbs : Int) +
        ((combSliceHi b 0 32 0).natAbs : Int) +
        ((combSliceLo b 0 32 0).natAbs : Int) < 2 * (n256 : Int) :=
      Int.lt_of_le_of_lt habs (Int.lt_trans (Int.sub_lt_self _ Int.zero_lt_one) h256_lt_2n)
    have h3b := natAbs_add3_lt habs256
    have hhi1 : (2 * combSliceAccAux b 0 32 31 + combSliceHi b 0 32 0) % (n256 : Int) ≠ 0 :=
      hasVal2_not_dvd_n256 hhi_res.1 (Int.lt_of_lt_of_le h3b.1 hz1)
    have hhi2 : (2 * combSliceAccAux b 0 32 31 - combSliceHi b 0 32 0) % (n256 : Int) ≠ 0 :=
      hasVal2_not_dvd_n256 hhi_res.2 (Int.lt_of_lt_of_le h3b.2.1 hz1)
    have hfinal : (2 * combSliceAccAux b 0 32 31 + combSliceHi b 0 32 0) + combSliceLo b 0 32 0 =
        (k' : Int) := by
      have h1 := comb1Core_reconstruct hk1 hk_lt
      dsimp only [combSliceScalar] at h1
      rw [combSliceAccAux_succ] at h1
      exact h1
    have hlo_add : (2 * combSliceAccAux b 0 32 31 + combSliceHi b 0 32 0 + combSliceLo b 0 32 0) %
        (n256 : Int) ≠ 0 := by
      rw [hfinal, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hk'_lt)]
      exact Int.ne_of_gt (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk'1))
    have hlo_sub : (2 * combSliceAccAux b 0 32 31 + combSliceHi b 0 32 0 - combSliceLo b 0 32 0) %
        (n256 : Int) ≠ 0 := by
      -- Bit-193 borrow contradiction!
      intro hmod0
      clear hstep0 h0b habs habs256 h3b hhi1 hhi2 hlo_add hloV hhiV haccV hdblV
        hhi_res hlo_res hv0 h255_lt_n h256_lt_2n hz0 hz1
      have hdiff : 2 * combSliceAccAux b 0 32 31 + combSliceHi b 0 32 0 - combSliceLo b 0 32 0 =
          (k' : Int) - 2 * combSliceLo b 0 32 0 := by omega
      rw [hdiff] at hmod0
      clear hfinal hdiff
      have hlo_bnd := combTooth4_abs_le b 0 64 0
      have hlo_eq : combSliceLo b 0 32 0 = combTooth4 b 0 64 0 := by
        simp [combSliceLo]
      have hsmall : 2 * ((combSliceLo b 0 32 0).natAbs : Int) < (n256 : Int) := by
        rw [hlo_eq]
        have hc : 2 * (1 + (2 ^ 64 : Int) + (2 ^ (2 * 64) : Int) + (2 ^ (3 * 64) : Int)) <
            (n256 : Int) := by
          exact_mod_cast (by decide : 2 * (1 + 2 ^ 64 + 2 ^ (2 * 64) + 2 ^ (3 * 64)) < n256)
        omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨m, hm⟩
      have hm1 := eq_one_of_odd_sub_even_eq_mul_n256 hodd hk'_lt hsmall hm
      rw [hm1, Int.mul_one, hlo_eq] at hm
      clear hlo_bnd hsmall hlo_eq hmod0 hm1
      -- Now k' - 2 * combTooth4 b 0 64 0 = n256, so combTooth4 < 0, forcing signedBit b 192 = -1
      have hsb : ∀ i, -1 ≤ signedBit b i ∧ signedBit b i ≤ 1 := fun i => by
        unfold signedBit natBit
        omega
      have hlo3 := signed_lin3_bounds (hsb 0) (hsb 64) (hsb 128)
        (Int.le_of_lt (Int.pow_pos (by decide) : (0 : Int) < 2 ^ 64))
        (Int.le_of_lt (Int.pow_pos (by decide) : (0 : Int) < 2 ^ 128))
      have ht_neg : combTooth4 b 0 64 0 < 0 := by omega
      have hs192_neg : signedBit b 192 = -1 := by
        unfold combTooth4 at ht_neg
        have hb192 : signedBit b 192 = 1 ∨ signedBit b 192 = -1 := by
          unfold signedBit natBit
          omega
        rcases hb192 with hpos | hneg
        · rw [show 0 + 0 + 3 * 64 = 192 from rfl, show 0 + 0 + 2 * 64 = 128 from rfl,
              show 0 + 0 + 64 = 64 from rfl, show 0 + 0 = 0 from rfl, hpos, Int.one_mul] at ht_neg
          have hbig : 1 + (2 ^ 64 : Int) + (2 ^ 128 : Int) < (2 ^ 192 : Int) := by
            exact_mod_cast (by decide : 1 + 2 ^ 64 + 2 ^ 128 < 2 ^ 192)
          omega
        · exact hneg
      -- Bounds on k' = n256 + 2 * combTooth4 when s_192 = -1 force bit 193 of k' to be 1!
      have h2_193 : (2 ^ 193 : Int) = 2 * (2 ^ 192 : Int) := by
        rw [Int.pow_succ]
        omega
      have hk'_range :
          (n256 : Int) - (2 ^ 193 : Int) - 2 * (1 + (2 ^ 64 : Int) + (2 ^ 128 : Int)) ≤ (k' : Int) ∧
          (k' : Int) ≤ (n256 : Int) - (2 ^ 193 : Int) +
            2 * (1 + (2 ^ 64 : Int) + (2 ^ 128 : Int)) := by
        have ht_eq : combTooth4 b 0 64 0 =
            signedBit b 0 + signedBit b 64 * (2 ^ 64 : Int) +
              signedBit b 128 * (2 ^ 128 : Int) - (2 ^ 192 : Int) := by
          unfold combTooth4
          rw [show 0 + 0 + 3 * 64 = 192 from rfl, show 0 + 0 + 2 * 64 = 128 from rfl,
              show 0 + 0 + 64 = 64 from rfl, show 0 + 0 = 0 from rfl, hs192_neg]
          omega
        omega
      have hk'_bit193 : (k' / 2 ^ 193) % 2 = 1 := by
        have hloN : n256 - 2 ^ 193 - 2 * (1 + 2 ^ 64 + 2 ^ 128) ≤ k' := by
          have hle1 : 2 ^ 193 ≤ n256 := by decide
          have hle2 : 2 * (1 + 2 ^ 64 + 2 ^ 128) ≤ n256 - 2 ^ 193 := by decide
          have hcast : ((n256 - 2 ^ 193 - 2 * (1 + 2 ^ 64 + 2 ^ 128) : Nat) : Int) =
              (n256 : Int) - (2 ^ 193 : Int) - 2 * (1 + (2 ^ 64 : Int) + (2 ^ 128 : Int)) := by
            rw [Int.natCast_sub hle2, Int.natCast_sub hle1]
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
            rfl
          exact Int.ofNat_le.mp (hcast.symm ▸ hk'_range.1)
        have hhiN : k' ≤ n256 - 2 ^ 193 + 2 * (1 + 2 ^ 64 + 2 ^ 128) := by
          have hle1 : 2 ^ 193 ≤ n256 := by decide
          have hcast : ((n256 - 2 ^ 193 + 2 * (1 + 2 ^ 64 + 2 ^ 128) : Nat) : Int) =
              (n256 : Int) - (2 ^ 193 : Int) + 2 * (1 + (2 ^ 64 : Int) + (2 ^ 128 : Int)) := by
            simp only [Int.natCast_add, Int.natCast_sub hle1, Int.natCast_mul, Int.natCast_pow]
            rfl
          exact Int.ofNat_le.mp (hcast.symm ▸ hk'_range.2)
        have hq_lo : (n256 - 2 ^ 193 - 2 * (1 + 2 ^ 64 + 2 ^ 128)) / 2 ^ 193 =
            0x7fffffff7fffffff := by decide
        have hq_hi : (n256 - 2 ^ 193 + 2 * (1 + 2 ^ 64 + 2 ^ 128)) / 2 ^ 193 =
            0x7fffffff7fffffff := by decide
        have hle1 : (n256 - 2 ^ 193 - 2 * (1 + 2 ^ 64 + 2 ^ 128)) / 2 ^ 193 ≤ k' / 2 ^ 193 :=
          Nat.div_le_div_right hloN
        have hle2 : k' / 2 ^ 193 ≤ (n256 - 2 ^ 193 + 2 * (1 + 2 ^ 64 + 2 ^ 128)) / 2 ^ 193 :=
          Nat.div_le_div_right hhiN
        rw [hq_lo] at hle1
        rw [hq_hi] at hle2
        have hqeq : k' / 2 ^ 193 = 0x7fffffff7fffffff := Nat.le_antisymm hle2 hle1
        rw [hqeq]
      have hb192_1 : natBit b 192 = 1 := by
        unfold natBit b combBits
        have hsplit : (k' / 2 + 2 ^ 255) / 2 ^ 192 = k' / 2 ^ 193 + 2 ^ 63 := by
          have h1 : 2 ^ 255 = 2 ^ 63 * 2 ^ 192 := by decide
          have h2 : 2 * 2 ^ 192 = 2 ^ 193 := by decide
          rw [h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 192), Nat.div_div_eq_div_mul, h2]
        rw [hsplit, Nat.add_mod, show 2 ^ 63 % 2 = 0 by decide, Nat.add_zero, Nat.mod_mod]
        exact hk'_bit193
      unfold signedBit at hs192_neg
      omega
    exact ⟨hhi1, hhi2, hlo_add, hlo_sub⟩
  · have hj_le255 : 0 + 8 * 32 - (31 - n) ≤ 255 := by
      clear hstep0 h0b habs
      omega
    have hmon := pow2_mono hj_le255
    have habs_n : ((2 * combSliceAccAux b 0 32 n).natAbs : Int) +
        ((combSliceHi b 0 32 (31 - n)).natAbs : Int) +
        ((combSliceLo b 0 32 (31 - n)).natAbs : Int) < (n256 : Int) :=
      Int.lt_of_le_of_lt habs
        (Int.lt_trans (Int.lt_of_lt_of_le (Int.sub_lt_self _ Int.zero_lt_one) hmon) h255_lt_n)
    have h3b := natAbs_add3_lt habs_n
    have hn_lt_2n : (n256 : Int) < 2 * (n256 : Int) := by
      exact_mod_cast (by decide : n256 < 2 * n256)
    have h3b2 := natAbs_add3_lt (Int.lt_trans habs_n hn_lt_2n)
    exact ⟨hasVal2_not_dvd_n256 hhi_res.1 (Int.lt_of_lt_of_le h3b2.1 hz1),
           hasVal2_not_dvd_n256 hhi_res.2 (Int.lt_of_lt_of_le h3b2.2.1 hz1),
           hasVal2_not_dvd_n256 hlo_res.1 (Int.lt_of_lt_of_le h3b.2.2.1 hz0),
           hasVal2_not_dvd_n256 hlo_res.2 (Int.lt_of_lt_of_le h3b.2.2.2 hz0)⟩

/-- **Theorem 2.1(c) — Level-1 Merge Exception Freedom (4-Core `Q0+Q1`, `Q2+Q3`; 3-Core `Q0+Q1`):**
Every Level-1 XYZZ addition satisfies `S_a ± S_b ≢ 0 (mod n256)`. -/
theorem combL1_merges_exception_free (b : Nat) :
    -- 4-core L1 `Q0 + Q1` (`B=0,d=8` + `B=64,d=8`)
    ((combSliceScalar b 0 8 + combSliceScalar b 64 8) % (n256 : Int) ≠ 0 ∧
     (combSliceScalar b 0 8 - combSliceScalar b 64 8) % (n256 : Int) ≠ 0) ∧
    -- 4-core L1 `Q2 + Q3` (`B=128,d=8` + `B=192,d=8`)
    ((combSliceScalar b 128 8 + combSliceScalar b 192 8) % (n256 : Int) ≠ 0 ∧
     (combSliceScalar b 128 8 - combSliceScalar b 192 8) % (n256 : Int) ≠ 0) ∧
    -- 3-core L1 `Q0 + Q1` (`B=0,d=11` + `B=88,d=11`)
    ((combSliceScalar b 0 11 + combSliceScalar b 88 11) % (n256 : Int) ≠ 0 ∧
     (combSliceScalar b 0 11 - combSliceScalar b 88 11) % (n256 : Int) ≠ 0) := by
  have hv := fun B d (hd : 2 ≤ d) => (combSlice_val2 b B d hd).2.2 d (by omega) (Nat.le_refl d)
  have habs : ∀ B d, ((combSliceScalar b B d).natAbs : Int) < (2 ^ (B + 8 * d) : Int) := by
    intro B d
    rw [combSliceScalar_eq_range]
    have h := sumSignedRange_abs_le_diff b B (8 * d)
    have hpos : (0 : Int) < (2 ^ B : Int) := Int.pow_pos (by decide)
    omega
  have h4_01 := hasVal2_add_sub_lt (hv 0 8 (by decide)) (hv 64 8 (by decide)) (by decide)
  have h4_23 := hasVal2_add_sub_lt (hv 128 8 (by decide)) (hv 192 8 (by decide)) (by decide)
  have h3_01 := hasVal2_add_sub_lt (hv 0 11 (by decide)) (hv 88 11 (by decide)) (by decide)
  have c1 : (2 ^ 64 : Int) + (2 ^ 128 : Int) < (n256 : Int) := by
    exact_mod_cast (by decide : 2 ^ 64 + 2 ^ 128 < n256)
  have c2 : (2 ^ 192 : Int) + (2 ^ 256 : Int) < (2 ^ 128 : Int) * (n256 : Int) := by
    have h1 : (2 ^ 192 : Int) + (2 ^ 256 : Int) < 2 * (2 ^ 256 : Int) := by
      exact_mod_cast (by decide : 2 ^ 192 + 2 ^ 256 < 2 * 2 ^ 256)
    have h2 : 2 * (2 ^ 256 : Int) < (2 ^ 128 : Int) * (n256 : Int) := by
      have hn : (2 ^ 255 : Int) < (n256 : Int) := by exact_mod_cast (by decide : 2 ^ 255 < n256)
      have hmul := Int.mul_lt_mul_of_pos_left hn
        (Int.pow_pos (by decide) : (0 : Int) < (2 ^ 128 : Int))
      have hp : (2 ^ 128 : Int) * (2 ^ 255 : Int) = (2 ^ 383 : Int) := by
        rw [← Int.pow_add]
      have hcmp : 2 * (2 ^ 256 : Int) ≤ (2 ^ 383 : Int) := by
        have h257 : 2 * (2 ^ 256 : Int) = (2 ^ 257 : Int) := by
          rw [Int.pow_succ]
          omega
        rw [h257]
        exact pow2_mono (by decide : 257 ≤ 383)
      omega
    omega
  have c3 : (2 ^ 88 : Int) + (2 ^ 176 : Int) < (n256 : Int) := by
    exact_mod_cast (by decide : 2 ^ 88 + 2 ^ 176 < n256)
  have b4_01 := natAbs_add_sub_lt (Int.lt_trans (Int.add_lt_add (habs 0 8) (habs 64 8)) c1)
  have b4_23 := natAbs_add_sub_lt (Int.lt_trans (Int.add_lt_add (habs 128 8) (habs 192 8)) c2)
  have b3_01 := natAbs_add_sub_lt (Int.lt_trans (Int.add_lt_add (habs 0 11) (habs 88 11)) c3)
  exact ⟨⟨hasVal2_not_dvd_n256 h4_01.1 (by simpa using b4_01.1),
          hasVal2_not_dvd_n256 h4_01.2 (by simpa using b4_01.2)⟩,
         ⟨hasVal2_not_dvd_n256 h4_23.1 b4_23.1,
          hasVal2_not_dvd_n256 h4_23.2 b4_23.2⟩,
         ⟨hasVal2_not_dvd_n256 h3_01.1 (by simpa using b3_01.1),
          hasVal2_not_dvd_n256 h3_01.2 (by simpa using b3_01.2)⟩⟩

/-! ## 5. Unique Root-Merge Doubling Collision & Parallel Guard Completeness (§2.4) -/

/-- Exact unique odd root-merge doubling collision scalar for 4-core (`s = 128`). -/
def kColl4cOdd : Nat := 0xffffffff00000000fffffffffffffffe4319055258e8617b0c46353d039cdaaf

/-- Exact unique even partner for 4-core (`k_even = n256 - kColl4cOdd`). -/
def kColl4cEven : Nat := 0x0000000000000000000000000000000179cdf55b4e2f3d09e7739585f8c64aa2

/-- Exact unique odd root-merge doubling collision scalar for 3-core (`s = 176`). -/
def kColl3cOdd : Nat := 0xffffffff00000000fffe0000000000004319055258e8617b0c46353d039cdaaf

/-- Exact unique even partner for 3-core (`k_even = n256 - kColl3cOdd`). -/
def kColl3cEven : Nat := 0x00000000000000000001ffffffffffff79cdf55b4e2f3d09e7739585f8c64aa2

theorem kColl4c_formula :
    kColl4cOdd = n256 - 2 * (n256 % 2 ^ 128) ∧ kColl4cOdd + kColl4cEven = n256 := by decide

theorem kColl3c_formula :
    kColl3cOdd = n256 - 2 * (n256 % 2 ^ 176) ∧ kColl3cOdd + kColl3cEven = n256 := by decide

/-- **Section 2.4 Master Theorem — Root-Merge Non-Inverse & Unique Doubling Collision:**
For split bit `s ∈ {128, 176}` and any odd scalar `k' ∈ [1, n256 - 1]` with `b = combBits 256 k'`,
`S_lo = sumSignedRange b 0 s`, and `S_hi = sumSignedRange b s (256 - s)`:
1. `(S_hi + S_lo) % n256 ≠ 0` (so `P1 ≠ -P2` ALWAYS — root merge can NEVER produce `O`), and
2. `(S_hi - S_lo) % n256 = 0 ↔ k' = n256 - 2 * (n256 % 2^s)` (unique doubling collision!). -/
theorem rootMerge_collision_iff {s k' : Nat} (hs : s = 128 ∨ s = 176)
    (hodd : k' % 2 = 1) (hk1 : 1 ≤ k') (hk_lt : k' < n256) :
    let b := combBits 256 k'
    let sLo := sumSignedRange b 0 s
    let sHi := sumSignedRange b s (256 - s)
    (sHi + sLo) % (n256 : Int) ≠ 0 ∧
    ((sHi - sLo) % (n256 : Int) = 0 ↔ k' = n256 - 2 * (n256 % 2 ^ s)) := by
  dsimp only
  let b := combBits 256 k'
  let sLo := sumSignedRange b 0 s
  let sHi := sumSignedRange b s (256 - s)
  have hk_lt256 : k' < 2 ^ 256 := Nat.lt_trans hk_lt n256_lt_pow256
  have hsum : sLo + sHi = (k' : Int) := by
    have h1 := sumSignedRange_add_aux b 0 s (256 - s)
    rw [Nat.zero_add, show s + (256 - s) = 256 by omega, sumSignedRange_zero_eq] at h1
    rw [← h1]
    exact signedBit_reconstruct 256 k' (by decide) hodd hk_lt256
  have hno_inv : (sHi + sLo) % (n256 : Int) ≠ 0 := by
    rw [Int.add_comm, hsum, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  refine ⟨hno_inv, ?_⟩
  -- Key exact identity: `sLo = (k' % 2^(s+1)) - 2^s`!
  have hsLo_eq : sLo = ((k' % 2 ^ (s + 1) : Nat) : Int) - (2 ^ s : Int) := by
    change sumSignedRange b 0 s = _
    rw [sumSignedRange_zero_eq, sumSignedBits_eq]
    have hb_mod : b % 2 ^ s = (k' / 2) % 2 ^ s := by
      unfold b combBits
      have hdvd : 2 ^ s ∣ 2 ^ 255 := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨c, hc⟩
      rw [hc, Nat.add_mul_mod_self_left]
    rw [hb_mod]
    have hmod_step : 2 * ((k' / 2) % 2 ^ s) + 1 = k' % 2 ^ (s + 1) := by
      have h2s : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2s, Nat.mod_mul, hodd]
      omega
    omega
  have hsLo_abs : (sLo.natAbs : Int) < (2 ^ s : Int) := by
    have := sumSignedRange_abs_lt b 0 s
    simpa using this
  have h2s1_lt_n : (2 ^ (s + 1) : Int) < (n256 : Int) := by
    rcases hs with rfl | rfl
    · exact_mod_cast (by decide : 2 ^ 129 < n256)
    · exact_mod_cast (by decide : 2 ^ 177 < n256)
  have hn_bit_s : n256 % 2 ^ (s + 1) = 2 ^ s + n256 % 2 ^ s := by
    rcases hs with rfl | rfl <;> decide
  have hdiff : sHi - sLo = (k' : Int) - 2 * sLo := by omega
  rw [hdiff]
  constructor
  · intro hmod0
    rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨m, hm⟩
    have h2s : (2 ^ (s + 1) : Int) = 2 * (2 ^ s : Int) := by
      rw [Int.pow_succ]
      omega
    have hm1 := eq_one_of_odd_sub_even_eq_mul_n256 hodd hk_lt (by omega) hm
    rw [hm1, Int.mul_one, hsLo_eq] at hm
    -- Now `k' - 2 * (k' % 2^(s+1) - 2^s) = n256`, and `k' < n256` implies `k' % 2^(s+1) < 2^s`.
    have h2s_cast : ((2 ^ s : Nat) : Int) = (2 ^ s : Int) := Int.natCast_pow 2 s
    have h2s1_cast : ((2 ^ (s + 1) : Nat) : Int) = (2 ^ (s + 1) : Int) := Int.natCast_pow 2 (s + 1)
    have hrem_lt : k' % 2 ^ (s + 1) < 2 ^ s := by omega
    have hnat : k' + 2 ^ (s + 1) = n256 + 2 * (k' % 2 ^ (s + 1)) := by omega
    have hmod_eq : (n256 + 2 * (k' % 2 ^ (s + 1))) % 2 ^ (s + 1) = k' % 2 ^ (s + 1) := by
      rw [← hnat, Nat.add_mod_right]
    have hrem_val : k' % 2 ^ (s + 1) = 2 ^ s - n256 % 2 ^ s := by
      have h1 : (n256 % 2 ^ (s + 1) + 2 * (k' % 2 ^ (s + 1))) % 2 ^ (s + 1) =
          k' % 2 ^ (s + 1) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact hmod_eq
      rw [hn_bit_s] at h1
      have h2sN : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      have hn_lt : n256 % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
      by_cases hge : 2 ^ (s + 1) ≤ 2 ^ s + n256 % 2 ^ s + 2 * (k' % 2 ^ (s + 1))
      · rw [Nat.mod_eq_sub_mod hge] at h1
        by_cases hge2 : 2 ^ (s + 1) ≤ 2 ^ s + n256 % 2 ^ s + 2 * (k' % 2 ^ (s + 1)) - 2 ^ (s + 1)
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1
        omega
    omega
  · intro hkEq
    subst hkEq
    have hrem_val : (n256 - 2 * (n256 % 2 ^ s)) % 2 ^ (s + 1) = 2 ^ s - n256 % 2 ^ s := by
      rcases hs with rfl | rfl <;> decide
    have h2s : (2 ^ (s + 1) : Int) = 2 * (2 ^ s : Int) := by
      rw [Int.pow_succ]
      omega
    have hle : 2 * (n256 % 2 ^ s) ≤ n256 := by rcases hs with rfl | rfl <;> decide
    have hn_lt : n256 % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
    have hval : ((n256 - 2 * (n256 % 2 ^ s) : Nat) : Int) - 2 * sLo = (n256 : Int) := by
      rw [hsLo_eq, hrem_val, Int.natCast_sub hle, Int.natCast_sub (Nat.le_of_lt hn_lt)]
      push_cast
      omega
    rw [hval, Int.emod_self]

/-- **Headline Theorem (Parallel Root-Merge Guard Completeness, §2.4):**
When `P1` represents `(x1, y1)` and `P2` represents `(x2, y2)` with `P1` and `P2` canonical
XYZZ outputs of the root merge (`feFreeze (xyzzAdd P1 P2).ZZ = 0`), the zero-test fires iff
`x1 % p256 = x2 % p256`, and `xyzzDblXzz P2` produces the exact `(X, ZZ)` of `2 · P2`. -/
theorem rootMerge_guard_complete {P1 P2 : XyzzPt} {x1 y1 x2 y2 : Nat}
    (h1 : P1.representsAff x1 y1) (h2 : P2.representsAff x2 y2) :
    (feFreeze (xyzzAdd P1 P2).ZZ = 0 ↔ x1 % p256 = x2 % p256) ∧
    xyzzDblXzz P2 = ((xyzzDbl P2).X, (xyzzDbl P2).ZZ) := by
  have hlt : (xyzzAdd P1 P2).ZZ < 2 ^ 256 :=
    Nat.lt_trans (Nat.mod_lt _ p256_pos) p256_lt_pow256
  rw [(feFreeze_spec hlt).1]
  exact ⟨xyzzAdd_zz_zero_iff h1 h2, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
