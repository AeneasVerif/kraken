/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.FieldKernels

/-!
# Shared Relocatable NIST P-256 Montgomery Reduction & Multiplication Kernels
(`P256.Subr.MontKernels`)

Verifies the shared, relocatable pure-RV32IMC + `{x26, x27}` P-256 Montgomery reduction,
multiplication, and order-`n` subtraction/selection subroutines ONCE over
`Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) + `Kraken.SeparationMem` + `P256FieldMath` +
`LimbGrind.mont_cancel_mod` (`<= std3`, zero `sorry`, zero `simp` bombs), with 1-line `by decide`
`SubImageAt` certificates into concrete `ImageDataP256` binaries:

1. **`.Lmont_red8_lazy` (468 B body + 4 B tail-jump, 7 binaries!):** 1-pass 0-mul P-256
   Montgomery reduction `T[0..15] ↦ (T · 2⁻²⁵⁶) mod p256 ∈ [0, 2^256)` shared across
   `ecdh_3core_c0..2`, `ecdh_4core_c0,c1,c3`, and `verify_1core`.
2. **`sub8_buf` (38 B) & `csel8` (26 B) (`csub_n` primitives, `4core_c2` & `3core_c2`):**
   constant-time 8-limb borrow subtraction and masked word selection via `Kraken.tailrec_loop`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

local macro "ralu_norm" : tactic =>
  `(tactic| (try dsimp only; dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set,
    blockByteSize, aluBlockLeak]; try dsimp only))

local macro "bind_eq " h:ident x:ident " := " t:term : tactic =>
  `(tactic| (obtain ⟨$x, $h⟩ : ∃ v, $t = v := ⟨_, rfl⟩; rw [$h:term]))

local macro "bind_ult " h:ident x:ident " := " a:term "," b:term : tactic =>
  `(tactic| (obtain ⟨$x, $h⟩ : ∃ v, cond (($a : BitVec 32).ult $b) 1#32 0#32 = v := ⟨_, rfl⟩
             rw [$h:term]))

private theorem bv32_xori_neg1_add (v : BitVec 32) :
    (v ^^^ ((-1 : Int64).toBitVec.setWidth 32)).toNat + v.toNat + 1 = 2 ^ 32 := by
  have h1 : v ^^^ ((-1 : Int64).toBitVec.setWidth 32) = ~~~v := by
    change v ^^^ BitVec.allOnes 32 = ~~~v
    exact BitVec.xor_allOnes
  rw [h1, BitVec.toNat_not]
  have := v.isLt; omega

private theorem p256_add_224_1 : p256 + 2 ^ 224 + 1 = 2 ^ 256 + 2 ^ 192 + 2 ^ 96 := by
  rw [p256_formula]

private theorem p256_plus1_lt : 2 ^ 256 + p256 + 1 < 2 * 2 ^ 256 := by
  rw [p256_formula]; decide

private theorem montRed8_sum_lt {t m : Nat} (hm : m < 2 ^ 256)
    (ht : t < 2 ^ 256 * (2 ^ 256 + p256 - (2 ^ 256 - 1) * p256 / 2 ^ 256) ∨
      t ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1)) :
    t + m * p256 < 2 * 2 ^ 512 := by
  have hpLt := p256_lt_pow256
  have hMbound : m * p256 ≤ (2 ^ 256 - 1) * p256 := Nat.mul_le_mul_right p256 (by omega)
  rcases ht with hT1 | hT2
  · have hdm := Nat.div_add_mod ((2 ^ 256 - 1) * p256) (2 ^ 256)
    have hml := Nat.mod_lt ((2 ^ 256 - 1) * p256) (by decide : 0 < 2 ^ 256)
    have hqle : (2 ^ 256 - 1) * p256 / 2 ^ 256 ≤ p256 := by
      have : (2 ^ 256 - 1) * p256 < 2 ^ 256 * p256 :=
        Nat.mul_lt_mul_of_pos_right (by omega) p256_pos
      omega
    have hmul1 : 2 ^ 256 * (2 ^ 256 + p256 - (2 ^ 256 - 1) * p256 / 2 ^ 256) +
        2 ^ 256 * ((2 ^ 256 - 1) * p256 / 2 ^ 256) = 2 ^ 256 * (2 ^ 256 + p256) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hmul2 : 2 ^ 256 * (2 ^ 256 + p256 + 1) < 2 ^ 256 * (2 * 2 ^ 256) :=
      Nat.mul_lt_mul_of_pos_left p256_plus1_lt (by decide)
    have hmul3 : 2 ^ 256 * (2 ^ 256 + p256) + 2 ^ 256 = 2 ^ 256 * (2 ^ 256 + p256 + 1) := by
      symm; rw [Nat.mul_add, Nat.mul_one]
    omega
  · have h1 : (2 ^ 256 - 1) * (2 ^ 256 - 1) < 2 ^ 256 * 2 ^ 256 :=
      Nat.mul_lt_mul'' (by omega) (by omega)
    have h2 : (2 ^ 256 - 1) * p256 < 2 ^ 256 * 2 ^ 256 :=
      Nat.mul_lt_mul'' (by omega) hpLt
    omega

private theorem bv32_add3_carry_nat {a b c s1 c1 s2 c2 cout : BitVec 32}
    (hs1 : a + b = s1) (hc1 : cond (s1.ult b) 1#32 0#32 = c1)
    (hs2 : s1 + c = s2) (hc2 : cond (s2.ult c) 1#32 0#32 = c2) (hco : c2 + c1 = cout) :
    s2.toNat + 2 ^ 32 * cout.toNat = a.toNat + b.toNat + c.toNat ∧ cout.toNat ≤ 2 := by
  subst hs1 hc1 hs2 hc2 hco
  have ⟨h1, k1⟩ := bv32_add_carry_nat a b
  have ⟨h2, k2⟩ := bv32_add_carry_nat (a + b) c
  have he := bv32_add_toNat_of_lt (a := cond ((a + b + c).ult c) 1#32 0#32)
    (b := cond ((a + b).ult b) 1#32 0#32) (by omega)
  omega

private theorem bv32_add_step_acc {s a s' k c c' : BitVec 32} {cap : Nat}
    (hc : c.toNat ≤ cap) (hcap : cap + 1 < 2 ^ 32)
    (hs' : s + a = s') (hk : cond (s'.ult a) 1#32 0#32 = k) (hc' : c + k = c') :
    s'.toNat + 2 ^ 32 * c'.toNat = s.toNat + a.toNat + 2 ^ 32 * c.toNat ∧ c'.toNat ≤ cap + 1 := by
  have ⟨h1, h2⟩ := bv32_add_carry_nat s a
  rw [hs', hk] at h1 h2
  have he := hc' ▸ bv32_add_toNat_of_lt (a := c) (b := k) (by omega)
  omega

private theorem bv32_add_step_acc_comm {a s s' k c c' : BitVec 32} {cap : Nat}
    (hc : c.toNat ≤ cap) (hcap : cap + 1 < 2 ^ 32)
    (hs' : a + s = s') (hk : cond (s'.ult s) 1#32 0#32 = k) (hc' : c + k = c') :
    s'.toNat + 2 ^ 32 * c'.toNat = a.toNat + s.toNat + 2 ^ 32 * c.toNat ∧ c'.toNat ≤ cap + 1 := by
  have ⟨h1, h2⟩ := bv32_add_carry_nat a s
  rw [hs', hk] at h1 h2
  have he := hc' ▸ bv32_add_toNat_of_lt (a := c) (b := k) (by omega)
  omega

private theorem bv32_add5_acc_nat {t cin a1 a2 a3 a4 s0 k0 s1 k1 c1 s2 k2 c2 s3 k3 c3 s4 k4 c4 :
    BitVec 32}
    (hs0 : t + cin = s0) (hk0 : cond (s0.ult cin) 1#32 0#32 = k0)
    (hs1 : s0 + a1 = s1) (hk1 : cond (s1.ult a1) 1#32 0#32 = k1) (hc1 : k0 + k1 = c1)
    (hs2 : s1 + a2 = s2) (hk2 : cond (s2.ult a2) 1#32 0#32 = k2) (hc2 : c1 + k2 = c2)
    (hs3 : s2 + a3 = s3) (hk3 : cond (s3.ult a3) 1#32 0#32 = k3) (hc3 : c2 + k3 = c3)
    (hs4 : a4 + s3 = s4) (hk4 : cond (s4.ult s3) 1#32 0#32 = k4) (hc4 : c3 + k4 = c4) :
    s4.toNat + 2 ^ 32 * c4.toNat =
      t.toNat + cin.toNat + a1.toNat + a2.toNat + a3.toNat + a4.toNat ∧ c4.toNat ≤ 5 := by
  have ⟨h0, b0⟩ := bv32_add_carry_nat t cin; rw [hs0, hk0] at h0 b0
  have ⟨h1, b1⟩ := bv32_add_step_acc b0 (by omega) hs1 hk1 hc1
  have ⟨h2, b2⟩ := bv32_add_step_acc b1 (by omega) hs2 hk2 hc2
  have ⟨h3, b3⟩ := bv32_add_step_acc b2 (by omega) hs3 hk3 hc3
  have ⟨h4, b4⟩ := bv32_add_step_acc_comm b3 (by omega) hs4 hk4 hc4
  omega

private theorem bv32_add4_acc_nat {t cin a1 a2 a3 s0 k0 s1 k1 c1 s2 k2 c2 s3 k3 c3 : BitVec 32}
    (hs0 : t + cin = s0) (hk0 : cond (s0.ult cin) 1#32 0#32 = k0)
    (hs1 : s0 + a1 = s1) (hk1 : cond (s1.ult a1) 1#32 0#32 = k1) (hc1 : k0 + k1 = c1)
    (hs2 : s1 + a2 = s2) (hk2 : cond (s2.ult a2) 1#32 0#32 = k2) (hc2 : c1 + k2 = c2)
    (hs3 : a3 + s2 = s3) (hk3 : cond (s3.ult s2) 1#32 0#32 = k3) (hc3 : c2 + k3 = c3) :
    s3.toNat + 2 ^ 32 * c3.toNat =
      t.toNat + cin.toNat + a1.toNat + a2.toNat + a3.toNat ∧ c3.toNat ≤ 4 := by
  have ⟨h0, b0⟩ := bv32_add_carry_nat t cin; rw [hs0, hk0] at h0 b0
  have ⟨h1, b1⟩ := bv32_add_step_acc b0 (by omega) hs1 hk1 hc1
  have ⟨h2, b2⟩ := bv32_add_step_acc b1 (by omega) hs2 hk2 hc2
  have ⟨h3, b3⟩ := bv32_add_step_acc_comm b2 (by omega) hs3 hk3 hc3
  omega

private theorem bv32_add3_acc_nat {t cin a1 a2 s0 k0 s1 k1 c1 s2 k2 c2 : BitVec 32}
    (hs0 : t + cin = s0) (hk0 : cond (s0.ult cin) 1#32 0#32 = k0)
    (hs1 : s0 + a1 = s1) (hk1 : cond (s1.ult a1) 1#32 0#32 = k1) (hc1 : k0 + k1 = c1)
    (hs2 : a2 + s1 = s2) (hk2 : cond (s2.ult s1) 1#32 0#32 = k2) (hc2 : c1 + k2 = c2) :
    s2.toNat + 2 ^ 32 * c2.toNat = t.toNat + cin.toNat + a1.toNat + a2.toNat ∧ c2.toNat ≤ 3 := by
  have ⟨h0, b0⟩ := bv32_add_carry_nat t cin; rw [hs0, hk0] at h0 b0
  have ⟨h1, b1⟩ := bv32_add_step_acc b0 (by omega) hs1 hk1 hc1
  have ⟨h2, b2⟩ := bv32_add_step_acc_comm b1 (by omega) hs2 hk2 hc2
  omega

private theorem bv32_montL6_carry_nat {l6 m3 l0 c6 m6a c6a m6b c6b c6ab m6 c6c c7 : BitVec 32}
    (hm6a : l6 + m3 = m6a) (hc6a : cond (m6a.ult m3) 1#32 0#32 = c6a)
    (hm6b : m6a + l0 = m6b) (hc6b : cond (m6b.ult l0) 1#32 0#32 = c6b)
    (hc6ab : c6a + c6b = c6ab) (hm6e : m6b + c6 = m6)
    (hc6c : cond (m6.ult c6) 1#32 0#32 = c6c) (hc7e : c6c + c6ab = c7) :
    m6.toNat + 2 ^ 32 * c7.toNat = l6.toNat + m3.toNat + l0.toNat + c6.toNat := by
  have ⟨a1, ka1⟩ := bv32_add_carry_nat l6 m3; rw [hm6a, hc6a] at a1 ka1
  have ⟨a2, ka2⟩ := bv32_add_carry_nat m6a l0; rw [hm6b, hc6b] at a2 ka2
  have eab : c6ab.toNat = c6a.toNat + c6b.toNat := hc6ab ▸ bv32_add_toNat_of_lt (by omega)
  have ⟨a3, ka3⟩ := bv32_add_carry_nat m6b c6; rw [hm6e, hc6c] at a3 ka3
  have ec7 : c7.toNat = c6c.toNat + c6ab.toNat := hc7e ▸ bv32_add_toNat_of_lt (by omega)
  omega

private theorem bv32_montL7_carry_nat
    {l7 l0 m4 l1 c7 m7a b70 c70 m7b c7a c7s1 m7c c7b c7s2 m7 c7c c8in : BitVec 32}
    (hm7a : l7 - l0 = m7a) (hb70 : cond (l7.ult l0) 1#32 0#32 = b70)
    (hc70 : b70 ^^^ (1 : Int64).toBitVec.setWidth 32 = c70)
    (hm7b : m7a + m4 = m7b) (hc7a : cond (m7b.ult m4) 1#32 0#32 = c7a)
    (hc7s1 : c70 + c7a = c7s1) (hm7c : m7b + l1 = m7c)
    (hc7b : cond (m7c.ult l1) 1#32 0#32 = c7b) (hc7s2 : c7s1 + c7b = c7s2)
    (hm7e : m7c + c7 = m7) (hc7c : cond (m7.ult c7) 1#32 0#32 = c7c)
    (hc8in : c7c + c7s2 = c8in) :
    m7.toNat + l0.toNat + 2 ^ 32 * c8in.toNat =
      l7.toNat + 2 ^ 32 + m4.toNat + l1.toNat + c7.toNat := by
  have ⟨sb, ksb⟩ := bv32_sub_borrow_nat l7 l0; rw [hm7a, hb70] at sb; rw [hb70] at ksb
  have hc70n : c70.toNat = 1 - b70.toNat := by
    rw [← hc70, show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl]
    have : b70.toNat = 0 ∨ b70.toNat = 1 := by omega
    rcases this with h0 | h1
    · rw [BitVec.eq_of_toNat_eq (x := b70) (y := 0#32) h0]; decide
    · rw [BitVec.eq_of_toNat_eq (x := b70) (y := 1#32) h1]; decide
  have ⟨a1, ka1⟩ := bv32_add_carry_nat m7a m4; rw [hm7b, hc7a] at a1 ka1
  have es1 : c7s1.toNat = c70.toNat + c7a.toNat := hc7s1 ▸ bv32_add_toNat_of_lt (by omega)
  have ⟨a2, ka2⟩ := bv32_add_carry_nat m7b l1; rw [hm7c, hc7b] at a2 ka2
  have es2 : c7s2.toNat = c7s1.toNat + c7b.toNat := hc7s2 ▸ bv32_add_toNat_of_lt (by omega)
  have ⟨a3, ka3⟩ := bv32_add_carry_nat m7c c7; rw [hm7e, hc7c] at a3 ka3
  have ec8 : c8in.toNat = c7c.toNat + c7s2.toNat := hc8in ▸ bv32_add_toNat_of_lt (by omega)
  omega

private theorem bv32_sbb_limb_nat (a b bIn : BitVec 32) (hbIn : bIn.toNat ≤ 1) :
    let s0 : BitVec 32 := cond (a.ult bIn) 1#32 0#32
    let a1 := a - bIn
    let b2 : BitVec 32 := cond (a1.ult b) 1#32 0#32
    let d := a1 - b
    let bOut := b2 + s0
    d.toNat + b.toNat + bIn.toNat = a.toNat + 2 ^ 32 * bOut.toNat ∧ bOut.toNat ≤ 1 := by
  dsimp only
  have ⟨h1, k1⟩ := bv32_sub_borrow_nat a bIn
  have ⟨h2, k2⟩ := bv32_sub_borrow_nat (a - bIn) b
  have hbo : (cond ((a - bIn).ult b) 1#32 0#32 + cond (a.ult bIn) 1#32 0#32).toNat =
      (cond ((a - bIn).ult b) 1#32 0#32).toNat + (cond (a.ult bIn) 1#32 0#32).toNat :=
    bv32_add_toNat_of_lt (by omega)
  have := a.isLt; have := b.isLt; have := (a - bIn - b).isLt
  have hle1 : (cond ((a - bIn).ult b) 1#32 0#32).toNat +
      (cond (a.ult bIn) 1#32 0#32).toNat ≤ 1 := by
    omega
  omega

@[expose] public section

/-! ## 1. 16-Limb Wide Product Representation & `.Lmont_red8_lazy` (7 Binaries!) -/

/-- `16 × 32`-bit little-endian wide product `T = lo + 2^256 · hi ∈ [0, 2^512)`. -/
structure Fe16 where
  lo : Fe8
  hi : Fe8
  deriving DecidableEq, Repr

/-- Positional integer value `T.lo.val + 2^256 * T.hi.val ∈ [0, 2^512)`. -/
noncomputable def Fe16.val (T : Fe16) : Nat :=
  T.lo.val + 2 ^ 256 * T.hi.val

/-- Exact 468-byte `.Lmont_red8_lazy` body halfwords shared byte-for-byte across **7** P-256 BIO
binaries (`ecdh_3core_c0..2`, `ecdh_4core_c0,c1,c3`, `verify_1core`). -/
noncomputable def montRed8BodyHws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x29c 0x470

/-- Standalone 468-byte `.Lmont_red8_lazy` body image (followed by 4B `j .Llazy_fold_add_reg`). -/
noncomputable def montRed8BodySubr : ByteArray :=
  bioHalfwordsToBytes montRed8BodyHws

/-- Stack-frame readability predicate for `.Lmont_red8_lazy`: `0..56(sp)` holds `T[0..14]`,
`64(sp)` holds saved `ra`, and `68(sp)` holds saved `outPtr`. -/
noncomputable def MontRed8FrameReadable (dm : Mem 32) (sp : BitVec 32) (T : Fe16)
    (savedRa outPtr : BitVec 32) : Prop :=
  Fe8Readable dm sp T.lo ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec T.hi.l0).At (sp + 32#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec T.hi.l1).At (sp + 36#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec T.hi.l2).At (sp + 40#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec T.hi.l3).At (sp + 44#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec T.hi.l4).At (sp + 48#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec T.hi.l5).At (sp + 52#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec T.hi.l6).At (sp + 56#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec savedRa).At (sp + 64#32)) ⋆ R) ∧
  (∃ R, dm =⋆ Eq ((UInt32.ofBitVec outPtr).At (sp + 68#32)) ⋆ R)

/-- Compact helper for one `.Lmont_red8_lazy` upper-limb leakage segment (`lw` + `k` fetches). -/
noncomputable def montRed8LimbLeak (base sp : BitVec 32) (pcOff spOff : Nat)
    (aluSzs : List Nat) : LeakTrace 32 :=
  .fetch (base + BitVec.ofNat 32 pcOff) 2 :: .load (sp + BitVec.ofNat 32 spOff) .W32 ::
    (aluSzs.foldl (fun (acc : Nat × LeakTrace 32) sz =>
      (acc.1 + sz, acc.2 ++ [.fetch (base + BitVec.ofNat 32 acc.1) sz])) (pcOff + 2, [])).2

/-- Split `montRed8BodyLeak` into Lo (L0..L7), Mid (L8..L11), Hi (L12..L15 + epilogue). -/
noncomputable def montRed8LoLeak (base sp : BitVec 32) : LeakTrace 32 :=
  [.fetch base 2, .load sp .W32,
   .fetch (base + 2#32) 2, .load (sp + 4#32) .W32,
   .fetch (base + 4#32) 2, .load (sp + 8#32) .W32,
   .fetch (base + 6#32) 2, .load (sp + 12#32) .W32,
   .fetch (base + 8#32) 4, .fetch (base + 12#32) 4,
   .fetch (base + 16#32) 4, .load (sp + 16#32) .W32,
   .fetch (base + 20#32) 4, .fetch (base + 24#32) 4, .fetch (base + 28#32) 4,
   .fetch (base + 32#32) 4, .fetch (base + 36#32) 2,
   .fetch (base + 38#32) 2, .load (sp + 20#32) .W32,
   .fetch (base + 40#32) 4, .fetch (base + 44#32) 4, .fetch (base + 48#32) 4,
   .fetch (base + 52#32) 4, .fetch (base + 56#32) 4,
   .fetch (base + 60#32) 4, .load (sp + 24#32) .W32,
   .fetch (base + 64#32) 4, .fetch (base + 68#32) 4, .fetch (base + 72#32) 4,
   .fetch (base + 76#32) 4, .fetch (base + 80#32) 2, .fetch (base + 82#32) 2,
   .fetch (base + 84#32) 4, .fetch (base + 88#32) 4,
   .fetch (base + 92#32) 4, .load (sp + 28#32) .W32,
   .fetch (base + 96#32) 4, .fetch (base + 100#32) 4, .fetch (base + 104#32) 4,
   .fetch (base + 108#32) 4, .fetch (base + 112#32) 4, .fetch (base + 116#32) 2,
   .fetch (base + 118#32) 2, .fetch (base + 120#32) 4, .fetch (base + 124#32) 2,
   .fetch (base + 126#32) 2, .fetch (base + 128#32) 4, .fetch (base + 132#32) 4,
   .fetch (base + 136#32) 4]

noncomputable def montRed8MidLeak (base sp : BitVec 32) : LeakTrace 32 :=
  montRed8LimbLeak base sp 140 32 [2, 4, 4, 4, 2, 2, 4, 2, 2, 4, 2, 2, 4, 4, 4] ++
  montRed8LimbLeak base sp 188 36 [2, 4, 4, 4, 2, 2, 4, 2, 2, 4, 2, 2, 4, 4, 4] ++
  montRed8LimbLeak base sp 236 40 [2, 4, 4, 4, 2, 2, 4, 2, 2, 4, 2, 2, 4, 4, 4] ++
  montRed8LimbLeak base sp 284 44 [2, 4, 4, 4, 2, 2, 4, 2, 2, 4, 4, 4]

noncomputable def montRed8HiLeak (base sp : BitVec 32) : LeakTrace 32 :=
  montRed8LimbLeak base sp 324 48 [2, 4, 4, 4, 2, 2, 4, 2, 2, 4, 4, 4] ++
  montRed8LimbLeak base sp 364 52 [2, 4, 4, 4, 2, 2, 4, 2, 2, 4, 4, 4] ++
  montRed8LimbLeak base sp 404 56 [2, 4, 4, 4, 2, 2, 4, 4, 4, 4, 4, 4, 4, 2, 2, 4] ++
  [.fetch (base + 460#32) 4, .load (sp + 64#32) .W32,
   .fetch (base + 464#32) 2, .load (sp + 68#32) .W32,
   .fetch (base + 466#32) 2]

/-- Public `CtProfile.bao1x` leakage trace of the 468-byte `.Lmont_red8_lazy` body (depends
ONLY on public `(base, sp)`, zero dependence on secret `T`). -/
noncomputable def montRed8BodyLeak (base sp : BitVec 32) : LeakTrace 32 :=
  montRed8LoLeak base sp ++ montRed8MidLeak base sp ++ montRed8HiLeak base sp

private theorem montRed8Body_arith {T : Fe16}
    {m3 m4 m5 m6 m7 c4 c5 c6 c7 c8in n1 n2 n3 n4 n5 n6 n7 : BitVec 32}
    {u0 u1 u2 u3 u4 u5 u6 u7p u7 c9 c10 c11 c12 c13 c14 c15 c16p bor : BitVec 32}
    (hL3 : m3.toNat + 2 ^ 32 * c4.toNat = T.lo.l3.toNat + T.lo.l0.toNat)
    (hL4 : m4.toNat + 2 ^ 32 * c5.toNat = T.lo.l4.toNat + T.lo.l1.toNat + c4.toNat)
    (hL5 : m5.toNat + 2 ^ 32 * c6.toNat = T.lo.l5.toNat + T.lo.l2.toNat + c5.toNat)
    (hL6 : m6.toNat + 2 ^ 32 * c7.toNat = T.lo.l6.toNat + m3.toNat + T.lo.l0.toNat + c6.toNat)
    (hL7 : m7.toNat + T.lo.l0.toNat + 2 ^ 32 * c8in.toNat =
      T.lo.l7.toNat + 2 ^ 32 + m4.toNat + T.lo.l1.toNat + c7.toNat)
    (hn1 : n1.toNat + T.lo.l1.toNat + 1 = 2 ^ 32)
    (hn2 : n2.toNat + T.lo.l2.toNat + 1 = 2 ^ 32)
    (hn3 : n3.toNat + m3.toNat + 1 = 2 ^ 32)
    (hn4 : n4.toNat + m4.toNat + 1 = 2 ^ 32)
    (hn5 : n5.toNat + m5.toNat + 1 = 2 ^ 32)
    (hn6 : n6.toNat + m6.toNat + 1 = 2 ^ 32)
    (hn7 : n7.toNat + m7.toNat + 1 = 2 ^ 32)
    (hL8 : u0.toNat + 2 ^ 32 * c9.toNat =
      T.hi.l0.toNat + c8in.toNat + n1.toNat + m5.toNat + T.lo.l2.toNat + T.lo.l0.toNat)
    (hL9 : u1.toNat + 2 ^ 32 * c10.toNat =
      T.hi.l1.toNat + c9.toNat + n2.toNat + m6.toNat + m3.toNat + T.lo.l1.toNat)
    (hL10 : u2.toNat + 2 ^ 32 * c11.toNat =
      T.hi.l2.toNat + c10.toNat + n3.toNat + m7.toNat + m4.toNat + T.lo.l2.toNat)
    (hL11 : u3.toNat + 2 ^ 32 * c12.toNat =
      T.hi.l3.toNat + c11.toNat + n4.toNat + m5.toNat + m3.toNat)
    (hL12 : u4.toNat + 2 ^ 32 * c13.toNat =
      T.hi.l4.toNat + c12.toNat + n5.toNat + m6.toNat + m4.toNat)
    (hL13 : u5.toNat + 2 ^ 32 * c14.toNat =
      T.hi.l5.toNat + c13.toNat + n6.toNat + m7.toNat + m5.toNat)
    (hL14 : u6.toNat + 2 ^ 32 * c15.toNat =
      T.hi.l6.toNat + c14.toNat + n7.toNat + m6.toNat)
    (hL15 : u7p.toNat + 2 ^ 32 * c16p.toNat = T.hi.l7.toNat + c15.toNat + m7.toNat)
    (hu7 : u7.toNat + 1 = u7p.toNat + 2 ^ 32 * bor.toNat)
    (hTlt : T.val < 2 ^ 256 * (2 ^ 256 + p256 - (2 ^ 256 - 1) * p256 / 2 ^ 256) ∨
      T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1)) :
    let mFe : Fe8 := ⟨T.lo.l0, T.lo.l1, T.lo.l2, m3, m4, m5, m6, m7⟩
    let uFe : Fe8 := ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
    bor.toNat ≤ c16p.toNat ∧ c16p.toNat - bor.toNat ≤ 1 ∧
      T.val + mFe.val * p256 = 2 ^ 256 * (uFe.val + (c16p.toNat - bor.toNat) * 2 ^ 256) := by
  dsimp only
  let mFe : Fe8 := ⟨T.lo.l0, T.lo.l1, T.lo.l2, m3, m4, m5, m6, m7⟩
  let uFe : Fe8 := ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  have hraw : T.val + mFe.val * p256 + 2 ^ 512 * bor.toNat =
      2 ^ 256 * uFe.val + 2 ^ 512 * c16p.toNat := by
    have hlo : T.lo.val + (T.lo.l0.toNat + 2 ^ 32 * T.lo.l1.toNat + 2 ^ 64 * T.lo.l2.toNat +
        2 ^ 96 * m3.toNat + 2 ^ 128 * m4.toNat) * 2 ^ 96 +
        (T.lo.l0.toNat + 2 ^ 32 * T.lo.l1.toNat) * 2 ^ 192 + 2 ^ 256 =
        mFe.val + 2 ^ 224 * T.lo.l0.toNat + 2 ^ 256 * c8in.toNat := by
      clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15 hu7 hTlt
      dsimp only [Fe8.val, mFe]
      omega
    have hhiA : (u0.toNat + 2 ^ 32 * u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 96 * u3.toNat) +
        (T.lo.l1.toNat + 2 ^ 32 * T.lo.l2.toNat + 2 ^ 64 * m3.toNat + 2 ^ 96 * m4.toNat) +
        1 + 2 ^ 128 * c12.toNat =
        (T.hi.l0.toNat + 2 ^ 32 * T.hi.l1.toNat + 2 ^ 64 * T.hi.l2.toNat + 2 ^ 96 * T.hi.l3.toNat) +
        c8in.toNat + (m5.toNat + 2 ^ 32 * m6.toNat + 2 ^ 64 * m7.toNat) +
        (T.lo.l2.toNat + 2 ^ 32 * m3.toNat + 2 ^ 64 * m4.toNat + 2 ^ 96 * m5.toNat) +
        (T.lo.l0.toNat + 2 ^ 32 * T.lo.l1.toNat + 2 ^ 64 * T.lo.l2.toNat + 2 ^ 96 * m3.toNat) +
        2 ^ 128 := by
      clear hL3 hL4 hL5 hL6 hL7 hL12 hL13 hL14 hL15 hu7 hn5 hn6 hn7 hTlt hlo
      omega
    have hhiB : (u4.toNat + 2 ^ 32 * u5.toNat + 2 ^ 64 * u6.toNat + 2 ^ 96 * u7.toNat) +
        (m5.toNat + 2 ^ 32 * m6.toNat + 2 ^ 64 * m7.toNat) +
        1 + 2 ^ 128 * c16p.toNat =
        (T.hi.l4.toNat + 2 ^ 32 * T.hi.l5.toNat + 2 ^ 64 * T.hi.l6.toNat + 2 ^ 96 * T.hi.l7.toNat) +
        c12.toNat + (m6.toNat + 2 ^ 32 * m7.toNat) +
        (m4.toNat + 2 ^ 32 * m5.toNat + 2 ^ 64 * m6.toNat + 2 ^ 96 * m7.toNat) +
        2 ^ 128 * bor.toNat := by
      clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hn1 hn2 hn3 hn4 hTlt hlo hhiA
      omega
    have hhi : uFe.val + (T.lo.l1.toNat + 2 ^ 32 * T.lo.l2.toNat + 2 ^ 64 * m3.toNat +
        2 ^ 96 * m4.toNat + 2 ^ 128 * m5.toNat + 2 ^ 160 * m6.toNat + 2 ^ 192 * m7.toNat) +
        1 + 2 ^ 256 * c16p.toNat =
        T.hi.val + c8in.toNat + (m5.toNat + 2 ^ 32 * m6.toNat + 2 ^ 64 * m7.toNat) +
        (T.lo.l2.toNat + 2 ^ 32 * m3.toNat + 2 ^ 64 * m4.toNat + 2 ^ 96 * m5.toNat +
         2 ^ 128 * m6.toNat + 2 ^ 160 * m7.toNat) + mFe.val + 2 ^ 256 * bor.toNat := by
      clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15
        hu7 hTlt hlo
      dsimp only [Fe8.val, uFe, mFe]
      omega
    have hmp : mFe.val * p256 + mFe.val * 2 ^ 224 + mFe.val =
        mFe.val * 2 ^ 256 + mFe.val * 2 ^ 192 + mFe.val * 2 ^ 96 := by
      simpa only [Nat.mul_add, Nat.mul_one] using congrArg (mFe.val * ·) p256_add_224_1
    have hme : mFe.val = T.lo.l0.toNat + 2 ^ 32 * T.lo.l1.toNat + 2 ^ 64 * T.lo.l2.toNat +
        2 ^ 96 * m3.toNat + 2 ^ 128 * m4.toNat + 2 ^ 160 * m5.toNat +
        2 ^ 192 * m6.toNat + 2 ^ 224 * m7.toNat := rfl
    have hTe : T.val = T.lo.val + 2 ^ 256 * T.hi.val := rfl
    clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15
      hu7 hTlt hhiA hhiB
    omega
  have hsumLt : T.val + mFe.val * p256 < 2 * 2 ^ 512 := montRed8_sum_lt mFe.val_lt hTlt
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15
    hu7 hTlt
  have hUlt := uFe.val_lt
  have hpos : bor.toNat ≤ c16p.toNat := by
    by_cases hlt : c16p.toNat < bor.toNat
    · have : 2 ^ 512 * (c16p.toNat + 1) ≤ 2 ^ 512 * bor.toNat := Nat.mul_le_mul_left _ hlt
      omega
    · omega
  exact ⟨hpos, by omega, by
    change T.val + mFe.val * p256 = 2 ^ 256 * (uFe.val + (c16p.toNat - bor.toNat) * 2 ^ 256)
    omega⟩

private theorem montRed8Body_lo_spec {subrBase sp0 savedRa outPtr : BitVec 32} {T : Fe16}
    {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + montRed8BodySubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp0 = true)
    (hsp : d.regs.get .sp = sp0) (ht2 : d.regs.get .t2 = T.hi.l7)
    (hframe : MontRed8FrameReadable d.dmem sp0 T savedRa outPtr) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x montRed8BodySubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 140 ∧ st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .t2 = T.hi.l7 ∧
        st.ms.data.regs.get .s0 = T.lo.l0 ∧ st.ms.data.regs.get .s1 = T.lo.l1 ∧
        st.ms.data.regs.get .gp = T.lo.l2 ∧
        (∃ m3 m4 m5 m6 m7 c4 c5 c6 c7 c8in n1 : BitVec 32,
          st.ms.data.regs.get .tp = m3 ∧ st.ms.data.regs.get .x26 = m4 ∧
          st.ms.data.regs.get .x27 = m5 ∧ st.ms.data.regs.get .a1 = m6 ∧
          st.ms.data.regs.get .a2 = m7 ∧ st.ms.data.regs.get .t0 = c8in ∧
          st.ms.data.regs.get .a5 = n1 ∧
          (m3.toNat + 2 ^ 32 * c4.toNat = T.lo.l3.toNat + T.lo.l0.toNat) ∧
          (m4.toNat + 2 ^ 32 * c5.toNat = T.lo.l4.toNat + T.lo.l1.toNat + c4.toNat) ∧
          (m5.toNat + 2 ^ 32 * c6.toNat = T.lo.l5.toNat + T.lo.l2.toNat + c5.toNat) ∧
          (m6.toNat + 2 ^ 32 * c7.toNat = T.lo.l6.toNat + m3.toNat + T.lo.l0.toNat + c6.toNat) ∧
          (m7.toNat + T.lo.l0.toNat + 2 ^ 32 * c8in.toNat =
            T.lo.l7.toNat + 2 ^ 32 + m4.toNat + T.lo.l1.toNat + c7.toNat) ∧
          n1.toNat + T.lo.l1.toNat + 1 = 2 ^ 32) ∧
        st.leak = tr ++ montRed8LoLeak subrBase sp0)
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩; cases rf
  dsimp only [RegFile.get] at hsp ht2; rw [hsp, ht2]
  have hsz : montRed8BodySubr.size = 468 := by
    rw [montRed8BodySubr, size_bioHalfwordsToBytes]; decide
  have halsp : ∀ off, off % 4 = 0 → isAligned .W32 (sp0 + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const hspAl off hoff
  rcases hframe.1 with ⟨⟨R0, hm0⟩, ⟨R1, hm1⟩, ⟨R2, hm2⟩, ⟨R3, hm3⟩,
    ⟨R4, hm4⟩, ⟨R5, hm5⟩, ⟨R6, hm6⟩, ⟨R7, hm7⟩⟩
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .s0) (rs1 := .sp) (v := T.lo.l0) (R := R0)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hm0) (halsp 0 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 4) (rd := .s1) (rs1 := .sp) (v := T.lo.l1) (R := R1)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm1 (halsp 4 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 8) (rd := .gp) (rs1 := .sp) (v := T.lo.l2) (R := R2)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm2 (halsp 8 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 12) (rd := .a3) (rs1 := .sp) (v := T.lo.l3) (R := R3)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm3 (halsp 12 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .tp .a3 .s0), (4, .SLTU .t0 .tp .s0)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hm3e m3 := T.lo.l3 + T.lo.l0; bind_ult hc4e c4 := m3, T.lo.l0
  refine reloc_lw_off (sz := 4) (off := 16) (rd := .a3) (rs1 := .sp) (v := T.lo.l4) (R := R4)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm4 (halsp 16 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .x26 .a3 .s1), (4, .SLTU .a4 .x26 .s1),
    (4, .ADD .x26 .x26 .t0), (4, .SLTU .t0 .x26 .t0), (2, .ADD .t0 .t0 .a4)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hm4a m4a := T.lo.l4 + T.lo.l1; bind_ult hc4a c4a := m4a, T.lo.l1
  bind_eq hm4e m4 := m4a + c4; bind_ult hc4b c4b := m4, c4; bind_eq hc5e c5 := c4b + c4a
  refine reloc_lw_off (sz := 2) (off := 20) (rd := .a3) (rs1 := .sp) (v := T.lo.l5) (R := R5)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm5 (halsp 20 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .x27 .a3 .gp), (4, .SLTU .a4 .x27 .gp),
    (4, .ADD .x27 .x27 .t0), (4, .SLTU .t0 .x27 .t0), (4, .ADD .t0 .t0 .a4)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hm5a m5a := T.lo.l5 + T.lo.l2; bind_ult hc5a c5a := m5a, T.lo.l2
  bind_eq hm5e m5 := m5a + c5; bind_ult hc5b c5b := m5, c5; bind_eq hc6e c6 := c5b + c5a
  refine reloc_lw_off (sz := 4) (off := 24) (rd := .a3) (rs1 := .sp) (v := T.lo.l6) (R := R6)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm6 (halsp 24 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .ADD .a1 .a3 .tp), (4, .SLTU .a4 .a1 .tp),
    (4, .ADD .a1 .a1 .s0), (4, .SLTU .a5 .a1 .s0), (2, .ADD .a4 .a4 .a5),
    (2, .ADD .a1 .a1 .t0), (4, .SLTU .t0 .a1 .t0), (4, .ADD .t0 .t0 .a4)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hm6a m6a := T.lo.l6 + m3; bind_ult hc6a c6a := m6a, m3
  bind_eq hm6b m6b := m6a + T.lo.l0; bind_ult hc6b c6b := m6b, T.lo.l0
  bind_eq hc6ab c6ab := c6a + c6b; bind_eq hm6e m6 := m6b + c6
  bind_ult hc6c c6c := m6, c6; bind_eq hc7e c7 := c6c + c6ab
  refine reloc_lw_off (sz := 4) (off := 28) (rd := .a3) (rs1 := .sp) (v := T.lo.l7) (R := R7)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm7 (halsp 28 (by decide)) ?_
  refine reloc_aluBlock_step [(4, .SUB .a2 .a3 .s0), (4, .SLTU .a5 .a3 .s0),
    (4, .XORI .a5 .a5 (.int64 1)), (4, .ADD .a2 .a2 .x26), (4, .SLTU .a4 .a2 .x26),
    (2, .ADD .a5 .a5 .a4), (2, .ADD .a2 .a2 .s1), (4, .SLTU .a4 .a2 .s1),
    (2, .ADD .a5 .a5 .a4), (2, .ADD .a2 .a2 .t0), (4, .SLTU .t0 .a2 .t0),
    (4, .ADD .t0 .t0 .a5), (4, .XORI .a5 .s1 (.int64 (-1)))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hm7a m7a := T.lo.l7 - T.lo.l0; bind_ult hb70 b70 := T.lo.l7, T.lo.l0
  bind_eq hc70 c70 := b70 ^^^ (1 : Int64).toBitVec.setWidth 32
  bind_eq hm7b m7b := m7a + m4; bind_ult hc7a c7a := m7b, m4; bind_eq hc7s1 c7s1 := c70 + c7a
  bind_eq hm7c m7c := m7b + T.lo.l1
  bind_ult hc7b c7b := m7c, T.lo.l1
  bind_eq hc7s2 c7s2 := c7s1 + c7b
  bind_eq hm7e m7 := m7c + c7; bind_ult hc7c c7c := m7, c7; bind_eq hc8in c8in := c7c + c7s2
  bind_eq hn1 n1 := T.lo.l1 ^^^ ((-1 : Int64).toBitVec.setWidth 32)
  have ⟨hL3, _⟩ := bv32_add_carry_nat T.lo.l3 T.lo.l0; rw [hm3e, hc4e] at hL3
  have ⟨hL4, _⟩ := bv32_add3_carry_nat hm4a hc4a hm4e hc4b hc5e
  have ⟨hL5, _⟩ := bv32_add3_carry_nat hm5a hc5a hm5e hc5b hc6e
  have hL6 := bv32_montL6_carry_nat hm6a hc6a hm6b hc6b hc6ab hm6e hc6c hc7e
  have hL7 := bv32_montL7_carry_nat hm7a hb70 hc70 hm7b hc7a hc7s1 hm7c hc7b hc7s2 hm7e hc7c hc8in
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨m3, m4, m5, m6, m7, c4, c5, c6, c7, c8in, n1,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, hL3, hL4, hL5, hL6, hL7,
     hn1 ▸ bv32_xori_neg1_add T.lo.l1⟩, ?_⟩
  dsimp only [RegFile.get, montRed8LoLeak]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]

private theorem montRed8Body_mid_spec {subrBase sp0 savedRa outPtr : BitVec 32} {T : Fe16}
    {m3 m4 m5 m6 m7 c8in n1 : BitVec 32} {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + montRed8BodySubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp0 = true)
    (hsp : d.regs.get .sp = sp0) (ht2 : d.regs.get .t2 = T.hi.l7)
    (hs0 : d.regs.get .s0 = T.lo.l0) (hs1 : d.regs.get .s1 = T.lo.l1)
    (hgp : d.regs.get .gp = T.lo.l2) (htp : d.regs.get .tp = m3)
    (hx26 : d.regs.get .x26 = m4) (hx27 : d.regs.get .x27 = m5)
    (ha1 : d.regs.get .a1 = m6) (ha2 : d.regs.get .a2 = m7)
    (ht0 : d.regs.get .t0 = c8in) (ha5 : d.regs.get .a5 = n1)
    (hframe : MontRed8FrameReadable d.dmem sp0 T savedRa outPtr) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x montRed8BodySubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 324 ∧ st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .t2 = T.hi.l7 ∧
        st.ms.data.regs.get .x26 = m4 ∧ st.ms.data.regs.get .x27 = m5 ∧
        st.ms.data.regs.get .a1 = m6 ∧ st.ms.data.regs.get .a2 = m7 ∧
        (∃ u0 u1 u2 u3 c9 c10 c11 c12 n2 n3 n4 n5 : BitVec 32,
          st.ms.data.regs.get .s0 = u0 ∧ st.ms.data.regs.get .s1 = u1 ∧
          st.ms.data.regs.get .gp = u2 ∧ st.ms.data.regs.get .tp = u3 ∧
          st.ms.data.regs.get .t0 = c12 ∧ st.ms.data.regs.get .a5 = n5 ∧
          n2.toNat + T.lo.l2.toNat + 1 = 2 ^ 32 ∧ n3.toNat + m3.toNat + 1 = 2 ^ 32 ∧
          n4.toNat + m4.toNat + 1 = 2 ^ 32 ∧ n5.toNat + m5.toNat + 1 = 2 ^ 32 ∧
          (u0.toNat + 2 ^ 32 * c9.toNat =
            T.hi.l0.toNat + c8in.toNat + n1.toNat + m5.toNat + T.lo.l2.toNat + T.lo.l0.toNat) ∧
          (u1.toNat + 2 ^ 32 * c10.toNat =
            T.hi.l1.toNat + c9.toNat + n2.toNat + m6.toNat + m3.toNat + T.lo.l1.toNat) ∧
          (u2.toNat + 2 ^ 32 * c11.toNat =
            T.hi.l2.toNat + c10.toNat + n3.toNat + m7.toNat + m4.toNat + T.lo.l2.toNat) ∧
          (u3.toNat + 2 ^ 32 * c12.toNat =
            T.hi.l3.toNat + c11.toNat + n4.toNat + m5.toNat + m3.toNat)) ∧
        st.leak = tr ++ montRed8MidLeak subrBase sp0)
      ⟨⟨d, pcAt subrBase 140⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩; cases rf
  dsimp only [RegFile.get] at hsp ht2 hs0 hs1 hgp htp hx26 hx27 ha1 ha2 ht0 ha5
  rw [hsp, ht2, hs0, hs1, hgp, htp, hx26, hx27, ha1, ha2, ht0, ha5]
  have hsz : montRed8BodySubr.size = 468 := by
    rw [montRed8BodySubr, size_bioHalfwordsToBytes]; decide
  have halsp : ∀ off, off % 4 = 0 → isAligned .W32 (sp0 + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const hspAl off hoff
  rcases hframe.2 with ⟨⟨R8, hm8⟩, ⟨R9, hm9⟩, ⟨R10, hm10⟩, ⟨R11, hm11⟩, _⟩
  refine reloc_lw_off (sz := 2) (off := 32) (rd := .a3) (rs1 := .sp) (v := T.hi.l0) (R := R8)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm8 (halsp 32 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .ADD .a3 .a3 .t0), (4, .SLTU .t0 .a3 .t0),
    (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .a3 .a3 .x27), (4, .SLTU .a4 .a3 .x27), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .a3 .a3 .gp), (4, .SLTU .a4 .a3 .gp), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .s0 .s0 .a3), (4, .SLTU .a4 .s0 .a3), (4, .ADD .t0 .t0 .a4),
    (4, .XORI .a5 .gp (.int64 (-1)))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hl8a l8a := T.hi.l0 + c8in; bind_ult hk8a k8a := l8a, c8in
  bind_eq hl8b l8b := l8a + n1; bind_ult hk8b k8b := l8b, n1; bind_eq hk8_1 k8_1 := k8a + k8b
  bind_eq hl8c l8c := l8b + m5; bind_ult hk8c k8c := l8c, m5; bind_eq hk8_2 k8_2 := k8_1 + k8c
  bind_eq hl8d l8d := l8c + T.lo.l2
  bind_ult hk8d k8d := l8d, T.lo.l2
  bind_eq hk8_3 k8_3 := k8_2 + k8d
  bind_eq hu0 u0 := T.lo.l0 + l8d; bind_ult hk8e k8e := u0, l8d; bind_eq hc9e c9 := k8_3 + k8e
  bind_eq hn2 n2 := T.lo.l2 ^^^ ((-1 : Int64).toBitVec.setWidth 32)
  refine reloc_lw_off (sz := 2) (off := 36) (rd := .a3) (rs1 := .sp) (v := T.hi.l1) (R := R9)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm9 (halsp 36 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .ADD .a3 .a3 .t0), (4, .SLTU .t0 .a3 .t0),
    (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .a3 .a3 .a1), (4, .SLTU .a4 .a3 .a1), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .a3 .a3 .tp), (4, .SLTU .a4 .a3 .tp), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .s1 .s1 .a3), (4, .SLTU .a4 .s1 .a3), (4, .ADD .t0 .t0 .a4),
    (4, .XORI .a5 .tp (.int64 (-1)))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hl9a l9a := T.hi.l1 + c9; bind_ult hk9a k9a := l9a, c9
  bind_eq hl9b l9b := l9a + n2; bind_ult hk9b k9b := l9b, n2; bind_eq hk9_1 k9_1 := k9a + k9b
  bind_eq hl9c l9c := l9b + m6; bind_ult hk9c k9c := l9c, m6; bind_eq hk9_2 k9_2 := k9_1 + k9c
  bind_eq hl9d l9d := l9c + m3; bind_ult hk9d k9d := l9d, m3; bind_eq hk9_3 k9_3 := k9_2 + k9d
  bind_eq hu1 u1 := T.lo.l1 + l9d; bind_ult hk9e k9e := u1, l9d; bind_eq hc10e c10 := k9_3 + k9e
  bind_eq hn3 n3 := m3 ^^^ ((-1 : Int64).toBitVec.setWidth 32)
  refine reloc_lw_off (sz := 2) (off := 40) (rd := .a3) (rs1 := .sp) (v := T.hi.l2) (R := R10)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm10 (halsp 40 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .ADD .a3 .a3 .t0), (4, .SLTU .t0 .a3 .t0),
    (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .a3 .a3 .a2), (4, .SLTU .a4 .a3 .a2), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .a3 .a3 .x26), (4, .SLTU .a4 .a3 .x26), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .gp .gp .a3), (4, .SLTU .a4 .gp .a3), (4, .ADD .t0 .t0 .a4),
    (4, .XORI .a5 .x26 (.int64 (-1)))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hl10a l10a := T.hi.l2 + c10; bind_ult hk10a k10a := l10a, c10
  bind_eq hl10b l10b := l10a + n3
  bind_ult hk10b k10b := l10b, n3
  bind_eq hk10_1 k10_1 := k10a + k10b
  bind_eq hl10c l10c := l10b + m7
  bind_ult hk10c k10c := l10c, m7
  bind_eq hk10_2 k10_2 := k10_1 + k10c
  bind_eq hl10d l10d := l10c + m4
  bind_ult hk10d k10d := l10d, m4
  bind_eq hk10_3 k10_3 := k10_2 + k10d
  bind_eq hu2 u2 := T.lo.l2 + l10d
  bind_ult hk10e k10e := u2, l10d
  bind_eq hc11e c11 := k10_3 + k10e
  bind_eq hn4 n4 := m4 ^^^ ((-1 : Int64).toBitVec.setWidth 32)
  refine reloc_lw_off (sz := 2) (off := 44) (rd := .a3) (rs1 := .sp) (v := T.hi.l3) (R := R11)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm11 (halsp 44 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .ADD .a3 .a3 .t0), (4, .SLTU .t0 .a3 .t0),
    (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .a3 .a3 .x27), (4, .SLTU .a4 .a3 .x27), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .tp .tp .a3), (4, .SLTU .a4 .tp .a3), (4, .ADD .t0 .t0 .a4),
    (4, .XORI .a5 .x27 (.int64 (-1)))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hl11a l11a := T.hi.l3 + c11; bind_ult hk11a k11a := l11a, c11
  bind_eq hl11b l11b := l11a + n4
  bind_ult hk11b k11b := l11b, n4
  bind_eq hk11_1 k11_1 := k11a + k11b
  bind_eq hl11c l11c := l11b + m5
  bind_ult hk11c k11c := l11c, m5
  bind_eq hk11_2 k11_2 := k11_1 + k11c
  bind_eq hu3 u3 := m3 + l11c; bind_ult hk11d k11d := u3, l11c; bind_eq hc12e c12 := k11_2 + k11d
  bind_eq hn5 n5 := m5 ^^^ ((-1 : Int64).toBitVec.setWidth 32)
  have ⟨hL8, _⟩ :=
    bv32_add5_acc_nat hl8a hk8a hl8b hk8b hk8_1 hl8c hk8c hk8_2 hl8d hk8d hk8_3 hu0 hk8e hc9e
  have ⟨hL9, _⟩ :=
    bv32_add5_acc_nat hl9a hk9a hl9b hk9b hk9_1 hl9c hk9c hk9_2 hl9d hk9d hk9_3 hu1 hk9e hc10e
  have ⟨hL10, _⟩ :=
    bv32_add5_acc_nat hl10a hk10a hl10b hk10b hk10_1 hl10c hk10c hk10_2 hl10d hk10d hk10_3
      hu2 hk10e hc11e
  have ⟨hL11, _⟩ :=
    bv32_add4_acc_nat hl11a hk11a hl11b hk11b hk11_1 hl11c hk11c hk11_2 hu3 hk11d hc12e
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨u0, u1, u2, u3, c9, c10, c11, c12, n2, n3, n4, n5,
     rfl, rfl, rfl, rfl, rfl, rfl,
     hn2 ▸ bv32_xori_neg1_add T.lo.l2, hn3 ▸ bv32_xori_neg1_add m3,
     hn4 ▸ bv32_xori_neg1_add m4, hn5 ▸ bv32_xori_neg1_add m5,
     hL8, hL9, hL10, hL11⟩, ?_⟩
  dsimp only [RegFile.get, montRed8MidLeak, montRed8LimbLeak]
  simp only [List.foldl_cons, List.foldl_nil, List.append_assoc, List.cons_append, List.nil_append]

private theorem montRed8Body_hi_spec {subrBase sp0 savedRa outPtr : BitVec 32} {T : Fe16}
    {m4 m5 m6 m7 u0 u1 u2 u3 c12 n5 : BitVec 32} {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + montRed8BodySubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp0 = true)
    (hsp : d.regs.get .sp = sp0) (ht2 : d.regs.get .t2 = T.hi.l7)
    (hs0 : d.regs.get .s0 = u0) (hs1 : d.regs.get .s1 = u1)
    (hgp : d.regs.get .gp = u2) (htp : d.regs.get .tp = u3)
    (hx26 : d.regs.get .x26 = m4) (hx27 : d.regs.get .x27 = m5)
    (ha1 : d.regs.get .a1 = m6) (ha2 : d.regs.get .a2 = m7)
    (ht0 : d.regs.get .t0 = c12) (ha5 : d.regs.get .a5 = n5)
    (hframe : MontRed8FrameReadable d.dmem sp0 T savedRa outPtr) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x montRed8BodySubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 468 ∧ st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .ra = savedRa ∧
        st.ms.data.regs.get .sp = sp0 + 80#32 ∧
        st.ms.data.regs.get .s0 = u0 ∧ st.ms.data.regs.get .s1 = u1 ∧
        st.ms.data.regs.get .gp = u2 ∧ st.ms.data.regs.get .tp = u3 ∧
        (∃ u4 u5 u6 u7p u7 c13 c14 c15 c16p bor n6 n7 : BitVec 32,
          st.ms.data.regs.get .x26 = u4 ∧ st.ms.data.regs.get .x27 = u5 ∧
          st.ms.data.regs.get .a1 = u6 ∧ st.ms.data.regs.get .a2 = u7 ∧
          st.ms.data.regs.get .a5 = c16p - bor ∧
          n6.toNat + m6.toNat + 1 = 2 ^ 32 ∧ n7.toNat + m7.toNat + 1 = 2 ^ 32 ∧
          (u4.toNat + 2 ^ 32 * c13.toNat =
            T.hi.l4.toNat + c12.toNat + n5.toNat + m6.toNat + m4.toNat) ∧
          (u5.toNat + 2 ^ 32 * c14.toNat =
            T.hi.l5.toNat + c13.toNat + n6.toNat + m7.toNat + m5.toNat) ∧
          (u6.toNat + 2 ^ 32 * c15.toNat =
            T.hi.l6.toNat + c14.toNat + n7.toNat + m6.toNat) ∧
          (u7p.toNat + 2 ^ 32 * c16p.toNat = T.hi.l7.toNat + c15.toNat + m7.toNat) ∧
          (u7.toNat + 1 = u7p.toNat + 2 ^ 32 * bor.toNat)) ∧
        st.leak = tr ++ montRed8HiLeak subrBase sp0)
      ⟨⟨d, pcAt subrBase 324⟩, tr⟩ := by
  rcases d with ⟨rf, dm, csrs⟩; cases rf
  dsimp only [RegFile.get] at hsp ht2 hs0 hs1 hgp htp hx26 hx27 ha1 ha2 ht0 ha5
  rw [hsp, ht2, hs0, hs1, hgp, htp, hx26, hx27, ha1, ha2, ht0, ha5]
  have hsz : montRed8BodySubr.size = 468 := by
    rw [montRed8BodySubr, size_bioHalfwordsToBytes]; decide
  have halsp : ∀ off, off % 4 = 0 → isAligned .W32 (sp0 + BitVec.ofNat 32 off) = true :=
    fun off hoff => isAligned32_add_const hspAl off hoff
  rcases hframe.2 with
    ⟨_, _, _, _, ⟨R12, hm12⟩, ⟨R13, hm13⟩, ⟨R14, hm14⟩, ⟨Rra, hmra⟩, ⟨Rout, hmout⟩⟩
  refine reloc_lw_off (sz := 2) (off := 48) (rd := .a3) (rs1 := .sp) (v := T.hi.l4) (R := R12)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm12 (halsp 48 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .ADD .a3 .a3 .t0), (4, .SLTU .t0 .a3 .t0),
    (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .a3 .a3 .a1), (4, .SLTU .a4 .a3 .a1), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .x26 .x26 .a3), (4, .SLTU .a4 .x26 .a3), (4, .ADD .t0 .t0 .a4),
    (4, .XORI .a5 .a1 (.int64 (-1)))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hl12a l12a := T.hi.l4 + c12; bind_ult hk12a k12a := l12a, c12
  bind_eq hl12b l12b := l12a + n5
  bind_ult hk12b k12b := l12b, n5
  bind_eq hk12_1 k12_1 := k12a + k12b
  bind_eq hl12c l12c := l12b + m6
  bind_ult hk12c k12c := l12c, m6
  bind_eq hk12_2 k12_2 := k12_1 + k12c
  bind_eq hu4 u4 := m4 + l12c; bind_ult hk12d k12d := u4, l12c; bind_eq hc13e c13 := k12_2 + k12d
  bind_eq hn6 n6 := m6 ^^^ ((-1 : Int64).toBitVec.setWidth 32)
  refine reloc_lw_off (sz := 2) (off := 52) (rd := .a3) (rs1 := .sp) (v := T.hi.l5) (R := R13)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm13 (halsp 52 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .ADD .a3 .a3 .t0), (4, .SLTU .t0 .a3 .t0),
    (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .a3 .a3 .a2), (4, .SLTU .a4 .a3 .a2), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .x27 .x27 .a3), (4, .SLTU .a4 .x27 .a3), (4, .ADD .t0 .t0 .a4),
    (4, .XORI .a5 .a2 (.int64 (-1)))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hl13a l13a := T.hi.l5 + c13; bind_ult hk13a k13a := l13a, c13
  bind_eq hl13b l13b := l13a + n6
  bind_ult hk13b k13b := l13b, n6
  bind_eq hk13_1 k13_1 := k13a + k13b
  bind_eq hl13c l13c := l13b + m7
  bind_ult hk13c k13c := l13c, m7
  bind_eq hk13_2 k13_2 := k13_1 + k13c
  bind_eq hu5 u5 := m5 + l13c; bind_ult hk13d k13d := u5, l13c; bind_eq hc14e c14 := k13_2 + k13d
  bind_eq hn7 n7 := m7 ^^^ ((-1 : Int64).toBitVec.setWidth 32)
  refine reloc_lw_off (sz := 2) (off := 56) (rd := .a3) (rs1 := .sp) (v := T.hi.l6) (R := R14)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hm14 (halsp 56 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .ADD .a3 .a3 .t0), (4, .SLTU .t0 .a3 .t0),
    (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5), (2, .ADD .t0 .t0 .a4),
    (2, .ADD .a1 .a1 .a3), (4, .SLTU .a4 .a1 .a3), (4, .ADD .t0 .t0 .a4),
    (4, .ADD .a3 .t2 .t0), (4, .SLTU .t0 .a3 .t0), (4, .ADD .a2 .a2 .a3),
    (4, .SLTU .a4 .a2 .a3), (4, .SLTIU .a5 .a2 (.int64 1)), (2, .ADD .t0 .t0 .a4),
    (2, .ADDI .a2 .a2 (.int64 (-1))), (4, .SUB .a5 .t0 .a5)]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  bind_eq hl14a l14a := T.hi.l6 + c14; bind_ult hk14a k14a := l14a, c14
  bind_eq hl14b l14b := l14a + n7
  bind_ult hk14b k14b := l14b, n7
  bind_eq hk14_1 k14_1 := k14a + k14b
  bind_eq hu6 u6 := m6 + l14b; bind_ult hk14c k14c := u6, l14b; bind_eq hc15e c15 := k14_1 + k14c
  bind_eq hl15a l15a := T.hi.l7 + c15; bind_ult hk15a k15a := l15a, c15
  bind_eq hu7p u7p := m7 + l15a; bind_ult hk15b k15b := u7p, l15a
  bind_ult hbor bor := u7p, (1 : Int64).toBitVec.setWidth 32
  bind_eq hc16p c16p := k15a + k15b
  bind_eq hu7 u7 := u7p + ((-1 : Int64).toBitVec.setWidth 32)
  refine reloc_lw_off (sz := 4) (off := 64) (rd := .ra) (rs1 := .sp) (v := savedRa) (R := Rra)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmra (halsp 64 (by decide)) ?_
  refine reloc_lw_off (sz := 2) (off := 68) (rd := .a0) (rs1 := .sp) (v := outPtr) (R := Rout)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide)) hmout (halsp 68 (by decide)) ?_
  refine reloc_aluBlock_step [(2, .ADDI .sp .sp (.int64 80))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  ralu_norm
  have h80 : (80 : Int64).toBitVec.setWidth 32 = 80#32 := rfl
  rw [h80]
  have ⟨hL12, _⟩ :=
    bv32_add4_acc_nat hl12a hk12a hl12b hk12b hk12_1 hl12c hk12c hk12_2 hu4 hk12d hc13e
  have ⟨hL13, _⟩ :=
    bv32_add4_acc_nat hl13a hk13a hl13b hk13b hk13_1 hl13c hk13c hk13_2 hu5 hk13d hc14e
  have ⟨hL14, _⟩ := bv32_add3_acc_nat hl14a hk14a hl14b hk14b hk14_1 hu6 hk14c hc15e
  have ⟨hL15a, hK15a⟩ := bv32_add_carry_nat T.hi.l7 c15; rw [hl15a, hk15a] at hL15a hK15a
  have ⟨hL15b, hK15b⟩ := bv32_add_carry_nat m7 l15a; rw [hu7p, hk15b] at hL15b hK15b
  have hL15 : u7p.toNat + 2 ^ 32 * c16p.toNat = T.hi.l7.toNat + c15.toNat + m7.toNat := by
    have : c16p.toNat = k15a.toNat + k15b.toNat := hc16p ▸ bv32_add_toNat_of_lt (by omega)
    omega
  have hu7_sub : u7.toNat + 1 = u7p.toNat + 2 ^ 32 * bor.toNat := by
    have hm1 : u7p + ((-1 : Int64).toBitVec.setWidth 32) = u7p - 1#32 := by grind
    have ⟨hs, _⟩ := bv32_sub_borrow_nat u7p 1#32
    rw [← hm1, hu7] at hs
    have heqb : (cond (u7p.ult 1#32) 1#32 0#32).toNat = bor.toNat := by rw [← hbor]; rfl
    rw [heqb, show (1#32 : BitVec 32).toNat = 1 from rfl] at hs
    exact hs
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨u4, u5, u6, u7p, u7, c13, c14, c15, c16p, bor, n6, n7,
     rfl, rfl, rfl, rfl, rfl,
     hn6 ▸ bv32_xori_neg1_add m6, hn7 ▸ bv32_xori_neg1_add m7,
     hL12, hL13, hL14, hL15, hu7_sub⟩, ?_⟩
  dsimp only [RegFile.get, montRed8HiLeak, montRed8LimbLeak]
  simp only [List.foldl_cons, List.foldl_nil, List.append_assoc, List.cons_append, List.nil_append]

/-- **Relocatable CT Correctness of `.Lmont_red8_lazy` Body (`montRed8Body_spec`):**
for ANY aligned `subrBase` and ANY 16-limb product `T` (`T.val < 2^256 * p256` or arbitrary
`T.val ≤ (2^256 - 1)^2`), computes `(U, c8)` in `(s0, s1, gp, tp, x26, x27, a1, a2)` + `a5`
satisfying the exact 512-bit Montgomery reduction identity:
  `∃ M < 2^256, T.val + M * p256 = 2^256 * (U.val + c8 * 2^256)`
and restores `ra := savedRa`, `a0 := outPtr`, `sp := sp0 + 80`, stopping at `pcAt subrBase 468`
with exact secret-independent `CtProfile.bao1x` leakage `montRed8BodyLeak subrBase sp0`. -/
theorem montRed8Body_spec {subrBase sp0 savedRa outPtr : BitVec 32} {T : Fe16}
    {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + montRed8BodySubr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp0 = true)
    (hsp : d.regs.get .sp = sp0) (ht2 : d.regs.get .t2 = T.hi.l7)
    (hTlt : T.val < 2 ^ 256 * (2 ^ 256 + p256 - (2 ^ 256 - 1) * p256 / 2 ^ 256) ∨
      T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1))
    (hframe : MontRed8FrameReadable d.dmem sp0 T savedRa outPtr) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x montRed8BodySubr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 468 ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .ra = savedRa ∧
        st.ms.data.regs.get .sp = sp0 + 80#32 ∧
        (∃ (u : Fe8) (M : Nat),
          M < 2 ^ 256 ∧
          st.ms.data.regs.get .s0 = u.l0 ∧ st.ms.data.regs.get .s1 = u.l1 ∧
          st.ms.data.regs.get .gp = u.l2 ∧ st.ms.data.regs.get .tp = u.l3 ∧
          st.ms.data.regs.get .x26 = u.l4 ∧ st.ms.data.regs.get .x27 = u.l5 ∧
          st.ms.data.regs.get .a1 = u.l6 ∧ st.ms.data.regs.get .a2 = u.l7 ∧
          (st.ms.data.regs.get .a5).toNat ≤ 1 ∧
          T.val + M * p256 = 2 ^ 256 * (u.val + (st.ms.data.regs.get .a5).toNat * 2 ^ 256)) ∧
        st.leak = tr ++ montRed8BodyLeak subrBase sp0)
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  refine eventually_trans _ _ _ _ (montRed8Body_lo_spec hal hfit hspAl hsp ht2 hframe) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, hsp1, ht21, hs01, hs11, hgp1,
    ⟨m3, m4, m5, m6, m7, c4, c5, c6, c7, c8in, n1,
     htp1, hx261, hx271, ha11, ha21, ht01, ha51, hL3, hL4, hL5, hL6, hL7, en1⟩, hlk1⟩
  dsimp only at hpc1 hdm1 hsp1 ht21 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 ht01 ha51 hlk1
  subst hpc1 hlk1
  refine eventually_trans _ _ _ _ (montRed8Body_mid_spec hal hfit hspAl hsp1 ht21 hs01 hs11 hgp1
    htp1 hx261 hx271 ha11 ha21 ht01 ha51 (hdm1.symm ▸ hframe)) ?_
  rintro ⟨⟨d2, pc2⟩, tr2⟩ ⟨hpc2, hdm2, hsp2, ht22, hx262, hx272, ha12, ha22,
    ⟨u0, u1, u2, u3, c9, c10, c11, c12, n2, n3, n4, n5,
     hs02, hs12, hgp2, htp2, ht02, ha52, en2, en3, en4, en5, hL8, hL9, hL10, hL11⟩, hlk2⟩
  dsimp only at hpc2 hdm2 hsp2 ht22 hx262 hx272 ha12 ha22 hs02 hs12 hgp2 htp2 ht02 ha52 hlk2
  subst hpc2 hlk2
  refine eventually_weaken _ _ _ _ (fun st3 h3 => ?_)
    (montRed8Body_hi_spec hal hfit hspAl hsp2 ht22 hs02 hs12 hgp2 htp2 hx262 hx272 ha12 ha22
      ht02 ha52 ((hdm2.trans hdm1).symm ▸ hframe))
  rcases h3 with ⟨hpc3, hdm3, ha03, hra3, hsp3, hs03, hs13, hgp3, htp3,
    ⟨u4, u5, u6, u7p, u7, c13, c14, c15, c16p, bor, n6, n7,
     hx263, hx273, ha13, ha23, ha53, en6, en7, hL12, hL13, hL14, hL15, hu7⟩, hlk3⟩
  have ⟨hpos, hc8le1, hid⟩ := montRed8Body_arith hL3 hL4 hL5 hL6 hL7 en1 en2 en3 en4 en5 en6 en7
    hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15 hu7 hTlt
  have hc8n : (st3.ms.data.regs.get .a5).toNat = c16p.toNat - bor.toNat :=
    ha53 ▸ bv32_sub_toNat_of_le hpos
  let mFe : Fe8 := ⟨T.lo.l0, T.lo.l1, T.lo.l2, m3, m4, m5, m6, m7⟩
  let uFe : Fe8 := ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  refine ⟨hpc3, hdm3.trans (hdm2.trans hdm1), ha03, hra3, hsp3,
    ⟨uFe, mFe.val, mFe.val_lt, hs03, hs13, hgp3, htp3, hx263, hx273, ha13, ha23,
     hc8n ▸ hc8le1, hc8n ▸ hid⟩, ?_⟩
  rw [hlk3]; simp only [montRed8BodyLeak, List.append_assoc]

/-- **Full End-to-End Relocatable `.Lmont_red8_lazy` Theorem (`montRed8Lazy_spec`):**
composes `montRed8Body_spec` + 4-byte `j .Llazy_fold_add_reg` + `lazyFoldAdd_spec` +
`LimbGrind.mont_cancel_mod`, proving for ANY `T : Fe16` with `T.val ≤ (2^256 - 1)^2` that
`.Lmont_red8_lazy` writes `out : Fe8` to `outPtr` satisfying:
  `out.val < 2^256 ∧ (out.val * 2^256) % p256 = T.val % p256`
(and hence `out.val % p256 = montMul x y` whenever `T.val = x * y`!). -/
theorem montRed8Lazy_spec {img : ByteArray}
    {baseAddr redBase foldBase sp0 savedRa outPtr : BitVec 32}
    {T : Fe16} {old : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {delta : Int64}
    (halImg : baseAddr.toNat % 2 = 0) (hfitImg : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hsubRed : SubImageAt img montRed8BodySubr baseAddr redBase)
    (hsubFold : SubImageAt img lazyFoldAddSubr baseAddr foldBase)
    (halRed : redBase.toNat % 2 = 0) (halFold : foldBase.toNat % 2 = 0)
    (hjOff : redBase.toNat - baseAddr.toNat + 468 < img.size)
    (hjDec : decodeAt img (redBase.toNat - baseAddr.toNat + 468) =
      some (4, ⟨.JAL .x0 (.int64 delta)⟩))
    (hjTarget : ((redBase.toNat - baseAddr.toNat + 468 : Nat) : Int) + delta.toInt =
      ((foldBase.toNat - baseAddr.toNat : Nat) : Int))
    (hspAl : isAligned .W32 sp0 = true) (houtAl : isAligned .W32 outPtr = true)
    (hsp : d.regs.get .sp = sp0) (ht2 : d.regs.get .t2 = T.hi.l7)
    (hTle : T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1))
    (hframe : MontRed8FrameReadable d.dmem sp0 T savedRa outPtr)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .ra = savedRa ∧
        st.ms.data.regs.get .sp = sp0 + 80#32 ∧
        (∃ out : Fe8,
          out.val < 2 ^ 256 ∧
          (out.val * 2 ^ 256) % p256 = T.val % p256 ∧
          (∀ x y : Nat, T.val = x * y → out.val % p256 = montMul x y) ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ montRed8BodyLeak redBase sp0 ++
          [.fetch (redBase + 468#32) 4, .jump] ++
          lazyFoldAddLeak foldBase outPtr savedRa)
      ⟨⟨d, pcAt redBase 0⟩, tr⟩ := by
  have hfitB : redBase.toNat + montRed8BodySubr.size ≤ 2 ^ 32 := by
    have := hsubRed.1; have := hsubRed.2.2.1; omega
  have hfitF : foldBase.toNat + lazyFoldAddSubr.size ≤ 2 ^ 32 := by
    have := hsubFold.1; have := hsubFold.2.2.1; omega
  have hev1 := eventually_byteStepCT_subimage hsubRed
    (montRed8Body_spec (tr := tr) halRed hfitB hspAl hsp ht2 (Or.inr hTle) hframe)
  refine eventually_trans _ _ _ _ hev1 fun st1 h1 => ?_
  rcases h1 with ⟨hpc1, hdm1, ha01, hra1, hsp1,
    ⟨u, M, hMlt, hs01, hs11, hgp1, htp1, hx261, hx271, ha11, ha21, hc8le1, hid⟩, hlk1⟩
  have hpc1Eq : st1.ms.pc = pcAt baseAddr (redBase.toNat - baseAddr.toNat + 468) := by
    rw [hpc1]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    have := hsubRed.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  dsimp only at hpc1Eq hdm1 ha01 hra1 hsp1 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 hc8le1 hid hlk1
  subst hpc1Eq hlk1
  have hleBase := hsubFold.2.1
  have hloJ : 0 ≤ ((redBase.toNat - baseAddr.toNat + 468 : Nat) : Int) + delta.toInt := by omega
  have htoNatJ : (((redBase.toNat - baseAddr.toNat + 468 : Nat) : Int) + delta.toInt).toNat =
      foldBase.toNat - baseAddr.toNat := by omega
  refine reloc_jal_step (sz := 4) (rd := .x0) (delta := delta) halImg hfitImg hjOff hjDec hloJ
    (by have := hsubFold.2.2.1; have := hsubFold.1; omega) (by rw [htoNatJ]; omega) ?_
  have hx0 : d1.regs.set .x0
      (baseAddr + BitVec.ofNat 32 (redBase.toNat - baseAddr.toNat + 468 + 4)) =
      d1.regs := by simp [RegFile.set]
  have hpcFold : pcAt baseAddr
      (((redBase.toNat - baseAddr.toNat + 468 : Nat) : Int) + delta.toInt).toNat =
      pcAt foldBase 0 := by
    rw [htoNatJ]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hx0, hpcFold]
  have hev2 := eventually_byteStepCT_subimage hsubFold
    (lazyFoldAdd_spec (tr := tr ++ montRed8BodyLeak redBase sp0 ++
        [.fetch (baseAddr + BitVec.ofNat 32 (redBase.toNat - baseAddr.toNat + 468)) 4, .jump])
      halFold hfitF houtAl (by omega) ha01 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 rfl
      (hdm1.symm ▸ hmem))
  refine eventually_weaken _ _ _ _ (fun st2 h2 => ?_) hev2
  rcases h2 with ⟨hpc2, ha02, hsp2, hra2, ⟨out, houtVal, hdm2⟩, hlk2⟩
  -- No-double-wrap: `c8 = 1` implies `u.val < p256`, so `u.val + c8 * p256Delta < 2^256`!
  have hnoWrap : u.val + (d1.regs.get .a5).toNat * p256Delta < 2 ^ 256 := by
    have hMbound : M * p256 ≤ (2 ^ 256 - 1) * p256 := Nat.mul_le_mul_right p256 (by omega)
    have hmax : (2 ^ 256 - 1) * (2 ^ 256 - 1) + (2 ^ 256 - 1) * p256 <
        2 ^ 256 * (2 ^ 256 + p256) := by
      have h1 : (2 ^ 256 - 1) * (2 ^ 256 - 1) < 2 ^ 256 * 2 ^ 256 :=
        Nat.mul_lt_mul'' (by omega) (by omega)
      have h2 : (2 ^ 256 - 1) * p256 < 2 ^ 256 * p256 :=
        Nat.mul_lt_mul_of_pos_right (by omega) p256_pos
      have h3 : 2 ^ 256 * 2 ^ 256 + 2 ^ 256 * p256 = 2 ^ 256 * (2 ^ 256 + p256) :=
        (Nat.mul_add ..).symm
      omega
    have hdel : p256 + p256Delta = 2 ^ 256 := p256_add_delta
    have hult := u.val_lt
    have hc01 : (d1.regs.get .a5).toNat = 0 ∨ (d1.regs.get .a5).toNat = 1 := by omega
    rcases hc01 with h0 | h1
    · rw [h0]; omega
    · rw [h1] at hid ⊢; omega
  have houtEq : out.val = u.val + (d1.regs.get .a5).toNat * p256Delta := by
    rw [houtVal, Nat.mod_eq_of_lt hnoWrap]
  have hcong : (out.val * 2 ^ 256) % p256 = T.val % p256 := by
    have hdel : p256 + p256Delta = 2 ^ 256 := p256_add_delta
    have hmul : (d1.regs.get .a5).toNat * p256 + (d1.regs.get .a5).toNat * p256Delta =
        (d1.regs.get .a5).toNat * 2 ^ 256 := by
      rw [← Nat.mul_add, hdel]
    have h1 : out.val + (d1.regs.get .a5).toNat * p256 =
        u.val + (d1.regs.get .a5).toNat * 2 ^ 256 := by omega
    have h2 : out.val * 2 ^ 256 + ((d1.regs.get .a5).toNat * 2 ^ 256) * p256 =
        T.val + M * p256 := by
      calc out.val * 2 ^ 256 + ((d1.regs.get .a5).toNat * 2 ^ 256) * p256
          = out.val * 2 ^ 256 + ((d1.regs.get .a5).toNat * p256) * 2 ^ 256 := by
              rw [Nat.mul_right_comm (d1.regs.get .a5).toNat (2 ^ 256) p256]
        _ = (out.val + (d1.regs.get .a5).toNat * p256) * 2 ^ 256 := (Nat.add_mul ..).symm
        _ = 2 ^ 256 * (u.val + (d1.regs.get .a5).toNat * 2 ^ 256) := by
              rw [h1, Nat.mul_comm]
        _ = T.val + M * p256 := hid.symm
    have h3 := congrArg (· % p256) h2
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h3
  refine ⟨hra1 ▸ hpc2, ha02, hra1 ▸ hra2, hsp1 ▸ hsp2, ⟨out, out.val_lt, hcong, ?_, hdm2⟩, ?_⟩
  · intro x y hxy
    rw [hxy] at hcong
    have hm : (2 ^ 256 * (out.val % p256)) % p256 = (x * y) % p256 := by
      rw [Nat.mul_comm, Nat.mod_mul_mod, hcong]
    exact mont_cancel_mod hm (show (2 ^ 256 * p256RInv) % p256 = 1 by decide)
      (Nat.mod_lt _ p256_pos)
  · have haddr : baseAddr + BitVec.ofNat 32 (redBase.toNat - baseAddr.toNat + 468) =
        redBase + 468#32 := by
      apply BitVec.eq_of_toNat_eq
      have := hsubRed.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hlk2, haddr, hra1]

/-! ### `SubImageAt` Certificates for `.Lmont_red8_lazy` Body (7 Binaries!) -/

theorem montRed8Body_subimage_ecdh_3core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) montRed8BodySubr 0#32 0x29c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem montRed8Body_subimage_ecdh_3core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) montRed8BodySubr 0#32 0x54c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem montRed8Body_subimage_ecdh_3core_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) montRed8BodySubr 0#32 0x498#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem montRed8Body_subimage_ecdh_4core_c0 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c0) montRed8BodySubr 0#32 0x6b8#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem montRed8Body_subimage_ecdh_4core_c1 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c1) montRed8BodySubr 0#32 0x6fc#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem montRed8Body_subimage_ecdh_4core_c3 :
    SubImageAt (bioImageBytes p256_ecdh_4core_c3) montRed8BodySubr 0#32 0x6e0#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem montRed8Body_subimage_verify_1core :
    SubImageAt (bioImageBytes p256_verify_1core) montRed8BodySubr 0#32 0x32c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 2. Shared CT `csub_n` Primitives (`sub8_buf` & `csel8`, `4core_c2` & `3core_c2`) -/

/-- Exact 38B `sub8_buf` halfwords shared byte-for-byte in `p256_4core_c2` & `p256_3core_c2`. -/
noncomputable def sub8BufHws : List (BitVec 16) :=
  bioSliceHws p256_4core_c2 0x5e4 0x60a

/-- Standalone 38-byte `sub8_buf` image (`0x000..0x026`). -/
noncomputable def sub8BufSubr : ByteArray :=
  bioHalfwordsToBytes sub8BufHws

/-- Exact 26B `csel8` halfword slice shared byte-for-byte in `p256_4core_c2` & `p256_3core_c2`. -/
noncomputable def csel8Hws : List (BitVec 16) :=
  bioSliceHws p256_4core_c2 0x60c 0x626

/-- Standalone 26-byte `csel8` image (`0x000..0x01a`). -/
noncomputable def csel8Subr : ByteArray :=
  bioHalfwordsToBytes csel8Hws

/-- Separation predicate for a contiguous word array `ws` starting at `base`. -/
noncomputable def wordsAt (base : BitVec 32) : List (BitVec 32) → Mem 32 → Prop
  | [] => Eq ∅
  | w :: rest => Eq ((UInt32.ofBitVec w).At base) ⋆ wordsAt (base + 4#32) rest

/-- Alias-safe read-only predicate for a contiguous word array `ws` starting at `base`. -/
noncomputable def WordsReadable (dm : Mem 32) (base : BitVec 32) : List (BitVec 32) → Prop
  | [] => True
  | w :: rest =>
    (∃ R, dm =⋆ Eq ((UInt32.ofBitVec w).At base) ⋆ R) ∧ WordsReadable dm (base + 4#32) rest

/-- Public `CtProfile.bao1x` leakage trace of `sub8_buf` loop for `k ≥ 1` remaining iterations. -/
noncomputable def sub8BufLoopLeak (base a0 a1 a2 : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    [.fetch (base + 4#32) 2, .load a1 .W32, .fetch (base + 6#32) 2, .load a2 .W32,
     .fetch (base + 8#32) 4, .fetch (base + 12#32) 4, .fetch (base + 16#32) 4,
     .fetch (base + 20#32) 2, .fetch (base + 22#32) 2, .store a0 .W32,
     .fetch (base + 24#32) 2, .fetch (base + 26#32) 2, .fetch (base + 28#32) 2,
     .fetch (base + 30#32) 2, .fetch (base + 32#32) 2,
     .fetch (base + 34#32) 2, .branch (decide (k ≠ 0))] ++
    sub8BufLoopLeak base (a0 + 4#32) (a1 + 4#32) (a2 + 4#32) k

/-- Public `CtProfile.bao1x` leakage trace of `csel8` loop for `k ≥ 1` remaining iterations. -/
noncomputable def csel8LoopLeak (base a0 a1 : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    [.fetch (base + 2#32) 2, .load a0 .W32, .fetch (base + 4#32) 2, .load a1 .W32,
     .fetch (base + 6#32) 2, .fetch (base + 8#32) 4, .fetch (base + 12#32) 2,
     .fetch (base + 14#32) 2, .store a0 .W32,
     .fetch (base + 16#32) 2, .fetch (base + 18#32) 2, .fetch (base + 20#32) 2,
     .fetch (base + 22#32) 2, .branch (decide (k ≠ 0))] ++
    csel8LoopLeak base (a0 + 4#32) (a1 + 4#32) k

/-- **Relocatable CT Correctness of `sub8_buf` via `Kraken.tailrec_loop` (`sub8Buf_spec`):**
constant-time 8-limb borrow subtraction `dst := (A - B) mod 2^256`, returning `t0 = borrow ∈ {0, 1}`
satisfying `evalWords32 res + evalWords32 b = evalWords32 a + 2^256 * bor`. -/
theorem sub8Buf_spec {subrBase dstPtr aPtr bPtr : BitVec 32} {dst a b : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sub8BufSubr.size ≤ 2 ^ 32)
    (hdstAl : isAligned .W32 dstPtr = true) (haAl : isAligned .W32 aPtr = true)
    (hbAl : isAligned .W32 bPtr = true)
    (hdLen : dst.length = 8) (haLen : a.length = 8) (hbLen : b.length = 8)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = aPtr) (ha2 : d.regs.get .a2 = bPtr)
    (hmem : d.dmem =⋆ wordsAt dstPtr dst ⋆ wordsAt aPtr a ⋆ wordsAt bPtr b ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sub8BufSubr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ (res : List (BitVec 32)) (bor : BitVec 32),
          res.length = 8 ∧ bor.toNat ≤ 1 ∧ st.ms.data.regs.get .t0 = bor ∧
          evalWords32 res + evalWords32 b = evalWords32 a + 2 ^ 256 * bor.toNat ∧
          (st.ms.data.dmem =⋆ wordsAt dstPtr res ⋆ wordsAt aPtr a ⋆ wordsAt bPtr b ⋆ R)) ∧
        st.leak = tr ++ [.fetch subrBase 2, .fetch (subrBase + 2#32) 2] ++
          sub8BufLoopLeak subrBase dstPtr aPtr bPtr 8 ++
          [.fetch (subrBase + 36#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz : sub8BufSubr.size = 38 := by rw [sub8BufSubr, size_bioHalfwordsToBytes]; decide
  refine reloc_aluBlock_step [(2, .ADDI .t0 .x0 (.int64 0)), (2, .ADDI .a5 .x0 (.int64 8))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  dsimp only [evalAluOps, evalAluOp32, blockByteSize, aluBlockLeak]
  rw [BitVec.add_zero]
  let onLoop : (Nat × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × (Mem 32 → Prop) × LeakTrace 32) →
      MachineStateCT 32 → Prop :=
    fun ⟨n, dp, ap, bp, bIn, ds, al, bl, F, trL⟩ st =>
      1 ≤ n ∧ n ≤ 8 ∧ bIn.toNat ≤ 1 ∧ ds.length = n ∧ al.length = n ∧ bl.length = n ∧
      isAligned .W32 dp = true ∧ isAligned .W32 ap = true ∧ isAligned .W32 bp = true ∧
      st.ms.pc = pcAt subrBase 4 ∧
      st.ms.data.regs.get .a0 = dp ∧ st.ms.data.regs.get .a1 = ap ∧
      st.ms.data.regs.get .a2 = bp ∧ st.ms.data.regs.get .t0 = bIn ∧
      st.ms.data.regs.get .a5 = BitVec.ofNat 32 n ∧
      st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
      (st.ms.data.dmem =⋆ wordsAt dp ds ⋆ wordsAt ap al ⋆ wordsAt bp bl ⋆ F) ∧
      st.leak = trL
  let onExit : (Nat × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × (Mem 32 → Prop) × LeakTrace 32) →
      MachineStateCT 32 → Prop :=
    fun ⟨n, dp, ap, bp, bIn, _, al, bl, F, trL⟩ st =>
      st.ms.pc = pcAt subrBase 36 ∧
      st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
      (∃ (res : List (BitVec 32)) (bor : BitVec 32),
        res.length = n ∧ bor.toNat ≤ 1 ∧ st.ms.data.regs.get .t0 = bor ∧
        evalWords32 res + evalWords32 bl + bIn.toNat =
          evalWords32 al + 2 ^ (32 * n) * bor.toNat ∧
        (st.ms.data.dmem =⋆ wordsAt dp res ⋆ wordsAt ap al ⋆ wordsAt bp bl ⋆ F)) ∧
      st.leak = trL ++ sub8BufLoopLeak subrBase dp ap bp n
  refine eventually_trans _ _ _ _
    (tailrec_loop onLoop onExit (fun x y => x.1 < y.1) (InvImage.wf Prod.fst Nat.lt_wfRel.wf)
      (8, dstPtr, aPtr, bPtr, 0#32, dst, a, b, R,
       tr ++ [.fetch subrBase 2, .fetch (subrBase + 2#32) 2]) ?_ ?_ (fun _ h => h)) ?_
  · refine ⟨by decide, by decide, by decide, hdLen, haLen, hbLen, hdstAl, haAl, hbAl, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem, rfl⟩
    · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha0
    · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha1
    · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha2
    · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      change 0#32 + (0 : Int64).toBitVec.setWidth 32 = 0#32; decide
    · rw [RegFile.get_set_same _ (by decide)]
      change 0#32 + (8 : Int64).toBitVec.setWidth 32 = 8#32; decide
    · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
    · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
  · rintro ⟨n, dp, ap, bp, bIn, ds, al, bl, F, trL⟩ ⟨⟨dL, pcL⟩, lkL⟩
      ⟨hn1, hn8, hbIn, hdl, hal', hbl, hdpA, hapA, hbpA, hpcL,
       ha0L, ha1L, ha2L, ht0L, ha5L, hspL, hraL, hmemL, hlkL⟩
    dsimp only at hpcL ha0L ha1L ha2L ht0L ha5L hspL hraL hmemL hlkL
    subst hpcL hlkL
    cases ds with
    | nil => simp at hdl; omega
    | cons dw drest =>
      cases al with
      | nil => simp at hal'; omega
      | cons aw arest =>
        cases bl with
        | nil => simp at hbl; omega
        | cons bw brest =>
          cases n with
          | zero => omega
          | succ k =>
            rcases dL with ⟨rfL, dmL, csrsL⟩; cases rfL
            dsimp only [RegFile.get] at ha0L ha1L ha2L ht0L ha5L hspL hraL
            rw [ha0L, ha1L, ha2L, ht0L, ha5L]
            unfold wordsAt at hmemL
            refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := aw)
              hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
              (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel)
              (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hapA) ?_
            refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := bw)
              hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
              (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; ecancel)
              (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hbpA) ?_
            refine reloc_aluBlock_step [(4, .SLTU .s0 .a3 .t0), (4, .SUB .a3 .a3 .t0),
              (4, .SLTU .t0 .a3 .a4), (2, .SUB .a3 .a3 .a4)]
              hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
            ralu_norm
            refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a0) (old := dw)
              hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
              (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; ecancel)
              (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hdpA)
              fun dm' hdm' => ?_
            dsimp only [RegFile.get, RegFile.set] at hdm'; rw [BitVec.add_zero] at hdm'
            refine reloc_aluBlock_step [(2, .ADD .t0 .t0 .s0), (2, .ADDI .a0 .a0 (.int64 4)),
              (2, .ADDI .a1 .a1 (.int64 4)), (2, .ADDI .a2 .a2 (.int64 4)),
              (2, .ADDI .a5 .a5 (.int64 (-1)))]
              hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
            ralu_norm
            have hsub1 : BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 =
                BitVec.ofNat 32 k := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add,
                show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
                BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
            have h4w : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
            rw [hsub1, h4w]
            refine reloc_bne_step (sz := 2) (rs1 := .a5) (rs2 := .x0) (delta := -30)
              hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
              (fun _ => by decide)
              (fun _ => by have h30 : (-30 : Int64).toInt = -30 := rfl; rw [h30]; omega)
              (fun _ => by decide) ?_
            dsimp only [RegFile.get]
            have hne_iff : (BitVec.ofNat 32 k != 0#32) = decide (k ≠ 0) := by
              by_cases hk0 : k = 0
              · subst hk0; decide
              · have hlt : k < 2 ^ 32 := by omega
                simp only [hk0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
                intro heq
                have := congrArg BitVec.toNat heq
                simp [BitVec.toNat_ofNat] at this
                omega
            rw [hne_iff]
            have ⟨hlimb, hboLe⟩ := bv32_sbb_limb_nat aw bw bIn hbIn
            let dw' := aw - bIn - bw
            let bMid := cond ((aw - bIn).ult bw) 1#32 0#32 + cond (aw.ult bIn) 1#32 0#32
            by_cases hk0 : k = 0
            · subst hk0
              have hdNil : drest = [] := by simpa using hdl
              have haNil : arest = [] := by simpa using hal'
              have hbNil : brest = [] := by simpa using hbl
              subst hdNil haNil hbNil
              refine .done _ (.break ⟨rfl, hspL, hraL, ⟨[dw'], bMid, rfl, hboLe, rfl, ?_, ?_⟩, ?_⟩)
              · dsimp only [evalWords32, evalRadix, List.map, dw', bMid]; omega
              · dsimp only [wordsAt, dw']; ecancel
              · simp only [sub8BufLoopLeak, List.append_assoc, List.cons_append, List.nil_append,
                  BitVec.add_zero]
            · simp only [hk0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
              let F' := Eq ((UInt32.ofBitVec dw').At dp) ⋆ Eq ((UInt32.ofBitVec aw).At ap) ⋆
                Eq ((UInt32.ofBitVec bw).At bp) ⋆ F
              refine .done _ (.loop (k, dp + 4#32, ap + 4#32, bp + 4#32, bMid,
                  drest, arest, brest, F', _)
                ⟨by omega, by omega, hboLe, by simp at hdl; omega, by simp at hal'; omega,
                 by simp at hbl; omega, isAligned32_add_const hdpA 4 (by decide),
                 isAligned32_add_const hapA 4 (by decide), isAligned32_add_const hbpA 4 (by decide),
                 rfl, rfl, rfl, rfl, rfl, rfl, hspL, hraL, ?_, rfl⟩
                (by omega) (fun t ht => ?_))
              · dsimp only [F', dw']; ecancel
              · rcases ht with
                  ⟨hpcT, hspT, hraT, ⟨resT, borT, hrLen, hborT, ht0T, hvalT, hdmT⟩, hlkT⟩
                refine ⟨hpcT, hspT, hraT,
                  ⟨dw' :: resT, borT, by simp [hrLen], hborT, ht0T, ?_, ?_⟩, ?_⟩
                · dsimp only [evalWords32, evalRadix, List.map, dw', bMid] at hvalT ⊢
                  have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
                    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
                  rw [hpow, Nat.mul_assoc]
                  have hscaled := congrArg (2 ^ 32 * ·) hvalT
                  simp only [Nat.mul_add] at hscaled
                  omega
                · dsimp only [F', wordsAt] at hdmT ⊢; ecancel
                · rw [hlkT]
                  simp only [sub8BufLoopLeak, hk0, ne_eq, not_false_eq_true, decide_true,
                    List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]
  · intro st ⟨hpcE, hspE, hraE, ⟨res, bor, hrLen, hbor, ht0E, hvalE, hdmE⟩, hlkE⟩
    rcases st with ⟨⟨dE, pcE⟩, lkE⟩
    dsimp only at hpcE hspE hraE ht0E hdmE hlkE
    subst hpcE hlkE
    refine reloc_ret_step (off := 36) (sz := 2) hal hfit (by omega)
      (decodeAt_of_hws (by decide) (by decide)) ?_
    refine .done _ ⟨by rw [hraE], hspE, hraE,
      ⟨res, bor, hrLen, hbor, ht0E, by simpa using hvalE, hdmE⟩, by rw [hraE]⟩

/-- **Relocatable CT Correctness of `csel8` via `Kraken.tailrec_loop` (`csel8_spec`):**
constant-time masked selection `dst[i] := if mask = -1 then dst[i] else src[i]` (equivalently
`((dst[i] ^^^ src[i]) &&& mask) ^^^ src[i]`) for all 8 words, using `Kraken.tailrec_loop`. -/
theorem csel8_spec {subrBase dstPtr srcPtr mask : BitVec 32} {dst src : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + csel8Subr.size ≤ 2 ^ 32)
    (hdstAl : isAligned .W32 dstPtr = true) (hsrcAl : isAligned .W32 srcPtr = true)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hdLen : dst.length = 8) (hsLen : src.length = 8)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = srcPtr) (ht0 : d.regs.get .t0 = mask)
    (hmem : d.dmem =⋆ wordsAt dstPtr dst ⋆ wordsAt srcPtr src ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x csel8Subr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ wordsAt dstPtr (if mask = 0xffffffff#32 then dst else src) ⋆
          wordsAt srcPtr src ⋆ R) ∧
        st.leak = tr ++ [.fetch subrBase 2] ++ csel8LoopLeak subrBase dstPtr srcPtr 8 ++
          [.fetch (subrBase + 24#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz : csel8Subr.size = 26 := by rw [csel8Subr, size_bioHalfwordsToBytes]; decide
  have hbitSel : ∀ a b : BitVec 32,
      ((a ^^^ b) &&& mask) ^^^ b = if mask = 0xffffffff#32 then a else b := fun a b => by
    rcases hmask with rfl | rfl
    · grind
    · have ha : (a ^^^ b) &&& 0xffffffff#32 = a ^^^ b := by grind
      simp only [↓reduceIte, ha]; grind
  -- Prologue: `li a5, 8`
  refine reloc_aluBlock_step [(2, .ADDI .a5 .x0 (.int64 8))]
    hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  dsimp only [evalAluOps, evalAluOp32, blockByteSize, aluBlockLeak]
  rw [BitVec.add_zero]
  -- Loop over `n ∈ 1..8` via `Kraken.tailrec_loop`!
  let onLoop : (Nat × BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32) ×
      (Mem 32 → Prop) × LeakTrace 32) → MachineStateCT 32 → Prop :=
    fun ⟨n, dp, sp', ds, ss, F, trL⟩ st =>
      1 ≤ n ∧ n ≤ 8 ∧ ds.length = n ∧ ss.length = n ∧
      isAligned .W32 dp = true ∧ isAligned .W32 sp' = true ∧
      st.ms.pc = pcAt subrBase 2 ∧
      st.ms.data.regs.get .a0 = dp ∧ st.ms.data.regs.get .a1 = sp' ∧
      st.ms.data.regs.get .t0 = mask ∧ st.ms.data.regs.get .a5 = BitVec.ofNat 32 n ∧
      st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
      (st.ms.data.dmem =⋆ wordsAt dp ds ⋆ wordsAt sp' ss ⋆ F) ∧
      st.leak = trL
  let onExit : (Nat × BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32) ×
      (Mem 32 → Prop) × LeakTrace 32) → MachineStateCT 32 → Prop :=
    fun ⟨n, dp, sp', ds, ss, F, trL⟩ st =>
      st.ms.pc = pcAt subrBase 24 ∧
      st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
      (st.ms.data.dmem =⋆ wordsAt dp (if mask = 0xffffffff#32 then ds else ss) ⋆
        wordsAt sp' ss ⋆ F) ∧
      st.leak = trL ++ csel8LoopLeak subrBase dp sp' n
  refine eventually_trans _ _ _ _
    (tailrec_loop onLoop onExit (fun a b => a.1 < b.1)
      (InvImage.wf Prod.fst Nat.lt_wfRel.wf)
      (8, dstPtr, srcPtr, dst, src, R, tr ++ [.fetch subrBase 2]) ?_ ?_ (fun _ h => h)) ?_
  · refine ⟨by decide, by decide, hdLen, hsLen, hdstAl, hsrcAl, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
      hmem, rfl⟩
    · rw [RegFile.get_set_of_ne _ (by decide)]; exact ha0
    · rw [RegFile.get_set_of_ne _ (by decide)]; exact ha1
    · rw [RegFile.get_set_of_ne _ (by decide)]; exact ht0
    · rw [RegFile.get_set_same _ (by decide)]
      change 0#32 + (8 : Int64).toBitVec.setWidth 32 = 8#32; decide
    · rw [RegFile.get_set_of_ne _ (by decide)]
    · rw [RegFile.get_set_of_ne _ (by decide)]
  · rintro ⟨n, dp, sp', ds, ss, F, trL⟩ ⟨⟨dL, pcL⟩, lkL⟩
      ⟨hn1, hn8, hdl, hsl, hdpA, hspA, hpcL, ha0L, ha1L, ht0L, ha5L, hspL, hraL, hmemL, hlkL⟩
    dsimp only at hpcL ha0L ha1L ht0L ha5L hspL hraL hmemL hlkL
    subst hpcL hlkL
    cases ds with
    | nil => simp at hdl; omega
    | cons dw drest =>
      cases ss with
      | nil => simp at hsl; omega
      | cons sw srest =>
        cases n with
        | zero => omega
        | succ k =>
          rcases dL with ⟨rfL, dmL, csrsL⟩
          cases rfL
          dsimp only [RegFile.get] at ha0L ha1L ht0L ha5L hspL hraL
          rw [ha0L, ha1L, ht0L, ha5L]
          unfold wordsAt at hmemL
          refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a0) (v := dw)
            hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
            (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; ecancel)
            (by dsimp only [RegFile.get]; rw [BitVec.add_zero]; exact hdpA) ?_
          refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a1) (v := sw)
            hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
            (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; ecancel)
            (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hspA) ?_
          refine reloc_aluBlock_step [(2, .XOR .a3 .a3 .a4), (4, .AND .a3 .a3 .t0),
            (2, .XOR .a3 .a3 .a4)] hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
          ralu_norm
          rw [hbitSel dw sw]
          refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a0) (old := dw)
            hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
            (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; ecancel)
            (by dsimp only [RegFile.get, RegFile.set]; rw [BitVec.add_zero]; exact hdpA)
            fun dm' hdm' => ?_
          dsimp only [RegFile.get, RegFile.set] at hdm'; rw [BitVec.add_zero] at hdm'
          refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 4)), (2, .ADDI .a1 .a1 (.int64 4)),
            (2, .ADDI .a5 .a5 (.int64 (-1)))] hal hfit
            (decodeAluBlock_of_hws (by decide) (by decide)) ?_
          ralu_norm
          have hsub1 : BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 =
              BitVec.ofNat 32 k := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add,
              show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            omega
          have h4w : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
          rw [hsub1, h4w]
          refine reloc_bne_step (sz := 2) (rs1 := .a5) (rs2 := .x0) (delta := -20)
            hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
            (fun _ => by decide)
            (fun _ => by have h20 : (-20 : Int64).toInt = -20 := rfl; rw [h20]; omega)
            (fun _ => by decide) ?_
          dsimp only [RegFile.get]
          have hne_iff : (BitVec.ofNat 32 k != 0#32) = decide (k ≠ 0) := by
            by_cases hk0 : k = 0
            · subst hk0; decide
            · have hlt : k < 2 ^ 32 := by omega
              simp only [hk0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
              intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
          rw [hne_iff]
          by_cases hk0 : k = 0
          · subst hk0
            have hdNil : drest = [] := by simpa using hdl
            have hsNil : srest = [] := by simpa using hsl
            subst hdNil hsNil
            refine .done _ (.break ⟨rfl, hspL, hraL, ?_, ?_⟩)
            · by_cases hm : mask = 0xffffffff#32 <;>
                simp only [hm, ↓reduceIte, wordsAt] at hdm' ⊢ <;> ecancel
            · simp only [csel8LoopLeak, List.append_assoc, List.cons_append, List.nil_append,
                BitVec.add_zero]
          · simp only [hk0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
            let F' := Eq ((UInt32.ofBitVec (if mask = 0xffffffff#32 then dw else sw)).At dp) ⋆
              Eq ((UInt32.ofBitVec sw).At sp') ⋆ F
            refine .done _ (.loop (k, dp + 4#32, sp' + 4#32, drest, srest, F', _)
              ⟨by omega, by omega, by simp at hdl; omega, by simp at hsl; omega,
               isAligned32_add_const hdpA 4 (by decide), isAligned32_add_const hspA 4 (by decide),
               rfl, rfl, rfl, rfl, rfl, hspL, hraL, ?_, rfl⟩
              (by omega) (fun t ht => ?_))
            · dsimp only [F']; ecancel
            · rcases ht with ⟨hpcT, hspT, hraT, hdmT, hlkT⟩
              refine ⟨hpcT, hspT, hraT, ?_, ?_⟩
              · dsimp only [F'] at hdmT
                by_cases hm : mask = 0xffffffff#32 <;>
                  simp only [hm, ↓reduceIte, wordsAt] at hdmT ⊢ <;> ecancel
              · rw [hlkT]
                simp only [csel8LoopLeak, hk0, ne_eq, not_false_eq_true, decide_true,
                  List.append_assoc, List.cons_append, List.nil_append, BitVec.add_zero]
  · intro st ⟨hpcE, hspE, hraE, hdmE, hlkE⟩
    rcases st with ⟨⟨dE, pcE⟩, lkE⟩
    dsimp only at hpcE hspE hraE hdmE hlkE
    subst hpcE hlkE
    refine reloc_ret_step (off := 24) (sz := 2) hal hfit (by omega)
      (decodeAt_of_hws (by decide) (by decide)) ?_
    refine .done _ ⟨by rw [hraE], hspE, hraE, hdmE, by rw [hraE]⟩

theorem sub8Buf_subimage_4core_c2 :
    SubImageAt (bioImageBytes p256_4core_c2) sub8BufSubr 0#32 0x5e4#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem sub8Buf_subimage_3core_c2 :
    SubImageAt (bioImageBytes p256_3core_c2) sub8BufSubr 0#32 0x554#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem csel8_subimage_4core_c2 :
    SubImageAt (bioImageBytes p256_4core_c2) csel8Subr 0#32 0x60c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)
theorem csel8_subimage_3core_c2 :
    SubImageAt (bioImageBytes p256_3core_c2) csel8Subr 0#32 0x57c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
