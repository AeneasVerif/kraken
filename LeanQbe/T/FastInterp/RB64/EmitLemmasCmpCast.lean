/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.EmitLemmasBase
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas
import LeanQbe.T.FastInterp.OpSimLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Comparison, Select, Cast, and Prefetch Emission Soundness (`EmitLemmasCmpCast`)

Proves `emitCmpRI_sound`, `emitCmpRR_sound`, `emitCmp_sound`, and per-opcode
`emitOp_{cmp,select,zext,sext,trunc,ofBool,bitcast,prefetch}_sound`
covering `cmp` (direct `OptOp.cmp`/`OptOp.cmpi`, all 10 predicates, `.bool` and `.bits n`),
`select`, `zext`, `sext`, `trunc`, `ofBool`, `bitcast`, and `prefetch`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## Comparison Word Identities -/

private theorem u64_lt_one_iff (x : UInt64) : (x < 1) ↔ x = 0 := by u64_omega

private theorem u64_lt_add_one_iff {x y : UInt64} (hne : y ≠ RB64.mask64) :
    (x < y + 1) ↔ x ≤ y := by
  have := y.toNat_lt; have : y.toNat ≠ 2 ^ 64 - 1 := fun h => hne (UInt64.toNat.inj h)
  u64_omega

private theorem sext64_toInt_range {w : Nat} (hw0 : 0 < w) (hw : w ≤ 64)
    {x : UInt64} (hx : x.toNat < 2 ^ w) :
    -(2 : Int) ^ (w - 1) ≤ (sext64 (UInt8.ofNat (64 - w)) x).toInt ∧
      (sext64 (UInt8.ofNat (64 - w)) x).toInt ≤ (2 : Int) ^ (w - 1) - 1 := by
  let bv : BitVec w := BitVec.ofNat w x.toNat
  have hbv : enc (.bits w) bv = x := by
    apply UInt64.toNat.inj
    rw [enc_bits_toNat hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have heq : (sext64 (UInt8.ofNat (64 - w)) x).toInt = bv.toInt := by
    rw [← hbv, sext64_eq_toInt64_sextWord hw0 hw bv, sextWord_64_toInt hw0 hw bv]
  rw [heq]
  have h1 : -(2 : Int) ^ (w - 1) ≤ bv.toInt := by
    have := BitVec.le_toInt bv
    simpa [show (2 : Int) ^ w / 2 = (2 : Int) ^ (w - 1) by
      conv =>
        lhs
        rw [show w = (w - 1) + 1 by omega, Int.pow_succ, Int.mul_comm]
      exact Int.mul_ediv_cancel_left _ (by decide)] using this
  have h2 : bv.toInt < (2 : Int) ^ (w - 1) := BitVec.toInt_lt
  exact ⟨h1, by omega⟩

private theorem maxS_toInt {w : Nat} (hw0 : 0 < w) (hw : w ≤ 64) :
    ((((1 : UInt64) <<< (w - 1).toUInt64) - 1).toInt64).toInt = (2 : Int) ^ (w - 1) - 1 := by
  have hsh : ((1 : UInt64) <<< (w - 1).toUInt64).toNat = 2 ^ (w - 1) := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : w - 1 < 64),
      Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : w - 1 < 64))]
  have hp : 1 ≤ 2 ^ (w - 1) := Nat.pow_pos (by decide)
  have hle63 : 2 ^ (w - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsub : (((1 : UInt64) <<< (w - 1).toUInt64) - 1).toNat = 2 ^ (w - 1) - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hsh, UInt64.toNat_one]; omega),
      hsh, UInt64.toNat_one]
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_cond,
    UInt64.toNat_toBitVec, hsub]
  have hlt : 2 * (2 ^ (w - 1) - 1) < 2 ^ 64 := by omega
  simp only [hlt, ↓reduceIte, Int.ofNat_sub hp, Int.natCast_pow]
  rfl

private theorem int64_add_one_toInt {x : UInt64} (hlt : x.toInt64.toInt < 2 ^ 63 - 1) :
    (x + 1).toInt64.toInt = x.toInt64.toInt + 1 := by
  rw [← Int64.toInt_toBitVec x.toInt64, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_cond,
    UInt64.toNat_toBitVec] at hlt
  rw [← Int64.toInt_toBitVec (x + 1).toInt64, ← Int64.toInt_toBitVec x.toInt64,
    UInt64.toBitVec_toInt64, UInt64.toBitVec_toInt64,
    BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
    UInt64.toNat_toBitVec, UInt64.toNat_toBitVec]
  have hx := x.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at hx
  by_cases hsign : 2 * x.toNat < 2 ^ 64
  · simp only [hsign, ↓reduceIte] at hlt ⊢
    have hx1 : (x + 1).toNat = x.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [hx1]
    have hsign1 : 2 * (x.toNat + 1) < 2 ^ 64 := by omega
    simp only [hsign1, ↓reduceIte]
    omega
  · simp only [hsign, ↓reduceIte] at hlt ⊢
    by_cases hmax : x.toNat = 2 ^ 64 - 1
    · have hx1 : (x + 1).toNat = 0 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, hmax]
      rw [hx1, hmax]; decide
    · have hx1 : (x + 1).toNat = x.toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      rw [hx1]
      have hsign1 : ¬ (2 * (x.toNat + 1) < 2 ^ 64) := by omega
      simp only [hsign1, ↓reduceIte]
      omega

private theorem int64_lt_add_one_iff {a b : UInt64} (hlt : b.toInt64.toInt < 2 ^ 63 - 1) :
    (a.toInt64 < (b + 1).toInt64) ↔ a.toInt64 ≤ b.toInt64 := by
  rw [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, int64_add_one_toInt hlt]
  omega

private theorem int64_ge_min (x : Int64) :
    ((0x8000000000000000 : UInt64).toInt64) ≤ x := by
  rw [Int64.le_iff_toInt_le,
    show ((0x8000000000000000 : UInt64).toInt64).toInt = -(2 : Int) ^ 63 by decide,
    ← Int64.toInt_toBitVec]
  have h := BitVec.le_toInt x.toBitVec
  simpa using h

private theorem evalCmp_ule_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .ule) sh x y = if x ≤ y then 1 else 0 := by
  dsimp only [evalCmp, cmpCode, evalCmpBool]; by_cases h : x ≤ y <;> simp [h]

private theorem evalCmp_ugt_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .ugt) sh x y = if y < x then 1 else 0 := by
  dsimp only [evalCmp, cmpCode, evalCmpBool]; by_cases h : y < x <;> simp [h]

private theorem evalCmp_uge_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .uge) sh x y = if y ≤ x then 1 else 0 := by
  dsimp only [evalCmp, cmpCode, evalCmpBool]; by_cases h : y ≤ x <;> simp [h]

private theorem evalCmp_slt_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .slt) sh x y = if sext64 sh x < sext64 sh y then 1 else 0 := by
  dsimp only [evalCmp, cmpCode, evalCmpBool]; by_cases h : sext64 sh x < sext64 sh y <;> simp [h]

private theorem evalCmp_sle_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .sle) sh x y = if sext64 sh x ≤ sext64 sh y then 1 else 0 := by
  dsimp only [evalCmp, cmpCode, evalCmpBool]; by_cases h : sext64 sh x ≤ sext64 sh y <;> simp [h]

private theorem evalCmp_sgt_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .sgt) sh x y = if sext64 sh y < sext64 sh x then 1 else 0 := by
  dsimp only [evalCmp, cmpCode, evalCmpBool]; by_cases h : sext64 sh y < sext64 sh x <;> simp [h]

private theorem evalCmp_sge_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .sge) sh x y = if sext64 sh y ≤ sext64 sh x then 1 else 0 := by
  dsimp only [evalCmp, cmpCode, evalCmpBool]; by_cases h : sext64 sh y ≤ sext64 sh x <;> simp [h]

private theorem evalCmp_0_eq (sh : UInt8) (x y : UInt64) :
    evalCmp 0 sh x y = if x == y then 1 else 0 := rfl

private theorem evalCmp_1_eq (sh : UInt8) (x y : UInt64) :
    evalCmp 1 sh x y = if x != y then 1 else 0 := rfl

private theorem evalCmp_2_eq (sh : UInt8) (x y : UInt64) :
    evalCmp 2 sh x y = if x < y then 1 else 0 := by
  dsimp only [evalCmp, evalCmpBool]; by_cases h : x < y <;> simp [h]

private theorem evalCmp_5_eq (sh : UInt8) (x y : UInt64) :
    evalCmp 5 sh x y = if y ≤ x then 1 else 0 := by
  dsimp only [evalCmp, evalCmpBool]; by_cases h : y ≤ x <;> simp [h]

private theorem evalCmp_6_eq (sh : UInt8) (x y : UInt64) :
    evalCmp 6 sh x y = if sext64 sh x < sext64 sh y then 1 else 0 := by
  dsimp only [evalCmp, evalCmpBool]; by_cases h : sext64 sh x < sext64 sh y <;> simp [h]

private theorem evalCmp_9_eq (sh : UInt8) (x y : UInt64) :
    evalCmp 9 sh x y = if sext64 sh y ≤ sext64 sh x then 1 else 0 := by
  dsimp only [evalCmp, evalCmpBool]; by_cases h : sext64 sh y ≤ sext64 sh x <;> simp [h]

private theorem sext64_0_eq (x : UInt64) : sext64 0 x = x.toInt64 := by
  dsimp only [sext64]; apply Int64.toBitVec_inj.mp; simp

private theorem sext64_and_widthMask (bw : Width) (x : UInt64) :
    sext64 bw.shift (x &&& bw.mask) = sext64 bw.shift x := by
  dsimp only [sext64]; congr 2; have := x.toNat_lt
  cases bw <;> (dsimp only [Width.shift, Width.mask]; u64_omega)

private theorem sext64_sext64_toUInt64 (bw : Width) (y : UInt64) :
    sext64 bw.shift ((sext64 bw.shift y).toUInt64 &&& bw.mask) = sext64 bw.shift y := by
  rw [sext64_and_widthMask]
  dsimp only [sext64]
  have hshl : ∀ (k : Nat), k < 64 →
      (((y <<< (UInt8.ofNat k).toUInt64).toInt64 >>>
          (UInt8.ofNat k).toUInt64.toInt64).toUInt64 <<< (UInt8.ofNat k).toUInt64) =
        y <<< (UInt8.ofNat k).toUInt64 := by
    intro k hk
    apply UInt64.eq_of_toBitVec_eq
    rw [UInt64.toBitVec_shiftLeft, Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight,
      UInt64.toBitVec_toInt64, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_toInt64]
    have hku : (UInt8.ofNat k).toUInt64.toBitVec = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      rw [UInt64.toNat_toBitVec, UInt8.toNat_toUInt64, UInt8.toNat_ofNat',
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hku]
    have hmodu : BitVec.ofNat 64 k % (64 : BitVec 64) = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 by decide,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmods : (BitVec.ofNat 64 k).smod (64 : BitVec 64) = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toInt_eq
      have h2k : 2 * k < 2 ^ 64 := by omega
      rw [BitVec.toInt_smod, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      simp only [h2k, ↓reduceIte, show (64 : BitVec 64).toInt = 64 by decide]
      rw [Int.fmod_eq_emod_of_nonneg _ (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
    have hshlEq : ∀ (v : BitVec 64), v <<< (BitVec.ofNat 64 k % 64) = v <<< k := fun v => by
      rw [hmodu]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    have hsshEq : ∀ (v : BitVec 64),
        v.sshiftRight' ((BitVec.ofNat 64 k).smod 64) = v.sshiftRight k :=
      fun v => by
        rw [hmods]
        change v.sshiftRight (BitVec.ofNat 64 k).toNat = v.sshiftRight k
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    rw [hshlEq, hshlEq, hsshEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight, hi, decide_true,
      Bool.true_and]
    by_cases hik : i < k
    · simp [hik]
    · have hadd : k + (i - k) = i := by omega
      simp [hik, hadd, hi]
      intro _; omega
  cases bw with
  | w8 =>
    dsimp only [Width.shift]
    rw [show (56 : UInt8) = UInt8.ofNat 56 from rfl, hshl 56 (by decide)]
  | w16 =>
    dsimp only [Width.shift]
    rw [show (48 : UInt8) = UInt8.ofNat 48 from rfl, hshl 48 (by decide)]
  | w32 =>
    dsimp only [Width.shift]
    rw [show (32 : UInt8) = UInt8.ofNat 32 from rfl, hshl 32 (by decide)]
  | w64 =>
    dsimp only [Width.shift]
    rw [show (0 : UInt8) = UInt8.ofNat 0 from rfl, hshl 0 (by decide)]

private theorem widthOfNat?_spec {w : Nat} {bw : Width} (h : QbeToRB64.widthOfNat? w = some bw) :
    (w = 8 ∧ bw = .w8) ∨ (w = 16 ∧ bw = .w16) ∨ (w = 32 ∧ bw = .w32) ∨ (w = 64 ∧ bw = .w64) := by
  dsimp only [QbeToRB64.widthOfNat?] at h
  split at h <;> cases h <;> simp

private theorem u64_eq_of_toInt64_toInt_eq {a b : UInt64} (h : a.toInt64.toInt = b.toInt64.toInt) :
    a = b := by
  have hi : a.toInt64 = b.toInt64 := Int64.toInt_inj.mp h
  apply UInt64.eq_of_toBitVec_eq
  simpa only [UInt64.toBitVec_toInt64] using congrArg Int64.toBitVec hi

private theorem sext64_eq_self_of_range {w : Nat} {bw : Width}
    (hw : QbeToRB64.widthOfNat? w = some bw)
    {z : UInt64} (hlo : -(2 : Int) ^ (w - 1) ≤ z.toInt64.toInt)
    (hhi : z.toInt64.toInt ≤ (2 : Int) ^ (w - 1) - 1) :
    sext64 bw.shift z = z.toInt64 := by
  apply Int64.toInt_inj.mp
  have hzlt := z.toNat_lt_size; have hsz : UInt64.size = 2 ^ 64 := rfl
  have hzInt : z.toInt64.toInt =
      if 2 * z.toNat < 2 ^ 64 then (z.toNat : Int) else (z.toNat : Int) - (2 : Int) ^ 64 := by
    rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_cond,
      UInt64.toNat_toBitVec]; rfl
  rw [hzInt] at hlo hhi ⊢
  have haux : ∀ (k : Nat) (hk0 : 0 < k) (hk64 : k ≤ 64) (sh : UInt8) (mask : UInt64),
      sh = UInt8.ofNat (64 - k) → mask.toNat = 2 ^ k - 1 →
      sext64 sh (z &&& mask) = sext64 sh z →
      -(2 : Int) ^ (k - 1) ≤ (if 2 * z.toNat < 2 ^ 64 then (z.toNat : Int)
        else (z.toNat : Int) - (2 : Int) ^ 64) →
      (if 2 * z.toNat < 2 ^ 64 then (z.toNat : Int)
        else (z.toNat : Int) - (2 : Int) ^ 64) ≤ (2 : Int) ^ (k - 1) - 1 →
      (sext64 sh z).toInt =
        if 2 * z.toNat < 2 ^ 64 then (z.toNat : Int) else (z.toNat : Int) - (2 : Int) ^ 64 := by
    intro k hk0 hk64 sh mask hsh hm hmask h1 h2
    have hbv : (sext64 sh z).toInt = (BitVec.ofNat k z.toNat).toInt := by
      have he := sext64_eq_toInt64_sextWord hk0 hk64 (BitVec.ofNat k z.toNat)
      have henc : enc (.bits k) (BitVec.ofNat k z.toNat) = z &&& mask := by
        apply UInt64.toNat.inj
        rw [enc_bits_toNat hk64, BitVec.toNat_ofNat, UInt64.toNat_and, hm,
          Nat.and_two_pow_sub_one_eq_mod]
      rw [← hmask, ← henc, hsh, he, sextWord_64_toInt hk0 hk64]
    rw [hbv, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    by_cases hsign : 2 * z.toNat < 2 ^ 64
    · simp only [hsign, ↓reduceIte] at h1 h2 ⊢
      have hzk : z.toNat < 2 ^ (k - 1) := by
        have hpow : ((2 ^ (k - 1) : Nat) : Int) = (2 : Int) ^ (k - 1) := by simp
        omega
      rw [Nat.mod_eq_of_lt (by omega : z.toNat < 2 ^ k)]
      have hlt2 : 2 * z.toNat < 2 ^ k := by omega
      simp only [hlt2, ↓reduceIte]
    · simp only [hsign, ↓reduceIte] at h1 h2 ⊢
      have hpow : ((2 ^ (k - 1) : Nat) : Int) = (2 : Int) ^ (k - 1) := by simp
      have hpowk : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by simp
      have hge : 2 ^ 64 - 2 ^ (k - 1) ≤ z.toNat := by omega
      have hlt64 : z.toNat < 2 ^ 64 := by rw [← hsz]; exact hzlt
      have hk_le64 : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk64
      have hdvd : 2 ^ k ∣ 2 ^ 64 := ⟨2 ^ (64 - k), by rw [← Nat.pow_add, Nat.add_sub_cancel' hk64]⟩
      have hmod : z.toNat % 2 ^ k = z.toNat + 2 ^ k - 2 ^ 64 := by
        have hsum : z.toNat = (2 ^ 64 - 2 ^ k) + (z.toNat + 2 ^ k - 2 ^ 64) := by omega
        have hd2 : 2 ^ k ∣ (2 ^ 64 - 2 ^ k) := by
          rcases hdvd with ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hq]
        conv => lhs; rw [hsum]
        rcases hd2 with ⟨q, hq⟩
        rw [hq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hge2 : ¬ (2 * (z.toNat + 2 ^ k - 2 ^ 64) < 2 ^ k) := by omega
      simp only [hge2, ↓reduceIte]
      omega
  rcases widthOfNat?_spec hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact haux 8 (by decide) (by decide) 56 0xff rfl (by decide)
      (sext64_and_widthMask .w8 z) hlo hhi
  · exact haux 16 (by decide) (by decide) 48 0xffff rfl (by decide)
      (sext64_and_widthMask .w16 z) hlo hhi
  · exact haux 32 (by decide) (by decide) 32 0xffffffff rfl (by decide)
      (sext64_and_widthMask .w32 z) hlo hhi
  · rw [show Width.w64.shift = 0 from rfl, sext64_0_eq, hzInt]

private theorem sext64_add_one_width {w : Nat} {bw : Width}
    (hw : QbeToRB64.widthOfNat? w = some bw)
    {y : UInt64} (hy : y.toNat < 2 ^ w)
    (hne : (sext64 bw.shift y).toUInt64 ≠ ((1 : UInt64) <<< (w - 1).toUInt64) - 1) :
    sext64 bw.shift (((sext64 bw.shift y).toUInt64 + 1) &&& bw.mask) =
      ((sext64 bw.shift y).toUInt64 + 1).toInt64 := by
  rw [sext64_and_widthMask]
  have hcases := widthOfNat?_spec hw
  have hw0 : 0 < w := by rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hw64 : w ≤ 64 := by rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hsh : bw.shift = UInt8.ofNat (64 - w) := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hr := sext64_toInt_range hw0 hw64 hy
  rw [← hsh] at hr
  have hmax := maxS_toInt hw0 hw64
  have hsEq : ((sext64 bw.shift y).toUInt64).toInt64 = sext64 bw.shift y := by
    apply Int64.toBitVec_inj.mp; simp
  have hltMax : (sext64 bw.shift y).toInt < (2 : Int) ^ (w - 1) - 1 := by
    have hneInt : (sext64 bw.shift y).toInt ≠ (2 : Int) ^ (w - 1) - 1 := by
      intro heq
      apply hne
      apply u64_eq_of_toInt64_toInt_eq
      rw [hsEq, heq, hmax]
    omega
  have hlt63 : ((sext64 bw.shift y).toUInt64).toInt64.toInt < 2 ^ 63 - 1 := by
    have hpow : (2 : Int) ^ (w - 1) ≤ (2 : Int) ^ 63 := by
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    rw [hsEq]; omega
  have hadd := int64_add_one_toInt hlt63
  rw [hsEq] at hadd
  exact sext64_eq_self_of_range hw (by omega) (by omega)

private theorem reachIn_single_set {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {ins : RB64.Instr} {v : UInt64}
    (hstep : RB64.step R s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) v })
    (hreq : vs.length + 1 ≤ info.numSlots.toNat) (hlen : s.frame.length = info.numSlots.toNat) :
    ∃ frame',
      RB64.ReachIn R [ins].length s { s with pc := s.pc + [ins].length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some v := by
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  refine ⟨AVM.frameSet s.frame (UInt16.ofNat vs.length) v, reachIn_step hstep,
    by rw [frameSet_length, hlen],
    fun k hk => frameSet_getElem?_ne _ (by omega), ?_⟩
  have hself := frameSet_getElem?_self (f := s.frame) (s := UInt16.ofNat vs.length) v (by omega)
  rwa [hdu] at hself

/-! ## `emitCmpRI` & `emitCmpRR` Soundness (Direct `OptOp.cmp`/`cmpi`) -/

private theorem emitCmpRI_unsigned_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (o : CmpOp) (huns : isSignedCmp o = false) (w : Nat) (sa : Slot) (x y : UInt64)
    (hsa : AVM.frameGet s.frame sa = x) (hsalt : sa.toNat < vs.length)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitCmpRI vs.length o w sa y))
    (hreq : vs.length + 2 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) :
    let sh : UInt8 := if w == 0 then 0 else UInt8.ofNat (64 - w)
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitCmpRI vs.length o w sa y).length s
        { s with
          pc := s.pc + (QbeToRB64.emitCmpRI vs.length o w sa y).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some (evalCmp (cmpCode o) sh x y) := by
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  dsimp only [QbeToRB64.emitCmpRI] at hcode ⊢
  simp only [huns, Bool.not_false, ↓reduceIte] at hcode ⊢
  cases o with
  | eq =>
    have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
    rw [hsa, evalCmp_0_eq] at hs
    rw [show evalCmp (cmpCode .eq) (if w == 0 then 0 else UInt8.ofNat (64 - w)) x y =
        if x == y then 1 else 0 from evalCmp_0_eq _ _ _]
    exact reachIn_single_set h65 s vs hs (by omega) hlen
  | ne =>
    rw [show evalCmp (cmpCode .ne) (if w == 0 then 0 else UInt8.ofNat (64 - w)) x y =
        if x != y then 1 else 0 from evalCmp_1_eq _ _ _]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
      rw [hsa, evalCmp_1_eq] at hs
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    · have hyf : (y == 0) = false := beq_false_of_ne hy0
      simp only [hyf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
      have hs0 := step_of_codeAt_movi hg0
      let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) y
      let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
      have hs1 := step_of_codeAt_cmp (s := s1) (codeSliceAt_singleton_get hrest)
      have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = y := frameGet_frameSet_self _ (by omega)
      have hsa1 : AVM.frameGet f1 sa = x := by rw [frameGet_frameSet_ne _ (by omega), hsa]
      rw [show s1.frame = f1 from rfl, hsa1, hd1, evalCmp_1_eq] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (if x != y then 1 else 0)
      refine ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
          reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
        by rw [frameSet_length, frameSet_length, hlen],
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)),
        ?_⟩
      have hself := frameSet_getElem?_self (f := f1) (s := UInt16.ofNat vs.length)
        (if x != y then 1 else 0) (by rw [frameSet_length, hlen]; omega)
      rwa [hdu] at hself
  | ult =>
    rw [show evalCmp (cmpCode .ult) (if w == 0 then 0 else UInt8.ofNat (64 - w)) x y =
        if x < y then 1 else 0 from evalCmp_2_eq _ _ _]
    by_cases hy1 : y = 1
    · subst hy1
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
      have heq : evalCmp 0 Width.w64.shift x 0 = if x < 1 then 1 else 0 := by
        rw [evalCmp_0_eq]
        by_cases hx : x = 0 <;> simp [hx]
      rw [hsa, heq] at hs
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    · have hyf : (y == 1) = false := beq_false_of_ne hy1
      simp only [hyf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
      rw [hsa, evalCmp_2_eq] at hs
      exact reachIn_single_set h65 s vs hs (by omega) hlen
  | uge =>
    rw [evalCmp_uge_eq]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
      have hge : (0 : UInt64) ≤ x := by rw [UInt64.le_iff_toNat_le, UInt64.toNat_zero]; omega
      simp only [hge, ↓reduceIte]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    · have hy0f : (y == 0) = false := beq_false_of_ne hy0
      simp only [hy0f, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases hy1 : y = 1
      · subst hy1
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
        have heq : evalCmp 1 Width.w64.shift x 0 = if (1 : UInt64) ≤ x then 1 else 0 := by
          rw [evalCmp_1_eq]
          by_cases hx : x = 0
          · subst hx; decide
          · have h1 : (1 : UInt64) ≤ x := by
              rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]
              have hne : x.toNat ≠ 0 :=
                fun h => hx (UInt64.toNat.inj (h.trans UInt64.toNat_zero.symm))
              omega
            simp [hx, h1]
        rw [hsa, heq] at hs
        exact reachIn_single_set h65 s vs hs (by omega) hlen
      · have hy1f : (y == 1) = false := beq_false_of_ne hy1
        simp only [hy1f, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
        rw [hsa, evalCmp_5_eq] at hs
        exact reachIn_single_set h65 s vs hs (by omega) hlen
  | ule =>
    rw [evalCmp_ule_eq]
    by_cases hym : y = RB64.mask64
    · subst hym
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
      have hle : x ≤ RB64.mask64 := by
        rw [UInt64.le_iff_toNat_le, show RB64.mask64.toNat = 2 ^ 64 - 1 by decide]
        have hx := x.toNat_lt_size; have hsz : UInt64.size = 2 ^ 64 := rfl; omega
      simp only [hle, ↓reduceIte]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    · have hymf : (y == RB64.mask64) = false := beq_false_of_ne hym
      simp only [hymf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases hy0 : y = 0
      · subst hy0
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
        have heq : evalCmp 0 Width.w64.shift x 0 = if x ≤ 0 then 1 else 0 := by
          simp only [evalCmp, evalCmpBool]
          by_cases hx : x = 0
          · subst hx; decide
          · have hne : ¬ (x ≤ 0) := by
              rw [UInt64.le_iff_toNat_le, UInt64.toNat_zero]
              intro h0; exact hx (UInt64.toNat.inj (Nat.eq_zero_of_le_zero h0))
            simp [hx, hne]
        rw [hsa, heq] at hs
        exact reachIn_single_set h65 s vs hs (by omega) hlen
      · have hy0f : (y == 0) = false := beq_false_of_ne hy0
        simp only [hy0f, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
        have heq : evalCmp 2 Width.w64.shift x (y + 1) = if x ≤ y then 1 else 0 := by
          dsimp only [evalCmp, evalCmpBool]
          by_cases hle : x ≤ y
          · simp [u64_lt_add_one_iff hym, hle]
          · simp [u64_lt_add_one_iff hym, hle]
        rw [hsa, heq] at hs
        exact reachIn_single_set h65 s vs hs (by omega) hlen
  | ugt =>
    rw [evalCmp_ugt_eq]
    by_cases hym : y = RB64.mask64
    · subst hym
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
      have hnlt : ¬ (RB64.mask64 < x) := by
        rw [UInt64.lt_iff_toNat_lt, show RB64.mask64.toNat = 2 ^ 64 - 1 by decide]
        have hx := x.toNat_lt_size; have hsz : UInt64.size = 2 ^ 64 := rfl; omega
      simp only [hnlt, ↓reduceIte]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    · have hymf : (y == RB64.mask64) = false := beq_false_of_ne hym
      simp only [hymf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases hy0 : y = 0
      · subst hy0
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
        have heq : evalCmp 1 Width.w64.shift x 0 = if (0 : UInt64) < x then 1 else 0 := by
          simp only [evalCmp, evalCmpBool]
          by_cases hx : x = 0
          · subst hx; decide
          · have hgt : (0 : UInt64) < x := by
              rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero]
              have hne : x.toNat ≠ 0 :=
                fun h => hx (UInt64.toNat.inj (h.trans UInt64.toNat_zero.symm))
              omega
            simp [hx, hgt]
        rw [hsa, heq] at hs
        exact reachIn_single_set h65 s vs hs (by omega) hlen
      · have hy0f : (y == 0) = false := beq_false_of_ne hy0
        simp only [hy0f, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
        have heq : evalCmp 5 Width.w64.shift x (y + 1) = if y < x then 1 else 0 := by
          simp only [evalCmp, evalCmpBool]
          have hiff : ((y + 1) ≤ x) ↔ (y < x) := by
            have h1 := u64_lt_add_one_iff (x := x) hym
            rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
            rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at h1
            omega
          simp [hiff]
        rw [hsa, heq] at hs
        exact reachIn_single_set h65 s vs hs (by omega) hlen
  | slt | sle | sgt | sge => simp [isSignedCmp] at huns

private theorem emitCmpRI_signed_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (o : CmpOp) (hsig : isSignedCmp o = true) (w : Nat) (hw : w ≤ 64)
    (sa : Slot) (x y : UInt64)
    (hx : x.toNat < 2 ^ w) (hy : y.toNat < 2 ^ w)
    (hsa : AVM.frameGet s.frame sa = x)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitCmpRI vs.length o w sa y))
    (hreq : vs.length + 2 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) :
    let sh : UInt8 := if w == 0 then 0 else UInt8.ofNat (64 - w)
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitCmpRI vs.length o w sa y).length s
        { s with
          pc := s.pc + (QbeToRB64.emitCmpRI vs.length o w sa y).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some (evalCmp (cmpCode o) sh x y) := by
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  dsimp only [QbeToRB64.emitCmpRI] at hcode ⊢
  simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
  by_cases hw0 : w = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
    have hx0 : x = 0 := UInt64.toNat.inj (by rw [UInt64.toNat_zero]; simp at hx; omega)
    have hy0 : y = 0 := UInt64.toNat.inj (by rw [UInt64.toNat_zero]; simp at hy; omega)
    subst hx0; subst hy0
    have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
    cases o with
    | slt =>
      rw [show evalCmp (cmpCode .slt) 0 0 0 = 0 by decide]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    | sle =>
      rw [show evalCmp (cmpCode .sle) 0 0 0 = 1 by decide]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    | sgt =>
      rw [show evalCmp (cmpCode .sgt) 0 0 0 = 0 by decide]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    | sge =>
      rw [show evalCmp (cmpCode .sge) 0 0 0 = 1 by decide]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    | eq | ne | ult | ule | ugt | uge => simp [isSignedCmp] at hsig
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw0
    have hwne0 : (w == 0) = false := beq_false_of_ne hw0
    simp only [hwne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    let sh := UInt8.ofNat (64 - w)
    let simm := (sext64 sh y).toUInt64
    let maxS : UInt64 := ((1 : UInt64) <<< (w - 1).toUInt64) - 1
    have hsimmInt : simm.toInt64 = sext64 sh y := by apply Int64.toBitVec_inj.mp; simp [simm]
    have hsimmToInt : simm.toInt64.toInt = (sext64 (UInt8.ofNat (64 - w)) y).toInt :=
      congrArg Int64.toInt hsimmInt
    have hrx := sext64_toInt_range hwpos hw hx
    have hry := sext64_toInt_range hwpos hw hy
    have hmaxInt := maxS_toInt hwpos hw
    have hpow63 : (2 : Int) ^ (w - 1) ≤ (2 : Int) ^ 63 := by
      have hn : 2 ^ (w - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast hn
    cases hwn : QbeToRB64.widthOfNat? w with
    | some bw =>
      simp only [hwn] at hcode ⊢
      have hbwSh : bw.shift = sh := by
        rcases widthOfNat?_spec hwn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      cases o with
      | slt =>
        rw [evalCmp_slt_eq]
        have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
        have heq : evalCmp 6 bw.shift x (simm &&& bw.mask) =
            if sext64 sh x < sext64 sh y then 1 else 0 := by
          rw [evalCmp_6_eq]
          have hse := sext64_sext64_toUInt64 bw y
          rw [hbwSh] at hse ⊢; dsimp only [simm]; rw [hse]
        rw [hsa, heq] at hs
        exact reachIn_single_set h65 s vs hs (by omega) hlen
      | sge =>
        rw [evalCmp_sge_eq]
        by_cases hmin : (simm == 0x8000000000000000 && w == 64) = true
        · have hmin' : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 ==
              0x8000000000000000 && w == 64) = true := hmin
          simp only [hmin', ↓reduceIte] at hcode ⊢
          have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
          have hminEq : simm = 0x8000000000000000 :=
            beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hmin).1
          have hge : sext64 (UInt8.ofNat (64 - w)) y ≤ sext64 (UInt8.ofNat (64 - w)) x := by
            rw [← hsimmInt, hminEq]; exact int64_ge_min _
          simp only [hge, ↓reduceIte]
          exact reachIn_single_set h65 s vs hs (by omega) hlen
        · have hminf : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 ==
              0x8000000000000000 && w == 64) = false :=
            Bool.eq_false_iff.mpr hmin
          simp only [hminf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
          have heq : evalCmp 9 bw.shift x (simm &&& bw.mask) =
              if sext64 sh y ≤ sext64 sh x then 1 else 0 := by
            rw [evalCmp_9_eq]
            have hse := sext64_sext64_toUInt64 bw y
            rw [hbwSh] at hse ⊢; dsimp only [simm]; rw [hse]
          rw [hsa, heq] at hs
          exact reachIn_single_set h65 s vs hs (by omega) hlen
      | sle =>
        rw [evalCmp_sle_eq]
        by_cases hmx : simm = maxS
        · have hmxb : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 ==
              ((1 : UInt64) <<< (w - 1).toUInt64) - 1) = true := beq_iff_eq.mpr hmx
          simp only [hmxb, ↓reduceIte] at hcode ⊢
          have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
          have hle : sext64 (UInt8.ofNat (64 - w)) x ≤ sext64 (UInt8.ofNat (64 - w)) y := by
            rw [Int64.le_iff_toInt_le, ← hsimmInt, hmx, hmaxInt]; exact hrx.2
          simp only [hle, ↓reduceIte]
          exact reachIn_single_set h65 s vs hs (by omega) hlen
        · have hmxf : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 ==
              ((1 : UInt64) <<< (w - 1).toUInt64) - 1) = false := beq_false_of_ne hmx
          simp only [hmxf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
          have hne_lt : simm.toInt64.toInt < 2 ^ 63 - 1 := by
            have hneInt : simm.toInt64.toInt ≠ (2 : Int) ^ (w - 1) - 1 := by
              intro h; apply hmx; apply u64_eq_of_toInt64_toInt_eq
              exact h.trans hmaxInt.symm
            omega
          have hadd := sext64_add_one_width hwn hy (by rwa [hbwSh])
          rw [hbwSh] at hadd
          have heq : evalCmp 6 bw.shift x ((simm + 1) &&& bw.mask) =
              if sext64 sh x ≤ sext64 sh y then 1 else 0 := by
            rw [evalCmp_6_eq, hbwSh]; dsimp only [simm]; rw [hadd]
            have hiff : (sext64 sh x < ((sext64 sh y).toUInt64 + 1).toInt64) ↔
                (sext64 sh x ≤ sext64 sh y) := by
              rw [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, int64_add_one_toInt hne_lt,
                hsimmToInt]
              dsimp only [sh]; omega
            simp only [hiff]
          rw [hsa, heq] at hs
          exact reachIn_single_set h65 s vs hs (by omega) hlen
      | sgt =>
        rw [evalCmp_sgt_eq]
        by_cases hmx : simm = maxS
        · have hmxb : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 ==
              ((1 : UInt64) <<< (w - 1).toUInt64) - 1) = true := beq_iff_eq.mpr hmx
          simp only [hmxb, ↓reduceIte] at hcode ⊢
          have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
          have hnlt : ¬ (sext64 (UInt8.ofNat (64 - w)) y < sext64 (UInt8.ofNat (64 - w)) x) := by
            rw [Int64.lt_iff_toInt_lt, ← hsimmToInt, hmx, hmaxInt]; omega
          simp only [hnlt, ↓reduceIte]
          exact reachIn_single_set h65 s vs hs (by omega) hlen
        · have hmxf : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 ==
              ((1 : UInt64) <<< (w - 1).toUInt64) - 1) = false := beq_false_of_ne hmx
          simp only [hmxf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          have hs := step_of_codeAt_cmpi (codeSliceAt_singleton_get hcode)
          have hne_lt : simm.toInt64.toInt < 2 ^ 63 - 1 := by
            have hneInt : simm.toInt64.toInt ≠ (2 : Int) ^ (w - 1) - 1 := by
              intro h; apply hmx; apply u64_eq_of_toInt64_toInt_eq
              exact h.trans hmaxInt.symm
            omega
          have hadd := sext64_add_one_width hwn hy (by rwa [hbwSh])
          rw [hbwSh] at hadd
          have heq : evalCmp 9 bw.shift x ((simm + 1) &&& bw.mask) =
              if sext64 sh y < sext64 sh x then 1 else 0 := by
            rw [evalCmp_9_eq, hbwSh]; dsimp only [simm]; rw [hadd]
            have hiff : (((sext64 sh y).toUInt64 + 1).toInt64 ≤ sext64 sh x) ↔
                (sext64 sh y < sext64 sh x) := by
              rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, int64_add_one_toInt hne_lt,
                hsimmToInt]
              dsimp only [sh]; omega
            simp only [hiff]
          rw [hsa, heq] at hs
          exact reachIn_single_set h65 s vs hs (by omega) hlen
      | eq | ne | ult | ule | ugt | uge => simp [isSignedCmp] at hsig
    | none =>
      simp only [hwn] at hcode ⊢
      let es := QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) sa w
      have hsext_after (k : CmpCode) (immVal : UInt64)
          (hc : RB64.CodeSliceAt R.code s.pc
            (es.1 ++ [RB64.Instr.opt (.cmpi k (UInt16.ofNat vs.length) es.2 immVal .w64)])) :
          ∃ frame',
            RB64.ReachIn R (es.1 ++
                [RB64.Instr.opt (.cmpi k (UInt16.ofNat vs.length) es.2 immVal .w64)]).length s
              { s with
                pc := s.pc + (es.1 ++
                  [RB64.Instr.opt (.cmpi k (UInt16.ofNat vs.length) es.2 immVal .w64)]).length
                frame := frame' } ∧
            frame'.length = info.numSlots.toNat ∧
            (∀ i, i < vs.length → frame'[i]? = s.frame[i]?) ∧
            frame'[vs.length]? = some (evalCmp k 0 (sext64 sh x).toUInt64 immVal) := by
        rcases reachIn_emitSextFixed (UInt16.ofNat vs.length) sa w hwpos hw (by omega)
            (codeSliceAt_append_left hc) with ⟨f1, hr1, hflen1, hpres1, hta1, _⟩
        rw [hsa] at hta1
        let s1 : AVM.State := { s with pc := s.pc + es.1.length, frame := f1 }
        have hs1 := step_of_codeAt_cmpi (s := s1)
          (codeSliceAt_singleton_get (codeSliceAt_append_right hc))
        rw [show s1.frame = f1 from rfl, hta1] at hs1
        have hsh0 : Width.w64.shift = 0 := rfl
        rw [hsh0] at hs1
        let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length)
          (evalCmp k 0 (sext64 sh x).toUInt64 immVal)
        simp only [List.length_append, List.length_singleton]
        refine ⟨f2, by simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 (reachIn_step hs1),
          by rw [frameSet_length, hflen1, hlen],
          fun i hi => (frameSet_getElem?_ne _ (by omega)).trans (hpres1 i (by omega)), ?_⟩
        have hself := frameSet_getElem?_self (f := f1)
          (s := UInt16.ofNat vs.length) (evalCmp k 0 (sext64 sh x).toUInt64 immVal)
          (by rw [hflen1, hlen]; omega)
        rwa [hdu] at hself
      have hsxInt : ((sext64 sh x).toUInt64).toInt64 = sext64 sh x := by
        apply Int64.toBitVec_inj.mp; simp
      cases o with
      | slt =>
        rcases hsext_after 6 simm hcode with ⟨f, hr, hflen, hpres, hv⟩
        rw [evalCmp_slt_eq]
        have heq : evalCmp 6 0 (sext64 sh x).toUInt64 simm =
            if sext64 sh x < sext64 sh y then 1 else 0 := by
          rw [evalCmp_6_eq, sext64_0_eq, sext64_0_eq, hsxInt, hsimmInt]
        rw [heq] at hv
        exact ⟨f, hr, hflen, hpres, hv⟩
      | sge =>
        rcases hsext_after 9 simm hcode with ⟨f, hr, hflen, hpres, hv⟩
        rw [evalCmp_sge_eq]
        have heq : evalCmp 9 0 (sext64 sh x).toUInt64 simm =
            if sext64 sh y ≤ sext64 sh x then 1 else 0 := by
          rw [evalCmp_9_eq, sext64_0_eq, sext64_0_eq, hsxInt, hsimmInt]
        rw [heq] at hv
        exact ⟨f, hr, hflen, hpres, hv⟩
      | sle =>
        rw [evalCmp_sle_eq]
        by_cases hmx : simm = maxS
        · have hmxb : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 ==
              ((1 : UInt64) <<< (w - 1).toUInt64) - 1) = true := beq_iff_eq.mpr hmx
          simp only [hmxb, ↓reduceIte] at hcode ⊢
          have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
          have hle : sext64 (UInt8.ofNat (64 - w)) x ≤ sext64 (UInt8.ofNat (64 - w)) y := by
            rw [Int64.le_iff_toInt_le, ← hsimmInt, hmx, hmaxInt]; exact hrx.2
          simp only [hle, ↓reduceIte]
          exact reachIn_single_set h65 s vs hs (by omega) hlen
        · have hmxf : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 ==
              ((1 : UInt64) <<< (w - 1).toUInt64) - 1) = false := beq_false_of_ne hmx
          simp only [hmxf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          rcases hsext_after 6 (simm + 1) hcode with ⟨f, hr, hflen, hpres, hv⟩
          have hne_lt : simm.toInt64.toInt < 2 ^ 63 - 1 := by
            have hneInt : simm.toInt64.toInt ≠ (2 : Int) ^ (w - 1) - 1 := by
              intro h; apply hmx; apply u64_eq_of_toInt64_toInt_eq
              exact h.trans hmaxInt.symm
            omega
          have heq : evalCmp 6 0 (sext64 sh x).toUInt64 (simm + 1) =
              if sext64 sh x ≤ sext64 sh y then 1 else 0 := by
            rw [evalCmp_6_eq, sext64_0_eq, sext64_0_eq, hsxInt]
            have hiff : (sext64 sh x < (simm + 1).toInt64) ↔ (sext64 sh x ≤ sext64 sh y) := by
              rw [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, int64_add_one_toInt hne_lt,
                hsimmToInt]
              dsimp only [sh]; omega
            simp only [hiff]
          rw [heq] at hv
          exact ⟨f, hr, hflen, hpres, hv⟩
      | sgt =>
        rw [evalCmp_sgt_eq]
        by_cases hmx : simm = maxS
        · have hmxb : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 ==
              ((1 : UInt64) <<< (w - 1).toUInt64) - 1) = true := beq_iff_eq.mpr hmx
          simp only [hmxb, ↓reduceIte] at hcode ⊢
          have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
          have hnlt : ¬ (sext64 (UInt8.ofNat (64 - w)) y < sext64 (UInt8.ofNat (64 - w)) x) := by
            rw [Int64.lt_iff_toInt_lt, ← hsimmToInt, hmx, hmaxInt]; omega
          simp only [hnlt, ↓reduceIte]
          exact reachIn_single_set h65 s vs hs (by omega) hlen
        · have hmxf : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 ==
              ((1 : UInt64) <<< (w - 1).toUInt64) - 1) = false := beq_false_of_ne hmx
          simp only [hmxf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          rcases hsext_after 9 (simm + 1) hcode with ⟨f, hr, hflen, hpres, hv⟩
          have hne_lt : simm.toInt64.toInt < 2 ^ 63 - 1 := by
            have hneInt : simm.toInt64.toInt ≠ (2 : Int) ^ (w - 1) - 1 := by
              intro h; apply hmx; apply u64_eq_of_toInt64_toInt_eq
              exact h.trans hmaxInt.symm
            omega
          have heq : evalCmp 9 0 (sext64 sh x).toUInt64 (simm + 1) =
              if sext64 sh y < sext64 sh x then 1 else 0 := by
            rw [evalCmp_9_eq, sext64_0_eq, sext64_0_eq, hsxInt]
            have hiff : ((simm + 1).toInt64 ≤ sext64 sh x) ↔ (sext64 sh y < sext64 sh x) := by
              rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, int64_add_one_toInt hne_lt,
                hsimmToInt]
              dsimp only [sh]; omega
            simp only [hiff]
          rw [heq] at hv
          exact ⟨f, hr, hflen, hpres, hv⟩
      | eq | ne | ult | ule | ugt | uge => simp [isSignedCmp] at hsig

private theorem emitCmpRR_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (o : CmpOp) (w : Nat) (hw : w ≤ 64) (sa sb : Slot) (x y : UInt64)
    (hx : x.toNat < 2 ^ w) (hy : y.toNat < 2 ^ w)
    (hsa : AVM.frameGet s.frame sa = x) (hsb : AVM.frameGet s.frame sb = y)
    (hsalt : sa.toNat < vs.length) (hsblt : sb.toNat < vs.length)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitCmpRR vs.length o w sa sb))
    (hreq : vs.length + 2 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) :
    let sh : UInt8 := if w == 0 then 0 else UInt8.ofNat (64 - w)
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitCmpRR vs.length o w sa sb).length s
        { s with
          pc := s.pc + (QbeToRB64.emitCmpRR vs.length o w sa sb).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some (evalCmp (cmpCode o) sh x y) := by
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  dsimp only [QbeToRB64.emitCmpRR] at hcode ⊢
  cases hsig : isSignedCmp o
  · rw [hsig] at hcode
    simp only [Bool.not_false, ↓reduceIte] at hcode ⊢
    cases o with
    | eq =>
      have hs := step_of_codeAt_cmp (codeSliceAt_singleton_get hcode)
      rw [hsa, hsb, evalCmp_0_eq] at hs
      rw [show evalCmp (cmpCode .eq) (if w == 0 then 0 else UInt8.ofNat (64 - w)) x y =
          if x == y then 1 else 0 from evalCmp_0_eq _ _ _]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    | ne =>
      have hs := step_of_codeAt_cmp (codeSliceAt_singleton_get hcode)
      rw [hsa, hsb, evalCmp_1_eq] at hs
      rw [show evalCmp (cmpCode .ne) (if w == 0 then 0 else UInt8.ofNat (64 - w)) x y =
          if x != y then 1 else 0 from evalCmp_1_eq _ _ _]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    | ult =>
      have hs := step_of_codeAt_cmp (codeSliceAt_singleton_get hcode)
      rw [hsa, hsb, evalCmp_2_eq] at hs
      rw [show evalCmp (cmpCode .ult) (if w == 0 then 0 else UInt8.ofNat (64 - w)) x y =
          if x < y then 1 else 0 from evalCmp_2_eq _ _ _]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    | ugt =>
      have hs := step_of_codeAt_cmp (codeSliceAt_singleton_get hcode)
      rw [hsa, hsb, evalCmp_2_eq] at hs
      rw [evalCmp_ugt_eq]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    | uge =>
      have hs := step_of_codeAt_cmp (codeSliceAt_singleton_get hcode)
      rw [hsa, hsb, evalCmp_5_eq] at hs
      rw [evalCmp_uge_eq]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    | ule =>
      have hs := step_of_codeAt_cmp (codeSliceAt_singleton_get hcode)
      rw [hsa, hsb, evalCmp_5_eq] at hs
      rw [evalCmp_ule_eq]
      exact reachIn_single_set h65 s vs hs (by omega) hlen
    | slt | sle | sgt | sge => simp [isSignedCmp] at hsig
  · rw [hsig] at hcode
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    by_cases hw0 : w = 0
    · subst hw0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hx0 : x = 0 := UInt64.toNat.inj (by rw [UInt64.toNat_zero]; simp at hx; omega)
      have hy0 : y = 0 := UInt64.toNat.inj (by rw [UInt64.toNat_zero]; simp at hy; omega)
      subst hx0; subst hy0
      have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
      cases o with
      | slt =>
        rw [show evalCmp (cmpCode .slt) 0 0 0 = 0 by decide]
        exact reachIn_single_set h65 s vs hs (by omega) hlen
      | sle =>
        rw [show evalCmp (cmpCode .sle) 0 0 0 = 1 by decide]
        exact reachIn_single_set h65 s vs hs (by omega) hlen
      | sgt =>
        rw [show evalCmp (cmpCode .sgt) 0 0 0 = 0 by decide]
        exact reachIn_single_set h65 s vs hs (by omega) hlen
      | sge =>
        rw [show evalCmp (cmpCode .sge) 0 0 0 = 1 by decide]
        exact reachIn_single_set h65 s vs hs (by omega) hlen
      | eq | ne | ult | ule | ugt | uge => simp [isSignedCmp] at hsig
    · have hwpos : 0 < w := Nat.pos_of_ne_zero hw0
      have hwne0 : (w == 0) = false := beq_false_of_ne hw0
      simp only [hwne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      let d := UInt16.ofNat vs.length
      have hdu' : d.toNat = vs.length := hdu
      let t1 := UInt16.ofNat (vs.length + 1)
      have ht1u : t1.toNat = vs.length + 1 := u16_toNat_ofNat_lt (by omega)
      let e1 := QbeToRB64.emitSextFixed d sa w
      let e2 := QbeToRB64.emitSextFixed t1 sb w
      have hcode' := codeSliceAt_append.mp hcode
      have hcode12 := codeSliceAt_append.mp hcode'.1
      rcases reachIn_emitSextFixed d sa w hwpos hw (by omega) hcode12.1 with
        ⟨f1, hr1, hflen1, hpres1, hta1, _⟩
      rw [hsa] at hta1
      let s1 : AVM.State := { s with pc := s.pc + e1.1.length, frame := f1 }
      have hsb1 : AVM.frameGet f1 sb = y := by
        have hg := hpres1 sb.toNat (by omega)
        rw [AVM.frameGet, List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
        exact hsb
      rcases reachIn_emitSextFixed (s := s1) t1 sb w hwpos hw
          (by rw [show s1.frame = f1 from rfl, hflen1, hlen]; omega) hcode12.2 with
        ⟨f2, hr2, hflen2, hpres2, htb2, _⟩
      rw [show s1.frame = f1 from rfl, hsb1] at htb2
      have hta2 : AVM.frameGet f2 e1.2 = (sext64 (UInt8.ofNat (64 - w)) x).toUInt64 := by
        have hlt : e1.2.toNat < t1.toNat := by
          by_cases h64 : w = 64
          · have : e1.2 = sa := by dsimp only [e1, QbeToRB64.emitSextFixed]; simp [h64]
            rw [this]; omega
          · have : e1.2 = d := by
              dsimp only [e1, QbeToRB64.emitSextFixed]
              have h64f : (w == 64) = false := beq_false_of_ne h64
              simp only [h64f, Bool.false_eq_true, ↓reduceIte]
              split <;> try rfl
              split <;> try rfl
              split <;> rfl
            rw [this]; omega
        have hg := hpres2 e1.2.toNat (by omega)
        rw [AVM.frameGet, List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
        exact hta1
      have hr12 : RB64.ReachIn R (e1.1.length + e2.1.length) s
          { s with pc := s.pc + (e1.1.length + e2.1.length), frame := f2 } := by
        simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 hr2
      have hpres12 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
        (hpres2 k (by omega)).trans (hpres1 k (by omega))
      let s2 : AVM.State := { s with pc := s.pc + (e1.1.length + e2.1.length), frame := f2 }
      have hbody := codeSliceAt_append_right hcode
      rw [List.length_append] at hbody
      have hsxInt : ((sext64 (UInt8.ofNat (64 - w)) x).toUInt64).toInt64 =
          sext64 (UInt8.ofNat (64 - w)) x := by apply Int64.toBitVec_inj.mp; simp
      have hsyInt : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64).toInt64 =
          sext64 (UInt8.ofNat (64 - w)) y := by apply Int64.toBitVec_inj.mp; simp
      cases o with
      | slt =>
        have hs1 := step_of_codeAt_cmp (s := s2) (codeSliceAt_singleton_get hbody)
        rw [show s2.frame = f2 from rfl, hta2, htb2] at hs1
        have heq : evalCmp 6 Width.w64.shift (sext64 (UInt8.ofNat (64 - w)) x).toUInt64
            (sext64 (UInt8.ofNat (64 - w)) y).toUInt64 =
            evalCmp (cmpCode .slt) (UInt8.ofNat (64 - w)) x y := by
          rw [evalCmp_6_eq, evalCmp_slt_eq, show Width.w64.shift = 0 from rfl,
            sext64_0_eq, sext64_0_eq, hsxInt, hsyInt]
        rw [heq] at hs1
        let f3 := AVM.frameSet f2 d (evalCmp (cmpCode .slt) (UInt8.ofNat (64 - w)) x y)
        simp only [List.length_append, List.length_singleton]
        refine ⟨f3, by simpa only [s2, Nat.add_assoc] using reachIn_trans hr12 (reachIn_step hs1),
          by rw [frameSet_length, hflen2, hflen1, hlen],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (hpres12 k hk), ?_⟩
        have hself := frameSet_getElem?_self (f := f2) (s := d)
          (evalCmp (cmpCode .slt) (UInt8.ofNat (64 - w)) x y)
          (by rw [hflen2, hflen1, hlen]; omega)
        rwa [hdu'] at hself
      | sgt =>
        have hs1 := step_of_codeAt_cmp (s := s2) (codeSliceAt_singleton_get hbody)
        rw [show s2.frame = f2 from rfl, hta2, htb2] at hs1
        have heq : evalCmp 6 Width.w64.shift (sext64 (UInt8.ofNat (64 - w)) y).toUInt64
            (sext64 (UInt8.ofNat (64 - w)) x).toUInt64 =
            evalCmp (cmpCode .sgt) (UInt8.ofNat (64 - w)) x y := by
          rw [evalCmp_6_eq, evalCmp_sgt_eq, show Width.w64.shift = 0 from rfl,
            sext64_0_eq, sext64_0_eq, hsxInt, hsyInt]
        rw [heq] at hs1
        let f3 := AVM.frameSet f2 d (evalCmp (cmpCode .sgt) (UInt8.ofNat (64 - w)) x y)
        simp only [List.length_append, List.length_singleton]
        refine ⟨f3, by simpa only [s2, Nat.add_assoc] using reachIn_trans hr12 (reachIn_step hs1),
          by rw [frameSet_length, hflen2, hflen1, hlen],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (hpres12 k hk), ?_⟩
        have hself := frameSet_getElem?_self (f := f2) (s := d)
          (evalCmp (cmpCode .sgt) (UInt8.ofNat (64 - w)) x y)
          (by rw [hflen2, hflen1, hlen]; omega)
        rwa [hdu'] at hself
      | sge =>
        have hs1 := step_of_codeAt_cmp (s := s2) (codeSliceAt_singleton_get hbody)
        rw [show s2.frame = f2 from rfl, hta2, htb2] at hs1
        have heq : evalCmp 9 Width.w64.shift (sext64 (UInt8.ofNat (64 - w)) x).toUInt64
            (sext64 (UInt8.ofNat (64 - w)) y).toUInt64 =
            evalCmp (cmpCode .sge) (UInt8.ofNat (64 - w)) x y := by
          rw [evalCmp_9_eq, evalCmp_sge_eq, show Width.w64.shift = 0 from rfl,
            sext64_0_eq, sext64_0_eq, hsxInt, hsyInt]
        rw [heq] at hs1
        let f3 := AVM.frameSet f2 d (evalCmp (cmpCode .sge) (UInt8.ofNat (64 - w)) x y)
        simp only [List.length_append, List.length_singleton]
        refine ⟨f3, by simpa only [s2, Nat.add_assoc] using reachIn_trans hr12 (reachIn_step hs1),
          by rw [frameSet_length, hflen2, hflen1, hlen],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (hpres12 k hk), ?_⟩
        have hself := frameSet_getElem?_self (f := f2) (s := d)
          (evalCmp (cmpCode .sge) (UInt8.ofNat (64 - w)) x y)
          (by rw [hflen2, hflen1, hlen]; omega)
        rwa [hdu'] at hself
      | sle =>
        have hs1 := step_of_codeAt_cmp (s := s2) (codeSliceAt_singleton_get hbody)
        rw [show s2.frame = f2 from rfl, hta2, htb2] at hs1
        have heq : evalCmp 9 Width.w64.shift (sext64 (UInt8.ofNat (64 - w)) y).toUInt64
            (sext64 (UInt8.ofNat (64 - w)) x).toUInt64 =
            evalCmp (cmpCode .sle) (UInt8.ofNat (64 - w)) x y := by
          rw [evalCmp_9_eq, evalCmp_sle_eq, show Width.w64.shift = 0 from rfl,
            sext64_0_eq, sext64_0_eq, hsxInt, hsyInt]
        rw [heq] at hs1
        let f3 := AVM.frameSet f2 d (evalCmp (cmpCode .sle) (UInt8.ofNat (64 - w)) x y)
        simp only [List.length_append, List.length_singleton]
        refine ⟨f3, by simpa only [s2, Nat.add_assoc] using reachIn_trans hr12 (reachIn_step hs1),
          by rw [frameSet_length, hflen2, hflen1, hlen],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (hpres12 k hk), ?_⟩
        have hself := frameSet_getElem?_self (f := f2) (s := d)
          (evalCmp (cmpCode .sle) (UInt8.ofNat (64 - w)) x y)
          (by rw [hflen2, hflen1, hlen]; omega)
        rwa [hdu'] at hself
      | eq | ne | ult | ule | ugt | uge => simp [isSignedCmp] at hsig

/-! ## `emitCmp_sound` and Per-Opcode Comparison/Cast/Prefetch Soundness -/

private theorem emitCmp_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (o : CmpOp) (w : Nat) (hw : w ≤ 64) {t dst : Ty}
    (a b : Arg K t) (va vb : Val t) (vr : Val dst)
    (hx : (encVal va).toNat < 2 ^ w) (hy : (encVal vb).toNat < 2 ^ w)
    (hf1 : evalCmp (cmpCode o) (if w == 0 then 0 else UInt8.ofNat (64 - w))
        (encVal va) (encVal vb) = encVal vr)
    (hf2 : evalCmp (cmpCode o.swap) (if w == 0 then 0 else UInt8.ofNat (64 - w))
        (encVal vb) (encVal va) = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitCmp vs.length o w a b))
    (hrel : EnvRel vs s.frame) (hreq : vs.length + 2 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitCmp vs.length o w a b).length s
        { s with
          pc := s.pc + (QbeToRB64.emitCmp vs.length o w a b).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [dst]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only [QbeToRB64.emitCmp] at hcode ⊢
  cases a with
  | var i =>
    have hla := envRel_lookupV hrel (by omega) ha
    have hilt := (envRel_evalArg hrel (by omega) ha).2
    cases b with
    | imm c =>
      dsimp only [evalArg] at hb; injection hb with hb; subst hb
      cases hsig : isSignedCmp o
      · rcases emitCmpRI_unsigned_sound h65 s vs o hsig w (slotOf vs.length i)
            (encVal va) (encVal c) hla hilt hcode hreq hlen with ⟨f, hr, hflen, hpres, hv⟩
        rw [hf1] at hv
        exact ⟨f, hr, hflen, by omega,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
          hpres⟩
      · rcases emitCmpRI_signed_sound h65 s vs o hsig w hw (slotOf vs.length i)
            (encVal va) (encVal c) hx hy hla hcode hreq hlen with ⟨f, hr, hflen, hpres, hv⟩
        rw [hf1] at hv
        exact ⟨f, hr, hflen, by omega,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
          hpres⟩
    | var j =>
      have hlb := envRel_lookupV hrel (by omega) hb
      have hjlt := (envRel_evalArg hrel (by omega) hb).2
      rcases emitCmpRR_sound h65 s vs o w hw (slotOf vs.length i) (slotOf vs.length j)
          (encVal va) (encVal vb) hx hy hla hlb hilt hjlt hcode hreq hlen with
        ⟨f, hr, hflen, hpres, hv⟩
      rw [hf1] at hv
      exact ⟨f, hr, hflen, by omega, envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
        hpres⟩
  | imm c1 =>
    dsimp only [evalArg] at ha; injection ha with ha; subst ha
    cases b with
    | var j =>
      have hlb := envRel_lookupV hrel (by omega) hb
      have hjlt := (envRel_evalArg hrel (by omega) hb).2
      cases hsig : isSignedCmp o.swap
      · rcases emitCmpRI_unsigned_sound h65 s vs o.swap hsig w (slotOf vs.length j)
            (encVal vb) (encVal c1) hlb hjlt hcode hreq hlen with ⟨f, hr, hflen, hpres, hv⟩
        rw [hf2] at hv
        exact ⟨f, hr, hflen, by omega,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
          hpres⟩
      · rcases emitCmpRI_signed_sound h65 s vs o.swap hsig w hw (slotOf vs.length j)
            (encVal vb) (encVal c1) hy hx hlb hcode hreq hlen with ⟨f, hr, hflen, hpres, hv⟩
        rw [hf2] at hv
        exact ⟨f, hr, hflen, by omega,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
          hpres⟩
    | imm c2 =>
      dsimp only [evalArg] at hb; injection hb with hb; subst hb
      exact reachIn_emitMovi h65 s vs vr _ hf1 hcode hrel (by omega) hlen

private theorem reachIn_emitTruncMask {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {m n : Nat} (a : Arg K (.bits m)) (va : Val (.bits m)) (vr : Val (.bits n))
    (hf : encVal va &&& widthMask n = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (if n == 0 then [.movi (UInt16.ofNat vs.length) 0]
       else if n == 32 then QbeToRB64.emitUnary vs.length a .zextw
       else QbeToRB64.emitUnary vs.length a (fun dst sa => .andi dst sa (widthMask n))))
    (hrel : EnvRel vs s.frame) (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (ha : evalArg vs a = some va) :
    let code := if n == 0 then [RB64.Instr.movi (UInt16.ofNat vs.length) 0]
      else if n == 32 then QbeToRB64.emitUnary vs.length a .zextw
      else QbeToRB64.emitUnary vs.length a (fun dst sa => .andi dst sa (widthMask n))
    ∃ frame',
      RB64.ReachIn R code.length s { s with pc := s.pc + code.length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [.bits n]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
    exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    by_cases h32 : n = 32
    · subst h32; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      rw [widthMask_32] at hf
      exact reachIn_emitUnary h65 s vs a va vr .zextw zext32
        (fun _ _ _ hg => step_of_codeAt_zextw hg) hf hcode hrel hreq hlen ha
    · simp only [beq_false_of_ne h32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitUnary h65 s vs a va vr (fun dst sa => .andi dst sa (widthMask n))
        (· &&& widthMask n) (fun _ _ _ hg => step_of_codeAt_andi hg) hf hcode hrel hreq hlen ha

public section

theorem emitOp_cmp_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (o : CmpOp) {t dst : Ty} (hdst : dst = t.mask) (a b : Arg K t) (r : Tup Val [dst])
    (hsup : opRB64Supported (.cmp o t dst hdst) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.cmp o t dst hdst, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.cmp o t dst hdst, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.cmp o t dst hdst, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.cmp o t dst hdst, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.cmp o t dst hdst, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  subst hdst
  rcases evalOp_unfold (.cmp o t t.mask rfl) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim :=
    opSim (.cmp o t t.mask rfl) (opRB64Supported_eq _ ▸ hsup) (va, vb, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_cmp] at hreq
  cases t with
  | bool =>
    have hf1 : evalCmp (cmpCode o) (if (1 : Nat) == 0 then 0 else UInt8.ofNat (64 - 1))
        (encVal va) (encVal vb) = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]
      simpa using (evalCmp_eq_cmpWord_bool o va vb).trans hsim.1
    have hf2 : evalCmp (cmpCode o.swap) (if (1 : Nat) == 0 then 0 else UInt8.ofNat (64 - 1))
        (encVal vb) (encVal va) = encVal vr := by
      have hsw := cmpWord_swap_eq o hsup va vb; dsimp only [Ty.wordWidth] at hsw
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]
      simpa using (evalCmp_eq_cmpWord_bool o.swap vb va).trans (hsw.trans hsim.1)
    exact emitCmp_sound h65 s vs o 1 (by decide) a b va vb vr
      (by cases va <;> decide) (by cases vb <;> decide) hf1 hf2 hcode hrel hreq hlen ha hb
  | bits n =>
    have hsw := cmpWord_swap_eq o hsup va vb; dsimp only [Ty.wordWidth] at hsw
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    have hf1 : evalCmp (cmpCode o) (if n == 0 then 0 else UInt8.ofNat (64 - n))
        (encVal va) (encVal vb) = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalCmp_eq_cmpWord_bits o hsup va vb]
      exact hsim.1
    have hf2 : evalCmp (cmpCode o.swap) (if n == 0 then 0 else UInt8.ofNat (64 - n))
        (encVal vb) (encVal va) = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
        evalCmp_eq_cmpWord_bits o.swap hsup vb va, hsw]
      exact hsim.1
    exact emitCmp_sound h65 s vs o n hsup a b va vb vr
      (by rw [encVal_bits_toNat hsup]; exact va.isLt)
      (by rw [encVal_bits_toNat hsup]; exact vb.isLt) hf1 hf2 hcode hrel hreq hlen ha hb
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

theorem emitOp_select_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (cond : Arg K .bool) (a b : Arg K t) (r : Tup Val [t])
    (hsup : opRB64Supported (.select t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.select t, (cond, a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.select t, (cond, a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.select t, (cond, a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.select t, (cond, a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.select t, (cond, a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.select t) (cond, a, b, ()) r heval with ⟨⟨vc, va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_three hxs with ⟨hc0, ha, hb⟩
  have hsim := opSim (.select t) (opRB64Supported_eq _ ▸ hsup) (vc, va, vb, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_select] at hreq
  have hf : (if encVal vc != 0 then encVal va else encVal vb) = encVal vr := by
    rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
  cases t with
  | bool | bits _ =>
    exact reachIn_emitTern h65 s vs cond a b vc va vb vr .select
      (fun _ _ _ _ _ hg hg0 hg1 hg2 => by
        have hs := step_of_codeAt_select hg; rw [hg0, hg1, hg2, hf] at hs; exact hs)
      hcode hrel hreq hlen hc0 ha hb
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

theorem emitOp_zext_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (m n : Nat) (a : Arg K (.bits m)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.zext m n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.zext m n, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.zext m n, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.zext m n, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.zext m n, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.zext m n, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.zext m n) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; have ha := evalArgs_one hxs
  have hsim := opSim (.zext m n) (opRB64Supported_eq _ ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
  simp only [hsup.1, hsup.2, decide_true, Bool.and_true, ↓reduceIte, Option.some.injEq,
    Prod.mk.injEq] at hsim
  rw [opReqSlots_zext] at hreq
  let code : List RB64.Instr :=
    let d := UInt16.ofNat vs.length
    if m ≤ n then QbeToRB64.emitMoveArg vs.length a
    else if n == 0 then [.movi d 0]
    else if n == 32 then QbeToRB64.emitUnary vs.length a .zextw
    else QbeToRB64.emitUnary vs.length a (fun dst sa => .andi dst sa (widthMask n))
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hmn' : m ≤ n
  · simp only [hmn', ↓reduceIte] at hsim hcode ⊢
    exact reachIn_emitMoveArg h65 s vs a va vr (by rw [encVal_eq_enc, encVal_eq_enc, hsim.1])
      hcode hrel hreq hlen ha
  · simp only [hmn', ↓reduceIte] at hsim hcode ⊢
    exact reachIn_emitTruncMask h65 s vs a va vr
      (by rw [widthMask_eq_mask64 hsup.2, encVal_eq_enc, encVal_eq_enc]; exact hsim.1)
      hcode hrel hreq hlen ha

theorem emitOp_sext_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (m n : Nat) (a : Arg K (.bits m)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.sext m n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.sext m n, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.sext m n, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.sext m n, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.sext m n, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.sext m n, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.sext m n) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; have ha := evalArgs_one hxs
  have hsim := opSim (.sext m n) (opRB64Supported_eq _ ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
  simp only [hsup.1, hsup.2, decide_true, Bool.and_true, ↓reduceIte, Option.some.injEq,
    Prod.mk.injEq] at hsim
  rw [opReqSlots_sext] at hreq
  let code : List RB64.Instr :=
    let d := UInt16.ofNat vs.length
    if !(m ≤ n) then
      if n == 0 then [.movi d 0]
      else if n == 32 then QbeToRB64.emitUnary vs.length a .zextw
      else QbeToRB64.emitUnary vs.length a (fun dst sa => .andi dst sa (widthMask n))
    else if m == 0 then [.movi d 0]
    else if m == n then QbeToRB64.emitMoveArg vs.length a
    else
      let (pre, sa, _) := QbeToRB64.materializeArg vs.length vs.length a
      let (ext, _) := QbeToRB64.emitSextFixed d sa m
      pre ++ ext ++ QbeToRB64.emitMaskTo d n
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hmn' : m ≤ n
  · simp only [hmn', ↓reduceIte] at hsim hcode ⊢
    by_cases hm0 : m = 0
    · subst hm0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hvr : 0 = encVal vr := by
        have h0 : sextWord 0 n (enc (.bits 0) va) = enc (.bits n) vr := hsim.1
        rw [encVal_eq_enc, ← h0]; rfl
      exact reachIn_emitMovi h65 s vs vr 0 hvr hcode hrel hreq hlen
    · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
      simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases hmeq : m = n
      · subst hmeq; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        have hval : encVal vr = encVal va := by
          rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1,
            sextWord_eq_enc hsup.1 hsup.2 (Nat.le_refl m)]; simp
        exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
      · simp only [beq_false_of_ne hmeq, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        have hm64 : m ≠ 64 := by omega
        have hca := argImmCost_le_one a
        have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
        let m1 := QbeToRB64.materializeArg vs.length vs.length a
        let ext := QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) m1.2.1 m
        have hc12 := codeSliceAt_append_left hcode
        have hc3 := codeSliceAt_append_right hcode
        rw [List.length_append] at hc3
        rcases reachIn_materializeArg (codeSliceAt_append_left hc12) hrel ha (Nat.le_refl _)
            (by omega) h65 hlen with ⟨f1, hr1, hflen1, _, hpres1, hga, _, _⟩
        let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
        rcases reachIn_emitSextFixed (s := s1) (UInt16.ofNat vs.length) m1.2.1 m hpos hsup.1
            (by rw [show s1.frame = f1 from rfl, hflen1]; omega)
            (codeSliceAt_append_right hc12) with ⟨f2, hr2, hflen2, hpres2, _, htmp2⟩
        rw [show s1.frame = f1 from rfl, hga] at htmp2
        have hr12 : RB64.ReachIn R (m1.1 ++ ext.1).length s
            { s with pc := s.pc + (m1.1 ++ ext.1).length, frame := f2 } := by
          rw [List.length_append]; simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 hr2
        have hpres12 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
          (hpres2 k (by omega)).trans (hpres1 k hk)
        have hv2 : f2[vs.length]? =
            some (sext64 (UInt8.ofNat (64 - m)) (encVal va)).toUInt64 := by
          have h := (htmp2 hm64).2; rwa [hdu] at h
        rcases reachIn_emitMaskTo h65 s vs hsup.2 hr12 (hflen2.trans hflen1) hpres12 hv2 hreq
            (by rw [List.length_append]; exact hc3) with ⟨f3, hr3, hflen3, hpres3, hv3⟩
        have hres : (sext64 (UInt8.ofNat (64 - m)) (encVal va)).toUInt64 &&& widthMask n =
            encVal vr := by
          have h0 := evalSext_eq_sextWord hpos hsup.1 hsup.2 va
          rwa [hsim.1, ← encVal_eq_enc vr, ← encVal_eq_enc va] at h0
        rw [hres] at hv3
        exact ⟨f3, hr3, hflen3, hreq,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres3 vr hv3, hpres3⟩
  · simp only [hmn', ↓reduceIte] at hsim hcode ⊢
    exact reachIn_emitTruncMask h65 s vs a va vr
      (by rw [widthMask_eq_mask64 hsup.2, encVal_eq_enc, encVal_eq_enc]; exact hsim.1)
      hcode hrel hreq hlen ha

theorem emitOp_trunc_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (m n : Nat) (a : Arg K (.bits m)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.trunc m n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.trunc m n, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.trunc m n, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.trunc m n, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.trunc m n, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.trunc m n, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.trunc m n) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; have ha := evalArgs_one hxs
  have hsim := opSim (.trunc m n) (opRB64Supported_eq _ ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
  simp only [hsup.1, hsup.2, decide_true, Bool.and_true, ↓reduceIte, Option.some.injEq,
    Prod.mk.injEq] at hsim
  rw [opReqSlots_trunc] at hreq
  let code : List RB64.Instr :=
    let d := UInt16.ofNat vs.length
    if !(n ≤ m) then QbeToRB64.emitMoveArg vs.length a
    else if n == 0 then [.movi d 0]
    else if n == m || n == 64 then QbeToRB64.emitMoveArg vs.length a
    else if n == 32 then QbeToRB64.emitUnary vs.length a .zextw
    else QbeToRB64.emitUnary vs.length a (fun dst sa => .andi dst sa (widthMask n))
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hnm' : n ≤ m
  · simp only [hnm', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsim hcode ⊢
    have hf : encVal va &&& widthMask n = encVal vr := by
      rw [widthMask_eq_mask64 hsup.2, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      by_cases htriv : (n == m || n == 64) = true
      · simp only [hne0, htriv, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        have hval : encVal vr = encVal va := by
          rw [← hf, widthMask_eq_mask64 hsup.2]
          apply and_mask64_eq_of_lt hsup.2; rw [encVal_bits_toNat hsup.1]
          simp only [Bool.or_eq_true, beq_iff_eq] at htriv
          rcases htriv with rfl | rfl
          · exact va.isLt
          · exact Nat.lt_of_lt_of_le va.isLt (Nat.pow_le_pow_right (by decide) hsup.1)
        exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
      · have htrivf : (n == m || n == 64) = false := Bool.eq_false_iff.mpr htriv
        simp only [hne0, htrivf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        have hcode' : RB64.CodeSliceAt R.code s.pc
            (if n == 0 then [.movi (UInt16.ofNat vs.length) 0]
             else if n == 32 then QbeToRB64.emitUnary vs.length a .zextw
             else QbeToRB64.emitUnary vs.length a (fun dst sa => .andi dst sa (widthMask n))) := by
          simp only [hne0, Bool.false_eq_true, ↓reduceIte]; exact hcode
        have hres := reachIn_emitTruncMask h65 s vs a va vr hf hcode' hrel hreq hlen ha
        simpa only [hne0, Bool.false_eq_true, ↓reduceIte] using hres
  · simp only [hnm', ↓reduceIte] at hsim hcode ⊢
    exact reachIn_emitMoveArg h65 s vs a va vr (by rw [encVal_eq_enc, encVal_eq_enc, hsim.1])
      hcode hrel hreq hlen ha

theorem emitOp_ofBool_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (c0 : Arg K .bool) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.ofBool n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.ofBool n, (c0, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.ofBool n, (c0, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.ofBool n, (c0, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.ofBool n, (c0, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.ofBool n, (c0, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.ofBool n) (c0, ()) r heval with ⟨⟨vc, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; have ha := evalArgs_one hxs
  have hsim := opSim (.ofBool n) (opRB64Supported_eq _ ▸ hsup) (vc, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_ofBool] at hreq
  let code : List RB64.Instr :=
    if n == 0 then [.movi (UInt16.ofNat vs.length) 0] else QbeToRB64.emitMoveArg vs.length c0
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
    exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    have hval : encVal vr = encVal vc := by
      rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1]
      apply and_mask64_eq_of_lt hsup
      have h1 : (enc .bool vc).toNat < 2 ^ 1 := by cases vc <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    exact reachIn_emitMoveArg h65 s vs c0 vc vr hval hcode hrel hreq hlen ha

theorem emitOp_bitcast_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t u : Ty} (hsz : t.size = u.size) (a : Arg K t) (r : Tup Val [u])
    (hsup : opRB64Supported (.bitcast t u hsz) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.bitcast t u hsz, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.bitcast t u hsz, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.bitcast t u hsz, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.bitcast t u hsz, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.bitcast t u hsz, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.bitcast t u hsz) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; have ha := evalArgs_one hxs
  have hsim := opSim (.bitcast t u hsz) (opRB64Supported_eq _ ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup
  simp only [tyFiSupported_eq, Bool.and_eq_true] at hsup
  simp only [hsup.1, hsup.2, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_bitcast] at hreq
  exact reachIn_emitMoveArg h65 s vs a va vr (by rw [encVal_eq_enc, encVal_eq_enc, hsim.1])
    hcode hrel hreq hlen ha

theorem emitOp_prefetch_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (hint : PrefetchHint) (a : Arg K (.bits 64)) (r : Tup Val [])
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.prefetch hint, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.prefetch hint, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.prefetch hint, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + ([] : List Ty).length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases r with ⟨⟩; rw [opReqSlots_prefetch] at hreq
  change ∃ frame', RB64.ReachIn R 0 s { s with pc := s.pc + 0, frame := frame' } ∧ _
  exact ⟨s.frame, by simpa using reachIn_zero R s, hlen, by simp only [List.length_nil]; omega,
    hrel, fun _ _ => rfl⟩

end

end LeanQbe.T.FastInterp.RB64
