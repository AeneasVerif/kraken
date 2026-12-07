/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.NatDivKernel
public import LeanQbe.T.FastInterp.MemLemmas

/-!
# Little-Endian `ByteArray` Limb Codec Lemmas for `Pack64NatDiv`

Self-contained (`<= std3`, zero `Entry` dependency) specification lemmas for `decodeLimbsLE`,
`zeroLimbsLEAux`, `encodeLimbsIterAux`, `encodeLimbsLEAux`, and `natDivModMemFast` over
little-endian 64-bit limbs in `ByteArray`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Little-Endian Limb Value Specification (`limbAt` / `limbsNat`) -/

/-- Value of the 8-byte little-endian `UInt64` limb at byte offset `off` (0 if out of bounds). -/
@[expose] public def limbAt (mem : ByteArray) (off : Nat) : Nat :=
  if h : off + 8 ≤ mem.size ∧ mem.size < USize.size then
    have hoff : (USize.ofNat off).toNat = off := by
      have hsz : mem.size < 2 ^ System.Platform.numBits := h.2
      change off % 2 ^ System.Platform.numBits = off
      exact Nat.mod_eq_of_lt (by omega)
    (mem.ugetUInt64LE (USize.ofNat off) (by rw [hoff]; exact h.1)).toNat
  else 0

/-- Little-endian natural number value of `n` consecutive 8-byte limbs starting at `off`. -/
@[expose] public def limbsNat (mem : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => limbAt mem off + limbsNat mem (off + 8) k * 2 ^ 64

public theorem limbAt_lt (mem : ByteArray) (off : Nat) : limbAt mem off < 2 ^ 64 := by
  unfold limbAt
  split
  · exact UInt64.toNat_lt _
  · decide

private theorem uget64_congr_off {a : ByteArray} {o1 o2 : USize} (h : o1 = o2)
    (h1 : o1.toNat + 8 ≤ a.size) (h2 : o2.toNat + 8 ≤ a.size) :
    a.ugetUInt64LE o1 h1 = a.ugetUInt64LE o2 h2 := by
  subst h; rfl

public theorem limbAt_eq_uget {mem : ByteArray} {off : USize}
    (h : off.toNat + 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    limbAt mem off.toNat = (mem.ugetUInt64LE off h).toNat := by
  unfold limbAt
  simp only [h, hsz, and_self, ↓reduceDIte]
  exact congrArg UInt64.toNat (uget64_congr_off USize.ofNat_toNat _ h)

public theorem limbAt_eq_ld8 {mem : ByteArray} {off : USize}
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size) :
    limbAt mem off.toNat = (ld8 mem off h hsz).toNat :=
  limbAt_eq_uget (by omega) hsz

public theorem limbAt_congr {m1 m2 : ByteArray} {off : Nat}
    (hsz : m1.size = m2.size) (hfit : off + 8 ≤ m1.size) (hlt : m1.size < USize.size)
    (hag : ∀ j (_ : off ≤ j) (_ : j < off + 8), m1[j]'(by omega) = m2[j]'(by omega)) :
    limbAt m1 off = limbAt m2 off := by
  have hfit2 : off + 8 ≤ m2.size := hsz ▸ hfit
  have hlt2 : m2.size < USize.size := hsz ▸ hlt
  have hoff : (USize.ofNat off).toNat = off := by
    have hsz' : m1.size < 2 ^ System.Platform.numBits := hlt
    change off % 2 ^ System.Platform.numBits = off
    exact Nat.mod_eq_of_lt (by omega)
  unfold limbAt
  simp only [hfit, hlt, hfit2, hlt2, and_self, ↓reduceDIte]
  congr 1
  rw [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.ugetUInt64LE_eq_bytes]
  simp only [hoff]
  rw [hag off (by omega) (by omega),
    hag (off + 1) (by omega) (by omega),
    hag (off + 2) (by omega) (by omega),
    hag (off + 3) (by omega) (by omega),
    hag (off + 4) (by omega) (by omega),
    hag (off + 5) (by omega) (by omega),
    hag (off + 6) (by omega) (by omega),
    hag (off + 7) (by omega) (by omega)]

public theorem limbsNat_lt (mem : ByteArray) (off n : Nat) :
    limbsNat mem off n < 2 ^ (64 * n) := by
  induction n generalizing off with
  | zero => simp [limbsNat]
  | succ k ih =>
    simp only [limbsNat]
    have h0 := limbAt_lt mem off
    have hk := ih (off + 8)
    rw [show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
    have h2 : 0 < 2 ^ 64 := by decide
    have hmul : limbsNat mem (off + 8) k * 2 ^ 64 + 2 ^ 64 ≤ 2 ^ (64 * k) * 2 ^ 64 := by
      have : limbsNat mem (off + 8) k + 1 ≤ 2 ^ (64 * k) := hk
      calc limbsNat mem (off + 8) k * 2 ^ 64 + 2 ^ 64
          = (limbsNat mem (off + 8) k + 1) * 2 ^ 64 := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ (64 * k) * 2 ^ 64 := Nat.mul_le_mul_right _ this
    omega

public theorem limbsNat_add (mem : ByteArray) (off m k : Nat) :
    limbsNat mem off (m + k) =
      limbsNat mem off m + limbsNat mem (off + m * 8) k * 2 ^ (64 * m) := by
  induction m generalizing off with
  | zero => simp [limbsNat]
  | succ m ih =>
    rw [show m + 1 + k = (m + k) + 1 by omega]
    simp only [limbsNat]
    rw [ih (off + 8), show off + 8 + m * 8 = off + (m + 1) * 8 by omega]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, show 64 * m + 64 = 64 * (m + 1) by omega]
    omega

public theorem limbsNat_snoc (mem : ByteArray) (off k : Nat) :
    limbsNat mem off (k + 1) =
      limbsNat mem off k + limbAt mem (off + k * 8) * 2 ^ (64 * k) := by
  rw [limbsNat_add mem off k 1]
  simp [limbsNat]

public theorem limbsNat_pos_of_top {mem : ByteArray} {off n : Nat}
    (hn : 0 < n) (htop : limbAt mem (off + (n - 1) * 8) ≠ 0) :
    0 < limbsNat mem off n := by
  have h1 : n = (n - 1) + 1 := by omega
  rw [h1, limbsNat_snoc]
  have hpow : 0 < 2 ^ (64 * (n - 1)) := Nat.pow_pos (by decide)
  have hmul : 0 < limbAt mem (off + (n - 1) * 8) * 2 ^ (64 * (n - 1)) :=
    Nat.mul_pos (Nat.pos_of_ne_zero htop) hpow
  omega

public theorem limbsNat_congr {m1 m2 : ByteArray} {off n : Nat}
    (hsz : m1.size = m2.size) (hfit : off + n * 8 ≤ m1.size) (hlt : m1.size < USize.size)
    (hag : ∀ j (_ : off ≤ j) (_ : j < off + n * 8), m1[j]'(by omega) = m2[j]'(by omega)) :
    limbsNat m1 off n = limbsNat m2 off n := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [limbsNat]
    have h0 := limbAt_congr hsz (by omega) hlt (fun j hj1 hj2 => hag j hj1 (by omega))
    have hk := ih (off := off + 8) (by omega) (fun j hj1 hj2 => hag j (by omega) (by omega))
    rw [h0, hk]

public theorem limbAt_uset_self {mem : ByteArray} {off : USize} {v : UInt64}
    (h : off.toNat + 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    limbAt (mem.usetUInt64LE off v h) off.toNat = v.toNat := by
  have hsz' : (mem.usetUInt64LE off v h).size = mem.size := ByteArray.size_usetUInt64LE mem off v h
  rw [limbAt_eq_uget (by rw [hsz']; exact h) (hsz' ▸ hsz),
    ByteArray.ugetUInt64LE_usetUInt64LE_self]

public theorem limbAt_uset_disjoint {mem : ByteArray} {off : USize} {off2 : Nat} {v : UInt64}
    (h : off.toNat + 8 ≤ mem.size) (h2 : off2 + 8 ≤ mem.size) (hsz : mem.size < USize.size)
    (hdisj : off2 + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ off2) :
    limbAt (mem.usetUInt64LE off v h) off2 = limbAt mem off2 := by
  have hsz' : (mem.usetUInt64LE off v h).size = mem.size := ByteArray.size_usetUInt64LE mem off v h
  apply limbAt_congr hsz' (by rw [hsz']; exact h2) (hsz' ▸ hsz)
  intro j hj1 hj2
  rw [ByteArray.getElem_usetUInt64LE]
  have hnot : ¬(off.toNat ≤ j ∧ j < off.toNat + 8) := by omega
  simp [hnot]

public theorem limbsNat_uset_disjoint {mem : ByteArray} {off : USize} {off2 n : Nat} {v : UInt64}
    (h : off.toNat + 8 ≤ mem.size) (h2 : off2 + n * 8 ≤ mem.size) (hsz : mem.size < USize.size)
    (hdisj : off2 + n * 8 ≤ off.toNat ∨ off.toNat + 8 ≤ off2) :
    limbsNat (mem.usetUInt64LE off v h) off2 n = limbsNat mem off2 n := by
  have hsz' : (mem.usetUInt64LE off v h).size = mem.size := ByteArray.size_usetUInt64LE mem off v h
  apply limbsNat_congr hsz' (by rw [hsz']; exact h2) (hsz' ▸ hsz)
  intro j hj1 hj2
  rw [ByteArray.getElem_usetUInt64LE]
  have hnot : ¬(off.toNat ≤ j ∧ j < off.toNat + 8) := by omega
  simp [hnot]

public theorem limbsNat_uset_at {mem : ByteArray} {base : Nat} {n k : Nat} {off : USize}
    {v : UInt64} (h : off.toNat + 8 ≤ mem.size) (hfit : base + n * 8 ≤ mem.size)
    (hsz : mem.size < USize.size) (hk : k < n) (hoff : off.toNat = base + k * 8) :
    limbsNat (mem.usetUInt64LE off v h) base n + limbAt mem (base + k * 8) * 2 ^ (64 * k) =
      limbsNat mem base n + v.toNat * 2 ^ (64 * k) := by
  have hsz' : (mem.usetUInt64LE off v h).size = mem.size := ByteArray.size_usetUInt64LE mem off v h
  have hsplit : n = k + (1 + (n - k - 1)) := by omega
  rw [hsplit, limbsNat_add, limbsNat_add (mem := mem)]
  rw [limbsNat_add (mem := mem.usetUInt64LE off v h) (off := base + k * 8) (m := 1),
    limbsNat_add (mem := mem) (off := base + k * 8) (m := 1)]
  have hlo : limbsNat (mem.usetUInt64LE off v h) base k = limbsNat mem base k :=
    limbsNat_uset_disjoint h (by omega) hsz (Or.inl (by omega))
  have hhi : limbsNat (mem.usetUInt64LE off v h) (base + k * 8 + 1 * 8) (n - k - 1) =
      limbsNat mem (base + k * 8 + 1 * 8) (n - k - 1) :=
    limbsNat_uset_disjoint h (by omega) hsz (Or.inr (by omega))
  have hmid : limbsNat (mem.usetUInt64LE off v h) (base + k * 8) 1 = v.toNat := by
    simp only [limbsNat, Nat.zero_mul, Nat.add_zero]
    rw [← hoff, limbAt_uset_self h hsz]
  have hmid0 : limbsNat mem (base + k * 8) 1 = limbAt mem (base + k * 8) := by
    simp [limbsNat]
  rw [hlo, hhi, hmid, hmid0, Nat.add_mul, Nat.add_mul]
  omega

/-! ## 2. Injectivity of Little-Endian Limb Encoding -/

private theorem nat_or_mul_two_pow {lo hi s : Nat} (hlo : lo < 2 ^ s) :
    lo ||| (hi * 2 ^ s) = lo + hi * 2 ^ s := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_mul_two_pow]
  by_cases hiLt : i < s
  · have hge : ¬(s ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : s = i + (s - i) := by omega
    have hpow : 2 ^ s = 2 ^ i * 2 ^ (s - i) := by rw [← Nat.pow_add, ← hsplit]
    have hdiv : (lo + hi * 2 ^ s) / 2 ^ i = lo / 2 ^ i + hi * 2 ^ (s - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm hi, Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
    have heven : 2 ∣ 2 ^ (s - i) := by
      have h1 : s - i = (s - i - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]; exact ⟨2 ^ (s - i - 1), by omega⟩
    obtain ⟨m, hm⟩ := heven
    rw [hdiv, hm, ← Nat.mul_assoc, Nat.mul_comm hi 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · have hge : s ≤ i := by omega
    have hlo0 : lo.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hge))
    simp only [hlo0, hge, decide_true, Bool.true_and, Bool.false_or]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : i = s + (i - s) := by omega
    have hdiv : (lo + hi * 2 ^ s) / 2 ^ i = hi / 2 ^ (i - s) := by
      have hpow : 2 ^ i = 2 ^ s * 2 ^ (i - s) := by rw [← Nat.pow_add, ← hsplit]
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hdiv]

private theorem u64_pack8_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
     (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
     (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)).toNat =
    b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
    2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat := by
  have step : ∀ (lo : UInt64) (b : UInt8) (s : Nat) (_ : s + 8 ≤ 64),
      lo.toNat < 2 ^ s →
      (lo ||| (b.toUInt64 <<< UInt64.ofNat s)).toNat = lo.toNat + 2 ^ s * b.toNat ∧
      (lo ||| (b.toUInt64 <<< UInt64.ofNat s)).toNat < 2 ^ (s + 8) := by
    intro lo b s hs hlo
    have hb : b.toNat < 256 := b.toNat_lt
    have hsm : (UInt64.ofNat s).toNat % 64 = s := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : s < 64)]
    have hsh : (b.toUInt64 <<< UInt64.ofNat s).toNat = b.toNat * 2 ^ s := by
      rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hsm, Nat.shiftLeft_eq]
      have hpow : 2 ^ 8 * 2 ^ s ≤ 2 ^ 64 := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : b.toNat * 2 ^ s < 2 ^ 8 * 2 ^ s :=
        Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
      exact Nat.mod_eq_of_lt (by omega)
    have hor : (lo ||| (b.toUInt64 <<< UInt64.ofNat s)).toNat = lo.toNat + 2 ^ s * b.toNat := by
      rw [UInt64.toNat_or, hsh, nat_or_mul_two_pow hlo, Nat.mul_comm b.toNat]
    have hpow2 : 2 ^ (s + 8) = 2 ^ s * 256 := by rw [Nat.pow_add]
    have hlt2 : lo.toNat + 2 ^ s * b.toNat < 2 ^ (s + 8) := by
      rw [hpow2]
      have h1 : 2 ^ s * b.toNat + 2 ^ s ≤ 2 ^ s * 256 := by
        calc 2 ^ s * b.toNat + 2 ^ s = 2 ^ s * (b.toNat + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 2 ^ s * 256 := Nat.mul_le_mul_left _ hb
      omega
    exact ⟨hor, hor ▸ hlt2⟩
  have h0 : b0.toUInt64.toNat < 2 ^ 8 := by rw [UInt8.toNat_toUInt64]; exact b0.toNat_lt
  have ⟨e1, h1⟩ := step b0.toUInt64 b1 8 (by decide) h0
  have ⟨e2, h2⟩ := step _ b2 16 (by decide) h1
  have ⟨e3, h3⟩ := step _ b3 24 (by decide) h2
  have ⟨e4, h4⟩ := step _ b4 32 (by decide) h3
  have ⟨e5, h5⟩ := step _ b5 40 (by decide) h4
  have ⟨e6, h6⟩ := step _ b6 48 (by decide) h5
  have ⟨e7, _⟩ := step _ b7 56 (by decide) h6
  change (b0.toUInt64 ||| (b1.toUInt64 <<< UInt64.ofNat 8) ||| (b2.toUInt64 <<< UInt64.ofNat 16) |||
    (b3.toUInt64 <<< UInt64.ofNat 24) ||| (b4.toUInt64 <<< UInt64.ofNat 32) |||
    (b5.toUInt64 <<< UInt64.ofNat 40) ||| (b6.toUInt64 <<< UInt64.ofNat 48) |||
    (b7.toUInt64 <<< UInt64.ofNat 56)).toNat = _
  rw [e7, e6, e5, e4, e3, e2, e1, UInt8.toNat_toUInt64]

private theorem u64_bytes_eq_of_eq {b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : UInt8}
    (h : (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
          (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
          (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)) =
         (c0.toUInt64 ||| (c1.toUInt64 <<< 8) ||| (c2.toUInt64 <<< 16) |||
          (c3.toUInt64 <<< 24) ||| (c4.toUInt64 <<< 32) ||| (c5.toUInt64 <<< 40) |||
          (c6.toUInt64 <<< 48) ||| (c7.toUInt64 <<< 56))) :
    b0 = c0 ∧ b1 = c1 ∧ b2 = c2 ∧ b3 = c3 ∧ b4 = c4 ∧ b5 = c5 ∧ b6 = c6 ∧ b7 = c7 := by
  have hn := congrArg UInt64.toNat h
  rw [u64_pack8_toNat, u64_pack8_toNat] at hn
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
  have hc0 := c0.toNat_lt; have hc1 := c1.toNat_lt; have hc2 := c2.toNat_lt; have hc3 := c3.toNat_lt
  have hc4 := c4.toNat_lt; have hc5 := c5.toNat_lt; have hc6 := c6.toNat_lt; have hc7 := c7.toNat_lt
  refine ⟨UInt8.toNat.inj (by omega), UInt8.toNat.inj (by omega),
          UInt8.toNat.inj (by omega), UInt8.toNat.inj (by omega),
          UInt8.toNat.inj (by omega), UInt8.toNat.inj (by omega),
          UInt8.toNat.inj (by omega), UInt8.toNat.inj (by omega)⟩

public theorem bytes_eq_of_limbAt_eq {m1 m2 : ByteArray} {off : Nat}
    (hsz : m1.size = m2.size) (hfit : off + 8 ≤ m1.size) (hlt : m1.size < USize.size)
    (heq : limbAt m1 off = limbAt m2 off) :
    ∀ j (_ : off ≤ j) (_ : j < off + 8), m1[j]'(by omega) = m2[j]'(by omega) := by
  have hfit2 : off + 8 ≤ m2.size := hsz ▸ hfit
  have hlt2 : m2.size < USize.size := hsz ▸ hlt
  have hoff : (USize.ofNat off).toNat = off := by
    have hsz' : m1.size < 2 ^ System.Platform.numBits := hlt
    change off % 2 ^ System.Platform.numBits = off
    exact Nat.mod_eq_of_lt (by omega)
  unfold limbAt at heq
  simp only [hfit, hlt, hfit2, hlt2, and_self, ↓reduceDIte] at heq
  have hu := UInt64.toNat.inj heq
  rw [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.ugetUInt64LE_eq_bytes] at hu
  simp only [hoff] at hu
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := u64_bytes_eq_of_eq hu
  intro j hj1 hj2
  have hcase : j = off ∨ j = off + 1 ∨ j = off + 2 ∨ j = off + 3 ∨
      j = off + 4 ∨ j = off + 5 ∨ j = off + 6 ∨ j = off + 7 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

public theorem bytes_eq_of_limbsNat_eq {m1 m2 : ByteArray} {off n : Nat}
    (hsz : m1.size = m2.size) (hfit : off + n * 8 ≤ m1.size) (hlt : m1.size < USize.size)
    (heq : limbsNat m1 off n = limbsNat m2 off n) :
    ∀ j (_ : off ≤ j) (_ : j < off + n * 8), m1[j]'(by omega) = m2[j]'(by omega) := by
  induction n generalizing off with
  | zero => intro j hj1 hj2; omega
  | succ k ih =>
    simp only [limbsNat] at heq
    have hlt1 := limbAt_lt m1 off
    have hlt2 := limbAt_lt m2 off
    have h0 : limbAt m1 off = limbAt m2 off := by
      have hm := congrArg (· % 2 ^ 64) heq
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm
      exact hm
    have hk : limbsNat m1 (off + 8) k = limbsNat m2 (off + 8) k := by
      have hd := congrArg (· / 2 ^ 64) heq
      have hpos : 0 < 2 ^ 64 := by decide
      rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, Nat.zero_add, Nat.zero_add] at hd
      exact hd
    intro j hj1 hj2
    by_cases hj8 : j < off + 8
    · exact bytes_eq_of_limbAt_eq hsz (by omega) hlt h0 j hj1 hj8
    · exact ih (by omega) hk j (by omega) (by omega)

/-! ## 3. `decodeLimbsLE` & `encodeLimbsLEAux` Equivalence Against `limbsNat` -/

private theorem nat_lor_shl_eq_add {lo hi s : Nat} (hlo : lo < 2 ^ s) :
    lo ||| (hi <<< s) = lo + hi * 2 ^ s := by
  rw [Nat.shiftLeft_eq]
  exact nat_or_mul_two_pow hlo

public theorem decodeLimbsLE_eq_limbsNat (mem : ByteArray) (off : USize) (n : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    decodeLimbsLE mem off n h hsz = limbsNat mem off.toNat n := by
  induction n using Nat.strongRecOn generalizing off with
  | ind n ih =>
    unfold decodeLimbsLE
    by_cases h0 : n = 0
    · simp [h0, limbsNat]
    · by_cases h1 : n = 1
      · subst h1
        simp only [h0, ↓reduceDIte, limbsNat, Nat.zero_mul, Nat.add_zero]
        exact (limbAt_eq_uget h hsz).symm
      · simp only [h0, h1, ↓reduceDIte]
        let mid := n / 2
        have hmid_lt : mid < n := Nat.div_lt_self (by omega) (by decide)
        have hrem_lt : n - mid < n := by omega
        have hhiOff : (off + USize.ofNat (mid * 8)).toNat = off.toNat + mid * 8 :=
          natDiv_usize_add_mul8_toNat (by omega) h hsz
        rw [ih mid hmid_lt off (by omega),
          ih (n - mid) hrem_lt (off + USize.ofNat (mid * 8)) (by omega)]
        rw [hhiOff]
        have hsplit : n = mid + (n - mid) := by omega
        have hln := limbsNat_add mem off.toNat mid (n - mid)
        rw [← hsplit] at hln
        rw [hln]
        by_cases hhi0 : limbsNat mem (off.toNat + mid * 8) (n - mid) = 0
        · simp [hhi0]
        · have hne : (limbsNat mem (off.toNat + mid * 8) (n - mid) == 0) = false :=
            beq_false_of_ne hhi0
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [show mid * 64 = 64 * mid by omega]
          exact nat_lor_shl_eq_add (limbsNat_lt mem off.toNat mid)

public theorem zeroLimbsLEAux_spec (mem : ByteArray) (off : USize) (n : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    let out := (zeroLimbsLEAux mem off n h hsz).1
    limbsNat out off.toNat n = 0 ∧
    ∀ j (hj : j < mem.size),
      (j < off.toNat ∨ off.toNat + n * 8 ≤ j) →
      out[j]'(by rw [(zeroLimbsLEAux mem off n h hsz).2]; exact hj) = mem[j]'hj := by
  induction n generalizing mem off with
  | zero =>
    exact ⟨rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    dsimp only
    unfold zeroLimbsLEAux
    dsimp only
    let mem1 := mem.usetUInt64LE off 0 (by omega)
    have hsz1 : mem1.size = mem.size := ByteArray.size_usetUInt64LE mem off 0 (by omega)
    have hoff1 : (off + 8).toNat = off.toNat + 8 := natDiv_usize_add8_toNat h hsz
    have hih := ih mem1 (off + 8) (by omega) (by rw [hsz1]; exact hsz)
    let out := (zeroLimbsLEAux mem1 (off + 8) k (by omega) (by rw [hsz1]; exact hsz)).1
    have houtSz : out.size = mem.size :=
      (zeroLimbsLEAux mem1 (off + 8) k (by omega) (by rw [hsz1]; exact hsz)).2.trans hsz1
    have h0 : limbAt out off.toNat = 0 := by
      have hcon : limbAt out off.toNat = limbAt mem1 off.toNat := by
        apply limbAt_congr (houtSz.trans hsz1.symm) (by rw [houtSz]; omega) (houtSz ▸ hsz)
        intro j hj1 hj2
        exact hih.2 j (by omega) (Or.inl (by omega))
      rw [hcon, limbAt_uset_self (by omega) hsz]
      rfl
    refine ⟨?_, fun j hj hdisj => ?_⟩
    · simp only [limbsNat]
      rw [← hoff1]
      change limbAt out off.toNat + limbsNat out (off + 8).toNat k * 2 ^ 64 = 0
      rw [h0, hih.1]
    · have h1 := hih.2 j (by omega) (by rcases hdisj with hlt | hge <;> omega)
      have h2 : mem1[j]'(by omega) = mem[j]'hj := by
        dsimp only [mem1]
        rw [ByteArray.getElem_usetUInt64LE]
        have hnot : ¬(off.toNat ≤ j ∧ j < off.toNat + 8) := by omega
        simp [hnot]
      exact h1.trans h2

public theorem encodeLimbsIterAux_spec (mem : ByteArray) (off : USize) (n v : Nat)
    (h : off.toNat + n * 8 ≤ mem.size) (hsz : mem.size < USize.size) :
    let out := (encodeLimbsIterAux mem off n v h hsz).1
    limbsNat out off.toNat n = v % 2 ^ (64 * n) ∧
    ∀ j (hj : j < mem.size),
      (j < off.toNat ∨ off.toNat + n * 8 ≤ j) →
      out[j]'(by rw [(encodeLimbsIterAux mem off n v h hsz).2]; exact hj) = mem[j]'hj := by
  induction n generalizing mem off v with
  | zero =>
    exact ⟨by simp [limbsNat, Nat.mod_one], fun _ _ _ => rfl⟩
  | succ k ih =>
    dsimp only
    unfold encodeLimbsIterAux
    by_cases hv0 : v = 0
    · subst hv0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hz := zeroLimbsLEAux_spec mem off (k + 1) h hsz
      exact ⟨by rw [hz.1, Nat.zero_mod], hz.2⟩
    · have hne : (v == 0) = false := beq_false_of_ne hv0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      let mem1 := mem.usetUInt64LE off (UInt64.ofNat v) (by omega)
      have hsz1 : mem1.size = mem.size := ByteArray.size_usetUInt64LE mem off _ (by omega)
      have hoff1 : (off + 8).toNat = off.toNat + 8 := natDiv_usize_add8_toNat h hsz
      have hih := ih mem1 (off + 8) (v >>> 64) (by omega) (by rw [hsz1]; exact hsz)
      let out := (encodeLimbsIterAux mem1 (off + 8) k (v >>> 64)
        (by omega) (by rw [hsz1]; exact hsz)).1
      have houtSz : out.size = mem.size :=
        (encodeLimbsIterAux mem1 (off + 8) k (v >>> 64)
          (by omega) (by rw [hsz1]; exact hsz)).2.trans hsz1
      have h0 : limbAt out off.toNat = v % 2 ^ 64 := by
        have hcon : limbAt out off.toNat = limbAt mem1 off.toNat := by
          apply limbAt_congr (houtSz.trans hsz1.symm) (by rw [houtSz]; omega) (houtSz ▸ hsz)
          intro j hj1 hj2
          exact hih.2 j (by omega) (Or.inl (by omega))
        rw [hcon, limbAt_uset_self (by omega) hsz, UInt64.toNat_ofNat']
      refine ⟨?_, fun j hj hdisj => ?_⟩
      · simp only [limbsNat]
        rw [← hoff1]
        change limbAt out off.toNat + limbsNat out (off + 8).toNat k * 2 ^ 64 =
          v % 2 ^ (64 * (k + 1))
        rw [h0, hih.1, Nat.shiftRight_eq_div_pow]
        rw [show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
        have hdm := Nat.div_add_mod (v % (2 ^ 64 * 2 ^ (64 * k))) (2 ^ 64)
        rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mul_comm (2 ^ 64)] at hdm
        omega
      · have h1 := hih.2 j (by omega) (by rcases hdisj with hlt | hge <;> omega)
        have h2 : mem1[j]'(by omega) = mem[j]'hj := by
          dsimp only [mem1]
          rw [ByteArray.getElem_usetUInt64LE]
          have hnot : ¬(off.toNat ≤ j ∧ j < off.toNat + 8) := by omega
          simp [hnot]
        exact h1.trans h2

public theorem encodeLimbsLEAux_spec (sz : Nat) (hsz : sz < USize.size) (n : Nat)
    (mem : ByteArray) (hm : mem.size = sz) (off : USize) (v : Nat)
    (h : off.toNat + n * 8 ≤ sz) :
    let out := (encodeLimbsLEAux sz hsz n mem hm off v h).1
    limbsNat out off.toNat n = v % 2 ^ (64 * n) ∧
    ∀ j (hj : j < sz),
      (j < off.toNat ∨ off.toNat + n * 8 ≤ j) →
      out[j]'(by rw [(encodeLimbsLEAux sz hsz n mem hm off v h).2]; exact hj) =
        mem[j]'(hm ▸ hj) := by
  induction n using Nat.strongRecOn generalizing mem off v with
  | ind n ih =>
    dsimp only
    unfold encodeLimbsLEAux
    by_cases hv0 : v = 0
    · subst hv0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hz := zeroLimbsLEAux_spec mem off n (by omega) (by omega)
      exact ⟨by rw [hz.1, Nat.zero_mod], fun j hj hd => hz.2 j (hm ▸ hj) hd⟩
    · have hne : (v == 0) = false := beq_false_of_ne hv0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases h64 : n ≤ 64
      · simp only [h64, ↓reduceDIte]
        have hi := encodeLimbsIterAux_spec mem off n v (by omega) (by omega)
        exact ⟨hi.1, fun j hj hd => hi.2 j (hm ▸ hj) hd⟩
      · simp only [h64, ↓reduceDIte]
        let mid := n / 2
        let sh := mid * 64
        let hi := v >>> sh
        let lo := v - (hi <<< sh)
        have hmid_lt : mid < n := Nat.div_lt_self (by omega) (by decide)
        have hrem_lt : n - mid < n := by omega
        let res1 := encodeLimbsLEAux sz hsz mid mem hm off lo (by omega)
        let hiOff := off + USize.ofNat (mid * 8)
        have hhiOff : hiOff.toNat = off.toNat + mid * 8 :=
          natDiv_usize_add_mul8_toNat (by omega) h hsz
        have h1 := ih mid hmid_lt mem hm off lo (by omega)
        have h2 := ih (n - mid) hrem_lt res1.1 res1.2 hiOff hi (by omega)
        let out := (encodeLimbsLEAux sz hsz (n - mid) res1.1 res1.2 hiOff hi (by omega)).1
        have houtSz : out.size = sz :=
          (encodeLimbsLEAux sz hsz (n - mid) res1.1 res1.2 hiOff hi (by omega)).2
        have hloAgree : limbsNat out off.toNat mid = limbsNat res1.1 off.toNat mid := by
          apply limbsNat_congr (houtSz.trans res1.2.symm) (by rw [houtSz]; omega) (houtSz ▸ hsz)
          intro j hj1 hj2
          exact h2.2 j (by omega) (Or.inl (by omega))
        refine ⟨?_, fun j hj hdisj => ?_⟩
        · have hsplit : n = mid + (n - mid) := by omega
          have hln := limbsNat_add out off.toNat mid (n - mid)
          rw [← hsplit] at hln
          rw [hln, hloAgree, h1.1, ← hhiOff, h2.1]
          have hshEq : sh = 64 * mid := by dsimp only [sh]; omega
          have hloEq : lo = v % 2 ^ (64 * mid) := by
            dsimp only [lo, hi]
            rw [hshEq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
            have hdm := Nat.div_add_mod v (2 ^ (64 * mid))
            have hmul : v / 2 ^ (64 * mid) * 2 ^ (64 * mid) =
                2 ^ (64 * mid) * (v / 2 ^ (64 * mid)) :=
              Nat.mul_comm _ _
            omega
          rw [hloEq, Nat.mod_mod]
          dsimp only [hi]
          rw [hshEq, Nat.shiftRight_eq_div_pow]
          rw [show 64 * n = 64 * mid + 64 * (n - mid) by omega, Nat.pow_add]
          have hdm := Nat.div_add_mod (v % (2 ^ (64 * mid) * 2 ^ (64 * (n - mid)))) (2 ^ (64 * mid))
          rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self,
            Nat.mul_comm (2 ^ (64 * mid))] at hdm
          omega
        · have hs2 := h2.2 j hj (by rcases hdisj with hlt | hge <;> omega)
          have hs1 := h1.2 j hj (by rcases hdisj with hlt | hge <;> omega)
          exact hs2.trans hs1

/-! ## 4. `natDivModRangesOk` & `natDivModMemFast` Unpacking -/

public structure PackNatDivRanges (sz : Nat) (a na b nb q r : UInt64) : Prop where
  naGe : 4 ≤ na.toNat
  naLt : na.toNat < 0x10000000
  nbGe : 2 ≤ nb.toNat
  nbLt : nb.toNat < 0x10000000
  aFit : a.toNat + na.toNat * 8 ≤ sz
  bFit : b.toNat + nb.toNat * 8 ≤ sz
  qFit : q.toNat + na.toNat * 8 ≤ sz
  rFit : r.toNat + nb.toNat * 8 ≤ sz
  disjQA : q.toNat + na.toNat * 8 ≤ a.toNat ∨ a.toNat + na.toNat * 8 ≤ q.toNat
  disjQB : q.toNat + na.toNat * 8 ≤ b.toNat ∨ b.toNat + nb.toNat * 8 ≤ q.toNat
  disjRA : r.toNat + nb.toNat * 8 ≤ a.toNat ∨ a.toNat + na.toNat * 8 ≤ r.toNat
  disjRB : r.toNat + nb.toNat * 8 ≤ b.toNat ∨ b.toNat + nb.toNat * 8 ≤ r.toNat
  disjQR : q.toNat + na.toNat * 8 ≤ r.toNat ∨ r.toNat + nb.toNat * 8 ≤ q.toNat
  disjAB : a.toNat + na.toNat * 8 ≤ b.toNat ∨ b.toNat + nb.toNat * 8 ≤ a.toNat

private theorem rangesDisjoint_nat {sz : Nat} {l1 len1 l2 len2 : UInt64}
    (hsz : sz < USize.size)
    (h1 : l1.toNat + len1.toNat ≤ sz) (h2 : l2.toNat + len2.toNat ≤ sz)
    (hd : rangesDisjointU64 l1 len1 l2 len2 = true) :
    l1.toNat + len1.toNat ≤ l2.toNat ∨ l2.toNat + len2.toNat ≤ l1.toNat := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  unfold rangesDisjointU64 at hd
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
  have ha1 : (l1 + len1).toNat = l1.toNat + len1.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have ha2 : (l2 + len2).toNat = l2.toNat + len2.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rcases hd with hle1 | hle2
  · exact Or.inl (by rw [← ha1]; exact hle1)
  · exact Or.inr (by rw [← ha2]; exact hle2)

public theorem packNatDivModRangesOk_unpack {sz : Nat} {a na b nb q r : UInt64}
    (hsz : sz < USize.size) (h : natDivModRangesOk sz.toUInt64 a na b nb q r = true) :
    PackNatDivRanges sz a na b nb q r := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : sz.toUInt64.toNat = sz := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold natDivModRangesOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hshl : ∀ {n : UInt64}, n.toNat < 0x10000000 → (n <<< 3).toNat = n.toNat * 8 := fun hn => by
    rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hrb : ∀ (p bytes : UInt64), rangeInBoundsU64 sz.toUInt64 p bytes = true →
      p.toNat + bytes.toNat ≤ sz := fun p bytes hr => by
    unfold rangeInBoundsU64 at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have h1 : p.toNat ≤ sz := by rw [← hszNat]; exact hr.1
    have h2 : bytes.toNat ≤ (sz.toUInt64 - p).toNat := hr.2
    rw [UInt64.toNat_sub_of_le _ _ hr.1, hszNat] at h2
    omega
  have hnaGe : 4 ≤ na.toNat := h.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hnaLt : na.toNat < 0x10000000 := h.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hnbGe : 2 ≤ nb.toNat := h.1.1.1.1.1.1.1.1.1.1.1.2
  have hnbLt : nb.toNat < 0x10000000 := h.1.1.1.1.1.1.1.1.1.1.2
  have haB := hshl hnaLt
  have hbB := hshl hnbLt
  have haFit := hrb a (na <<< 3) h.1.1.1.1.1.1.1.1.1.2
  have hbFit := hrb b (nb <<< 3) h.1.1.1.1.1.1.1.1.2
  have hqFit := hrb q (na <<< 3) h.1.1.1.1.1.1.1.2
  have hrFit := hrb r (nb <<< 3) h.1.1.1.1.1.1.2
  have dQA := rangesDisjoint_nat hsz hqFit haFit h.1.1.1.1.1.2
  have dQB := rangesDisjoint_nat hsz hqFit hbFit h.1.1.1.1.2
  have dRA := rangesDisjoint_nat hsz hrFit haFit h.1.1.1.2
  have dRB := rangesDisjoint_nat hsz hrFit hbFit h.1.1.2
  have dQR := rangesDisjoint_nat hsz hqFit hrFit h.1.2
  have dAB := rangesDisjoint_nat hsz haFit hbFit h.2
  rw [haB] at haFit hqFit dQA dQB dRA dQR dAB
  rw [hbB] at hbFit hrFit dQB dRA dRB dQR dAB
  exact ⟨hnaGe, hnaLt, hnbGe, hnbLt, haFit, hbFit, hqFit, hrFit, dQA, dQB, dRA, dRB, dQR, dAB⟩

public theorem packNatDivModMemFast_spec {mem memFast : ByteArray}
    (hsz : mem.size < USize.size) {a na b nb q r : UInt64}
    (hfast : natDivModMemFast mem hsz a na b nb q r = some memFast) :
    PackNatDivRanges mem.size a na b nb q r ∧
    0 < limbsNat mem b.toNat nb.toNat ∧
    ∃ (hszF : memFast.size = mem.size),
      limbsNat memFast q.toNat na.toNat =
        limbsNat mem a.toNat na.toNat / limbsNat mem b.toNat nb.toNat ∧
      limbsNat memFast r.toNat nb.toNat =
        limbsNat mem a.toNat na.toNat % limbsNat mem b.toNat nb.toNat ∧
      (∀ j (hj : j < mem.size),
        (j < q.toNat ∨ q.toNat + na.toNat * 8 ≤ j) →
        (j < r.toNat ∨ r.toNat + nb.toNat * 8 ≤ j) →
        memFast[j]'(hszF ▸ hj) = mem[j]'hj) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  unfold natDivModMemFast at hfast
  split at hfast
  · next hcore =>
    have hr := packNatDivModRangesOk_unpack hsz hcore
    dsimp only at hfast
    split at hfast
    · next htop =>
      cases hfast
      have hsz' : mem.size < 2 ^ System.Platform.numBits := hsz
      have htoU : ∀ (x : UInt64), x.toNat < mem.size → x.toUSize.toNat = x.toNat := fun x hx => by
        rw [UInt64.toNat_toUSize,
          Nat.mod_eq_of_lt
            (by simpa [USize.size] using (by omega : x.toNat < 2 ^ System.Platform.numBits))]
      have haU := htoU a (by have := hr.aFit; have := hr.naGe; omega : a.toNat < mem.size)
      have hbU := htoU b (by have := hr.bFit; have := hr.nbGe; omega : b.toNat < mem.size)
      have hqU := htoU q (by have := hr.qFit; have := hr.naGe; omega : q.toNat < mem.size)
      have hrU := htoU r (by have := hr.rFit; have := hr.nbGe; omega : r.toNat < mem.size)
      have htopOff : (b + ((nb - 1) <<< 3)).toUSize.toNat = b.toNat + (nb.toNat - 1) * 8 := by
        have h1 : (1 : UInt64) ≤ nb :=
          UInt64.le_iff_toNat_le.mpr (by have := hr.nbGe; change 1 ≤ nb.toNat; omega)
        have hsub : (nb - 1).toNat = nb.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ h1]; rfl
        have hsh : ((nb - 1) <<< 3).toNat = (nb.toNat - 1) * 8 := by
          rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq,
            hsub, Nat.mod_eq_of_lt (by have := hr.nbLt; omega)]
        have hadd : (b + ((nb - 1) <<< 3)).toNat = b.toNat + (nb.toNat - 1) * 8 := by
          rw [UInt64.toNat_add, hsh, Nat.mod_eq_of_lt (by have := hr.bFit; omega)]
        rw [UInt64.toNat_toUSize, hadd,
          Nat.mod_eq_of_lt (by
            have := hr.bFit
            simpa [USize.size] using
              (by omega : b.toNat + (nb.toNat - 1) * 8 < 2 ^ System.Platform.numBits))]
      have htopNe : limbAt mem (b.toNat + (nb.toNat - 1) * 8) ≠ 0 := by
        rw [← htopOff, limbAt_eq_uget (natDivMod_topLimb_lt hsz hcore) hsz]
        intro h0
        have hu0 : mem.ugetUInt64LE (b + ((nb - 1) <<< 3)).toUSize
            (natDivMod_topLimb_lt hsz hcore) = 0 := UInt64.toNat.inj h0
        rw [hu0] at htop; cases htop
      have hbPos : 0 < limbsNat mem b.toNat nb.toNat :=
        limbsNat_pos_of_top (by have := hr.nbGe; omega) htopNe
      have haDec : decodeLimbsLE mem a.toUSize na.toNat (natDivMod_a_lt hsz hcore) hsz =
          limbsNat mem a.toNat na.toNat := by
        rw [decodeLimbsLE_eq_limbsNat, haU]
      have hbDec : decodeLimbsLE mem b.toUSize nb.toNat (natDivMod_b_lt hsz hcore) hsz =
          limbsNat mem b.toNat nb.toNat := by
        rw [decodeLimbsLE_eq_limbsNat, hbU]
      let aVal := decodeLimbsLE mem a.toUSize na.toNat (natDivMod_a_lt hsz hcore) hsz
      let bVal := decodeLimbsLE mem b.toUSize nb.toNat (natDivMod_b_lt hsz hcore) hsz
      let qVal := aVal / bVal
      let rVal := aVal - qVal * bVal
      have hqLt : qVal < 2 ^ (64 * na.toNat) := by
        have haLt := limbsNat_lt mem a.toNat na.toNat
        have : qVal ≤ aVal := Nat.div_le_self aVal bVal
        rw [← haDec] at haLt; omega
      have hrEqMod : rVal = aVal % bVal := by
        dsimp only [rVal, qVal]
        have hdm := Nat.div_add_mod aVal bVal
        have hmul : aVal / bVal * bVal = bVal * (aVal / bVal) := Nat.mul_comm _ _
        omega
      have hrLt : rVal < 2 ^ (64 * nb.toNat) := by
        rw [hrEqMod]
        have hbPos' : 0 < bVal := by dsimp only [bVal]; rw [hbDec]; exact hbPos
        have hbLt' : bVal < 2 ^ (64 * nb.toNat) := by
          dsimp only [bVal]; rw [hbDec]; exact limbsNat_lt mem b.toNat nb.toNat
        exact Nat.lt_trans (Nat.mod_lt aVal hbPos') hbLt'
      let res1 := encodeLimbsLEAux mem.size hsz na.toNat mem rfl q.toUSize qVal
        (natDivMod_q_lt hsz hcore)
      let res2 := encodeLimbsLEAux mem.size hsz nb.toNat res1.1 res1.2 r.toUSize rVal
        (natDivMod_r_lt hsz hcore)
      have hsp1 := encodeLimbsLEAux_spec mem.size hsz na.toNat mem rfl q.toUSize qVal
        (natDivMod_q_lt hsz hcore)
      have hsp2 := encodeLimbsLEAux_spec mem.size hsz nb.toNat res1.1 res1.2 r.toUSize rVal
        (natDivMod_r_lt hsz hcore)
      have hqPres : limbsNat res2.1 q.toNat na.toNat = limbsNat res1.1 q.toNat na.toNat := by
        apply limbsNat_congr (res2.2.trans res1.2.symm) (by rw [res2.2]; exact hr.qFit)
          (by rw [res2.2]; exact hsz)
        intro j hj1 hj2
        exact hsp2.2 j (by have := hr.qFit; omega)
          (by rw [hrU]; rcases hr.disjQR with h1 | h2 <;> omega)
      refine ⟨hr, hbPos, res2.2, ?_, ?_, fun j hj hdq hdr => ?_⟩
      · rw [hqPres, ← hqU, hsp1.1, Nat.mod_eq_of_lt hqLt]
        dsimp only [qVal, aVal, bVal]
        rw [haDec, hbDec]
      · rw [← hrU, hsp2.1, Nat.mod_eq_of_lt hrLt, hrEqMod]
        dsimp only [aVal, bVal]
        rw [haDec, hbDec]
      · exact (hsp2.2 j hj (hrU.symm ▸ hdr)).trans (hsp1.2 j hj (hqU.symm ▸ hdq))
    · cases hfast
  · cases hfast

public theorem mem_eq_of_natDiv_eq {m1 m2 mem0 : ByteArray} {a na b nb q r : UInt64}
    (hr : PackNatDivRanges mem0.size a na b nb q r) (hsz : mem0.size < USize.size)
    (hs1 : m1.size = mem0.size) (hs2 : m2.size = mem0.size)
    (hqEq : limbsNat m1 q.toNat na.toNat = limbsNat m2 q.toNat na.toNat)
    (hrEq : limbsNat m1 r.toNat nb.toNat = limbsNat m2 r.toNat nb.toNat)
    (hout1 : ∀ j (hj : j < mem0.size),
      (j < q.toNat ∨ q.toNat + na.toNat * 8 ≤ j) →
      (j < r.toNat ∨ r.toNat + nb.toNat * 8 ≤ j) →
      m1[j]'(hs1 ▸ hj) = mem0[j]'hj)
    (hout2 : ∀ j (hj : j < mem0.size),
      (j < q.toNat ∨ q.toNat + na.toNat * 8 ≤ j) →
      (j < r.toNat ∨ r.toNat + nb.toNat * 8 ≤ j) →
      m2[j]'(hs2 ▸ hj) = mem0[j]'hj) :
    m1 = m2 := by
  apply ByteArray.ext_getElem (hs1.trans hs2.symm)
  intro j hj1 hj2
  have hj0 : j < mem0.size := hs1 ▸ hj1
  by_cases hq : q.toNat ≤ j ∧ j < q.toNat + na.toNat * 8
  · exact bytes_eq_of_limbsNat_eq (hs1.trans hs2.symm) (hs1 ▸ hr.qFit) (hs1 ▸ hsz) hqEq j hq.1 hq.2
  · by_cases hrv : r.toNat ≤ j ∧ j < r.toNat + nb.toNat * 8
    · exact bytes_eq_of_limbsNat_eq (hs1.trans hs2.symm)
        (hs1 ▸ hr.rFit) (hs1 ▸ hsz) hrEq j hrv.1 hrv.2
    · exact (hout1 j hj0 (by omega) (by omega)).trans (hout2 j hj0 (by omega) (by omega)).symm

end LeanQbe.T.FastInterp
