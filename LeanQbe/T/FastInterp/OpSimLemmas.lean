module

public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.WordLemmas
public import LeanQbe.T.FastInterp.WordArithLemmas
public import LeanQbe.T.Fold

/-!
# Per-Opcode Simulation Proof (`opSim`) for `LeanQbe.T.FastInterp`

Proves `opSim`: for every `OpCode` in the supported v1 fragment (`c.wordSupported = true`),
if `c.eval? xs = some ys` then `evalWord c (encWordTup xs) = some (encWordTup ys)`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Word-Level Primitive Equations -/

private theorem notWord_bits_eq {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    ~~~(enc (.bits n) a) &&& mask64 n = enc (.bits n) (~~~a) := by
  apply UInt64.toNat.inj
  rw [and_mask64_toNat hn, enc_bits_toNat hn, ← UInt64.toNat_toBitVec, ← BitVec.toNat_setWidth]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ha_bv : (enc (.bits n) a).toBitVec = a.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toNat_toBitVec, enc_bits_toNat hn, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn))]
  rw [BitVec.getLsbD_setWidth,
    show (~~~enc (.bits n) a).toBitVec = ~~~(enc (.bits n) a).toBitVec from rfl,
    BitVec.getLsbD_not, ha_bv, BitVec.getLsbD_setWidth, BitVec.getLsbD_not]
  simp [hi, show i < 64 by omega]

private theorem addWord_bits_eq {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    (enc (.bits n) a + enc (.bits n) b) &&& mask64 n = enc (.bits n) (a + b) := by
  apply UInt64.toNat.inj
  rw [and_mask64_toNat hn, UInt64.toNat_add, enc_bits_toNat hn, enc_bits_toNat hn,
    enc_bits_toNat hn, BitVec.toNat_add]
  have hdvd : 2 ^ n ∣ 2 ^ 64 := ⟨2 ^ (64 - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]

private theorem subWord_bits_eq {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    (enc (.bits n) a - enc (.bits n) b) &&& mask64 n = enc (.bits n) (a - b) := by
  apply UInt64.toNat.inj
  rw [and_mask64_toNat hn, UInt64.toNat_sub, enc_bits_toNat hn, enc_bits_toNat hn,
    enc_bits_toNat hn, BitVec.toNat_sub]
  have hdvd : 2 ^ n ∣ 2 ^ 64 := ⟨2 ^ (64 - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]⟩
  have h1 : (((((2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64) % 2 ^ n : Nat)) : Int) =
      ((((2 ^ n - b.toNat + a.toNat) % 2 ^ n : Nat)) : Int) := by
    have hdvd_int : ((2 ^ n : Nat) : Int) ∣ (2 ^ 64 : Int) := by exact_mod_cast hdvd
    have h64c : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
    have ha64 : a.toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn)
    have hb64 : b.toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hn)
    have ha := a.isLt
    have hb := b.isLt
    rw [Int.natCast_emod, Int.natCast_emod, h64c, Int.emod_emod_of_dvd _ hdvd_int,
      Int.natCast_emod]
    have hl : ((2 ^ 64 - b.toNat + a.toNat : Nat) : Int) =
        ((a.toNat : Int) - (b.toNat : Int)) + (2 ^ 64 : Int) := by omega
    have hr : ((2 ^ n - b.toNat + a.toNat : Nat) : Int) =
        ((a.toNat : Int) - (b.toNat : Int)) + ((2 ^ n : Nat) : Int) := by omega
    rw [hl, hr, Int.add_emod_right]
    obtain ⟨k, hk⟩ := hdvd_int
    rw [hk, show ((2 ^ n : Nat) : Int) * k = k * ((2 ^ n : Nat) : Int) by ac_rfl,
      Int.add_mul_emod_self_right]
  exact Int.ofNat.inj h1

private theorem mulWord_bits_eq {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    (enc (.bits n) a * enc (.bits n) b) &&& mask64 n = enc (.bits n) (a * b) := by
  apply UInt64.toNat.inj
  rw [and_mask64_toNat hn, UInt64.toNat_mul, enc_bits_toNat hn, enc_bits_toNat hn,
    enc_bits_toNat hn, BitVec.toNat_mul]
  have hdvd : 2 ^ n ∣ 2 ^ 64 := ⟨2 ^ (64 - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]

private theorem negWord_bits_eq {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    (0 - enc (.bits n) a) &&& mask64 n = enc (.bits n) (-a) := by
  have hz : (0 : UInt64) = enc (.bits n) (0#n) := by
    apply UInt64.toNat.inj; simp [enc_bits_toNat hn]
  rw [hz, subWord_bits_eq hn (0#n) a]
  congr 1

private theorem u64_bne_zero_of_ne {n : Nat} (hn : n ≤ 64) {b : BitVec n} (hb : b ≠ 0) :
    (enc (.bits n) b != 0) = true := by
  have hz : (0 : UInt64) = enc (.bits n) (0#n) := by
    apply UInt64.toNat.inj; simp [enc_bits_toNat hn]
  cases h : enc (.bits n) b == 0
  · simp [bne, h]
  · rw [hz] at h
    exact absurd (enc_inj (by simp [Ty.wordSupported, hn]) (beq_iff_eq.mp h)) hb

private theorem u64_beq_zero_iff {n : Nat} (hn : n ≤ 64) (b : BitVec n) :
    (enc (.bits n) b == 0) = decide (b = 0) := by
  have hz : (0 : UInt64) = enc (.bits n) (0#n) := by
    apply UInt64.toNat.inj; simp [enc_bits_toNat hn]
  cases hb : b == 0#n
  · have hne : b ≠ 0#n := beq_eq_false_iff_ne.mp hb
    have hfalse : (enc (.bits n) b == 0) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      rw [hz] at h
      exact hne (enc_inj (by simp [Ty.wordSupported, hn]) (beq_iff_eq.mp h))
    have hdec : decide (b = 0) = false := decide_eq_false_iff_not.mpr hne
    rw [hfalse, hdec]
  · have heq : b = 0 := beq_iff_eq.mp hb
    subst heq
    rw [hz]
    simp

private theorem bitcast_enc_eq : ∀ {t u : Ty} (_ht : t.wordSupported = true)
    (_hu : u.wordSupported = true) (h : t.size = u.size) (a : Val t),
    enc t a = enc u (ofBits u ((toBits t a).cast h))
  | .bool, .bool, _, _, _, a => by cases a <;> simp [ofBits, toBits, enc]
  | .bool, .bits n, _, _hu, h, a => by
    have hn : n = 1 := by simpa [Ty.size] using h.symm
    subst hn
    cases a <;> simp [ofBits, toBits, enc]
  | .bits m, .bool, ht, _, h, a => by
    have hm : m = 1 := by simpa [Ty.size] using h
    subst hm
    apply UInt64.toNat.inj
    rw [enc_bits_toNat (by decide : 1 ≤ 64), enc_bool_toNat]
    dsimp only [ofBits, toBits]
    have hget : (a.cast rfl).getLsbD 0 = decide (a.toNat % 2 ≠ 0) := by
      rw [BitVec.cast_eq, BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_zero]
      cases Nat.mod_two_eq_zero_or_one a.toNat with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
    rw [hget]
    have hlt := a.isLt
    have h01 : a.toNat = 0 ∨ a.toNat = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  | .bits m, .bits n, _, _, h, a => by
    have hmn : m = n := by simpa [Ty.size] using h
    subst hmn
    rfl
  | .float _, _, ht, _, _, _ => by simp [Ty.wordSupported] at ht
  | .pair _ _, _, ht, _, _, _ => by simp [Ty.wordSupported] at ht
  | _, .float _, _, hu, _, _ => by simp [Ty.wordSupported] at hu
  | _, .pair _ _, _, hu, _, _ => by simp [Ty.wordSupported] at hu

/-! ## Family Simulation Lemmas -/

private theorem opSim_add {t : Ty} (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [t])
    (h : (OpCode.add t).eval? (a, b, ()) = some ys) :
    evalWord (.add t) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  rw [Ty.hasFloat_eq_false_of_wordSupported ht] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => cases a <;> cases b <;> rfl
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift2, Ty.wordWidth]
    rw [addWord_bits_eq ht]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_sub {t : Ty} (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [t])
    (h : (OpCode.sub t).eval? (a, b, ()) = some ys) :
    evalWord (.sub t) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  rw [Ty.hasFloat_eq_false_of_wordSupported ht] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => cases a <;> cases b <;> rfl
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift2, Ty.wordWidth]
    rw [subWord_bits_eq ht]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_mul {t : Ty} (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [t])
    (h : (OpCode.mul t).eval? (a, b, ()) = some ys) :
    evalWord (.mul t) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  rw [Ty.hasFloat_eq_false_of_wordSupported ht] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => cases a <;> cases b <;> rfl
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift2, Ty.wordWidth]
    rw [mulWord_bits_eq ht]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_neg {t : Ty} (ht : t.wordSupported = true) (a : Val t) (ys : Tup Val [t])
    (h : (OpCode.neg t).eval? (a, ()) = some ys) :
    evalWord (.neg t) (encWordTup (a, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  rw [Ty.hasFloat_eq_false_of_wordSupported ht] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => cases a <;> rfl
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift1, Ty.wordWidth]
    rw [negWord_bits_eq ht]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_and {t : Ty} (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [t])
    (h : (OpCode.and t).eval? (a, b, ()) = some ys) :
    evalWord (.and t) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => cases a <;> cases b <;> rfl
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift2]
    congr 2
    apply UInt64.toNat.inj
    rw [UInt64.toNat_and, enc_bits_toNat ht, enc_bits_toNat ht, enc_bits_toNat ht,
      BitVec.toNat_and]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_or {t : Ty} (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [t])
    (h : (OpCode.or t).eval? (a, b, ()) = some ys) :
    evalWord (.or t) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => cases a <;> cases b <;> rfl
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift2]
    congr 2
    apply UInt64.toNat.inj
    rw [UInt64.toNat_or, enc_bits_toNat ht, enc_bits_toNat ht, enc_bits_toNat ht,
      BitVec.toNat_or]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_xor {t : Ty} (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [t])
    (h : (OpCode.xor t).eval? (a, b, ()) = some ys) :
    evalWord (.xor t) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => cases a <;> cases b <;> rfl
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift2]
    congr 2
    apply UInt64.toNat.inj
    rw [UInt64.toNat_xor, enc_bits_toNat ht, enc_bits_toNat ht, enc_bits_toNat ht,
      BitVec.toNat_xor]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_not {t : Ty} (ht : t.wordSupported = true) (a : Val t) (ys : Tup Val [t])
    (h : (OpCode.not t).eval? (a, ()) = some ys) :
    evalWord (.not t) (encWordTup (a, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => cases a <;> rfl
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift1, Ty.wordWidth]
    rw [notWord_bits_eq ht]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_shl {t : Ty} (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [t])
    (h : (OpCode.shl t).eval? (a, b, ()) = some ys) :
    evalWord (.shl t) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  rw [Ty.hasFloat_eq_false_of_wordSupported ht] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => dsimp only [lift2, Ty.wordWidth]; rw [shlWord_bool]
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift2, Ty.wordWidth]; rw [shlWord_bits ht]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_lshr {t : Ty} (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [t])
    (h : (OpCode.lshr t).eval? (a, b, ()) = some ys) :
    evalWord (.lshr t) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  rw [Ty.hasFloat_eq_false_of_wordSupported ht] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => dsimp only [lift2, Ty.wordWidth]; rw [lshrWord_bool]
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift2, Ty.wordWidth]; rw [lshrWord_bits ht]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_ashr {t : Ty} (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [t])
    (h : (OpCode.ashr t).eval? (a, b, ()) = some ys) :
    evalWord (.ashr t) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  rw [Ty.hasFloat_eq_false_of_wordSupported ht] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => dsimp only [lift2, Ty.wordWidth]; rw [ashrWord_bool]
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift2, Ty.wordWidth]; rw [ashrWord_bits ht]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_rotl {t : Ty} (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [t])
    (h : (OpCode.rotl t).eval? (a, b, ()) = some ys) :
    evalWord (.rotl t) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  rw [Ty.hasFloat_eq_false_of_wordSupported ht] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => dsimp only [lift2, Ty.wordWidth]; rw [rotlWord_bool]
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift2, Ty.wordWidth]; rw [rotlWord_bits ht]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_rotr {t : Ty} (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [t])
    (h : (OpCode.rotr t).eval? (a, b, ()) = some ys) :
    evalWord (.rotr t) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  dsimp only [OpCode.eval?] at h
  rw [Ty.hasFloat_eq_false_of_wordSupported ht] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => dsimp only [lift2, Ty.wordWidth]; rw [rotrWord_bool]
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [lift2, Ty.wordWidth]; rw [rotrWord_bits ht]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

private theorem opSim_cmp (o : CmpOp) {t dst : Ty} (hdst : dst = t.mask)
    (ht : t.wordSupported = true) (a b : Val t) (ys : Tup Val [dst])
    (h : (OpCode.cmp o t dst hdst).eval? (a, b, ()) = some ys) :
    evalWord (.cmp o t dst hdst) (encWordTup (a, b, ())) = some (encWordTup ys) := by
  subst hdst
  dsimp only [OpCode.eval?] at h
  rw [Ty.hasFloat_eq_false_of_wordSupported ht] at h
  simp only [Bool.false_eq_true, ↓reduceIte, cast_eq] at h
  injection h with h; subst h
  dsimp only [evalWord, encWordTup]
  simp only [ht, ↓reduceIte]
  cases t with
  | bool => dsimp only [liftCmp, Ty.wordWidth]; rw [cmpWord_bool]
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    dsimp only [liftCmp, Ty.wordWidth]; rw [cmpWord_bits o ht]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

/-! ## Main Per-Opcode Simulation Theorem -/

/-- Word-level `evalWord` simulates every supported `OpCode` in `OpCode.eval?`. -/
theorem opSim {as rs : List Ty} (c : OpCode as rs) (hs : c.wordSupported = true)
    (xs : Tup Val as) (ys : Tup Val rs) (h : c.eval? xs = some ys) :
    evalWord c (encWordTup xs) = some (encWordTup ys) := by
  cases c with
  | copy t =>
    rcases xs with ⟨a, ⟨⟩⟩
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup, OpCode.wordSupported] at hs ⊢
    rw [hs]; rfl
  | add _ => rcases xs with ⟨a, b, ⟨⟩⟩; exact opSim_add hs a b ys h
  | sub _ => rcases xs with ⟨a, b, ⟨⟩⟩; exact opSim_sub hs a b ys h
  | mul _ => rcases xs with ⟨a, b, ⟨⟩⟩; exact opSim_mul hs a b ys h
  | neg _ => rcases xs with ⟨a, ⟨⟩⟩; exact opSim_neg hs a ys h
  | and _ => rcases xs with ⟨a, b, ⟨⟩⟩; exact opSim_and hs a b ys h
  | or _ => rcases xs with ⟨a, b, ⟨⟩⟩; exact opSim_or hs a b ys h
  | xor _ => rcases xs with ⟨a, b, ⟨⟩⟩; exact opSim_xor hs a b ys h
  | not _ => rcases xs with ⟨a, ⟨⟩⟩; exact opSim_not hs a ys h
  | shl _ => rcases xs with ⟨a, b, ⟨⟩⟩; exact opSim_shl hs a b ys h
  | lshr _ => rcases xs with ⟨a, b, ⟨⟩⟩; exact opSim_lshr hs a b ys h
  | ashr _ => rcases xs with ⟨a, b, ⟨⟩⟩; exact opSim_ashr hs a b ys h
  | rotl _ => rcases xs with ⟨a, b, ⟨⟩⟩; exact opSim_rotl hs a b ys h
  | rotr _ => rcases xs with ⟨a, b, ⟨⟩⟩; exact opSim_rotr hs a b ys h
  | bswap t =>
    rcases xs with ⟨a, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    cases t with
    | bool => dsimp only [OpCode.eval?, Ty.bswapOk] at h; contradiction
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hs
      by_cases h8 : n % 8 = 0
      · have hok : (Ty.bits n).bswapOk = true := by simp [Ty.bswapOk, h8]
        dsimp only [OpCode.eval?] at h
        rw [hok] at h; simp only [↓reduceIte] at h
        injection h with h; subst h
        dsimp only [evalWord, encWordTup, Ty.wordWidth, lift1]
        simp only [Ty.wordSupported, hs, decide_true, hok, Bool.and_self, ↓reduceIte,
          bswapWord_bits hs h8]
      · have hnok : (Ty.bits n).bswapOk = false := by simp [Ty.bswapOk, h8]
        dsimp only [OpCode.eval?] at h
        rw [hnok] at h; contradiction
    | float _ | pair _ _ => simp [Ty.wordSupported] at hs
  | clz n =>
    rcases xs with ⟨a, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs, ↓reduceIte, clzAux_eq hs]
  | ctz n =>
    rcases xs with ⟨a, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs, ↓reduceIte, ctzAux_eq hs]
  | popcnt n =>
    rcases xs with ⟨a, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs, ↓reduceIte, popcntAux_eq hs]
  | cmp o t dst hdst =>
    rcases xs with ⟨a, b, ⟨⟩⟩
    exact opSim_cmp o hdst hs a b ys h
  | select t =>
    rcases xs with ⟨c, a, b, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs, ↓reduceIte]
    cases c <;> simp [enc_bool]
  | zext m n =>
    rcases xs with ⟨a, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    split at h
    · rename_i hmn
      injection h with h; subst h
      dsimp only [evalWord, encWordTup]
      simp only [hs.1, hs.2, hmn, decide_true, Bool.and_true, ↓reduceIte]
      congr 2
      apply UInt64.toNat.inj
      rw [enc_bits_toNat hs.1, enc_bits_toNat hs.2, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hmn))]
    · contradiction
  | sext m n =>
    rcases xs with ⟨a, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    split at h
    · rename_i hmn
      injection h with h; subst h
      dsimp only [evalWord, encWordTup]
      simp only [hs.1, hs.2, hmn, decide_true, Bool.and_true, ↓reduceIte,
        sextWord_eq_enc hs.1 hs.2 hmn]
    · contradiction
  | trunc m n =>
    rcases xs with ⟨a, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    split at h
    · rename_i hnm
      injection h with h; subst h
      dsimp only [evalWord, encWordTup]
      simp only [hs.1, hs.2, hnm, decide_true, Bool.and_true, ↓reduceIte]
      congr 2
      apply UInt64.toNat.inj
      rw [and_mask64_toNat hs.2, enc_bits_toNat hs.1, enc_bits_toNat hs.2, BitVec.toNat_setWidth]
    · contradiction
  | ofBool n =>
    rcases xs with ⟨c, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs, ↓reduceIte]
    congr 2
    apply UInt64.toNat.inj
    rw [and_mask64_toNat hs, enc_bool_toNat, enc_bits_toNat hs, BitVec.toNat_ofNat]
  | addc n =>
    rcases xs with ⟨a, b, c, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs, ↓reduceIte, addcWord_eq hs]
  | subb n =>
    rcases xs with ⟨a, b, c, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs, ↓reduceIte, subbWord_eq hs]
  | umulw n =>
    rcases xs with ⟨a, b, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs, ↓reduceIte, mulWord_bits_eq hs, umulHiWord_eq hs]
  | smulw n =>
    rcases xs with ⟨a, b, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs, ↓reduceIte, mulWord_bits_eq hs, smulHiWord_eq hs]
  | udiv n =>
    rcases xs with ⟨a, b, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    split at h
    · rename_i hb
      injection h with h; subst h
      dsimp only [evalWord, encWordTup]
      simp only [hs, decide_true, u64_bne_zero_of_ne hs hb, Bool.and_true, ↓reduceIte]
      congr 2
      apply UInt64.toNat.inj
      rw [UInt64.toNat_div, enc_bits_toNat hs, enc_bits_toNat hs, enc_bits_toNat hs,
        BitVec.toNat_udiv]
    · contradiction
  | sdiv n =>
    rcases xs with ⟨a, b, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    split at h
    · rename_i hok
      injection h with h; subst h
      have hokw : sdivWordOk n (enc (.bits n) a) (enc (.bits n) b) = true := by
        rw [sdivWordOk_iff hs]; exact hok
      dsimp only [evalWord, encWordTup]
      simp only [hs, decide_true, hokw, Bool.and_true, ↓reduceIte, sdivWord_eq hs]
    · contradiction
  | urem n =>
    rcases xs with ⟨a, b, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    split at h
    · rename_i hb
      injection h with h; subst h
      dsimp only [evalWord, encWordTup]
      simp only [hs, decide_true, u64_bne_zero_of_ne hs hb, Bool.and_true, ↓reduceIte]
      congr 2
      apply UInt64.toNat.inj
      rw [UInt64.toNat_mod, enc_bits_toNat hs, enc_bits_toNat hs, enc_bits_toNat hs,
        BitVec.toNat_umod]
    · contradiction
  | srem n =>
    rcases xs with ⟨a, b, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    split at h
    · rename_i hok
      injection h with h; subst h
      have hokw : sdivWordOk n (enc (.bits n) a) (enc (.bits n) b) = true := by
        rw [sdivWordOk_iff hs]; exact hok
      dsimp only [evalWord, encWordTup]
      simp only [hs, decide_true, hokw, Bool.and_true, ↓reduceIte, sremWord_eq hs]
    · contradiction
  | udiv0 n =>
    rcases xs with ⟨a, b, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs, ↓reduceIte, u64_beq_zero_iff hs b]
    by_cases hb : b = 0
    · subst hb
      simp only [decide_true, ↓reduceIte]
      congr 2
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 2
      apply UInt64.toNat.inj
      rw [UInt64.toNat_div, enc_bits_toNat hs, enc_bits_toNat hs, enc_bits_toNat hs,
        BitVec.toNat_udiv]
  | sdiv0 n =>
    rcases xs with ⟨a, b, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [decide_eq_true_eq] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs, ↓reduceIte, u64_beq_zero_iff hs b]
    by_cases hb : b = 0
    · subst hb
      simp only [decide_true, ↓reduceIte]
      congr 2
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, sdivWord_eq hs]
  | bitcast t u hsz =>
    rcases xs with ⟨a, ⟨⟩⟩
    dsimp only [OpCode.wordSupported] at hs
    simp only [Bool.and_eq_true] at hs
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    dsimp only [evalWord, encWordTup]
    simp only [hs.1, hs.2, Bool.and_self, ↓reduceIte, bitcast_enc_eq hs.1 hs.2 hsz]
  | prefetch _ =>
    rcases xs with ⟨_, ⟨⟩⟩
    dsimp only [OpCode.eval?] at h
    injection h with h; subst h
    rfl
  | ternlog _ _ | fshl _ | fshr _ | cls _ | rbit _ | blend _ _ _
  | mkpair _ _ | unpair _ _ | shufd _ _ | shufb _ | alignr _ _ | blendw _ _
  | sha256rnds2 | sha256msg1 | sha256msg2
  | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _ | fcmp _ _ _ _
  | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _
  | urem0 _ | srem0 _ =>
    dsimp only [OpCode.wordSupported] at hs
    cases hs

end LeanQbe.T.FastInterp
