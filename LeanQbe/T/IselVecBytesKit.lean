module

public import LeanQbe.T.TargetLemmas
public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# Shared Byte/Slot-Unpack and BitVec Cast Kit for Vector Isel Proofs

Architecture-neutral `array64`/`bytes64`/`unpackSlotWords` and `BitVec` byte-splitting helpers
shared between `LeanQbe.T.Amd64.IselVecLemmas1` and `LeanQbe.T.Arm64.IselVecLemmas1`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap

public theorem vecPred_size_bytes (P : Ty → Bool)
    (hleaf : ∀ t, P t = true → (∀ a b, t ≠ .pair a b) → 8 * t.bytes = t.size)
    (hpair : ∀ a b, P (.pair a b) = true → a = b ∧ P a = true) :
    ∀ t, P t = true → 8 * t.bytes = t.size
  | .pair a b, h => by
    obtain ⟨rfl, ha⟩ := hpair a b h
    have := vecPred_size_bytes P hleaf hpair a ha
    simp only [Ty.size, Ty.bytes] at this ⊢; omega
  | .bool, h | .bits _, h | .float _, h => hleaf _ h (by simp)

public theorem setWidth_ofInt_of_eq {m n : Nat} (h : n = m) (i : Int) :
    (BitVec.ofInt m i).setWidth n = BitVec.ofInt n i := by
  subst h; exact BitVec.setWidth_eq _

public theorem toInt_eq_of_cast {m n : Nat} (h : m = n) (u : BitVec m) (v : BitVec n)
    (heq : u.cast h = v) : u.toInt = v.toInt := by
  subst h; cases heq; rfl

public theorem array64_eq_bytes64 (a : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = Eq ((bytes64 xs).At a) := by
  induction xs generalizing a with
  | nil => rw [array64_nil, bytes64, List.flatMap_nil]; exact eq_nil_At a
  | cons x xs ih =>
    have hl : (Int.toBytes 8 x.toInt).length + (bytes64 xs).length ≤ 2 ^ 64 := by
      simp only [Int.toBytes_length, bytes64_length] at *; simp at h; omega
    rw [array64_cons, ih (a + 8) (by simp at h; omega),
      show bytes64 (x :: xs) = Int.toBytes 8 x.toInt ++ bytes64 xs from rfl]
    show (Eq ((Int.toBytes 8 x.toInt).At a) ⋆
      Eq ((bytes64 xs).At (a + BitVec.ofNat 64 8))) = _
    rw [Mem.At_append_sep _ _ a hl, Int.toBytes_length]

public theorem toBytes_append_nat (a b n : Nat) :
    Int.toBytes (a + b) (n : Int) =
      Int.toBytes a (n : Int) ++ Int.toBytes b ((n / 256 ^ a : Nat) : Int) := by
  induction a generalizing n with
  | zero => simp [Int.toBytes]
  | succ a ih =>
    rw [Nat.succ_add, Int.toBytes, Int.toBytes, List.cons_append]
    congr 1
    rw [show (n : Int) / 256 = ((n / 256 : Nat) : Int) by omega, ih (n / 256), Nat.pow_succ,
      Nat.mul_comm (256 ^ a) 256, ← Nat.div_div_eq_div_mul]

public theorem toBytes_bitvec_eq_toNat {m n : Nat} (h : m = 8 * n) (x : BitVec m) :
    Int.toBytes n x.toInt = Int.toBytes n (x.toNat : Int) := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (x.toNat : Int)), Int.take, Int.take, ← h]
  congr 1
  rw [BitVec.toInt_eq_msb_cond]
  have hlt : (x.toNat : Int) < 2 ^ m := by exact_mod_cast x.isLt
  have hnn : (0 : Int) ≤ x.toNat := Int.natCast_nonneg _
  cases x.msb
  · simp [Int.emod_eq_of_lt hnn hlt]
  · simp only [↓reduceIte, Int.natCast_pow, Int.cast_ofNat_Int]
    rw [Int.sub_emod_right, Int.emod_eq_of_lt hnn hlt]

public theorem toBytes_extract_step {m : Nat} (k : Nat) (hk : 64 + 8 * k = m) (v : BitVec m) :
    Int.toBytes (8 + k) (v.toNat : Int) =
      Int.toBytes 8 (v.extractLsb' 0 64).toInt ++
        Int.toBytes k ((v.extractLsb' 64 (8 * k)).toNat : Int) := by
  rw [toBytes_append_nat 8 k v.toNat, toBytes_bitvec_eq_toNat (n := 8) rfl]
  have hlo : Int.toBytes 8 ((v.extractLsb' 0 64).toNat : Int) = Int.toBytes 8 (v.toNat : Int) := by
    rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (v.toNat : Int)), Int.take, Int.take]
    congr 1
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
      show (8 * 8 : Nat) = 64 from rfl]
    exact_mod_cast Nat.mod_eq_of_lt (Nat.mod_lt v.toNat (by decide : 0 < 2 ^ 64))
  have hhi : v.toNat / 256 ^ 8 = (v.extractLsb' 64 (8 * k)).toNat := by
    rw [show (256 : Nat) ^ 8 = 2 ^ 64 by decide, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    symm; apply Nat.mod_eq_of_lt
    have hv : v.toNat < 2 ^ m := v.isLt
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add,
      Nat.add_comm (8 * k) 64, hk]
    exact hv
  rw [hlo, hhi]

public theorem toBytes_bitvec64_split {m k : Nat} (h : 64 + 8 * k = m) (v : BitVec m) :
    Int.toBytes (8 + k) v.toInt =
      Int.toBytes 8 (v.extractLsb' 0 64).toInt ++
        Int.toBytes k (v.extractLsb' 64 (8 * k)).toInt := by
  rw [toBytes_bitvec_eq_toNat (m := m) (n := 8 + k) (by omega) v,
    toBytes_extract_step k h v, toBytes_bitvec_eq_toNat (m := 8 * k) (n := k) rfl]

public def extract64List (bv : BitVec 512) (off : Nat) : Nat → List (BitVec 64)
  | 0 => []
  | k + 1 => bv.extractLsb' off 64 :: extract64List bv (off + 64) k

public theorem extract64_zero {w : Nat} (bv : BitVec w) (off len : Nat) (hlen : 64 ≤ len) :
    (bv.extractLsb' off len).extractLsb' 0 64 = bv.extractLsb' off 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [show (i : Nat) < 64 from hi, show (i : Nat) < len by omega]

public theorem extract64_step_toInt {w : Nat} (bv : BitVec w) (off lo m1 m2 m3 : Nat)
    (hm1 : m1 = m2) (hm3 : m3 = lo + m2) :
    ((bv.extractLsb' off m3).extractLsb' lo m1).toInt =
      (bv.extractLsb' (off + lo) m2).toInt := by
  subst m1; subst m3
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [show (i : Nat) < m2 from hi, Nat.add_assoc]

public theorem bytes64_extract64List (bv : BitVec 512) :
    ∀ (k off : Nat), off + 64 * k ≤ 512 →
      bytes64 (extract64List bv off k) = Int.toBytes (8 * k) (bv.extractLsb' off (64 * k)).toInt
  | 0, _, _ => rfl
  | k + 1, off, _ => by
    dsimp only [extract64List]
    rw [show bytes64 (bv.extractLsb' off 64 :: extract64List bv (off + 64) k) =
        Int.toBytes 8 (bv.extractLsb' off 64).toInt ++ bytes64 (extract64List bv (off + 64) k)
        from rfl,
      bytes64_extract64List bv k (off + 64) (by omega),
      show 8 * (k + 1) = 8 + 8 * k from by omega,
      toBytes_bitvec64_split (m := 64 * (k + 1)) (k := 8 * k) (by omega)
        (bv.extractLsb' off (64 * (k + 1))),
      extract64_zero bv off (64 * (k + 1)) (by omega),
      extract64_step_toInt bv off 64 (8 * (8 * k)) (64 * k) (64 * (k + 1)) (by omega) (by omega)]

public theorem bytes64_unpackSlotWords (w : SlotWidth) (bv : BitVec 512) :
    bytes64 (unpackSlotWords w bv) =
      Int.toBytes (8 * w.slots) (bv.setWidth (64 * w.slots)).toInt := by
  have hlist : unpackSlotWords w bv = extract64List bv 0 w.slots := by cases w <;> rfl
  have hex : bv.extractLsb' 0 (64 * w.slots) = bv.setWidth (64 * w.slots) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [show (i : Nat) < 64 * w.slots from hi]
  rw [hlist, bytes64_extract64List bv w.slots 0 (by have := w.slots_le_eight; omega), hex]

end LeanQbe.T
