import P384.CurveSpec
import P384.OrdInstrRules
import Kraken.SeparationTactics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std
open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

namespace P384.AvxRules

theorem abstract_zmms {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {pc : Int64}
    {r : Reg64s} {z : RegZmms} {st : StatusFlags} {df : Bool} {dm : DataMem}
    {post : @Post MachineState}
    (hk : ∀ z' : RegZmms, z' = z →
      Eventually (step1 prog.toExecutable L) post ⟨⟨r, z', st, df, dm⟩, pc⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, z, st, df, dm⟩, pc⟩ :=
  hk z rfl

theorem aligned_add {a : BitVec 64} {n m : Nat} (hm : m ∣ 2 ^ 64)
    (ha : a.toNat % m = 0) (hn : n % m = 0) :
    (a + BitVec.ofNat 64 n).toNat % m = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases hm with ⟨k, hk⟩
  have h1 : (a.toNat + n % 2 ^ 64) % 2 ^ 64 % m = (a.toNat + n % 2 ^ 64) % m := by
    rw [hk, Nat.mod_mul_right_mod]
  have h2 : n % 2 ^ 64 % m = n % m := by
    rw [hk, Nat.mod_mul_right_mod]
  rw [h1, Nat.add_mod, h2, ha, hn]
  simp

theorem aligned16_add {a : BitVec 64} {n : Nat}
    (ha : a.toNat % 16 = 0) (hn : n % 16 = 0) :
    (a + BitVec.ofNat 64 n).toNat % 16 = 0 :=
  aligned_add ⟨2 ^ 60, by norm_num⟩ ha hn

theorem aligned32_add {a : BitVec 64} {n : Nat}
    (ha : a.toNat % 32 = 0) (hn : n % 32 = 0) :
    (a + BitVec.ofNat 64 n).toNat % 32 = 0 :=
  aligned_add ⟨2 ^ 59, by norm_num⟩ ha hn

theorem aligned16_of_sub {a : BitVec 64} {n : Nat}
    (ha : a.toNat % 16 = 8) (hn : n % 16 = 8) (hle : n ≤ 2 ^ 64) :
    (a - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have ha_lt := a.isLt
  have : 2 ^ 64 = 16 * 2 ^ 60 := by norm_num
  by_cases hlt : n < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have : n = 2 ^ 64 := by omega
    omega

private theorem toBytes_bitvec_eq_toNat {w n : Nat} (hw : w = 8 * n) (v : BitVec w) :
    Int.toBytes n v.toInt = Int.toBytes n (v.toNat : ℤ) := by
  rw [← Int.toBytes_emod n v.toInt, ← Int.toBytes_emod n (v.toNat : ℤ)]
  congr 1
  dsimp only [Int.take]
  rw [← hw]
  have hv := v.isLt
  have hmod : v.toInt % (2 : ℤ) ^ w = (v.toNat : ℤ) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have h2 : (2 : ℤ) ^ w = ((2 ^ w : ℕ) : ℤ) := by push_cast; rfl
    have hlt_z : (v.toNat : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hv
    have hnn : (0 : ℤ) ≤ (v.toNat : ℤ) := Int.natCast_nonneg _
    rw [h2] at hlt_z ⊢
    split_ifs with h
    · exact Int.emod_eq_of_lt hnn hlt_z
    · rw [Int.sub_emod_right, Int.emod_eq_of_lt hnn hlt_z]
  rw [hmod]
  have hlt : (v.toNat : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hv
  exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt).symm

private theorem toBytes_nat_add (n m v : Nat) :
    Int.toBytes (n + m) (v : ℤ) =
      Int.toBytes n (v : ℤ) ++ Int.toBytes m ((v / 256 ^ n : Nat) : ℤ) := by
  induction n generalizing v with
  | zero => simp [Int.toBytes]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [Int.toBytes, List.cons_append]
    congr 1
    have hdiv : (v : ℤ) / 256 = ((v / 256 : Nat) : ℤ) := rfl
    rw [hdiv, ih (v / 256), Nat.div_div_eq_div_mul, Nat.pow_succ']

private theorem shiftLeft_or_eq_add (a : Nat) :
    ∀ (w b : Nat), b < 2 ^ w → (a <<< w) ||| b = a * 2 ^ w + b
  | 0, b, hb => by
    have : b = 0 := by omega
    subst this; simp
  | w + 1, b, hb => by
    have hlow : (a <<< (w + 1)) ||| b =
        2 * ((a <<< w) ||| (b / 2)) + b % 2 := by
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_zero, Nat.testBit_zero]
        have hm : (2 * ((a <<< w) ||| (b / 2)) + b % 2) % 2 = b % 2 := by omega
        simp [hm]
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        have hd : (2 * ((a <<< w) ||| (b / 2)) + b % 2) / 2 = (a <<< w) ||| (b / 2) := by omega
        rw [hd, ← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_shiftLeft,
            Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_succ]
        have hle : (w + 1 ≤ j + 1) = (w ≤ j) := propext ⟨fun h => by omega, fun h => by omega⟩
        have hsub : j + 1 - (w + 1) = j - w := by omega
        simp [hle, hsub]
    have hsub : b / 2 < 2 ^ w := by rw [Nat.pow_succ] at hb; omega
    have ih := shiftLeft_or_eq_add a w (b / 2) hsub
    have hdm := Nat.div_add_mod b 2
    rw [hlow, ih, Nat.pow_succ]
    calc 2 * (a * 2 ^ w + b / 2) + b % 2
        = a * (2 ^ w * 2) + (2 * (b / 2) + b % 2) := by ring
      _ = a * (2 ^ w * 2) + b := by rw [hdm]

private theorem toBytes_append_bv {w1 w2 n1 n2 : Nat}
    (h1 : w1 = 8 * n1) (h2 : w2 = 8 * n2) (hi : BitVec w2) (lo : BitVec w1) :
    Int.toBytes (n1 + n2) (hi ++ lo).toInt =
      Int.toBytes n1 lo.toInt ++ Int.toBytes n2 hi.toInt := by
  have h12 : w2 + w1 = 8 * (n1 + n2) := by omega
  rw [toBytes_bitvec_eq_toNat h12, toBytes_bitvec_eq_toNat h1, toBytes_bitvec_eq_toNat h2]
  rw [toBytes_nat_add n1 n2 (hi ++ lo).toNat]
  have hcat : (hi ++ lo).toNat = hi.toNat * 2 ^ w1 + lo.toNat := by
    rw [BitVec.toNat_append]
    exact shiftLeft_or_eq_add hi.toNat w1 lo.toNat lo.isLt
  have hpow : 256 ^ n1 = 2 ^ w1 := by
    rw [h1, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
  rw [hcat, hpow]
  congr 1
  · rw [← Int.toBytes_emod n1, ← Int.toBytes_emod n1]
    congr 1
    dsimp only [Int.take]
    rw [← h1]
    have hlt : (lo.toNat : ℤ) < (2 : ℤ) ^ w1 := by exact_mod_cast lo.isLt
    have hcast : ((hi.toNat * 2 ^ w1 + lo.toNat : ℕ) : ℤ) =
        (lo.toNat : ℤ) + (2 : ℤ) ^ w1 * (hi.toNat : ℤ) := by push_cast; ring
    rw [hcast, Int.add_mul_emod_self_left, Int.emod_emod,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
  · have hq : (hi.toNat * 2 ^ w1 + lo.toNat) / 2 ^ w1 = hi.toNat := by
      have hpos : 0 < 2 ^ w1 := Nat.two_pow_pos w1
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
    rw [hq]

theorem eq_At_append_sep {bs1 bs2 : List UInt8} {a : BitVec 64}
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    Eq ((bs1 ++ bs2).At a) =
      (Eq (bs1.At a) ⋆ Eq (bs2.At (a + BitVec.ofNat 64 bs1.length))) := by
  funext m
  apply propext
  constructor
  · rintro rfl
    exact ⟨bs1.At a, bs2.At (a + BitVec.ofNat 64 bs1.length),
      (List.At_append bs1 bs2 a hlen).symm,
      List.disjoint_At_append bs1 bs2 a hlen, rfl, rfl⟩
  · rintro ⟨m1, m2, hu, _, rfl, rfl⟩
    rw [List.At_append bs1 bs2 a hlen, hu]

abbrev Word128At (addr : BitVec 64) (v : BitVec 128) : DataMem → Prop :=
  Eq ((Int.toBytes 16 v.toInt).At addr)

abbrev Word256At (addr : BitVec 64) (v : BitVec 256) : DataMem → Prop :=
  Eq ((Int.toBytes 32 v.toInt).At addr)

theorem word128At_eq_word64x2 (a : BitVec 64) (lo hi : BitVec 64) :
    Word128At a (hi ++ lo) = (Word64At a lo ⋆ Word64At (a + 8#64) hi) := by
  dsimp only [Word128At, Word64At]
  have htb : Int.toBytes 16 (hi ++ lo).toInt =
      Int.toBytes 8 lo.toInt ++ Int.toBytes 8 hi.toInt :=
    toBytes_append_bv (w1 := 64) (w2 := 64) (n1 := 8) (n2 := 8) rfl rfl hi lo
  rw [htb]
  have h := eq_At_append_sep (bs1 := Int.toBytes 8 lo.toInt) (bs2 := Int.toBytes 8 hi.toInt)
    (a := a) (by simp [Int.toBytes_length])
  simpa [Int.toBytes_length] using h

theorem word256At_eq_word128x2 (a : BitVec 64) (lo hi : BitVec 128) :
    Word256At a (hi ++ lo) = (Word128At a lo ⋆ Word128At (a + 16#64) hi) := by
  dsimp only [Word256At, Word128At]
  have htb : Int.toBytes 32 (hi ++ lo).toInt =
      Int.toBytes 16 lo.toInt ++ Int.toBytes 16 hi.toInt :=
    toBytes_append_bv (w1 := 128) (w2 := 128) (n1 := 16) (n2 := 16) rfl rfl hi lo
  rw [htb]
  have h := eq_At_append_sep (bs1 := Int.toBytes 16 lo.toInt) (bs2 := Int.toBytes 16 hi.toInt)
    (a := a) (by simp [Int.toBytes_length])
  simpa [Int.toBytes_length] using h

theorem limbs6At_eq_word128x3 (a : BitVec 64) (x : Limbs6) :
    Limbs6At a x =
      (Word128At a (x.l1 ++ x.l0) ⋆
       Word128At (a + 16#64) (x.l3 ++ x.l2) ⋆
       Word128At (a + 32#64) (x.l5 ++ x.l4)) := by
  rw [word128At_eq_word64x2, word128At_eq_word64x2, word128At_eq_word64x2]
  rw [show a + 16#64 + 8#64 = a + 24#64 by rw [BitVec.add_assoc]; rfl]
  rw [show a + 32#64 + 8#64 = a + 40#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [Limbs6At]
  ecancel

theorem word128_zero_eq_append : (0#128 : BitVec 128) = (0#64 ++ 0#64) := by decide
theorem word256_zero_eq_append : (0#256 : BitVec 256) = (0#128 ++ 0#128) := by decide

theorem owned16_to_word128 {m : DataMem} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Owned 16 a ⋆ R) : ∃ v : BitVec 128, m =⋆ Word128At a v ⋆ R := by
  rcases h with ⟨m1, m2, hu, hd, ⟨bs, hlen, rfl⟩, hm2⟩
  refine ⟨BitVec.ofInt 128 (Int.ofBytes bs), bs.At a, m2, hu, hd, ?_, hm2⟩
  dsimp only [Word128At]
  congr 1
  have hb : Int.toBytes 16 (BitVec.ofInt 128 (Int.ofBytes bs)).toInt = bs := by
    have hmod : (BitVec.ofInt 128 (Int.ofBytes bs)).toInt = (Int.ofBytes bs).bmod (256 ^ 16) := by
      simp [BitVec.toInt_ofInt]
    rw [hmod]
    exact Int.toBytes_bmod_ofBytes 16 bs hlen
  exact hb

abbrev JacAt (addr : BitVec 64) (P : RawJacobianPoint) : DataMem → Prop :=
  Limbs6At addr P.X ⋆ Limbs6At (addr + 48#64) P.Y ⋆ Limbs6At (addr + 96#64) P.Z

abbrev AffAt (addr : BitVec 64) (P : RawAffinePoint) : DataMem → Prop :=
  Limbs6At addr P.X ⋆ Limbs6At (addr + 48#64) P.Y

def _root_.P384.RawJacobianPoint.zero : RawJacobianPoint := ⟨.zero, .zero, .zero⟩

def _root_.P384.RawAffinePoint.zero : RawAffinePoint := ⟨.zero, .zero⟩

def _root_.P384.RawJacobianPoint.w0 (P : RawJacobianPoint) : BitVec 128 := P.X.l1 ++ P.X.l0
def _root_.P384.RawJacobianPoint.w1 (P : RawJacobianPoint) : BitVec 128 := P.X.l3 ++ P.X.l2
def _root_.P384.RawJacobianPoint.w2 (P : RawJacobianPoint) : BitVec 128 := P.X.l5 ++ P.X.l4
def _root_.P384.RawJacobianPoint.w3 (P : RawJacobianPoint) : BitVec 128 := P.Y.l1 ++ P.Y.l0
def _root_.P384.RawJacobianPoint.w4 (P : RawJacobianPoint) : BitVec 128 := P.Y.l3 ++ P.Y.l2
def _root_.P384.RawJacobianPoint.w5 (P : RawJacobianPoint) : BitVec 128 := P.Y.l5 ++ P.Y.l4
def _root_.P384.RawJacobianPoint.w6 (P : RawJacobianPoint) : BitVec 128 := P.Z.l1 ++ P.Z.l0
def _root_.P384.RawJacobianPoint.w7 (P : RawJacobianPoint) : BitVec 128 := P.Z.l3 ++ P.Z.l2
def _root_.P384.RawJacobianPoint.w8 (P : RawJacobianPoint) : BitVec 128 := P.Z.l5 ++ P.Z.l4

def _root_.P384.RawJacobianPoint.y0 (P : RawJacobianPoint) : BitVec 256 := P.w1 ++ P.w0
def _root_.P384.RawJacobianPoint.y1 (P : RawJacobianPoint) : BitVec 256 := P.w3 ++ P.w2
def _root_.P384.RawJacobianPoint.y2 (P : RawJacobianPoint) : BitVec 256 := P.w5 ++ P.w4
def _root_.P384.RawJacobianPoint.y3 (P : RawJacobianPoint) : BitVec 256 := P.w7 ++ P.w6

theorem jacAt_eq_w128x9 (a : BitVec 64) (P : RawJacobianPoint) :
    JacAt a P =
      (Word128At a P.w0 ⋆ Word128At (a + 16#64) P.w1 ⋆ Word128At (a + 32#64) P.w2 ⋆
       Word128At (a + 48#64) P.w3 ⋆ Word128At (a + 64#64) P.w4 ⋆ Word128At (a + 80#64) P.w5 ⋆
       Word128At (a + 96#64) P.w6 ⋆ Word128At (a + 112#64) P.w7 ⋆ Word128At (a + 128#64) P.w8) := by
  dsimp only [JacAt, RawJacobianPoint.w0, RawJacobianPoint.w1, RawJacobianPoint.w2,
    RawJacobianPoint.w3, RawJacobianPoint.w4, RawJacobianPoint.w5,
    RawJacobianPoint.w6, RawJacobianPoint.w7, RawJacobianPoint.w8]
  rw [limbs6At_eq_word128x3, limbs6At_eq_word128x3, limbs6At_eq_word128x3]
  rw [show a + 48#64 + 16#64 = a + 64#64 by rw [BitVec.add_assoc]; rfl]
  rw [show a + 48#64 + 32#64 = a + 80#64 by rw [BitVec.add_assoc]; rfl]
  rw [show a + 96#64 + 16#64 = a + 112#64 by rw [BitVec.add_assoc]; rfl]
  rw [show a + 96#64 + 32#64 = a + 128#64 by rw [BitVec.add_assoc]; rfl]
  ecancel

theorem jacAt_eq_w256x4_w128 (a : BitVec 64) (P : RawJacobianPoint) :
    JacAt a P =
      (Word256At a P.y0 ⋆ Word256At (a + 32#64) P.y1 ⋆
       Word256At (a + 64#64) P.y2 ⋆ Word256At (a + 96#64) P.y3 ⋆
       Word128At (a + 128#64) P.w8) := by
  rw [jacAt_eq_w128x9]
  dsimp only [RawJacobianPoint.y0, RawJacobianPoint.y1, RawJacobianPoint.y2, RawJacobianPoint.y3]
  rw [word256At_eq_word128x2, word256At_eq_word128x2, word256At_eq_word128x2, word256At_eq_word128x2]
  rw [show a + 32#64 + 16#64 = a + 48#64 by rw [BitVec.add_assoc]; rfl]
  rw [show a + 64#64 + 16#64 = a + 80#64 by rw [BitVec.add_assoc]; rfl]
  rw [show a + 96#64 + 16#64 = a + 112#64 by rw [BitVec.add_assoc]; rfl]
  ecancel

theorem jac_zero_ws :
    RawJacobianPoint.zero.w0 = 0#128 ∧ RawJacobianPoint.zero.w1 = 0#128 ∧
    RawJacobianPoint.zero.w2 = 0#128 ∧ RawJacobianPoint.zero.w3 = 0#128 ∧
    RawJacobianPoint.zero.w4 = 0#128 ∧ RawJacobianPoint.zero.w5 = 0#128 ∧
    RawJacobianPoint.zero.w6 = 0#128 ∧ RawJacobianPoint.zero.w7 = 0#128 ∧
    RawJacobianPoint.zero.w8 = 0#128 := by
  simp [RawJacobianPoint.zero, Limbs6.zero, RawJacobianPoint.w0, RawJacobianPoint.w1,
    RawJacobianPoint.w2, RawJacobianPoint.w3, RawJacobianPoint.w4, RawJacobianPoint.w5,
    RawJacobianPoint.w6, RawJacobianPoint.w7, RawJacobianPoint.w8, word128_zero_eq_append]

theorem jac_zero_ys :
    RawJacobianPoint.zero.y0 = 0#256 ∧ RawJacobianPoint.zero.y1 = 0#256 ∧
    RawJacobianPoint.zero.y2 = 0#256 ∧ RawJacobianPoint.zero.y3 = 0#256 ∧
    RawJacobianPoint.zero.w8 = 0#128 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := jac_zero_ws
  simp [RawJacobianPoint.y0, RawJacobianPoint.y1, RawJacobianPoint.y2, RawJacobianPoint.y3,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, word256_zero_eq_append]

def _root_.P384.RawAffinePoint.w0 (P : RawAffinePoint) : BitVec 128 := P.X.l1 ++ P.X.l0
def _root_.P384.RawAffinePoint.w1 (P : RawAffinePoint) : BitVec 128 := P.X.l3 ++ P.X.l2
def _root_.P384.RawAffinePoint.w2 (P : RawAffinePoint) : BitVec 128 := P.X.l5 ++ P.X.l4
def _root_.P384.RawAffinePoint.w3 (P : RawAffinePoint) : BitVec 128 := P.Y.l1 ++ P.Y.l0
def _root_.P384.RawAffinePoint.w4 (P : RawAffinePoint) : BitVec 128 := P.Y.l3 ++ P.Y.l2
def _root_.P384.RawAffinePoint.w5 (P : RawAffinePoint) : BitVec 128 := P.Y.l5 ++ P.Y.l4

def _root_.P384.RawAffinePoint.y0 (P : RawAffinePoint) : BitVec 256 := P.w1 ++ P.w0
def _root_.P384.RawAffinePoint.y1 (P : RawAffinePoint) : BitVec 256 := P.w3 ++ P.w2
def _root_.P384.RawAffinePoint.y2 (P : RawAffinePoint) : BitVec 256 := P.w5 ++ P.w4

theorem affAt_eq_w128x6 (a : BitVec 64) (P : RawAffinePoint) :
    AffAt a P =
      (Word128At a P.w0 ⋆ Word128At (a + 16#64) P.w1 ⋆ Word128At (a + 32#64) P.w2 ⋆
       Word128At (a + 48#64) P.w3 ⋆ Word128At (a + 64#64) P.w4 ⋆ Word128At (a + 80#64) P.w5) := by
  dsimp only [AffAt, RawAffinePoint.w0, RawAffinePoint.w1, RawAffinePoint.w2,
    RawAffinePoint.w3, RawAffinePoint.w4, RawAffinePoint.w5]
  rw [limbs6At_eq_word128x3, limbs6At_eq_word128x3]
  rw [show a + 48#64 + 16#64 = a + 64#64 by rw [BitVec.add_assoc]; rfl]
  rw [show a + 48#64 + 32#64 = a + 80#64 by rw [BitVec.add_assoc]; rfl]
  ecancel

theorem affAt_eq_w256x3 (a : BitVec 64) (P : RawAffinePoint) :
    AffAt a P =
      (Word256At a P.y0 ⋆ Word256At (a + 32#64) P.y1 ⋆ Word256At (a + 64#64) P.y2) := by
  rw [affAt_eq_w128x6]
  dsimp only [RawAffinePoint.y0, RawAffinePoint.y1, RawAffinePoint.y2]
  rw [word256At_eq_word128x2, word256At_eq_word128x2, word256At_eq_word128x2]
  rw [show a + 32#64 + 16#64 = a + 48#64 by rw [BitVec.add_assoc]; rfl]
  rw [show a + 64#64 + 16#64 = a + 80#64 by rw [BitVec.add_assoc]; rfl]
  ecancel

theorem aff_zero_ws :
    RawAffinePoint.zero.w0 = 0#128 ∧ RawAffinePoint.zero.w1 = 0#128 ∧
    RawAffinePoint.zero.w2 = 0#128 ∧ RawAffinePoint.zero.w3 = 0#128 ∧
    RawAffinePoint.zero.w4 = 0#128 ∧ RawAffinePoint.zero.w5 = 0#128 := by
  simp [RawAffinePoint.zero, Limbs6.zero, RawAffinePoint.w0, RawAffinePoint.w1,
    RawAffinePoint.w2, RawAffinePoint.w3, RawAffinePoint.w4, RawAffinePoint.w5,
    word128_zero_eq_append]

theorem aff_zero_ys :
    RawAffinePoint.zero.y0 = 0#256 ∧ RawAffinePoint.zero.y1 = 0#256 ∧
    RawAffinePoint.zero.y2 = 0#256 := by
  have ⟨h0, h1, h2, h3, h4, h5⟩ := aff_zero_ws
  simp [RawAffinePoint.y0, RawAffinePoint.y1, RawAffinePoint.y2,
    h0, h1, h2, h3, h4, h5, word256_zero_eq_append]

def JacTableAt (addr : BitVec 64) : List RawJacobianPoint → DataMem → Prop
  | [] => Eq ∅
  | p :: ps => JacAt addr p ⋆ JacTableAt (addr + 144#64) ps

def AffTableAt (addr : BitVec 64) : List RawAffinePoint → DataMem → Prop
  | [] => Eq ∅
  | p :: ps => AffAt addr p ⋆ AffTableAt (addr + 96#64) ps

def broadcast4 (x : BitVec 32) : BitVec 128 :=
  BitVec.ofLanes 128 32 (fun _ => x)

def broadcast8 (x : BitVec 32) : BitVec 256 :=
  BitVec.ofLanes 256 32 (fun _ => x)

abbrev LOne128At (addr : BitVec 64) : DataMem → Prop :=
  Word128At addr (broadcast4 1#32)

abbrev LOne256At (addr : BitVec 64) : DataMem → Prop :=
  Word256At addr (broadcast8 1#32)

abbrev LTwo256At (addr : BitVec 64) : DataMem → Prop :=
  Word256At addr (broadcast8 2#32)

private theorem foldl_or_ofLanes (w c : Nat) (hc : 0 < c) (f : Nat → BitVec c) :
    ∀ (k i : Nat), i < w →
      ((List.range k).foldl (fun acc j => acc ||| ((f j).setWidth w <<< (c * j))) 0#w).getLsbD i =
        (decide (i / c < k) && (f (i / c)).getLsbD (i % c))
  | 0, i, _ => by simp
  | k + 1, i, hi => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        BitVec.getLsbD_or, foldl_or_ofLanes w c hc f k i hi,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp only [hi, decide_true, Bool.true_and]
    by_cases hlt : i / c < k
    · have hge : ¬ c * k ≤ i := by
        have hdm := Nat.div_add_mod i c
        have hm := Nat.mod_lt i hc
        have h1 : c * (i / c + 1) ≤ c * k := Nat.mul_le_mul_left c hlt
        rw [Nat.mul_succ] at h1
        omega
      simp [hlt, show i / c < k + 1 by omega, hge]
    · by_cases heq : i / c = k
      · have hle : c * k ≤ i := by rw [← heq]; exact Nat.mul_div_le i c
        have hsub : i - c * k = i % c := by
          have hdm := Nat.div_add_mod i c
          rw [heq] at hdm; omega
        have hmod : i % c < c := Nat.mod_lt i hc
        simp [heq, hle, hsub, show i % c < w by omega, hmod]
      · have hgt : k < i / c := by omega
        have hle : c * k ≤ i := by
          have := Nat.mul_div_le i c
          exact Nat.le_trans (Nat.mul_le_mul_left c (Nat.le_of_lt hgt)) this
        have hbig : c ≤ i - c * k := by
          have hdm := Nat.div_add_mod i c
          have h1 : c * (k + 1) ≤ c * (i / c) := Nat.mul_le_mul_left c hgt
          rw [Nat.mul_succ] at h1
          omega
        have hgf : (f k).getLsbD (i - c * k) = false := by
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (f k).isLt (Nat.pow_le_pow_right (by omega) hbig))
        simp [hlt, show ¬ i / c < k + 1 by omega, hgf]

private theorem ofLanes_getLsbD (w c : Nat) (hc : 0 < c) (hdvd : c ∣ w)
    (f : Nat → BitVec c) {i : Nat} (hi : i < w) :
    (BitVec.ofLanes w c f).getLsbD i = (f (i / c)).getLsbD (i % c) := by
  dsimp only [BitVec.ofLanes]
  rw [foldl_or_ofLanes w c hc f (w / c) i hi]
  rcases hdvd with ⟨q, rfl⟩
  have hdiv : i / c < c * q / c := by
    rw [Nat.mul_div_right _ hc]
    exact Nat.div_lt_of_lt_mul hi
  simp [hdiv]

private theorem getLsbD_broadcast4 (x : BitVec 32) {i : Nat} (hi : i < 128) :
    (broadcast4 x).getLsbD i = x.getLsbD (i % 32) :=
  ofLanes_getLsbD 128 32 (by omega) ⟨4, rfl⟩ (fun _ => x) hi

private theorem getLsbD_broadcast8 (x : BitVec 32) {i : Nat} (hi : i < 256) :
    (broadcast8 x).getLsbD i = x.getLsbD (i % 32) :=
  ofLanes_getLsbD 256 32 (by omega) ⟨8, rfl⟩ (fun _ => x) hi

theorem broadcast4_zero : broadcast4 0#32 = 0#128 := by decide
theorem broadcast4_allOnes : broadcast4 0xffffffff#32 = BitVec.allOnes 128 := by decide
theorem broadcast8_zero : broadcast8 0#32 = 0#256 := by decide
theorem broadcast8_allOnes : broadcast8 0xffffffff#32 = BitVec.allOnes 256 := by decide

theorem broadcast8_eq_append (x : BitVec 32) :
    broadcast8 x = broadcast4 x ++ broadcast4 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_broadcast8 x hi, BitVec.getLsbD_append]
  split_ifs with h
  · rw [getLsbD_broadcast4 x h]
  · rw [getLsbD_broadcast4 x (by omega), show (i - 128) % 32 = i % 32 by omega]

theorem lOne256At_split (a : BitVec 64) :
    LOne256At a = (LOne128At a ⋆ LOne128At (a + 16#64)) := by
  dsimp only [LOne256At, LOne128At]
  rw [broadcast8_eq_append]
  exact word256At_eq_word128x2 a _ _

theorem pshufd_0_zeroExtend (v : BitVec 32) :
    (v.zeroExtend 128).shuffleDwords 0#8 = broadcast4 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [BitVec.shuffleDwords]
  rw [ofLanes_getLsbD 128 32 (by omega) ⟨4, rfl⟩ _ hi, getLsbD_broadcast4 v hi]
  have hq : i / 32 / 4 = 0 := by omega
  simp [BitVec.lane, hq, BitVec.zeroExtend,
    show i % 32 < 32 by omega, show i % 32 < 128 by omega]

theorem vpermd_0_zeroExtend (v : BitVec 32) :
    BitVec.ofLanes 256 32
      (fun i => (v.zeroExtend 256).lane 32 (((0#256).lane 32 i).toNat % 8)) = broadcast8 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ofLanes_getLsbD 256 32 (by omega) ⟨8, rfl⟩ _ hi, getLsbD_broadcast8 v hi]
  have hz : (0#256).lane 32 (i / 32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.lane, hj]
  rw [hz]
  simp [BitVec.lane, BitVec.zeroExtend,
    show i % 32 < 32 by omega, show i % 32 < 256 by omega]

private theorem packedBinOp_getLsbD (c : Nat) (hc : 0 < c) (op : BitVec c → BitVec c → BitVec c) :
    ∀ (k : Nat) (a b : BitVec (c * k)) (i : Nat), i < c * k →
      (BitVec.packedBinOp c op a b).getLsbD i =
        (op (a.lane c (i / c)) (b.lane c (i / c))).getLsbD (i % c)
  | 0, _, _, i, hi => by simp at hi
  | k + 1, a, b, i, hi => by
    have hge : ¬(c = 0 ∨ c * (k + 1) < c) := by
      have : c ≤ c * (k + 1) := Nat.le_mul_of_pos_right c (by omega)
      omega
    unfold BitVec.packedBinOp
    rw [dite_eq_right hge]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    change (BitVec.packedBinOp c op (a.drop c) (b.drop c) ++ op (a.take c) (b.take c)).getLsbD i = _
    rw [BitVec.getLsbD_append]
    by_cases hlt : i < c
    · simp only [hlt, ↓reduceIte, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      have ht (x : BitVec (c * (k + 1))) : x.take c = x.lane c 0 := by
        simp [BitVec.take, BitVec.lane]
      rw [ht a, ht b]
    · simp only [hlt, ↓reduceIte]
      have hsub : c * (k + 1) - c = c * k := by rw [Nat.mul_succ]; omega
      have hhi : i - c < c * k := by omega
      have hrec := packedBinOp_getLsbD c hc op k ((a.drop c).cast hsub) ((b.drop c).cast hsub) (i - c) hhi
      have hcast_pb : ∀ {w1 w2 : Nat} (hw : w1 = w2) (x y : BitVec w1),
          (BitVec.packedBinOp c op x y).getLsbD (i - c) =
            (BitVec.packedBinOp c op (x.cast hw) (y.cast hw)).getLsbD (i - c) := by
        intro w1 w2 hw x y; cases hw; rfl
      rw [hcast_pb hsub (a.drop c) (b.drop c), hrec]
      have hdiv : i / c = (i - c) / c + 1 := by
        have h1 : i = (i - c) + c := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_div_right _ hc]
      have hmod : (i - c) % c = i % c := by
        have h1 : i = (i - c) + c := by omega
        conv_rhs => rw [h1]
        rw [Nat.add_mod_right]
      have hlane (x : BitVec (c * (k + 1))) :
          ((x.drop c).cast hsub).lane c ((i - c) / c) = x.lane c (i / c) := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.drop, hj,
          decide_true, Bool.true_and]
        have h1 : c + (c * ((i - c) / c) + j) = c * (i / c) + j := by
          rw [hdiv, Nat.mul_succ]; omega
        have h2 : c * ((i - c) / c) + j < c * (k + 1) - c := by
          have := Nat.mul_div_le (i - c) c
          have hdm := Nat.div_add_mod (i - c) c
          have hq : (i - c) / c < k := Nat.div_lt_of_lt_mul hhi
          have hle : c * ((i - c) / c + 1) ≤ c * k := Nat.mul_le_mul_left c hq
          rw [Nat.mul_succ] at hle; omega
        rw [decide_eq_true h2, Bool.true_and, h1]
      rw [hlane a, hlane b, hmod]

theorem packedBinOp_broadcast4 (op : BitVec 32 → BitVec 32 → BitVec 32) (a b : BitVec 32) :
    BitVec.packedBinOp 32 op (broadcast4 a) (broadcast4 b) = broadcast4 (op a b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [packedBinOp_getLsbD 32 (by omega) op 4 (broadcast4 a) (broadcast4 b) i hi,
      getLsbD_broadcast4 _ hi]
  have hl (x : BitVec 32) : (broadcast4 x).lane 32 (i / 32) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hlt : 32 * (i / 32) + j < 128 := by omega
    simp [BitVec.lane, hj, getLsbD_broadcast4 x hlt,
      show (32 * (i / 32) + j) % 32 = j by omega]
  rw [hl a, hl b]

theorem packedBinOp_broadcast8 (op : BitVec 32 → BitVec 32 → BitVec 32) (a b : BitVec 32) :
    BitVec.packedBinOp 32 op (broadcast8 a) (broadcast8 b) = broadcast8 (op a b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [packedBinOp_getLsbD 32 (by omega) op 8 (broadcast8 a) (broadcast8 b) i hi,
      getLsbD_broadcast8 _ hi]
  have hl (x : BitVec 32) : (broadcast8 x).lane 32 (i / 32) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hlt : 32 * (i / 32) + j < 256 := by omega
    simp [BitVec.lane, hj, getLsbD_broadcast8 x hlt,
      show (32 * (i / 32) + j) % 32 = j by omega]
  rw [hl a, hl b]

theorem paddd_broadcast4 (a b : BitVec 32) :
    BitVec.packedBinOp 32 (· + ·) (broadcast4 a) (broadcast4 b) = broadcast4 (a + b) :=
  packedBinOp_broadcast4 (· + ·) a b

theorem vpaddd_broadcast8 (a b : BitVec 32) :
    BitVec.packedBinOp 32 (· + ·) (broadcast8 a) (broadcast8 b) = broadcast8 (a + b) :=
  packedBinOp_broadcast8 (· + ·) a b

theorem pcmpeqd_broadcast4 (a b : BitVec 32) :
    BitVec.packedBinOp 32 (fun x y => if x == y then 0xffffffff#32 else 0#32)
      (broadcast4 a) (broadcast4 b) =
      if a == b then BitVec.allOnes 128 else 0#128 := by
  rw [packedBinOp_broadcast4]
  split_ifs <;> simp [broadcast4_allOnes, broadcast4_zero]

theorem vpcmpeqd_broadcast8 (a b : BitVec 32) :
    BitVec.packedBinOp 32 (fun x y => if x == y then 0xffffffff#32 else 0#32)
      (broadcast8 a) (broadcast8 b) =
      if a == b then BitVec.allOnes 256 else 0#256 := by
  rw [packedBinOp_broadcast8]
  split_ifs <;> simp [broadcast8_allOnes, broadcast8_zero]

theorem allOnes256_take_128 : (BitVec.allOnes 256).take 128 = BitVec.allOnes 128 := by decide
theorem zero256_take_128 : (0#256).take 128 = 0#128 := by decide

theorem mask_select_or {w : Nat} (c : Bool) (acc v : BitVec w) :
    acc ||| (v &&& if c then BitVec.allOnes w else 0#w) =
      if c then acc ||| v else acc := by
  cases c <;> simp

theorem mask_select_xor {w : Nat} (c : Bool) (acc v : BitVec w) :
    acc ^^^ ((if c then BitVec.allOnes w else 0#w) &&& v) =
      if c then acc ^^^ v else acc := by
  cases c <;> simp

theorem mask_select_xor_comm {w : Nat} (c : Bool) (acc v : BitVec w) :
    acc ^^^ (v &&& (if c then BitVec.allOnes w else 0#w)) =
      if c then acc ^^^ v else acc := by
  cases c <;> simp

theorem ct_select128 (c : Bool) (a b : BitVec 128) :
    let m : BitVec 128 := if c then BitVec.allOnes 128 else 0#128
    (m &&& b) ||| (~~~m &&& a) = if c then b else a := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.zero_or,
      BitVec.not_zero, BitVec.allOnes_and]
  · simp only [↓reduceIte, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and,
      BitVec.or_zero]

theorem sse_is_zero_mask_eq (x : BitVec 128) :
    let s1 := x ||| x.shuffleDwords 0xb1#8
    let s2 := s1 ||| s1.shuffleDwords 0x1e#8
    let eq0 := BitVec.packedBinOp 32 (fun a b => if a == b then 0xffffffff#32 else 0#32) s2 0#128
    eq0.shuffleDwords 0#8 = if x == 0#128 then BitVec.allOnes 128 else 0#128 := by
  dsimp only
  have hshuf (v : BitVec 128) (imm : BitVec 8) (k : Nat) (hk : k < 4) :
      (v.shuffleDwords imm).lane 32 k = v.lane 32 ((imm.toNat >>> (2 * k)) % 4) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    dsimp only [BitVec.lane, BitVec.shuffleDwords]
    rw [BitVec.getLsbD_extractLsb', ofLanes_getLsbD 128 32 (by omega) ⟨4, rfl⟩ _ (by omega)]
    have hq : (32 * k + j) / 32 = k := by omega
    have hr : (32 * k + j) % 32 = j := by omega
    simp [hj, hq, hr, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
  have hor_lane (u v : BitVec 128) (k : Nat) : (u ||| v).lane 32 k = u.lane 32 k ||| v.lane 32 k := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.lane, hj]
  have hs1_0 : (x ||| x.shuffleDwords 0xb1#8).lane 32 0 = x.lane 32 0 ||| x.lane 32 1 := by
    rw [hor_lane, hshuf x 0xb1#8 0 (by omega)]; rfl
  have hs1_2 : (x ||| x.shuffleDwords 0xb1#8).lane 32 2 = x.lane 32 2 ||| x.lane 32 3 := by
    rw [hor_lane, hshuf x 0xb1#8 2 (by omega)]; rfl
  have hs2_0 : ((x ||| x.shuffleDwords 0xb1#8) ||| (x ||| x.shuffleDwords 0xb1#8).shuffleDwords 0x1e#8).lane 32 0 =
      (x.lane 32 0 ||| x.lane 32 1) ||| (x.lane 32 2 ||| x.lane 32 3) := by
    rw [hor_lane, hshuf _ 0x1e#8 0 (by omega), hs1_0, show (0x1e#8).toNat >>> (2 * 0) % 4 = 2 by decide, hs1_2]
  have hzero_iff : ((x.lane 32 0 ||| x.lane 32 1) ||| (x.lane 32 2 ||| x.lane 32 3) == 0#32) = (x == 0#128) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_zero]
      have hbit := congrArg (fun v => v.getLsbD (i % 32)) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, BitVec.lane, BitVec.getLsbD_extractLsb',
        show i % 32 < 32 by omega, decide_true, Bool.true_and, Bool.or_eq_false_iff] at hbit
      match hq : i / 32 with
      | 0 =>
        have he : 32 * 0 + i % 32 = i := by omega
        rw [← he]; exact hbit.1.1
      | 1 =>
        have he : 32 * 1 + i % 32 = i := by omega
        rw [← he]; exact hbit.1.2
      | 2 =>
        have he : 32 * 2 + i % 32 = i := by omega
        rw [← he]; exact hbit.2.1
      | 3 =>
        have he : 32 * 3 + i % 32 = i := by omega
        rw [← he]; exact hbit.2.2
      | n + 4 => omega
    · rintro rfl; decide
  have heq0_0 :
      (BitVec.packedBinOp 32 (fun a b => if a == b then 0xffffffff#32 else 0#32)
        ((x ||| x.shuffleDwords 0xb1#8) ||| (x ||| x.shuffleDwords 0xb1#8).shuffleDwords 0x1e#8)
        0#128).lane 32 0 =
        if x == 0#128 then 0xffffffff#32 else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    dsimp only [BitVec.lane]
    rw [BitVec.getLsbD_extractLsb', packedBinOp_getLsbD 32 (by omega) _ 4 _ _ (32 * 0 + j) (by omega)]
    have hq : (32 * 0 + j) / 32 = 0 := by omega
    have hr : (32 * 0 + j) % 32 = j := by omega
    rw [hq, hr, hs2_0, show (0#128).lane 32 0 = 0#32 by decide, hzero_iff]
    simp [hj]
  have hshuf0 (v : BitVec 128) {i : Nat} (hi : i < 128) :
      (v.shuffleDwords 0#8).getLsbD i = (v.lane 32 0).getLsbD (i % 32) := by
    dsimp only [BitVec.shuffleDwords]
    rw [ofLanes_getLsbD 128 32 (by omega) ⟨4, rfl⟩ _ hi]
    have hidx : 4 * (i / 32 / 4) + ((0#8).toNat >>> (2 * (i / 32 % 4))) % 4 = 0 := by
      have : i / 32 < 4 := by omega
      simp [Nat.div_eq_of_lt this]
    rw [hidx]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hshuf0 _ hi, heq0_0]
  cases h : (x == 0#128)
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
  · simp only [↓reduceIte, show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from rfl,
      BitVec.getLsbD_allOnes, hi, show i % 32 < 32 by omega, decide_true]

theorem take128_replaceLow128 (old : BitVec 512) (v : BitVec 128) :
    (old.replaceLow v).take 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.take, BitVec.replaceLow, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    show i < 512 by omega, Nat.zero_add]
  change (old.drop 128 ++ v).getLsbD i = v.getLsbD i
  rw [BitVec.getLsbD_append, ite_eq_left hi]

theorem take128_zeroExtend128 (v : BitVec 128) :
    (v.zeroExtend 512).take 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.take, BitVec.zeroExtend, hi, show i < 512 by omega]

theorem take256_zeroExtend256 (v : BitVec 256) :
    (v.zeroExtend 512).take 256 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.take, BitVec.zeroExtend, hi, show i < 512 by omega]

theorem take256_zeroExtend128 (v : BitVec 128) :
    (v.zeroExtend 512).take 256 = v.zeroExtend 256 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.take, BitVec.zeroExtend, hi, show i < 512 by omega]

theorem take128_zeroExtend256 (v : BitVec 256) :
    (v.zeroExtend 512).take 128 = v.take 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.take, BitVec.zeroExtend, hi, show i < 256 by omega, show i < 512 by omega]

theorem take64_zeroExtend64_128 (v : BitVec 64) :
    (v.zeroExtend 128).take 64 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.take, BitVec.zeroExtend, hi, show i < 128 by omega]

theorem get512_set512_self (z : RegZmms) (r : RegMm) (v : BitVec 512) :
    (z.set512 r v).get512 r = v := by
  cases r <;> rfl

private theorem get512_set512_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 512) :
    (z.set512 r v).get512 r' = z.get512 r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

theorem get_xmm_setLegacy_self (z : RegZmms) (r : RegMm) (v : BitVec 128) :
    (z.setLegacy (.xmm r) v).get (.xmm r) = v := by
  dsimp only [RegZmms.get, RegZmms.setLegacy, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_self, take128_replaceLow128]

theorem get_xmm_setLegacy_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 128) :
    (z.setLegacy (.xmm r) v).get (.xmm r') = z.get (.xmm r') := by
  dsimp only [RegZmms.get, RegZmms.setLegacy, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_ne z h]

theorem get_xmm_set_self (z : RegZmms) (r : RegMm) (v : BitVec 128) :
    (z.set (.xmm r) v).get (.xmm r) = v := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_self, take128_zeroExtend128]

theorem get_ymm_set_self (z : RegZmms) (r : RegMm) (v : BitVec 256) :
    (z.set (.ymm r) v).get (.ymm r) = v := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_self, take256_zeroExtend256]

theorem get_ymm_set_xmm_self (z : RegZmms) (r : RegMm) (v : BitVec 128) :
    (z.set (.xmm r) v).get (.ymm r) = v.zeroExtend 256 := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_self, take256_zeroExtend128]

theorem get_xmm_set_ymm_self (z : RegZmms) (r : RegMm) (v : BitVec 256) :
    (z.set (.ymm r) v).get (.xmm r) = v.take 128 := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_self, take128_zeroExtend256]

theorem get_ymm_set_ymm_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 256) :
    (z.set (.ymm r) v).get (.ymm r') = z.get (.ymm r') := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_ne z h]

theorem get_xmm_set_ymm_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 256) :
    (z.set (.ymm r) v).get (.xmm r') = z.get (.xmm r') := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_ne z h]

theorem get_ymm_set_xmm_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 128) :
    (z.set (.xmm r) v).get (.ymm r') = z.get (.ymm r') := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_ne z h]

theorem get_xmm_set_xmm_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 128) :
    (z.set (.xmm r) v).get (.xmm r') = z.get (.xmm r') := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_ne z h]

theorem loadAvx128_word {s : MachineData} {addr : BitVec 64} {v : BitVec 128}
    {R : DataMem → Prop} {checkAlign : Bool}
    {ret : BitVec 128 → MachineData → Effects} {post : MachineState → Prop}
    (halign : checkAlign = true → addr.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Word128At addr v ⋆ R)
    (hk : (ret v s).All post) :
    (s.loadAvx addr .W128 ret checkAlign).All post := by
  unfold MachineData.loadAvx
  have hc : (checkAlign && !isAligned AvxWidth.W128.bytes addr) = false := by
    cases checkAlign
    · rfl
    · simp [isAligned, AvxWidth.bytes, halign rfl]
  rw [hc, ite_eq_right Bool.false_ne_true]
  simp only [AvxWidth.bytes,
    Mem.loadInt_sep (Int.toBytes 16 v.toInt) addr 16 R s.dmem hmem (Int.toBytes_length 16 _) (by omega)]
  rw [Effects.All_require_read_access]
  simpa [AvxWidth.bits, BitVec.ofInt_ofBytes_toBytes 128 16 rfl] using hk

theorem loadAvx256_word {s : MachineData} {addr : BitVec 64} {v : BitVec 256}
    {R : DataMem → Prop} {checkAlign : Bool}
    {ret : BitVec 256 → MachineData → Effects} {post : MachineState → Prop}
    (halign : checkAlign = true → addr.toNat % 32 = 0)
    (hmem : s.dmem =⋆ Word256At addr v ⋆ R)
    (hk : (ret v s).All post) :
    (s.loadAvx addr .W256 ret checkAlign).All post := by
  unfold MachineData.loadAvx
  have hc : (checkAlign && !isAligned AvxWidth.W256.bytes addr) = false := by
    cases checkAlign
    · rfl
    · simp [isAligned, AvxWidth.bytes, halign rfl]
  rw [hc, ite_eq_right Bool.false_ne_true]
  simp only [AvxWidth.bytes,
    Mem.loadInt_sep (Int.toBytes 32 v.toInt) addr 32 R s.dmem hmem (Int.toBytes_length 32 _) (by omega)]
  rw [Effects.All_require_read_access]
  simpa [AvxWidth.bits, BitVec.ofInt_ofBytes_toBytes 256 32 rfl] using hk

theorem storeAvx128_word {s : MachineData} {addr : BitVec 64} {old v : BitVec 128}
    {R : DataMem → Prop} {checkAlign : Bool}
    {ret : MachineData → Effects} {post : MachineState → Prop}
    (halign : checkAlign = true → addr.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Word128At addr old ⋆ R)
    (hk : (ret { s with dmem := Mem.storeInt s.dmem addr 16 v.toInt }).All post) :
    (s.storeAvx addr (w := .W128) v ret checkAlign).All post := by
  unfold MachineData.storeAvx
  have hc : (checkAlign && !isAligned AvxWidth.W128.bytes addr) = false := by
    cases checkAlign
    · rfl
    · simp [isAligned, AvxWidth.bytes, halign rfl]
  rw [hc, ite_eq_right Bool.false_ne_true]
  simp only [AvxWidth.bytes,
    Mem.loadInt_sep (Int.toBytes 16 old.toInt) addr 16 R s.dmem hmem (Int.toBytes_length 16 _) (by omega)]
  rw [Effects.All_require_write_access]
  exact hk

theorem storeAvx256_word {s : MachineData} {addr : BitVec 64} {old v : BitVec 256}
    {R : DataMem → Prop} {checkAlign : Bool}
    {ret : MachineData → Effects} {post : MachineState → Prop}
    (halign : checkAlign = true → addr.toNat % 32 = 0)
    (hmem : s.dmem =⋆ Word256At addr old ⋆ R)
    (hk : (ret { s with dmem := Mem.storeInt s.dmem addr 32 v.toInt }).All post) :
    (s.storeAvx addr (w := .W256) v ret checkAlign).All post := by
  unfold MachineData.storeAvx
  have hc : (checkAlign && !isAligned AvxWidth.W256.bytes addr) = false := by
    cases checkAlign
    · rfl
    · simp [isAligned, AvxWidth.bytes, halign rfl]
  rw [hc, ite_eq_right Bool.false_ne_true]
  simp only [AvxWidth.bytes,
    Mem.loadInt_sep (Int.toBytes 32 old.toInt) addr 32 R s.dmem hmem (Int.toBytes_length 32 _) (by omega)]
  rw [Effects.All_require_write_access]
  exact hk

theorem storeInt128_word {m : DataMem} {addr : BitVec 64} {old v : BitVec 128}
    {R : DataMem → Prop} (hmem : m =⋆ Word128At addr old ⋆ R) :
    Mem.storeInt m addr 16 v.toInt =⋆ Word128At addr v ⋆ R :=
  Mem.storeInt_sep addr 16 (Int.toBytes 16 old.toInt) R m ⟨hmem, Int.toBytes_length 16 _⟩ v.toInt

theorem storeInt256_word {m : DataMem} {addr : BitVec 64} {old v : BitVec 256}
    {R : DataMem → Prop} (hmem : m =⋆ Word256At addr old ⋆ R) :
    Mem.storeInt m addr 32 v.toInt =⋆ Word256At addr v ⋆ R :=
  Mem.storeInt_sep addr 32 (Int.toBytes 32 old.toInt) R m ⟨hmem, Int.toBytes_length 32 _⟩ v.toInt

theorem step_prefetcht0 {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {a : AddrExpr}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64 (.prefetcht0 a))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, Operation.interp, Effects.All] using hk

theorem step_movdqa_r_rip {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : RegMm}
    {lbl : Label} {laddr : Int64} {val : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.movdqa (.avx (.xmm dst))
        (.mem ⟨some .rip, none, .sub (.label lbl) .after_current_instruction⟩)))))
    (hlbl : L.label? lbl = some laddr)
    (halign : laddr.toBitVec.toNat % 16 = 0)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word128At laddr.toBitVec val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.setLegacy (.xmm dst) val }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp]
  rw [Effects.All, rip_addr_base_interp hlbl]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact loadAvx128_word (fun _ => halign) hmem hk

theorem step_movdqa_rm {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : RegMm}
    {base : Reg64} {off : Int64} {val : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.movdqa (.avx (.xmm dst)) (.mem ⟨some (.reg base), none, .int64 off⟩)))))
    {s : MachineData} {post : @Post MachineState}
    (halign : (s.regs.get64 base + off.toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.setLegacy (.xmm dst) val }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact loadAvx128_word (fun _ => halign) hmem hk

theorem step_movdqa_mr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Reg64}
    {off : Int64} {src : RegMm} {old : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.movdqa (.mem ⟨some (.reg base), none, .int64 off⟩) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (halign : (s.regs.get64 base + off.toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 base + off.toBitVec) old ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word128At (s.regs.get64 base + off.toBitVec) (s.zmms.get (.xmm src)) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact storeAvx128_word (fun _ => halign) hmem (hk _ (storeInt128_word hmem))

theorem step_movdqa_mr_add {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Reg64}
    {d1 d2 : Int64} {src : RegMm} {old : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.movdqa (.mem ⟨some (.reg base), none, .add (.int64 d1) (.int64 d2)⟩) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (halign : (s.regs.get64 base + (d1 + d2).toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 base + (d1 + d2).toBitVec) old ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word128At (s.regs.get64 base + (d1 + d2).toBitVec) (s.zmms.get (.xmm src)) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy]
  rw [Effects.All, reg_addr_add_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact storeAvx128_word (fun _ => halign) hmem (hk _ (storeInt128_word hmem))

theorem step_movdqa_rr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.movdqa (.avx (.xmm dst)) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.setLegacy (.xmm dst) (s.zmms.get (.xmm src)) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, Effects.All] using hk

theorem step_movdqu_rm {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : RegMm}
    {base : Reg64} {off : Int64} {val : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.movdqu (.avx (.xmm dst)) (.mem ⟨some (.reg base), none, .int64 off⟩)))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.setLegacy (.xmm dst) val }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact loadAvx128_word (fun h => by contradiction) hmem hk

theorem step_movdqu_mr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Reg64}
    {off : Int64} {src : RegMm} {old : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.movdqu (.mem ⟨some (.reg base), none, .int64 off⟩) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 base + off.toBitVec) old ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word128At (s.regs.get64 base + off.toBitVec) (s.zmms.get (.xmm src)) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact storeAvx128_word (fun h => by contradiction) hmem (hk _ (storeInt128_word hmem))

theorem step_movdqu_mr_add {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Reg64}
    {d1 d2 : Int64} {src : RegMm} {old : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.movdqu (.mem ⟨some (.reg base), none, .add (.int64 d1) (.int64 d2)⟩) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 base + (d1 + d2).toBitVec) old ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word128At (s.regs.get64 base + (d1 + d2).toBitVec) (s.zmms.get (.xmm src)) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy]
  rw [Effects.All, reg_addr_add_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact storeAvx128_word (fun h => by contradiction) hmem (hk _ (storeInt128_word hmem))

theorem step_movd_r32_xmm {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : RegMm}
    {src : Reg64}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.movIn .W32 (.xmm dst) (.reg (.low src .W32))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.setLegacy (.xmm dst)
          (((s.regs.get64 src).take 32).zeroExtend 128)) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, Reg64s.get, Reg.base, Reg.offset, Width.bits, Effects.All]
  have hd0 : ((s.regs.get64 src).drop 0).take 32 = (s.regs.get64 src).take 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.take, BitVec.drop, hi]
  rw [hd0]; exact hk

theorem step_movq_r64_xmm {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : RegMm}
    {src : Reg64}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.movIn .W64 (.xmm dst) (.reg (.low src .W64))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.setLegacy (.xmm dst)
          ((s.regs.get64 src).zeroExtend 128)) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxLegacyReg, Reg64s.get, Reg.base, Reg.offset, Width.bits,
    bv64_drop0_take64, Effects.All] using hk

theorem step_movq_xmm_r64 {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : Reg64}
    {src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.movOut .W64 (.reg (.low dst .W64)) (.xmm src)))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with regs := s.regs.set64 dst ((s.zmms.get (.xmm src)).take 64) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, MachineData.set,
    MachineData.setReg, Reg64s.set, Width.bits, Effects.All] using hk

theorem step_pxor_rr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.pxor (.avx (.xmm dst)) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.setLegacy (.xmm dst)
          (s.zmms.get (.xmm dst) ^^^ s.zmms.get (.xmm src))) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, Effects.All] using hk

theorem step_pxor_self {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {r : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.pxor (.avx (.xmm r)) (.avx (.xmm r))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.setLegacy (.xmm r) 0#128 }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_pxor_rr hd (by simpa only [BitVec.xor_self] using hk)

theorem step_pshufd_ri {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : RegMm}
    {imm : Int64}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.pshufd (.avx (.xmm dst)) (.avx (.xmm src)) (.int64 imm)))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.setLegacy (.xmm dst)
          ((s.zmms.get (.xmm src)).shuffleDwords (imm.toBitVec.take 8))) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    ConstExpr.interp!, MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, Effects.All] using hk

theorem step_paddd_rr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.paddd (.avx (.xmm dst)) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.setLegacy (.xmm dst)
          (BitVec.packedBinOp 32 (· + ·) (s.zmms.get (.xmm dst)) (s.zmms.get (.xmm src)))) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, Effects.All] using hk

theorem step_pcmpeqd_rr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.pcmpeqd (.avx (.xmm dst)) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.setLegacy (.xmm dst)
          (BitVec.packedBinOp 32 (fun x y => if x == y then 0xffffffff#32 else 0#32)
            (s.zmms.get (.xmm dst)) (s.zmms.get (.xmm src)))) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, Effects.All] using hk

theorem step_pand_rr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.pand (.avx (.xmm dst)) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.setLegacy (.xmm dst)
          (s.zmms.get (.xmm dst) &&& s.zmms.get (.xmm src))) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, Effects.All] using hk

theorem step_pand_rm_add {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : RegMm}
    {base : Reg64} {d1 d2 : Int64} {val : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.pand (.avx (.xmm dst)) (.mem ⟨some (.reg base), none, .add (.int64 d1) (.int64 d2)⟩)))))
    {s : MachineData} {post : @Post MachineState}
    (halign : (s.regs.get64 base + (d1 + d2).toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 base + (d1 + d2).toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.setLegacy (.xmm dst) (s.zmms.get (.xmm dst) &&& val) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp]
  rw [Effects.All, reg_addr_add_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact loadAvx128_word (fun _ => halign) hmem hk

theorem step_pand_r_rip_off {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : RegMm}
    {lbl : Label} {laddr off : Int64} {val : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.pand (.avx (.xmm dst))
        (.mem ⟨some .rip, none, .sub (.add (.label lbl) (.int64 off)) .after_current_instruction⟩)))))
    (hlbl : L.label? lbl = some laddr)
    (halign : (laddr.toBitVec + off.toBitVec).toNat % 16 = 0)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word128At (laddr.toBitVec + off.toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.setLegacy (.xmm dst) (s.zmms.get (.xmm dst) &&& val) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp]
  rw [Effects.All, rip_addr_interp hlbl]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact loadAvx128_word (fun _ => halign) hmem hk

theorem step_pandn_rr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.pandn (.avx (.xmm dst)) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.setLegacy (.xmm dst)
          (~~~(s.zmms.get (.xmm dst)) &&& s.zmms.get (.xmm src))) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, Effects.All] using hk

theorem step_pandn_rm_add {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : RegMm}
    {base : Reg64} {d1 d2 : Int64} {val : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.pandn (.avx (.xmm dst)) (.mem ⟨some (.reg base), none, .add (.int64 d1) (.int64 d2)⟩)))))
    {s : MachineData} {post : @Post MachineState}
    (halign : (s.regs.get64 base + (d1 + d2).toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 base + (d1 + d2).toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.setLegacy (.xmm dst) (~~~(s.zmms.get (.xmm dst)) &&& val) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp]
  rw [Effects.All, reg_addr_add_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact loadAvx128_word (fun _ => halign) hmem hk

theorem step_por_rr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.por (.avx (.xmm dst)) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.setLegacy (.xmm dst)
          (s.zmms.get (.xmm dst) ||| s.zmms.get (.xmm src))) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, Effects.All] using hk

theorem step_vzeroupper {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128 .vzeroupper)))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.zeroUpper }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, Effects.All] using hk

theorem step_vmovdqa_r_rip {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : RegMm}
    {lbl : Label} {laddr : Int64} {val : BitVec 256} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256
      (.vmovdqa (.avx (.ymm dst))
        (.mem ⟨some .rip, none, .sub (.label lbl) .after_current_instruction⟩)))))
    (hlbl : L.label? lbl = some laddr)
    (halign : laddr.toBitVec.toNat % 32 = 0)
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word256At laddr.toBitVec val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.set (.ymm dst) val }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp]
  rw [Effects.All, rip_addr_base_interp hlbl]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact loadAvx256_word (fun _ => halign) hmem hk

theorem step_vmovdqa_rm {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : RegMm}
    {base : Reg64} {off : Int64} {val : BitVec 256} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256
      (.vmovdqa (.avx (.ymm dst)) (.mem ⟨some (.reg base), none, .int64 off⟩)))))
    {s : MachineData} {post : @Post MachineState}
    (halign : (s.regs.get64 base + off.toBitVec).toNat % 32 = 0)
    (hmem : s.dmem =⋆ Word256At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.set (.ymm dst) val }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact loadAvx256_word (fun _ => halign) hmem hk

theorem step_vmovdqu_mr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Reg64}
    {off : Int64} {src : RegMm} {old : BitVec 256} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256
      (.vmovdqu (.mem ⟨some (.reg base), none, .int64 off⟩) (.avx (.ymm src))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word256At (s.regs.get64 base + off.toBitVec) old ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word256At (s.regs.get64 base + off.toBitVec) (s.zmms.get (.ymm src)) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact storeAvx256_word (fun h => by contradiction) hmem (hk _ (storeInt256_word hmem))

theorem step_vmovdqu_xmm_mr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Reg64}
    {off : Int64} {src : RegMm} {old : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.vmovdqu (.mem ⟨some (.reg base), none, .int64 off⟩) (.avx (.xmm src))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 base + off.toBitVec) old ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word128At (s.regs.get64 base + off.toBitVec) (s.zmms.get (.xmm src)) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact storeAvx128_word (fun h => by contradiction) hmem (hk _ (storeInt128_word hmem))

theorem step_vmovd_r32_xmm {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst : RegMm}
    {src : Reg64}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.vmovIn .W32 (.xmm dst) (.reg (.low src .W32))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.set (.xmm dst)
          (((s.regs.get64 src).take 32).zeroExtend 128)) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, RegOrMem.interp,
    MachineData.setAvxReg, Reg64s.get, Reg.base, Reg.offset, Width.bits, Effects.All]
  have hd0 : ((s.regs.get64 src).drop 0).take 32 = (s.regs.get64 src).take 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.take, BitVec.drop, hi]
  rw [hd0]; exact hk

theorem step_vpxor_rrr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst s1 s2 : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256
      (.vpxor (.avx (.ymm dst)) (.avx (.ymm s1)) (.avx (.ymm s2))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.set (.ymm dst)
          (s.zmms.get (.ymm s1) ^^^ s.zmms.get (.ymm s2))) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, MachineData.setAvxReg, Effects.All] using hk

theorem step_vpxor_self {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {r : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256
      (.vpxor (.avx (.ymm r)) (.avx (.ymm r)) (.avx (.ymm r))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.set (.ymm r) 0#256 }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_vpxor_rrr hd (by simpa only [BitVec.xor_self] using hk)

theorem step_vpxor_xmm_rrr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst s1 s2 : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.vpxor (.avx (.xmm dst)) (.avx (.xmm s1)) (.avx (.xmm s2))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.set (.xmm dst)
          (s.zmms.get (.xmm s1) ^^^ s.zmms.get (.xmm s2))) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, MachineData.setAvxReg, Effects.All] using hk

theorem step_vpermd_rrr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst s1 s2 : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256
      (.vpermd (.avx (.ymm dst)) (.avx (.ymm s1)) (.avx (.ymm s2))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.set (.ymm dst)
          (BitVec.ofLanes 256 32 fun i =>
            (s.zmms.get (.ymm s2)).lane 32 (((s.zmms.get (.ymm s1)).lane 32 i).toNat % 8))) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, MachineData.setAvxReg, AvxWidth.bits, Effects.All] using hk

theorem step_vpcmpeqd_rrr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst s1 s2 : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256
      (.vpcmpeqd (.avx (.ymm dst)) (.avx (.ymm s1)) (.avx (.ymm s2))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.set (.ymm dst)
          (BitVec.packedBinOp 32 (fun x y => if x == y then 0xffffffff#32 else 0#32)
            (s.zmms.get (.ymm s1)) (s.zmms.get (.ymm s2)))) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, MachineData.setAvxReg, Effects.All] using hk

theorem step_vpaddd_rrr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst s1 s2 : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256
      (.vpaddd (.avx (.ymm dst)) (.avx (.ymm s1)) (.avx (.ymm s2))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.set (.ymm dst)
          (BitVec.packedBinOp 32 (· + ·) (s.zmms.get (.ymm s1)) (s.zmms.get (.ymm s2)))) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, MachineData.setAvxReg, Effects.All] using hk

theorem step_vpand_rrr {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst s1 s2 : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256
      (.vpand (.avx (.ymm dst)) (.avx (.ymm s1)) (.avx (.ymm s2))))))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := (s.zmms.set (.ymm dst)
          (s.zmms.get (.ymm s1) &&& s.zmms.get (.ymm s2))) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simpa only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, MachineData.setAvxReg, Effects.All] using hk

theorem step_vpand_rrm {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst s1 : RegMm}
    {base : Reg64} {off : Int64} {val : BitVec 256} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256
      (.vpand (.avx (.ymm dst)) (.avx (.ymm s1)) (.mem ⟨some (.reg base), none, .int64 off⟩)))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word256At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.set (.ymm dst) (s.zmms.get (.ymm s1) &&& val) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact loadAvx256_word (fun h => by contradiction) hmem hk

theorem step_vpand_xmm_rrm {L : Kraken.Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {dst s1 : RegMm}
    {base : Reg64} {off : Int64} {val : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128
      (.vpand (.avx (.xmm dst)) (.avx (.xmm s1)) (.mem ⟨some (.reg base), none, .int64 off⟩)))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 base + off.toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with zmms := s.zmms.set (.xmm dst) (s.zmms.get (.xmm s1) &&& val) },
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp]
  rw [Effects.All, reg_addr_interp]
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  exact loadAvx128_word (fun h => by contradiction) hmem hk

end P384.AvxRules
