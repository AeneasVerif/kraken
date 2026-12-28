/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrRunBc
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrSafeGcd

/-!
# 1-Core P-256 ECDH: Driver Stack Frame, `.rodata` Unpack & `EcdhRun` Call Combinators

Provides:
1. Stack layout predicates at `ecdhSp0 = 0x0d40#32` (`ecdhHdrAt`, `tbl4At`), unpacking the initial
   180-word stack `[0x0d30, 0x1000)` and `.rodata` (`0x0bf0..0x0d10`) from `ecdhInitKrakenState`.
2. Reusable `EcdhRun` combinators for `jal` calls to `to_mont`, `fe_mul`, `run_bc`, `run_dbl_2y`,
   and BIO FIFO pop/push steps used in `DriverPrecomp` (`0x0000..0x010a`) and `DriverMainLoop`
   (`0x010a..0x0264`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Fixed Stack Frame (`ecdhSp0 = 0x0d40#32`) & `.rodata` Unpacking -/

/-- Fixed stack pointer established by `_start` (`lui sp, 1; addi sp, sp, -0x2c0`). -/
def ecdhSp0 : BitVec 32 := 0x0d40#32

/-- 8-word header block at `sp + 0x00 .. sp + 0x1c`. -/
noncomputable def ecdhHdrAt (w0 w4 savedT6 wC w10 w14 w18 w1C : BitVec 32) : Mem 32 → Prop :=
  Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
  Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
  Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
  Eq ((UInt32.ofBitVec wC).At (ecdhSp0 + 12#32)) ⋆
  Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
  Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
  Eq ((UInt32.ofBitVec w18).At (ecdhSp0 + 24#32)) ⋆
  Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32))

/-- 4-entry precomputation table `T[0..3]` (`(x, 2y)` for `1P, 2P, 3P, 4P`) at
`sp + 0x140 .. sp + 0x23f`. -/
noncomputable def tbl4At (T : Fin 4 → Fe8 × Fe8) : Mem 32 → Prop :=
  fe8At (ecdhSp0 + 0x140#32) (T 0).1 ⋆ fe8At (ecdhSp0 + 0x160#32) (T 0).2 ⋆
  fe8At (ecdhSp0 + 0x180#32) (T 1).1 ⋆ fe8At (ecdhSp0 + 0x1a0#32) (T 1).2 ⋆
  fe8At (ecdhSp0 + 0x1c0#32) (T 2).1 ⋆ fe8At (ecdhSp0 + 0x1e0#32) (T 2).2 ⋆
  fe8At (ecdhSp0 + 0x200#32) (T 3).1 ⋆ fe8At (ecdhSp0 + 0x220#32) (T 3).2

theorem ecdhSp0_aligned : isAligned .W32 ecdhSp0 = true := by decide

theorem ecdhSp0_rng :
    0x0d30 ≤ (ecdhSp0 - 16#32).toNat ∧ ecdhSp0.toNat + 0x140 ≤ 0x1000 ∧
      0x0d30 ≤ ecdhSp0.toNat := by decide

theorem ecdhSp0_sub16_rng :
    0x0d30 ≤ (ecdhSp0 - 16#32).toNat ∧ (ecdhSp0 - 16#32).toNat + 12 ≤ 0x1000 := by decide

theorem ecdhSp0_off_aligned (k : Nat) (hk : k % 4 = 0) :
    isAligned .W32 (ecdhSp0 + BitVec.ofNat 32 k) = true :=
  isAligned32_add_const ecdhSp0_aligned k hk

theorem ecdhRodataAt_constR2_readable {F R : Mem 32 → Prop} {dm : Mem 32}
    (h : dm =⋆ F ⋆ (ecdhRodataAt ⋆ R)) :
    Fe8Readable dm 0x0c10#32 constR2ModPFe8 := by
  unfold ecdhRodataAt at h
  exact fe8Readable_of_sep
    (R := F ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ fe8At 0x0c30#32 constE0MontFe8 ⋆
      fe8At 0x0c50#32 constE0FinFe8 ⋆ hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
      hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
      hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
      hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆
      hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R)
    (by ecancel)

private theorem sep_of_ac {P Q : Mem 32 → Prop} {m : Mem 32} (h : P = Q) (hp : P m) : Q m :=
  h ▸ hp

private theorem bytesAt_nil_eq_empty (a : BitVec 32) : ([] : List UInt8).At a = (∅ : Mem 32) := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [Std.ExtHashMap.getElem?_empty, Std.ExtHashMap.getElem?_eq_none (by simp [_root_.mem_At_iff])]

private theorem sep_eq_empty_bytes (bs : List UInt8) (a : BitVec 32) (hfit : bs.length ≤ 2 ^ 32) :
    (Eq (bs.At a) ⋆ Eq ∅) = Eq (bs.At a) := by
  have hsep := Mem.At_append_sep bs [] a (by simp; omega)
  rw [List.append_nil, bytesAt_nil_eq_empty] at hsep
  exact hsep.symm

private theorem sep_eq_empty_u32 (a w : BitVec 32) :
    (Eq ((UInt32.ofBitVec w).At a) ⋆ Eq ∅) = Eq ((UInt32.ofBitVec w).At a) := by
  rw [UInt32.At]
  exact sep_eq_empty_bytes _ a (by simp [UInt32.toBytes, Int.toBytes])

private theorem sep_eq_empty_hws (a : BitVec 32) (ys : List (BitVec 16)) :
    (hwsAt a ys ⋆ Eq ∅) = hwsAt a ys := by
  induction ys generalizing a with
  | nil =>
    change (Eq ∅ ⋆ Eq ∅) = Eq ∅
    have h := sep_eq_empty_bytes [] 0#32 (by decide)
    rwa [bytesAt_nil_eq_empty] at h
  | cons h rest ih =>
    dsimp only [hwsAt]
    rw [Std.ExtHashMap.sep_assoc, ih]

private theorem bv16_append_toNat (hi lo : BitVec 16) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ 16 + lo.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  have hloLt := lo.isLt
  rw [Nat.add_comm]; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi16 : i < 16
  · have hhi0 : (hi.toNat * 2 ^ 16).testBit i = false := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
        show decide (16 ≤ i) = false from decide_eq_false (by omega), Bool.false_and]
    rw [Nat.testBit_or, hhi0, Bool.false_or]
    have hadd : (lo.toNat + hi.toNat * 2 ^ 16).testBit i = lo.toNat.testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have h16 : 2 ^ 16 = 2 ^ i * (2 * 2 ^ (15 - i)) := by
        rw [show 2 = 2 ^ 1 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hq : (lo.toNat + hi.toNat * 2 ^ 16) / 2 ^ i =
          lo.toNat / 2 ^ i + 2 * (hi.toNat * 2 ^ (15 - i)) := by
        rw [h16, show lo.toNat + hi.toNat * (2 ^ i * (2 * 2 ^ (15 - i))) =
          2 ^ i * (2 * (hi.toNat * 2 ^ (15 - i))) + lo.toNat by grind,
          Nat.mul_add_div (Nat.two_pow_pos i)]; omega
      rw [hq, Nat.add_mul_mod_self_left]
    exact hadd.symm
  · have hlo0 : lo.toNat.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hge : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hloLt hge)]; decide
    rw [Nat.testBit_or, hlo0, Bool.or_false]
    have hadd : (lo.toNat + hi.toNat * 2 ^ 16).testBit i = (hi.toNat * 2 ^ 16).testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ i = 2 ^ 16 * 2 ^ (i - 16) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 16), Nat.div_eq_of_lt hloLt,
        Nat.zero_add, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 16)]
    exact hadd.symm

private theorem u32_at_eq_two_u16 (a : BitVec 32) (lo hi : BitVec 16) :
    Eq ((UInt32.ofBitVec (hi ++ lo)).At a) =
    (Eq ((UInt16.ofBitVec lo).At a) ⋆ Eq ((UInt16.ofBitVec hi).At (a + 2#32))) := by
  have hcat := bv16_append_toNat hi lo
  have htake : ∀ x y : Int, x % 256 = y % 256 → (x.take 8).toNat = (y.take 8).toNat := by
    intro x y h
    have hx : x.take 8 = x % 256 := rfl
    have hy : y.take 8 = y % 256 := rfl
    rw [hx, hy, h]
  have hbytes : (UInt32.ofBitVec (hi ++ lo)).toBytes =
      (UInt16.ofBitVec lo).toBytes ++ (UInt16.ofBitVec hi).toBytes := by
    simp only [UInt32.toBytes, UInt16.toBytes, Int.toBytes, List.cons_append, List.nil_append]
    have hloLt := lo.isLt; have hhiLt := hi.isLt
    have hloI : (lo.toInt) % 256 = (lo.toNat : Int) % 256 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hhiI : (hi.toInt) % 256 = (hi.toNat : Int) % 256 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hloDiv : (lo.toInt / 256) % 256 = ((lo.toNat / 256 : Nat) : Int) % 256 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hhiDiv : (hi.toInt / 256) % 256 = ((hi.toNat / 256 : Nat) : Int) % 256 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have h0 : ((hi ++ lo).toInt) % 256 = (lo.toNat : Int) % 256 := by
      rw [BitVec.toInt_eq_toNat_cond, hcat]; split <;> omega
    have h1 : ((hi ++ lo).toInt / 256) % 256 = ((lo.toNat / 256 : Nat) : Int) % 256 := by
      rw [BitVec.toInt_eq_toNat_cond, hcat]; split <;> omega
    have h2 : ((hi ++ lo).toInt / 256 / 256) % 256 = (hi.toNat : Int) % 256 := by
      rw [BitVec.toInt_eq_toNat_cond, hcat]; split <;> omega
    have h3 : ((hi ++ lo).toInt / 256 / 256 / 256) % 256 = ((hi.toNat / 256 : Nat) : Int) % 256 :=
      by
      rw [BitVec.toInt_eq_toNat_cond, hcat]; split <;> omega
    congr 1
    · congr 1; exact htake _ _ (h0.trans hloI.symm)
    · congr 1
      · congr 1; exact htake _ _ (h1.trans hloDiv.symm)
      · congr 1
        · congr 1; exact htake _ _ (h2.trans hhiI.symm)
        · congr 1; congr 1; exact htake _ _ (h3.trans hhiDiv.symm)
  rw [UInt32.At, hbytes]
  have hsep := Mem.At_append_sep (UInt16.ofBitVec lo).toBytes (UInt16.ofBitVec hi).toBytes a
    (by simp [UInt16.toBytes, Int.toBytes])
  simpa [UInt16.At, UInt16.toBytes, Int.toBytes] using hsep

private theorem wordsAt_packHalfwords (a : BitVec 32) (hws : List (BitVec 16))
    (heven : hws.length % 2 = 0) :
    wordsAt a (packHalfwordsToWords32 hws) = hwsAt a hws := by
  match hws with
  | [] => rfl
  | [_] => simp at heven
  | h0 :: h1 :: rest =>
    have hev' : rest.length % 2 = 0 := by simp at heven; omega
    dsimp only [packHalfwordsToWords32, wordsAt, hwsAt]
    rw [wordsAt_packHalfwords (a + 4#32) rest hev', u32_at_eq_two_u16 a h0 h1,
      BitVec.add_assoc, show (2#32 + 2#32 : BitVec 32) = 4#32 by decide,
      Std.ExtHashMap.sep_assoc]

private theorem hwsAt_append (a : BitVec 32) (xs ys : List (BitVec 16)) :
    hwsAt a (xs ++ ys) = (hwsAt a xs ⋆ hwsAt (a + BitVec.ofNat 32 (2 * xs.length)) ys) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero]
    change hwsAt a ys = (Eq ∅ ⋆ hwsAt a ys)
    rw [Std.ExtHashMap.sep_comm, sep_eq_empty_hws]
  | cons h rest ih =>
    dsimp only [List.cons_append, List.length_cons, hwsAt]
    rw [ih (a + 2#32), Std.ExtHashMap.sep_assoc]
    congr 2
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Exact equality between the linked 72-word `.rodata` image at `0x0bf0` and `ecdhRodataAt`. -/
theorem ecdhRodataWords_eq_rodataAt :
    wordsAt 0x0bf0#32 p256_ecdh_1core.rodataWords = ecdhRodataAt := by
  have hlenRo : ecdhRodataHws.length % 2 = 0 := by
    unfold ecdhRodataHws
    simp only [List.length_append, List.flatMap_append,
      show ((fe8WordsList constRModPFe8).flatMap fun w =>
        [w.extractLsb' 0 16, w.extractLsb' 16 16]).length = 16 by
        simp [fe8WordsList],
      show ((fe8WordsList constR2ModPFe8).flatMap fun w =>
        [w.extractLsb' 0 16, w.extractLsb' 16 16]).length = 16 by
        simp [fe8WordsList],
      show ((fe8WordsList constE0MontFe8).flatMap fun w =>
        [w.extractLsb' 0 16, w.extractLsb' 16 16]).length = 16 by
        simp [fe8WordsList],
      show ((fe8WordsList constE0FinFe8).flatMap fun w =>
        [w.extractLsb' 0 16, w.extractLsb' 16 16]).length = 16 by
        simp [fe8WordsList],
      show (encodeBc9Prog bcDblu2yProg).length = 16 by decide,
      show (encodeBc9Prog bcZaddu2yProg).length = 18 by decide,
      show (encodeBc9Prog bcBwdPtProg).length = 6 by decide,
      show (encodeBc9Prog bcDbl2yProg).length = 18 by decide,
      show (encodeBc9Prog bcMadd2yProg).length = 21 by decide,
      List.length_singleton]
  rw [ecdhRodata_cert, wordsAt_packHalfwords 0x0bf0#32 ecdhRodataHws hlenRo]
  unfold ecdhRodataHws ecdhRodataAt
  repeat rw [hwsAt_append]
  have hfe : ∀ (a : BitVec 32) (x : Fe8),
      hwsAt a ((fe8WordsList x).flatMap fun w => [w.extractLsb' 0 16, w.extractLsb' 16 16]) =
        fe8At a x := by
    intro a x
    rw [← wordsAt_packHalfwords a _
      (by rcases x with ⟨_, _, _, _, _, _, _, _⟩; simp [fe8WordsList])]
    have hpk : packHalfwordsToWords32 ((fe8WordsList x).flatMap fun w =>
        [w.extractLsb' 0 16, w.extractLsb' 16 16]) = x.toList := by
      rcases x with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
      have h1 : ∀ w : BitVec 32, w.extractLsb' 16 16 ++ w.extractLsb' 0 16 = w := fun w => by
        apply BitVec.eq_of_toNat_eq
        rw [bv16_append_toNat, BitVec.extractLsb', BitVec.extractLsb']
        simp only [Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
        have hw := w.isLt; omega
      simp only [fe8WordsList, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, packHalfwordsToWords32, Fe8.toList, h1]
    rw [hpk, fe8At_eq_wordsAt]
  simp only [List.flatMap_append]
  repeat rw [hwsAt_append]
  simp only [List.length_append, hfe]
  simp only [show ((fe8WordsList constRModPFe8).flatMap fun w =>
    [w.extractLsb' 0 16, w.extractLsb' 16 16]).length = 16 from rfl,
    show ((fe8WordsList constR2ModPFe8).flatMap fun w =>
      [w.extractLsb' 0 16, w.extractLsb' 16 16]).length = 16 from rfl,
    show ((fe8WordsList constE0MontFe8).flatMap fun w =>
      [w.extractLsb' 0 16, w.extractLsb' 16 16]).length = 16 from rfl,
    show ((fe8WordsList constE0FinFe8).flatMap fun w =>
      [w.extractLsb' 0 16, w.extractLsb' 16 16]).length = 16 from rfl,
    show (encodeBc9Prog bcDblu2yProg).length = 16 by decide,
    show (encodeBc9Prog bcZaddu2yProg).length = 18 by decide,
    show (encodeBc9Prog bcBwdPtProg).length = 6 by decide,
    show (encodeBc9Prog bcDbl2yProg).length = 18 by decide,
    show (encodeBc9Prog bcMadd2yProg).length = 21 by decide,
    show (0x0bf0#32 + BitVec.ofNat 32 (2 * 16) : BitVec 32) = 0x0c10#32 by decide,
    show (0x0bf0#32 + BitVec.ofNat 32 (2 * (16 + 16)) : BitVec 32) = 0x0c30#32 by decide,
    show (0x0bf0#32 + BitVec.ofNat 32 (2 * (16 + 16 + 16)) : BitVec 32) = 0x0c50#32 by decide,
    show (0x0bf0#32 + BitVec.ofNat 32 (2 * (16 + 16 + 16 + 16)) : BitVec 32) = 0x0c70#32 by decide,
    show (0x0bf0#32 + BitVec.ofNat 32 (2 * (16 + 16 + 16 + 16 + 16)) : BitVec 32) =
      0x0c90#32 by decide,
    show (0x0bf0#32 + BitVec.ofNat 32 (2 * (16 + 16 + 16 + 16 + 16 + 18)) : BitVec 32) =
      0x0cb4#32 by decide,
    show (0x0bf0#32 + BitVec.ofNat 32 (2 * (16 + 16 + 16 + 16 + 16 + 18 + 6)) : BitVec 32) =
      0x0cc0#32 by decide,
    show (0x0bf0#32 + BitVec.ofNat 32 (2 * (16 + 16 + 16 + 16 + 16 + 18 + 6 + 18)) : BitVec 32) =
      0x0ce4#32 by decide,
    show (0x0bf0#32 + BitVec.ofNat 32 (2 * (16 + 16 + 16 + 16 + 16 + 18 + 6 + 18 +
      21)) : BitVec 32) = 0x0d0e#32 by decide,
    Std.ExtHashMap.sep_assoc]

/-- Unpack any 180-word initial stack `[0x0d30, 0x1000)` into the `_start` stack frame. -/
theorem ecdhStack180_unpack {stack180 : List (BitVec 32)} (hlen : stack180.length = 180) :
    ∃ (r0 r1 r2 pad3 w0 w4 w8 wC w10 w14 w18 w1C : BitVec 32)
      (S : Fin 9 → Fe8) (T : Fin 4 → Fe8 × Fe8) (b0 b1 b2 kFe : Fe8),
      wordsAt 0x0d30#32 stack180 =
        (feMulFrameAt ecdhSp0 r0 r1 r2 ⋆ Eq ((UInt32.ofBitVec pad3).At (ecdhSp0 - 4#32)) ⋆
         ecdhHdrAt w0 w4 w8 wC w10 w14 w18 w1C ⋆ slots9At ecdhSp0 S ⋆ tbl4At T ⋆
         fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
         fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe) := by
  have hslice : ∀ (a : BitVec 32) (ws : List (BitVec 32)) (n : Nat), n ≤ ws.length →
      4 * ws.length ≤ 2 ^ 32 →
      wordsAt a ws = (wordsAt a (ws.take n) ⋆ wordsAt (a + BitVec.ofNat 32 (4 * n)) (ws.drop n)) :=
        by
    intro a ws n hn hfit
    have h1 := List.take_append_drop n ws
    conv => lhs; rw [← h1]
    rw [wordsAt_append _ _ _ (by simp only [List.length_take, List.length_drop]; omega),
      List.length_take_of_le hn]
  have hfe : ∀ (a : BitVec 32) (ws : List (BitVec 32)), ws.length = 8 →
      ∃ x : Fe8, wordsAt a ws = fe8At a x := fun a ws h8 => by
    obtain ⟨x, hx⟩ := fe8_ofList_toList ws h8
    exact ⟨x, by rw [← hx, ← fe8At_eq_wordsAt]⟩
  have h4w : ∀ (a : BitVec 32) (ws : List (BitVec 32)), ws.length = 4 →
      ∃ x0 x1 x2 x3 : BitVec 32, wordsAt a ws =
        (Eq ((UInt32.ofBitVec x0).At a) ⋆ Eq ((UInt32.ofBitVec x1).At (a + 4#32)) ⋆
         Eq ((UInt32.ofBitVec x2).At (a + 8#32)) ⋆ Eq ((UInt32.ofBitVec x3).At (a + 12#32))) := by
    intro a ws h4
    rcases ws with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> try (simp at h4)
    refine ⟨x0, x1, x2, x3, ?_⟩
    dsimp only [wordsAt]
    rw [sep_eq_empty_u32]
    simp only [BitVec.add_assoc, show (4#32 + 4#32 : BitVec 32) = 8#32 by decide,
      show (8#32 + 4#32 : BitVec 32) = 12#32 by decide, Std.ExtHashMap.sep_assoc]
  have h8w : ∀ (a : BitVec 32) (ws : List (BitVec 32)), ws.length = 8 →
      ∃ x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32, wordsAt a ws =
        (Eq ((UInt32.ofBitVec x0).At a) ⋆ Eq ((UInt32.ofBitVec x1).At (a + 4#32)) ⋆
         Eq ((UInt32.ofBitVec x2).At (a + 8#32)) ⋆ Eq ((UInt32.ofBitVec x3).At (a + 12#32)) ⋆
         Eq ((UInt32.ofBitVec x4).At (a + 16#32)) ⋆ Eq ((UInt32.ofBitVec x5).At (a + 20#32)) ⋆
         Eq ((UInt32.ofBitVec x6).At (a + 24#32)) ⋆ Eq ((UInt32.ofBitVec x7).At (a + 28#32))) := by
    intro a ws h8
    rcases ws with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at h8)
    refine ⟨x0, x1, x2, x3, x4, x5, x6, x7, ?_⟩
    dsimp only [wordsAt]
    rw [sep_eq_empty_u32]
    simp only [BitVec.add_assoc, show (4#32 + 4#32 : BitVec 32) = 8#32 by decide,
      show (8#32 + 4#32 : BitVec 32) = 12#32 by decide,
      show (12#32 + 4#32 : BitVec 32) = 16#32 by decide,
      show (16#32 + 4#32 : BitVec 32) = 20#32 by decide,
      show (20#32 + 4#32 : BitVec 32) = 24#32 by decide,
      show (24#32 + 4#32 : BitVec 32) = 28#32 by decide, Std.ExtHashMap.sep_assoc]
  -- Direct 23-chunk decomposition (4 + 8 + 9*8 + 8*8 + 4*8 = 180 words)
  obtain ⟨r0, r1, r2, pad3, hf4⟩ := h4w 0x0d30#32 (stack180.take 4) (by simp [hlen])
  obtain ⟨w0, w4, w8, wC, w10, w14, w18, w1C, hf8⟩ :=
    h8w ecdhSp0 ((stack180.drop 4).take 8) (by simp [hlen])
  obtain ⟨s0, hs0⟩ := hfe (slotPtr ecdhSp0 0) ((stack180.drop 12).take 8) (by simp [hlen])
  obtain ⟨s1, hs1⟩ := hfe (slotPtr ecdhSp0 1) ((stack180.drop 20).take 8) (by simp [hlen])
  obtain ⟨s2, hs2⟩ := hfe (slotPtr ecdhSp0 2) ((stack180.drop 28).take 8) (by simp [hlen])
  obtain ⟨s3, hs3⟩ := hfe (slotPtr ecdhSp0 3) ((stack180.drop 36).take 8) (by simp [hlen])
  obtain ⟨s4, hs4⟩ := hfe (slotPtr ecdhSp0 4) ((stack180.drop 44).take 8) (by simp [hlen])
  obtain ⟨s5, hs5⟩ := hfe (slotPtr ecdhSp0 5) ((stack180.drop 52).take 8) (by simp [hlen])
  obtain ⟨s6, hs6⟩ := hfe (slotPtr ecdhSp0 6) ((stack180.drop 60).take 8) (by simp [hlen])
  obtain ⟨s7, hs7⟩ := hfe (slotPtr ecdhSp0 7) ((stack180.drop 68).take 8) (by simp [hlen])
  obtain ⟨s8, hs8⟩ := hfe (slotPtr ecdhSp0 8) ((stack180.drop 76).take 8) (by simp [hlen])
  obtain ⟨t0x, ht0x⟩ := hfe (ecdhSp0 + 0x140#32) ((stack180.drop 84).take 8) (by simp [hlen])
  obtain ⟨t0y, ht0y⟩ := hfe (ecdhSp0 + 0x160#32) ((stack180.drop 92).take 8) (by simp [hlen])
  obtain ⟨t1x, ht1x⟩ := hfe (ecdhSp0 + 0x180#32) ((stack180.drop 100).take 8) (by simp [hlen])
  obtain ⟨t1y, ht1y⟩ := hfe (ecdhSp0 + 0x1a0#32) ((stack180.drop 108).take 8) (by simp [hlen])
  obtain ⟨t2x, ht2x⟩ := hfe (ecdhSp0 + 0x1c0#32) ((stack180.drop 116).take 8) (by simp [hlen])
  obtain ⟨t2y, ht2y⟩ := hfe (ecdhSp0 + 0x1e0#32) ((stack180.drop 124).take 8) (by simp [hlen])
  obtain ⟨t3x, ht3x⟩ := hfe (ecdhSp0 + 0x200#32) ((stack180.drop 132).take 8) (by simp [hlen])
  obtain ⟨t3y, ht3y⟩ := hfe (ecdhSp0 + 0x220#32) ((stack180.drop 140).take 8) (by simp [hlen])
  obtain ⟨b0, hb0⟩ := hfe (ecdhSp0 + 0x240#32) ((stack180.drop 148).take 8) (by simp [hlen])
  obtain ⟨b1, hb1⟩ := hfe (ecdhSp0 + 0x260#32) ((stack180.drop 156).take 8) (by simp [hlen])
  obtain ⟨b2, hb2⟩ := hfe (ecdhSp0 + 0x280#32) ((stack180.drop 164).take 8) (by simp [hlen])
  obtain ⟨kFe, hkFe⟩ := hfe (ecdhSp0 + 0x2a0#32) (stack180.drop 172) (by simp [hlen])
  let S : Fin 9 → Fe8 := fun i =>
    match i.val with
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4
    | 5 => s5 | 6 => s6 | 7 => s7 | _ => s8
  let T : Fin 4 → Fe8 × Fe8 := fun i =>
    match i.val with
    | 0 => (t0x, t0y) | 1 => (t1x, t1y) | 2 => (t2x, t2y) | _ => (t3x, t3y)
  refine ⟨r0, r1, r2, pad3, w0, w4, w8, wC, w10, w14, w18, w1C, S, T, b0, b1, b2, kFe, ?_⟩
  rw [hslice 0x0d30#32 stack180 4 (by omega) (by omega),
    show (0x0d30#32 + BitVec.ofNat 32 (4 * 4) : BitVec 32) = ecdhSp0 by decide, hf4]
  rw [hslice ecdhSp0 (stack180.drop 4) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 4 + 8 = 12 from rfl,
    show (ecdhSp0 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = slotPtr ecdhSp0 0 by decide, hf8]
  rw [hslice (slotPtr ecdhSp0 0) (stack180.drop 12) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 12 + 8 = 20 from rfl,
    show (slotPtr ecdhSp0 0 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = slotPtr ecdhSp0 1 by decide,
      hs0]
  rw [hslice (slotPtr ecdhSp0 1) (stack180.drop 20) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 20 + 8 = 28 from rfl,
    show (slotPtr ecdhSp0 1 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = slotPtr ecdhSp0 2 by decide,
      hs1]
  rw [hslice (slotPtr ecdhSp0 2) (stack180.drop 28) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 28 + 8 = 36 from rfl,
    show (slotPtr ecdhSp0 2 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = slotPtr ecdhSp0 3 by decide,
      hs2]
  rw [hslice (slotPtr ecdhSp0 3) (stack180.drop 36) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 36 + 8 = 44 from rfl,
    show (slotPtr ecdhSp0 3 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = slotPtr ecdhSp0 4 by decide,
      hs3]
  rw [hslice (slotPtr ecdhSp0 4) (stack180.drop 44) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 44 + 8 = 52 from rfl,
    show (slotPtr ecdhSp0 4 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = slotPtr ecdhSp0 5 by decide,
      hs4]
  rw [hslice (slotPtr ecdhSp0 5) (stack180.drop 52) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 52 + 8 = 60 from rfl,
    show (slotPtr ecdhSp0 5 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = slotPtr ecdhSp0 6 by decide,
      hs5]
  rw [hslice (slotPtr ecdhSp0 6) (stack180.drop 60) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 60 + 8 = 68 from rfl,
    show (slotPtr ecdhSp0 6 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = slotPtr ecdhSp0 7 by decide,
      hs6]
  rw [hslice (slotPtr ecdhSp0 7) (stack180.drop 68) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 68 + 8 = 76 from rfl,
    show (slotPtr ecdhSp0 7 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = slotPtr ecdhSp0 8 by decide,
      hs7]
  rw [hslice (slotPtr ecdhSp0 8) (stack180.drop 76) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 76 + 8 = 84 from rfl,
    show (slotPtr ecdhSp0 8 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x140#32 by decide,
      hs8]
  rw [hslice (ecdhSp0 + 0x140#32) (stack180.drop 84) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 84 + 8 = 92 from rfl,
    show (ecdhSp0 + 0x140#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x160#32 by decide,
      ht0x]
  rw [hslice (ecdhSp0 + 0x160#32) (stack180.drop 92) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 92 + 8 = 100 from rfl,
    show (ecdhSp0 + 0x160#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x180#32 by decide,
      ht0y]
  rw [hslice (ecdhSp0 + 0x180#32) (stack180.drop 100) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 100 + 8 = 108 from rfl,
    show (ecdhSp0 + 0x180#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x1a0#32 by decide,
      ht1x]
  rw [hslice (ecdhSp0 + 0x1a0#32) (stack180.drop 108) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 108 + 8 = 116 from rfl,
    show (ecdhSp0 + 0x1a0#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x1c0#32 by decide,
      ht1y]
  rw [hslice (ecdhSp0 + 0x1c0#32) (stack180.drop 116) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 116 + 8 = 124 from rfl,
    show (ecdhSp0 + 0x1c0#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x1e0#32 by decide,
      ht2x]
  rw [hslice (ecdhSp0 + 0x1e0#32) (stack180.drop 124) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 124 + 8 = 132 from rfl,
    show (ecdhSp0 + 0x1e0#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x200#32 by decide,
      ht2y]
  rw [hslice (ecdhSp0 + 0x200#32) (stack180.drop 132) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 132 + 8 = 140 from rfl,
    show (ecdhSp0 + 0x200#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x220#32 by decide,
      ht3x]
  rw [hslice (ecdhSp0 + 0x220#32) (stack180.drop 140) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 140 + 8 = 148 from rfl,
    show (ecdhSp0 + 0x220#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x240#32 by decide,
      ht3y]
  rw [hslice (ecdhSp0 + 0x240#32) (stack180.drop 148) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 148 + 8 = 156 from rfl,
    show (ecdhSp0 + 0x240#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x260#32 by decide,
      hb0]
  rw [hslice (ecdhSp0 + 0x260#32) (stack180.drop 156) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 156 + 8 = 164 from rfl,
    show (ecdhSp0 + 0x260#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x280#32 by decide,
      hb1]
  rw [hslice (ecdhSp0 + 0x280#32) (stack180.drop 164) 8 (by simp [hlen]) (by simp [hlen]),
    List.drop_drop, show 164 + 8 = 172 from rfl,
    show (ecdhSp0 + 0x280#32 + BitVec.ofNat 32 (4 * 8) : BitVec 32) = ecdhSp0 + 0x2a0#32 by decide,
      hb2, hkFe]
  unfold feMulFrameAt ecdhHdrAt slots9At tbl4At
  simp only [S, T,
    show (0x0d30#32 : BitVec 32) = ecdhSp0 - 16#32 by decide,
    show (ecdhSp0 - 16#32 + 4#32 : BitVec 32) = ecdhSp0 - 12#32 by decide,
    show (ecdhSp0 - 16#32 + 8#32 : BitVec 32) = ecdhSp0 - 8#32 by decide,
    show (ecdhSp0 - 16#32 + 12#32 : BitVec 32) = ecdhSp0 - 4#32 by decide]
  ac_rfl

/-! ## 2. `EcdhRun` BIO FIFO & Call Combinators -/

/-- Execute a single pure `jal ra, target` instruction inside `EcdhRun`. -/
theorem ecdhRun_jal_at {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {off sz target : Nat} {delta : Int64}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 off)
    (hoffEv : off % 2 = 0) (hoffLt : off < 3054) (htgtLt : target < 3054)
    (hdec : decodeAt ecdhImg off = some (sz, ⟨.JAL .ra (.int64 delta)⟩))
    (hlo : 0 ≤ (off : Int) + delta.toInt)
    (htgt : ((off : Int) + delta.toInt).toNat = target)
    (hpar : target % 2 = 0)
    (hpure : fastPureEcdhPc (BitVec.ofNat 32 off) = true)
    (htgtV : fastValidEcdhPc (BitVec.ofNat 32 target) = true) :
    EcdhRun c₀ sh₀ ks₀ [BitVec.ofNat 32 off] [mkStepObs (BitVec.ofNat 32 off)] fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 target ∧ ks₁.data.dmem = ks₀.data.dmem ∧
      ks₁.data.regs = ks₀.data.regs.set .ra (BitVec.ofNat 32 (off + sz)) ∧
      sh₁.fifos = sh₀.fifos := by
  have hoffMod : (BitVec.ofNat 32 off).toNat = off := by simp only [BitVec.toNat_ofNat]; omega
  have hpcC := EcdhRun.pc_eq_of_rel (pc := BitVec.ofNat 32 off) hrel₀ (by rw [hpc, hoffMod])
  have hEv : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 target ∧ st.ms.data.dmem = ks₀.data.dmem ∧
        st.ms.data.regs = ks₀.data.regs.set .ra (BitVec.ofNat 32 (off + sz))) ∧
        st.leak = [] ++ [.fetch (BitVec.ofNat 32 off) sz, .jump]) ⟨ks₀, []⟩ := by
    rcases ks₀ with ⟨⟨rf0, dm0, cs0⟩, pc0⟩; dsimp only at hpc; subst hpc
    refine reloc_jal_step (off := off) (sz := sz) (rd := .ra) (delta := delta)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; exact hoffLt) hdec
      hlo (by rw [htgt]; simp; omega) (by rw [htgt]; exact hpar) ?_
    rw [htgt, BitVec.zero_add]
    exact .done _ ⟨⟨rfl, rfl, rfl⟩, by simp only [List.nil_append, BitVec.zero_add]⟩
  have hOk : EcdhPureLeakOk [.fetch (BitVec.ofNat 32 off) sz, .jump] :=
    ecdhPureLeakOk_of_noStore (by
      simp only [fetchPcsOfLeak, List.all_cons, List.all_nil,
        Bool.and_true, hpure]) (fun _ _ h => by simp at h)
  have hRun := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 target ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ks₀.data.regs.set .ra (BitVec.ofNat 32 (off + sz)))
    hrel₀ hdom₀ him₀ (isValidEcdhPc_of_fast (by
      rw [hpcC]; unfold fastPureEcdhPc at hpure; exact (Bool.and_eq_true .. |>.mp hpure).1))
    hEv hOk (fun ks h => isValidEcdhPc_of_fast (by
      have hp : ks.pc.toBitVec.setWidth 32 = BitVec.ofNat 32 target := by
        rw [h.1]; unfold pcAt BitVec.zeroExtend; rw [BitVec.zero_add]
        apply BitVec.eq_of_toNat_eq
        simp only [Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rwa [hp]))
  simpa only [fetchPcsOfLeak, obsTraceOfLeak, mkStepObs] using hRun.conseq
    fun _ _ ⟨⟨hp, hd, hr⟩, hf⟩ => ⟨hp, hd, hr, hf⟩

/-- Execute any `auipc rd, hi; addi rd, rd, lo` 8-byte address materialization inside `EcdhRun`. -/
theorem ecdhRun_auipc_addi_at {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {off : Nat} {rd : Reg} {hi lo : Int64} {addr : BitVec 32}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 off) (hrd0 : rd ≠ .x0)
    (hoffEv : off % 2 = 0) (hoffEnd : off + 8 ≤ 3054)
    (hDec1 : decodeAt ecdhImg off = some (4, ⟨.AUIPC rd (.int64 hi)⟩))
    (hSl2 : (bioSliceHws p256_ecdh_1core (off + 4) (off + 4 + 4)).length * 2 = 4)
    (hDec2 : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core (off + 4) (off + 4 + 4)) 0 1 =
      some [(4, .ADDI rd rd (.int64 lo))])
    (hAddr : (0#32 + BitVec.ofNat 32 off) + (hi.toBitVec.setWidth 32 <<< 12) +
      lo.toBitVec.setWidth 32 = addr)
    (hp1 : fastPureEcdhPc (BitVec.ofNat 32 off) = true)
    (hp2 : fastPureEcdhPc (BitVec.ofNat 32 (off + 4)) = true)
    (hendV : fastValidEcdhPc (BitVec.ofNat 32 (off + 8)) = true) :
    EcdhRun c₀ sh₀ ks₀ [BitVec.ofNat 32 off, BitVec.ofNat 32 (off + 4)]
      [mkStepObs (BitVec.ofNat 32 off), mkStepObs (BitVec.ofNat 32 (off + 4))] fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 (off + 8) ∧ ks₁.data.dmem = ks₀.data.dmem ∧
      ks₁.data.regs = ks₀.data.regs.set rd addr ∧ sh₁.fifos = sh₀.fifos := by
  have hoffMod : (BitVec.ofNat 32 off).toNat = off := by simp only [BitVec.toNat_ofNat]; omega
  have hpcC := EcdhRun.pc_eq_of_rel (pc := BitVec.ofNat 32 off) hrel₀ (by rw [hpc, hoffMod])
  let preL : LeakTrace 32 := [.fetch (BitVec.ofNat 32 off) 4, .fetch (BitVec.ofNat 32 (off + 4)) 4]
  have hrfStep : ∀ (rf : RegFile 32) (v : BitVec 32),
      evalAluOps (rf.set rd v) [(4, .ADDI rd rd (.int64 lo))] =
        rf.set rd (v + lo.toBitVec.setWidth 32) := fun rf v => by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ hrd0, RegFile.set_set_same]
  have hEv : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 (off + 8) ∧ st.ms.data.dmem = ks₀.data.dmem ∧
        st.ms.data.regs = ks₀.data.regs.set rd addr) ∧ st.leak = [] ++ preL) ⟨ks₀, []⟩ := by
    rcases ks₀ with ⟨⟨rf0, dm0, cs0⟩, pc0⟩; dsimp only at hpc; subst hpc
    refine reloc_auipc_step (off := off) (sz := 4) (rd := rd) (imm := hi)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; omega) hDec1 ?_
    refine ecdh_aluBlock_step (off := off + 4) (byteLen := 4) [(4, .ADDI rd rd (.int64 lo))]
      (by omega) (by omega) hSl2 hDec2 ?_
    refine .done _ ⟨⟨by dsimp only [blockByteSize], rfl,
      (hrfStep rf0 _).trans (congrArg (rf0.set rd) hAddr)⟩, ?_⟩
    dsimp only [preL, aluBlockLeak, blockByteSize]
    simp only [List.cons_append, List.nil_append, BitVec.zero_add]
  have hOk : EcdhPureLeakOk preL :=
    ecdhPureLeakOk_of_noStore (by
      simp only [preL, fetchPcsOfLeak, List.all_cons, List.all_nil,
        hp1, hp2, Bool.and_self]) (fun _ _ h => by simp [preL] at h)
  have hRun := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 (off + 8) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ks₀.data.regs.set rd addr)
    hrel₀ hdom₀ him₀ (isValidEcdhPc_of_fast (by
      rw [hpcC]; unfold fastPureEcdhPc at hp1; exact (Bool.and_eq_true .. |>.mp hp1).1))
    hEv hOk (fun ks h => isValidEcdhPc_of_fast (by
      have hp : ks.pc.toBitVec.setWidth 32 = BitVec.ofNat 32 (off + 8) := by
        rw [h.1]; unfold pcAt BitVec.zeroExtend; rw [BitVec.zero_add]
        apply BitVec.eq_of_toNat_eq
        simp only [Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rwa [hp]))
  simpa only [preL, fetchPcsOfLeak, obsTraceOfLeak, mkStepObs] using hRun.conseq
    fun _ _ ⟨⟨hp, hd, hr⟩, hf⟩ => ⟨hp, hd, hr, hf⟩

/-- Lift `ecdh_safegcdInvP_spec` (`0x324`) into `EcdhRun` at `sp = ecdhSp0`. -/
theorem ecdh_safegcdInvP_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {inGPtr e0Ptr oldDsRa old0 old4 old12 old24 : BitVec 32}
    {inG e0 : Fe8} {S : Fin 9 → Fe8} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x324)
    (he0Al : isAligned .W32 e0Ptr = true)
    (hinEq : (inGPtr = ecdhSp0 + 256#32 ∧ inG = S 7) ∨ (inGPtr = ecdhSp0 + 96#32 ∧ inG = S 2))
    (hraValid : isValidEcdhPc ((ks₀.data.regs.get .ra) &&& ~~~1#32) = true)
    (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (ha1 : ks₀.data.regs.get .a1 = inGPtr) (ha2 : ks₀.data.regs.get .a2 = e0Ptr)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec oldDsRa).At (ecdhSp0 - 16#32)) ⋆
      Eq ((UInt32.ofBitVec old0).At ecdhSp0) ⋆
      Eq ((UInt32.ofBitVec old4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec old12).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec old24).At (ecdhSp0 + 24#32)) ⋆
      slots9At ecdhSp0 S ⋆ fe8At e0Ptr e0 ⋆ R) :
    let l := safegcdInvPLeak ecdhSp0 inGPtr e0Ptr (ks₀.data.regs.get .ra)
    EcdhRun c₀ sh₀ ks₀ (fetchPcsOfLeak l) (obsTraceOfLeak l) fun ks₁ sh₁ =>
      ks₁.pc = Int64.ofBitVec (((ks₀.data.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
      ks₁.data.regs.get .sp = ecdhSp0 ∧ ks₁.data.regs.get .ra = ks₀.data.regs.get .ra ∧
      sh₁.fifos = sh₀.fifos ∧
      ∃ (outFe : Fe8) (S' : Fin 9 → Fe8) (w0 w4 w24 dsRa : BitVec 32),
        S' 7 = outFe ∧
        (inG.val % p256 ≠ 0 →
          (outFe.val * (inG.val % p256)) % p256 = (2 ^ 600 * e0.val) % p256) ∧
        (inG.val % p256 = 0 → outFe.val % p256 = 0) ∧
        (ks₁.data.dmem =⋆
          Eq ((UInt32.ofBitVec dsRa).At (ecdhSp0 - 16#32)) ⋆
          Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
          Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec (ks₀.data.regs.get .ra)).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec w24).At (ecdhSp0 + 24#32)) ⋆
          slots9At ecdhSp0 S' ⋆ fe8At e0Ptr e0 ⋆ R) := by
  dsimp only
  generalize hl : safegcdInvPLeak ecdhSp0 inGPtr e0Ptr (ks₀.data.regs.get .ra) = l
  let Psg : MachineState 32 → Prop := fun ms =>
    ms.pc = Int64.ofBitVec (((ks₀.data.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
    ms.data.regs.get .sp = ecdhSp0 ∧ ms.data.regs.get .ra = ks₀.data.regs.get .ra ∧
    ∃ (outFe s0' s1' s2' s3' s4' s5' s6' s8' : Fe8) (w0 w4 w24 dsRa : BitVec 32),
      outFe.val < 2 ^ 256 ∧
      (inG.val % p256 ≠ 0 →
        (outFe.val * (inG.val % p256)) % p256 = (2 ^ 600 * e0.val) % p256) ∧
      (inG.val % p256 = 0 → outFe.val % p256 = 0) ∧
      (ms.data.dmem =⋆
        Eq ((UInt32.ofBitVec dsRa).At (ecdhSp0 - 16#32)) ⋆
        Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
        Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec (ks₀.data.regs.get .ra)).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec w24).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 32#32) s0' ⋆ fe8At (ecdhSp0 + 64#32) s1' ⋆
        fe8At (ecdhSp0 + 96#32) s2' ⋆ fe8At (ecdhSp0 + 128#32) s3' ⋆
        fe8At (ecdhSp0 + 160#32) s4' ⋆ fe8At (ecdhSp0 + 192#32) s5' ⋆
        fe8At (ecdhSp0 + 224#32) s6' ⋆ fe8At (ecdhSp0 + 256#32) outFe ⋆
        fe8At (ecdhSp0 + 288#32) s8' ⋆ fe8At e0Ptr e0 ⋆ R)
  have hEv : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => Psg st.ms ∧ st.leak = [] ++ l) ⟨ks₀, []⟩ := by
    rw [← hl]
    rcases ks₀ with ⟨d0, pc0⟩; dsimp only at hpc hsp ha1 ha2 hmem; dsimp only [Psg]; subst hpc
    have h0 := ecdh_safegcdInvP_spec (sp0 := ecdhSp0) (inGPtr := inGPtr) (e0Ptr := e0Ptr)
      (oldDsRa := oldDsRa) (old0 := old0) (old4 := old4) (old12 := old12) (old24 := old24)
      (inG := inG) (e0 := e0) (s0 := S 0) (s1 := S 1) (s2 := S 2) (s3 := S 3) (s4 := S 4)
      (s5 := S 5) (s6 := S 6) (s7 := S 7) (s8 := S 8) (d := d0) (R := R) (tr := [])
      ecdhSp0_aligned he0Al hinEq hsp ha1 ha2 (by
        unfold slots9At slotPtr at hmem; exact sep_of_ac (by ac_rfl) hmem)
    exact eventually_trans _ _ _ _ h0 fun st ⟨hp, hs, hr, hex, hlk⟩ => .done _ ⟨⟨hp, hs, hr, hex⟩,
      hlk⟩
  have hOk : EcdhPureLeakOk l := by
    rw [← hl]
    exact ecdhPureLeakOk_safegcdInvP (sp0 := ecdhSp0) (inGPtr := inGPtr)
      (e0Ptr := e0Ptr) (ra := ks₀.data.regs.get .ra) (by decide)
  have hpcC := EcdhRun.pc_eq_of_rel (pc := 0x324#32) hrel₀ hpc
  refine (EcdhRun.of_pure (P := Psg) hrel₀ hdom₀ him₀
    (isValidEcdhPc_of_fast (by rw [hpcC]; decide))
    hEv hOk (fun ks h => by
      have hp : ks.pc.toBitVec.setWidth 32 = (ks₀.data.regs.get .ra) &&& ~~~1#32 := by
        rw [h.1]; apply BitVec.eq_of_toNat_eq
        simp only [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
        have := ((ks₀.data.regs.get .ra) &&& ~~~1#32).isLt; omega
      rwa [hp])).conseq fun ks₁ sh₁ ⟨⟨hp, hsp1, hra1, outFe, s0', s1', s2', s3', s4', s5', s6',
      s8', w0, w4, w24, dsRa, _, hnz, hz, hdm1⟩, hff1⟩ => ?_
  let S' : Fin 9 → Fe8 := fun i =>
    match i.val with
    | 0 => s0' | 1 => s1' | 2 => s2' | 3 => s3' | 4 => s4'
    | 5 => s5' | 6 => s6' | 7 => outFe | _ => s8'
  refine ⟨hp, hsp1, hra1, hff1, outFe, S', w0, w4, w24, dsRa, rfl, hnz, hz, ?_⟩
  unfold slots9At slotPtr S'
  exact sep_of_ac (by ac_rfl) hdm1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
