/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Proof Infrastructure for `Proofs.Ssl.Tls13Server` (`Basic`)

FrameCalc V2.9 shared lemmas (`0` `public section`, `framecalc.check true`, `#assert_std3` on all
on all exported theorems): bitvec/endian codecs, `BytesReadable` / `BytesReadableDisj` bridges,
separation-logic `recBuffersAlias` disjointness, `SrvTrWf` / `SrvAeadState` / `SrvProtocolMethodRo`
helpers, `stackalloc_exit`, and pure ClientHello / record-splitting properties.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. BitVec, Endianness, & `C0Arr` Lemmas -/

public theorem u8_ofNat_toBitVec (k : Nat) :
    (UInt8.ofNat k).toBitVec = BitVec.ofNat 8 k := rfl

public theorem chp_u16_eval (b0 b1 : UInt8) :
    BitVec.setWidth 16
      ((BitVec.setWidth 32 (BitVec.setWidth 16 b0.toBitVec) <<< ((8#32).toNat % 32)) |||
       BitVec.setWidth 32 (BitVec.setWidth 16 b1.toBitVec)) =
    beU16 [b0, b1] 0 := by
  dsimp only [beU16, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi,
    decide_true, Bool.true_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  by_cases h8 : i < 8 <;> simp [h8, show i < 32 by omega, show i - 8 < 16 by omega,
    show i - 8 < 32 by omega]

public theorem fsm_u24_eval (b0 b1 b2 : UInt8) :
    (((BitVec.setWidth 32 b0.toBitVec <<< ((16#32).toNat % 32)) |||
      (BitVec.setWidth 32 b1.toBitVec <<< ((8#32).toNat % 32))) |||
      BitVec.setWidth 32 b2.toBitVec) =
    beU24 [b0, b1, b2] 0 := by
  dsimp only [beU24, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rfl

public theorem u16_hi_byte (v : BitVec 16) :
    BitVec.setWidth 8 (((BitVec.setWidth 32 v).sshiftRight ((8#32).toNat % 32)) &&& 255#32) =
    (UInt8.ofNat (v.toNat / 256)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [u8_ofNat_toBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, show ¬ 32 ≤ i by omega, decide_false,
    Bool.not_false, show 8 + i < 32 by omega, show i < 32 by omega, ↓reduceIte]
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.and_true, show (256 : Nat) = 2 ^ 8 from rfl,
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 8 i]
  rfl

public theorem u16_lo_byte (v : BitVec 16) :
    BitVec.setWidth 8 (BitVec.setWidth 32 v &&& 255#32) =
    (UInt8.ofNat (v.toNat % 256)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [u8_ofNat_toBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, show i < 32 by omega,
    show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one, Bool.and_true,
    show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  rfl

public theorem u24_byte_hi (v : BitVec 64) :
    BitVec.setWidth 8 ((v >>> (BitVec.toNat (BitVec.signExtend 64 16#32) % 64)) &&&
      BitVec.setWidth 64 255#32) = (UInt8.ofNat ((v.toNat / 65536) % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show BitVec.toNat (BitVec.signExtend 64 16#32) % 64 = 16 from by decide,
    Nat.shiftRight_eq_div_pow, show (BitVec.setWidth 64 255#32).toNat = 2 ^ 8 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_mod]

public theorem u24_byte_mid (v : BitVec 64) :
    BitVec.setWidth 8 ((v >>> (BitVec.toNat (BitVec.signExtend 64 8#32) % 64)) &&&
      BitVec.setWidth 64 255#32) = (UInt8.ofNat ((v.toNat / 256) % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show BitVec.toNat (BitVec.signExtend 64 8#32) % 64 = 8 from by decide,
    Nat.shiftRight_eq_div_pow, show (BitVec.setWidth 64 255#32).toNat = 2 ^ 8 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_mod]

public theorem u24_byte_lo (v : BitVec 64) :
    BitVec.setWidth 8 (v &&& BitVec.setWidth 64 255#32) =
    (UInt8.ofNat (v.toNat % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (BitVec.setWidth 64 255#32).toNat = 2 ^ 8 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_mod]

public theorem u16BeBytes_eq (v : BitVec 16) :
    u16BeBytes v = [UInt8.ofNat (v.toNat / 256), UInt8.ofNat (v.toNat % 256)] := by
  have hv := v.isLt
  simp [u16BeBytes, encodeU16BE, Nat.mod_eq_of_lt (by omega : v.toNat / 256 < 256)]

public theorem u24BeBytes_eq (v : BitVec 64) :
    u24BeBytes v = [UInt8.ofNat ((v.toNat / 65536) % 256),
      UInt8.ofNat ((v.toNat / 256) % 256), UInt8.ofNat (v.toNat % 256)] := rfl

public theorem u16BeBytes_length (v : BitVec 16) : (u16BeBytes v).length = 2 := rfl
public theorem u24BeBytes_length (v : BitVec 64) : (u24BeBytes v).length = 3 := rfl

public theorem beU16_toNat_eq_decodeU16BE (b0 b1 : UInt8) :
    (beU16 [b0, b1] 0).toNat = (decodeU16BE [b0, b1]).getD 0 := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hdisj :
      ((b0.toBitVec.setWidth 16 <<< 8) ||| b1.toBitVec.setWidth 16).toNat =
      b0.toNat * 256 + b1.toNat := by
    have hbv :
        (b0.toBitVec.setWidth 16 <<< 8) ||| b1.toBitVec.setWidth 16 =
        (b0.toBitVec.setWidth 16 <<< 8) + b1.toBitVec.setWidth 16 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        BitVec.toNat_setWidth]
      have hb0 : b0.toBitVec.toNat = b0.toNat := rfl
      have hb1 : b1.toBitVec.toNat = b1.toNat := rfl
      rw [hb0, hb1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hor : ∀ (x y : Nat), y < 256 → (x * 256) ||| y = x * 256 + y := by
        intro x y hy
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or]
        have hmul : x * 256 = 2 ^ 8 * x := Nat.mul_comm x 256
        by_cases hi : i < 8
        · have h1x : (x * 256).testBit i = false := by
            rw [hmul, Nat.testBit_two_pow_mul]; simp [show ¬ 8 ≤ i by omega]
          have hadd : (x * 256 + y).testBit i = y.testBit i := by
            rw [hmul, Nat.testBit_two_pow_mul_add x hy]; simp [show ¬ 8 ≤ i by omega]
          rw [h1x, Bool.false_or, hadd]
        · have hge : 8 ≤ i := Nat.le_of_not_lt hi
          have h1y : y.testBit i = false :=
            Nat.testBit_lt_two_pow (by
              have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hge; omega)
          have h1x : (x * 256).testBit i = x.testBit (i - 8) := by
            rw [hmul, Nat.testBit_two_pow_mul]; simp [hge]
          have hadd : (x * 256 + y).testBit i = x.testBit (i - 8) := by
            rw [hmul, Nat.testBit_two_pow_mul_add x hy]; simp [hi]
          rw [h1x, h1y, Bool.or_false, hadd]
      exact hor b0.toNat b1.toNat h1
    rw [hbv, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth]
    have hb0 : b0.toBitVec.toNat = b0.toNat := rfl
    have hb1 : b1.toBitVec.toNat = b1.toNat := rfl
    rw [hb0, hb1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simpa [beU16, decodeU16BE] using hdisj

public theorem bv32_slt_zext16_false (c : BitVec 16) :
    BitVec.slt (c.setWidth 32) 0#32 = false := by
  have hc := c.isLt
  rw [BitVec.slt, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32),
    BitVec.toInt_zero]
  split <;> omega

public theorem bv16_trunc_zext32 (c : BitVec 16) : BitVec.setWidth 16 (c.setWidth 32) = c := by
  apply BitVec.eq_of_toNat_eq; have := c.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 16)]

public theorem bv8_and2_zext32_ne (g : BitVec 8) :
    ((BitVec.setWidth 32 g &&& 2#32) ≠ 0#32) ↔ (g &&& 2#8 ≠ 0#8) := by
  have h : (BitVec.setWidth 32 g &&& 2#32).toNat = (g &&& 2#8).toNat := by
    have := g.isLt
    simp [BitVec.toNat_and, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : g.toNat < 2 ^ 32)]
  constructor <;> intro hn h0 <;> apply hn <;> apply BitVec.eq_of_toNat_eq
  · have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1 ⊢; omega
  · have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1 ⊢; omega

public theorem c0ArrToByteList_fromBytes (n : Nat) (bs : List UInt8) (h : bs.length = n) :
    c0ArrToByteList (c0ArrFromBytes (c0ScalarFromBytes 8) 1 n bs) = bs := by
  unfold c0ArrToByteList
  refine c0ArrToBytes_fromBytes 1 n (c0ScalarToBytes 1 8) (c0ScalarFromBytes 8)
    (fun v => by rw [c0ScalarToBytes, toBytes_1_bv8]; rfl)
    (fun xs hxs => ?_) bs (by simpa using h)
  match xs, hxs with
  | [b], _ =>
    rw [c0ScalarToBytes, c0ScalarFromBytes, FC.ofInt_ofBytes_singleton, toBytes_1_bv8]
    simp [UInt8.toNat_toBitVec, UInt8.ofNat_toNat]

public theorem c0ArrFromBytes_toByteList {n : Nat} (xs : C0Arr (BitVec 8) n) :
    c0ArrFromBytes (c0ScalarFromBytes 8) 1 n (c0ArrToByteList xs) = xs := by
  unfold c0ArrToByteList
  refine c0ArrFromBytes_toBytes 1 n (c0ScalarToBytes 1 8) (c0ScalarFromBytes 8)
    (fun v => by rw [c0ScalarToBytes, toBytes_1_bv8]; rfl)
    (fun v => ?_) xs
  rw [c0ScalarToBytes, toBytes_1_bv8, c0ScalarFromBytes, FC.ofInt_ofBytes_singleton]
  apply BitVec.eq_of_toNat_eq
  rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.isLt]

public theorem c0ArrToByteList_zero (n : Nat) :
    c0ArrToByteList (c0ArrZero n) = List.replicate n 0 :=
  c0ArrToBytes_c0ArrZero n

/-! ## 2. Separation-Logic Bytes, Regions, Disjointness, & `stackalloc` -/

public theorem bytes_cons_eq_cell_i8 (p : BitVec 64) (b : UInt8) (tl : List UInt8)
    (hlen : tl.length + 1 ≤ 2 ^ 64) :
    bytes p (b :: tl) = (cell (t := i8) p b.toBitVec ⋆ bytes (p + 1#64) tl) := by
  change Eq (([b] ++ tl).At p) = _
  rw [Mem.At_append_sep [b] tl p (by simp; omega), List.length_singleton, byte_At_eq_cell_i8]
  rfl

public theorem bytes_nil_eq_emp (p : BitVec 64) : bytes p [] = emp :=
  FC.bytes_nil p

public theorem bytes_append_eq (p : BitVec 64) (a b : List UInt8)
    (hmax : a.length + b.length ≤ 2 ^ 64) :
    (bytes p a ⋆ bytes (p + BitVec.ofNat 64 a.length) b) = bytes p (a ++ b) := by
  change _ = Eq ((a ++ b).At p)
  rw [Mem.At_append_sep a b p hmax]; rfl

public theorem bytes_split_n (p : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (hmax : bs.length ≤ 2 ^ 64) :
    bytes p bs = (bytes p (bs.take k) ⋆ bytes (p + BitVec.ofNat 64 k) (bs.drop k)) := by
  change Eq (bs.At p) = _
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [Mem.At_append_sep _ _ _ (by simp [List.length_take, List.length_drop]; omega),
      List.length_take_of_le hk]; rfl

public theorem bytes_cell1 (p : BitVec 64) (b : UInt8) :
    cell (t := i8) p b.toBitVec = bytes p [b] :=
  (byte_At_eq_cell_i8 p b).symm

public theorem cell_i8_eq_bytes (p : BitVec 64) (v : BitVec 8) :
    cell (t := i8) p v = bytes p [UInt8.ofBitVec v] := by
  have h : v = (UInt8.ofBitVec v).toBitVec := rfl
  rw [h, bytes_cell1]

@[expose] public def bytesList (p : BitVec 64) : List (List UInt8) → (Mem 64 → Prop)
  | [] => emp
  | a :: tl => bytes p a ⋆ bytesList (p + BitVec.ofNat 64 a.length) tl

public theorem bytesList_eq (p : BitVec 64) (ls : List (List UInt8))
    (h : ls.flatten.length ≤ 2 ^ 64) : bytesList p ls = bytes p ls.flatten := by
  induction ls generalizing p with
  | nil => exact (FC.bytes_nil p).symm
  | cons a tl ih =>
    simp only [bytesList, List.flatten_cons, List.length_append] at h ⊢
    rw [ih (p + BitVec.ofNat 64 a.length) (by omega), bytes_append_eq p a tl.flatten h]

@[expose] public def regionList (p : BitVec 64) : List Nat → (Mem 64 → Prop)
  | [] => emp
  | k :: ks => region p k ⋆ regionList (p + BitVec.ofNat 64 k) ks

public theorem regionList_eq (p : BitVec 64) (ks : List Nat) (h : ks.sum ≤ 2 ^ 64) :
    regionList p ks = region p ks.sum := by
  induction ks generalizing p with
  | nil => exact region_zero.symm
  | cons k ks ih =>
    simp only [regionList, List.sum_cons] at h ⊢
    rw [ih (p + BitVec.ofNat 64 k) (by omega), ← region_split h]

public theorem list_splice_id (l : List UInt8) (a b : Nat) :
    l.take a ++ (l.drop a).take b ++ l.drop (a + b) = l := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

public theorem sep_of_eq_m {P Q : Mem 64 → Prop} {m m1 : Mem 64}
    (hm : P m) (h : (Eq m ⋆ Q) m1) : (P ⋆ Q) m1 := by
  obtain ⟨mL, mR, hu, hd, hL, hR⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨mL, mR, hu, hd, hL ▸ hm, hR⟩

public theorem stackalloc_exit {H : Mem 64 → Prop} {p : BitVec 64} {sz : Nat} {m : Mem 64}
    {P : Mem 64 → Prop} (hm : (H ⋆ region p sz) m) (hP : ∀ m', H m' → P m') :
    ∃ m', (Eq m' ⋆ region p sz) m ∧ P m' := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hm
  exact ⟨ml, sep_iff.mpr ⟨ml, mr, hu, hd, rfl, hmr⟩, hP ml hml⟩

public theorem stackalloc_exit2 {H : Mem 64 → Prop} (p0 p1 : BitVec 64) {s0 s1 : Nat}
    {m : Mem 64} {r : BitVec 32 × PUnit} {done0 : Post [i32]} {P : Mem 64 → Prop}
    (hm : (H ⋆ region p0 s0 ⋆ region p1 s1) m)
    (hd0 : ∀ mA, (∃ mB, (Eq mB ⋆ region p0 s0) mA ∧ P mB) → done0 r mA)
    (hP : ∀ mB, H mB → P mB) :
    ∃ mA, (Eq mA ⋆ region p1 s1) m ∧ done0 r mA :=
  stackalloc_exit (H := H ⋆ region p0 s0) (by fperm hm) fun _ hA =>
    hd0 _ (stackalloc_exit (H := H) hA hP)

public theorem stackalloc_exit4 {H : Mem 64 → Prop} (p0 p1 p2 p3 : BitVec 64)
    {s0 s1 s2 s3 : Nat} {m : Mem 64} {r : BitVec 32 × PUnit}
    {done0 done1 done2 : Post [i32]} {P : Mem 64 → Prop}
    (hm : (H ⋆ region p0 s0 ⋆ region p1 s1 ⋆ region p2 s2 ⋆ region p3 s3) m)
    (hd2 : ∀ mA, (∃ mB, (Eq mB ⋆ region p2 s2) mA ∧ done1 r mB) → done2 r mA)
    (hd1 : ∀ mB, (∃ mC, (Eq mC ⋆ region p1 s1) mB ∧ done0 r mC) → done1 r mB)
    (hd0 : ∀ mC, (∃ mD, (Eq mD ⋆ region p0 s0) mC ∧ P mD) → done0 r mC)
    (hP : ∀ mD, H mD → P mD) :
    ∃ mA, (Eq mA ⋆ region p3 s3) m ∧ done2 r mA :=
  stackalloc_exit (H := H ⋆ region p0 s0 ⋆ region p1 s1 ⋆ region p2 s2) (by fperm hm) fun _ hA =>
    hd2 _ (stackalloc_exit (H := H ⋆ region p0 s0 ⋆ region p1 s1) (by fperm hA) fun _ hB =>
      hd1 _ (stackalloc_exit (H := H ⋆ region p0 s0) (by fperm hB) fun _ hC =>
        hd0 _ (stackalloc_exit (H := H) hC hP)))

public theorem wpRoInd_loop_group {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs)
    (entry : Tup Cont [ts] → Expr Val Cont rs)
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (Js : Tup Cont [ts]) n xs m,
      (∀ n' ys m', n' < n → Inv n' ys m' → Js.fst ys m') →
      Inv n xs m → wpRoInd ro Γ Ψ Q X (body Js xs) m)
    (hentry : ∀ Js : Tup Cont [ts],
      (∀ n xs m, Inv n xs m → Js.fst xs m) →
      wpRoInd ro Γ Ψ Q X (entry Js) m) :
    wpRoInd ro Γ Ψ Q X (.group (fun Js => Blocks.cons (body Js) Blocks.nil) entry) m := by
  dsimp only [wpRoInd]; intro Js hc; apply hentry Js; intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro xs ml hI
      exact hc.1 xs ml (hbody Js n xs ml (fun n' ys m' hlt => ih n' hlt ys m') hI)

public theorem wpRoInd_intro_disj {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m : Mem 64}
    (h : m.inter ro.mem = ∅) (k : m.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X e m := k h

public theorem inter_union_empty {m1 m2 r : Mem 64}
    (h1 : m1.inter r = ∅) (h2 : m2.inter r = ∅) : (m1.union m2).inter r = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  have e1 := congrArg (fun x => x[k]?) h1; have e2 := congrArg (fun x => x[k]?) h2
  change ((m1 ∪ m2) ∩ r)[k]? = (∅ : Mem 64)[k]?
  change (m1 ∩ r)[k]? = (∅ : Mem 64)[k]? at e1
  change (m2 ∩ r)[k]? = (∅ : Mem 64)[k]? at e2
  simp only [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_empty] at e1 e2 ⊢
  split at e1 <;> simp_all

public theorem inter_of_union_left {m1 m2 r : Mem 64}
    (h : (m1.union m2).inter r = ∅) : m1.inter r = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  have e := congrArg (fun x => x[k]?) h
  change (m1 ∩ r)[k]? = (∅ : Mem 64)[k]?
  change ((m1 ∪ m2) ∩ r)[k]? = (∅ : Mem 64)[k]? at e
  simp only [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_empty] at e ⊢
  split at e
  · cases h2 : m2[k]? <;> simp_all
  · simp_all

public theorem inter_of_union_right {m1 m2 r : Mem 64}
    (h : (m1.union m2).inter r = ∅) : m2.inter r = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  have e := congrArg (fun x => x[k]?) h
  change (m2 ∩ r)[k]? = (∅ : Mem 64)[k]?
  change ((m1 ∪ m2) ∩ r)[k]? = (∅ : Mem 64)[k]? at e
  simp only [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_empty] at e ⊢
  split at e
  · simp_all
  · cases h1 : m1[k]? <;> simp_all

public theorem at_inter_empty_of_len_eq {p : BitVec 64} {a b : List UInt8} {r : Mem 64}
    (hl : a.length = b.length) (h : (a.At p).inter r = ∅) : (b.At p).inter r = ∅ := by
  have hs := Mem.storeBytes_sep p a.length a b (Eq r) ((a.At p).union r)
    ⟨sep_iff.mpr ⟨a.At p, r, rfl, h, rfl, rfl⟩, rfl, hl.symm⟩
  obtain ⟨_, _, _, hd, rfl, rfl⟩ := sep_iff.mp hs
  exact hd

public theorem region_inter_empty_of_sep {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {m r : Mem 64} (h : (region p n ⋆ R) m) (hd : m.inter r = ∅) :
    ∀ (bs : List UInt8), bs.length = n → (bs.At p).inter r = ∅ := by
  obtain ⟨m1, m2, hu, _, ⟨bs0, hl0, rfl⟩, _⟩ := sep_iff.mp h
  intro bs hlen
  exact at_inter_empty_of_len_eq (hl0.trans hlen.symm) (inter_of_union_left (hu ▸ hd))

public theorem sep_preserve_ro_disj {q : BitVec 64} {n : Nat} {Rest : Mem 64 → Prop}
    {m roMem : Mem 64} (hm : (region q n ⋆ Rest) m) :
    ∃ mRest, Rest mRest ∧ (region q n ⋆ Eq mRest) m ∧
      ∀ (newBs : List UInt8) (m' : Mem 64), newBs.length = n →
        (Eq (newBs.At q) ⋆ Eq mRest) m' →
        (Eq (newBs.At q) ⋆ Rest) m' ∧ (m.inter roMem = ∅ → m'.inter roMem = ∅) := by
  obtain ⟨m1, mRest, hu, hd12, ⟨old, hold, rfl⟩, hRest⟩ := sep_iff.mp hm
  refine ⟨mRest, hRest, sep_iff.mpr ⟨old.At q, mRest, hu, hd12, ⟨old, hold, rfl⟩, rfl⟩,
    fun newBs m' hlen hm' => ?_⟩
  obtain ⟨m1', m2', hu', hd', rfl, rfl⟩ := sep_iff.mp hm'
  refine ⟨sep_iff.mpr ⟨newBs.At q, mRest, hu', hd', rfl, hRest⟩, fun hdisj => ?_⟩
  rw [← hu] at hdisj; rw [← hu']
  exact inter_union_empty
    (at_inter_empty_of_len_eq (hold.trans hlen.symm) (inter_of_union_left hdisj))
    (inter_of_union_right hdisj)

public theorem sep_preserve_ro_disj_reg {q : BitVec 64} {n : Nat} {Rest : Mem 64 → Prop}
    {m roMem : Mem 64} (hm : (region q n ⋆ Rest) m) :
    ∃ mRest, Rest mRest ∧ (region q n ⋆ Eq mRest) m ∧
      ∀ (m' : Mem 64), (region q n ⋆ Eq mRest) m' →
        (region q n ⋆ Rest) m' ∧ (m.inter roMem = ∅ → m'.inter roMem = ∅) := by
  obtain ⟨mRest, hRest, hm0, hstep⟩ := sep_preserve_ro_disj (roMem := roMem) hm
  refine ⟨mRest, hRest, hm0, fun m' hm' => ?_⟩
  obtain ⟨bs, hbs, hmBs⟩ := region_sep_elim hm'
  obtain ⟨h1, h2⟩ := hstep bs m' hbs hmBs
  exact ⟨by framecalc using h1, h2⟩

public theorem sep_inter_empty_same_region {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {m m' r : Mem 64} (hm : (region p n ⋆ R) m) (hd : m.inter r = ∅)
    (hm' : (region p n ⋆ R) m') (hR : ∀ mr, R mr → mr.inter r = ∅) :
    m'.inter r = ∅ := by
  obtain ⟨m1, m2, hu, _, ⟨bs, hl, rfl⟩, h2⟩ := sep_iff.mp hm'
  rw [← hu]
  exact inter_union_empty (region_inter_empty_of_sep hm hd bs hl) (hR m2 h2)

/-! ## 3. `BytesReadable` / `BytesReadableDisj` & `recBuffersAlias` Bridges -/

public theorem bytesReadable_slice {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off n : Nat} (hfit : off + n ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hr : BytesReadable ro m p bs) :
    BytesReadable ro m (p + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  rcases hr with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · have hf := sep_slice_focus p bs bs.length off n R m rfl hfit hmax hm
    exact Or.inl ⟨_, hf⟩
  · have hf := sep_slice_focus p bs bs.length off n R_ro ro.mem rfl hfit hmax hro
    exact Or.inr ⟨hdisj, _, hf⟩

public theorem inter_symm_empty {m1 m2 : Mem 64} (h : m1.inter m2 = ∅) : m2.inter m1 = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  have e := congrArg (fun x => x[k]?) h
  change (m2 ∩ m1)[k]? = (∅ : Mem 64)[k]?
  change (m1 ∩ m2)[k]? = (∅ : Mem 64)[k]? at e
  simp only [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_empty] at e ⊢
  cases h1 : m1[k]? <;> cases h2 : m2[k]? <;> simp_all

public theorem bytesReadable_of_disj {ro : RoState} {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hm : (P ⋆ R) m) (hd : BytesReadableDisj ro R m p bs) :
    BytesReadable ro m p bs := by
  rcases hd with hR | hRo
  · obtain ⟨m1, m2, hu, hdisj, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨R', hR'⟩ := hR m2 h2
    have hcomb : (P ⋆ (Eq (bs.At p) ⋆ R')) m := sep_iff.mpr ⟨m1, m2, hu, hdisj, h1, hR'⟩
    exact Or.inl ⟨P ⋆ R', by fperm hcomb⟩
  · exact Or.inr hRo

public theorem bytesReadableDisj_slice {ro : RoState} {R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} {off n : Nat} (hfit : off + n ≤ bs.length)
    (hmax : bs.length < 2 ^ 64) (hd : BytesReadableDisj ro R m p bs) :
    BytesReadableDisj ro R m (p + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  rcases hd with hR | ⟨hdisj, R_ro, hro⟩
  · left; intro mr hmr
    obtain ⟨R', hm'⟩ := hR mr hmr
    exact ⟨_, sep_slice_focus p bs bs.length off n R' mr rfl hfit hmax hm'⟩
  · right; exact ⟨hdisj, _, sep_slice_focus p bs bs.length off n R_ro ro.mem rfl hfit hmax hro⟩

public theorem bytesReadableDisj_weaken_frame {ro : RoState} {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hd : BytesReadableDisj ro R m p bs) :
    BytesReadableDisj ro (P ⋆ R) m p bs := by
  rcases hd with hR | hRo
  · left; intro mr hmr
    obtain ⟨m1, m2, hu, hd12, h1, h2⟩ := sep_iff.mp hmr
    obtain ⟨R', hR'⟩ := hR m2 h2
    have hcomb : (P ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd12, h1, hR'⟩
    exact ⟨P ⋆ R', by fperm hcomb⟩
  · exact Or.inr hRo

public theorem load_byte_readable {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off : Nat} (hfit : off < bs.length) (hmax : bs.length < 2 ^ 64)
    (hr : BytesReadable ro m p bs) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) =
      some (bs[off]'hfit).toBitVec := by
  rcases hr with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · exact load_byte_off_ro ro p bs bs.length off R m rfl hfit hmax hm
  · exact load_byte_off_ro_mem ro p bs bs.length off R_ro m hdisj rfl hfit hmax hro

public theorem bytesReadable_of_two {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off : Nat} (hfit : off + 2 ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hr : BytesReadable ro m p bs) :
    BytesReadable ro m (p + BitVec.ofNat 64 off)
      [bs.getD off 0, bs.getD (off + 1) 0] := by
  have h1 := bytesReadable_slice (n := 2) hfit hmax hr
  have hEq : (bs.drop off).take 2 = [bs.getD off 0, bs.getD (off + 1) 0] := by
    have hlt0 : off < bs.length := by omega
    have hlt1 : off + 1 < bs.length := by omega
    rw [List.drop_eq_getElem_cons hlt0, List.take_succ_cons,
      List.drop_eq_getElem_cons hlt1, List.take_succ_cons, List.take_zero]
    simp [List.getD, List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1]
  rwa [hEq] at h1

public theorem bytesReadable_of_three {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off : Nat} (hfit : off + 3 ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hr : BytesReadable ro m p bs) :
    BytesReadable ro m (p + BitVec.ofNat 64 off)
      [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0] := by
  have h1 := bytesReadable_slice (n := 3) hfit hmax hr
  have hEq : (bs.drop off).take 3 =
      [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0] := by
    have hlt0 : off < bs.length := by omega
    have hlt1 : off + 1 < bs.length := by omega
    have hlt2 : off + 2 < bs.length := by omega
    rw [List.drop_eq_getElem_cons hlt0, List.take_succ_cons,
      List.drop_eq_getElem_cons hlt1, List.take_succ_cons,
      List.drop_eq_getElem_cons hlt2, List.take_succ_cons, List.take_zero]
    simp [List.getD, List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1,
      List.getElem?_eq_getElem hlt2]
  rwa [hEq] at h1

public theorem recBuffersAlias_false_of_disj {a aLen b bLen : BitVec 64}
    {aBs bBs : List UInt8} (haL : aBs.length = aLen.toNat) (hbL : bBs.length = bLen.toNat)
    (hd : (aBs.At a).inter (bBs.At b) = ∅) :
    recBuffersAlias a aLen b bLen = false := by
  unfold recBuffersAlias
  by_cases ha0 : aLen = 0#64
  · simp [ha0]
  by_cases hb0 : bLen = 0#64
  · simp [hb0]
  have haPos : 0 < aBs.length := by
    have : aLen.toNat ≠ 0 := fun h => ha0 (BitVec.eq_of_toNat_eq h); omega
  have hbPos : 0 < bBs.length := by
    have : bLen.toNat ≠ 0 := fun h => hb0 (BitVec.eq_of_toNat_eq h); omega
  simp only [beq_false_of_ne ha0, beq_false_of_ne hb0, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have noHit : ∀ k : BitVec 64, k ∈ aBs.At a → k ∉ bBs.At b := by
    intro k hka hkb
    have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨hka, hkb⟩
  have hmem0 : ∀ (p : BitVec 64) (bs : List UInt8), 0 < bs.length → p ∈ bs.At p := fun p bs hp =>
    (mem_At_iff bs p p).mpr ⟨0, hp, by simp⟩
  have hab : a ≠ b := by
    intro heq; subst heq
    exact noHit a (hmem0 a aBs haPos) (hmem0 a bBs hbPos)
  rw [beq_false_of_ne hab, ite_eq_right (by decide)]
  split
  · rw [BitVec.ult, decide_eq_false_iff_not]; intro hlt
    have hk : (b - a).toNat < aBs.length := by omega
    have h1 : b ∈ aBs.At a :=
      (mem_At_iff aBs a b).mpr ⟨(b - a).toNat, hk, by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
    exact noHit b h1 (hmem0 b bBs hbPos)
  · rw [BitVec.ult, decide_eq_false_iff_not]; intro hlt
    have hk : (a - b).toNat < bBs.length := by omega
    have h2 : a ∈ bBs.At b :=
      (mem_At_iff bBs b a).mpr ⟨(a - b).toNat, hk, by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
    exact noHit a (hmem0 a aBs haPos) h2

public theorem recBuffersAlias_false_of_sep {a aLen b bLen : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a aLen.toNat ⋆ region b bLen.toNat ⋆ R) m) :
    recBuffersAlias a aLen b bLen = false := by
  have hm' : (region a aLen.toNat ⋆ (region b bLen.toNat ⋆ R)) m := by fperm hm
  obtain ⟨m1, m23, _, hd1, ⟨aBs, haL, rfl⟩, hm23⟩ := sep_iff.mp hm'
  obtain ⟨m2, m3, hu23, _, ⟨bBs, hbL, rfl⟩, _⟩ := sep_iff.mp hm23
  rw [← hu23] at hd1
  have hd : (aBs.At a).inter (bBs.At b) = ∅ :=
    inter_symm_empty (inter_of_union_left (inter_symm_empty hd1))
  exact recBuffersAlias_false_of_disj haL hbL hd

public theorem recBuffersAlias_false_of_ro {ro : RoState} {a aLen b bLen : BitVec 64}
    {aBs : List UInt8} {R R_ro : Mem 64 → Prop} {m : Mem 64}
    (haL : aBs.length = aLen.toNat) (hdisj : m.inter ro.mem = ∅)
    (hro : (Eq (aBs.At a) ⋆ R_ro) ro.mem) (hm : (region b bLen.toNat ⋆ R) m) :
    recBuffersAlias a aLen b bLen = false := by
  obtain ⟨m1, m2, hu, _, ⟨bBs, hbL, rfl⟩, _⟩ := sep_iff.mp hm
  obtain ⟨r1, r2, hur, _, rfl, _⟩ := sep_iff.mp hro
  rw [← hu, ← hur] at hdisj
  have h1 := inter_of_union_left hdisj
  have hd := inter_of_union_left (inter_symm_empty h1)
  exact recBuffersAlias_false_of_disj haL hbL hd

/-! ## 4. Struct Pointer, AEAD, Transcript, & `.data.rel.ro` Helpers -/

public theorem ctxPtrValid_hsPtrValid {p : BitVec 64} (h : CtxPtrValid p) : HsPtrValid p :=
  ⟨h.1, by have := h.2; omega⟩

public theorem ptr_add_ne_zero {base : BitVec 64} {len off : Nat}
    (hNe : base ≠ 0#64) (hNoWrap : base.toNat + len < 2 ^ 64) (hOff : off < len) :
    base + BitVec.ofNat 64 off ≠ 0#64 := by
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at h1
  have hbn : base.toNat ≠ 0 := fun hz => hNe (BitVec.eq_of_toNat_eq hz)
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  omega

public theorem aeadCtxZeroFrom_eq_zeroSslAeadCtx (actx : SSL_AEAD_CTX) :
    aeadCtxZeroFrom actx = zeroSslAeadCtx actx.ctx._pad0 := by
  cases actx with | mk a b c d e f g h i j =>
    cases h; rfl

public theorem srvProtocolMethodRo_loads (ro : RoState) (methPtr : BitVec 64) (m : Mem 64)
    (hdisj : m.inter ro.mem = ∅) (hro : SrvProtocolMethodRo ro methPtr) :
    ∃ (meth : SSL_PROTOCOL_METHOD),
      ro.codeAddr "bssl_tls13_set_read_state" = some meth.set_read_state ∧
      ro.codeAddr "bssl_tls13_set_write_state" = some meth.set_write_state ∧
      ro.codeAddr "bssl_tls13_server_fin_step" = some meth.do_handshake ∧
      loadVal (roLoadMem ro.mem m) i64 (methPtr + BitVec.ofInt 64 16) = some meth.set_read_state ∧
      loadVal (roLoadMem ro.mem m) i64 (methPtr + BitVec.ofInt 64 24) = some meth.set_write_state ∧
      loadVal (roLoadMem ro.mem m) i64 (methPtr + BitVec.ofInt 64 32) = some meth.do_handshake := by
  obtain ⟨meth, R_ro, _, hsr, hsw, hdh, hmem⟩ := hro
  exact ⟨meth, hsr, hsw, hdh,
    roMethodField_load ro methPtr meth.set_read_state meth.toBytes 40 16 R_ro m hdisj
      (SSL_PROTOCOL_METHOD.toBytes_length meth) (by decide) (by decide)
      (SSL_PROTOCOL_METHOD.slice_set_read_state meth) hmem,
    roMethodField_load ro methPtr meth.set_write_state meth.toBytes 40 24 R_ro m hdisj
      (SSL_PROTOCOL_METHOD.toBytes_length meth) (by decide) (by decide)
      (SSL_PROTOCOL_METHOD.slice_set_write_state meth) hmem,
    roMethodField_load ro methPtr meth.do_handshake meth.toBytes 40 32 R_ro m hdisj
      (SSL_PROTOCOL_METHOD.toBytes_length meth) (by decide) (by decide)
      (SSL_PROTOCOL_METHOD.slice_do_handshake meth) hmem⟩

/-! ## 5. Pure ClientHello Parser Properties -/

public theorem chpHasU16From_fuel_mono (bs : List UInt8) (needle : BitVec 16) :
    ∀ f1 f2 i, bs.length - i ≤ f1 → bs.length - i ≤ f2 →
      chpHasU16From bs needle f1 i = chpHasU16From bs needle f2 i := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 i h1 _
    have hge : ¬ i < bs.length := by omega
    cases f2 <;> simp [chpHasU16From, hge]
  | succ k1 ih =>
    intro f2 i h1 h2
    by_cases hlt : i < bs.length
    · cases f2 with
      | zero => omega
      | succ k2 =>
        simp only [chpHasU16From, hlt, ↓reduceIte]
        split
        · rfl
        · exact ih k2 (i + 2) (by omega) (by omega)
    · cases f2 <;> simp [chpHasU16From, hlt]

public theorem chpFindKsGo_fuel_mono (bs : List UInt8) :
    ∀ f1 f2 kp seen ox op, bs.length - kp ≤ f1 → bs.length - kp ≤ f2 →
      chpFindKsGo bs f1 kp seen ox op = chpFindKsGo bs f2 kp seen ox op := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 kp seen ox op h1 _
    have hge : ¬ kp < bs.length := by omega
    cases f2 <;> simp [chpFindKsGo, hge]
  | succ k1 ih =>
    intro f2 kp seen ox op h1 h2
    by_cases hlt : kp < bs.length
    · cases f2 with
      | zero => omega
      | succ k2 =>
        simp only [chpFindKsGo, hlt, ↓reduceIte]
        split; · rfl
        split; · rfl
        split; · rfl
        split
        · split; · rfl
          exact ih k2 _ _ _ _ (by omega) (by omega)
        · split
          · split; · rfl
            exact ih k2 _ _ _ _ (by omega) (by omega)
          · exact ih k2 _ _ _ _ (by omega) (by omega)
    · cases f2 <;> simp [chpFindKsGo, hlt]

public theorem chpFindKsGo_props (bs : List UInt8) :
    ∀ fuel kp seen ox op,
      (∀ x, ox = some x → x.length = 32) → (∀ p, op = some p → p.length = 65) →
      match chpFindKsGo bs fuel kp seen ox op with
      | .err code => code.toInt < 0
      | .ok ox' op' =>
        (∀ x, ox' = some x → x.length = 32) ∧ (∀ p, op' = some p → p.length = 65) ∧
        (ox.isSome = true → ox'.isSome = true) ∧ (op.isSome = true → op'.isSome = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro kp seen ox op hox hop
    exact ⟨hox, hop, id, id⟩
  | succ k ih =>
    intro kp seen ox op hox hop
    unfold chpFindKsGo
    by_cases hlt : kp < bs.length
    · simp only [hlt, ↓reduceIte]
      by_cases h4 : kp + 4 > bs.length
      · simp only [h4, ↓reduceIte]; decide
      · simp only [h4, ↓reduceIte]
        by_cases hk0 : (beU16 bs (kp + 2)).toNat == 0 ||
            decide (kp + 4 + (beU16 bs (kp + 2)).toNat > bs.length)
        · simp only [hk0, ↓reduceIte]; decide
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hk0
          by_cases hseen : seen.contains (beU16 bs kp)
          · simp only [hseen, ↓reduceIte]; decide
          · simp only [hseen, Bool.false_eq_true, ↓reduceIte]
            let seen' := if seen.length < 16 then seen ++ [beU16 bs kp] else seen
            by_cases hg1 : beU16 bs kp == 0x001d#16
            · simp only [hg1, ↓reduceIte]
              by_cases hk32 : (beU16 bs (kp + 2)).toNat != 32
              · simp only [hk32, ↓reduceIte]; decide
              · simp only [hk32, Bool.false_eq_true, ↓reduceIte]
                simp only [bne_iff_ne, ne_eq, Classical.not_not] at hk32
                have hxL : ((bs.drop (kp + 4)).take 32).length = 32 := by
                  rw [List.length_take, List.length_drop]; omega
                have hrec := ih (kp + 4 + (beU16 bs (kp + 2)).toNat) seen'
                  (some ((bs.drop (kp + 4)).take 32)) op (fun x hx => by cases hx; exact hxL) hop
                cases hres : chpFindKsGo bs k (kp + 4 + (beU16 bs (kp + 2)).toNat) seen'
                    (some ((bs.drop (kp + 4)).take 32)) op with
                | err e => rw [hres] at hrec; exact hrec
                | ok ox' op' =>
                  rw [hres] at hrec
                  exact ⟨hrec.1, hrec.2.1, fun _ => hrec.2.2.1 rfl, hrec.2.2.2⟩
            · simp only [hg1, Bool.false_eq_true, ↓reduceIte]
              by_cases hg2 : beU16 bs kp == 0x0017#16
              · simp only [hg2, ↓reduceIte]
                by_cases hk65 : (beU16 bs (kp + 2)).toNat != 65
                · simp only [hk65, ↓reduceIte]; decide
                · simp only [hk65, Bool.false_eq_true, ↓reduceIte]
                  simp only [bne_iff_ne, ne_eq, Classical.not_not] at hk65
                  have hpL : ((bs.drop (kp + 4)).take 65).length = 65 := by
                    rw [List.length_take, List.length_drop]; omega
                  have hrec := ih (kp + 4 + (beU16 bs (kp + 2)).toNat) seen' ox
                    (some ((bs.drop (kp + 4)).take 65)) hox (fun p hp => by cases hp; exact hpL)
                  cases hres : chpFindKsGo bs k (kp + 4 + (beU16 bs (kp + 2)).toNat) seen' ox
                      (some ((bs.drop (kp + 4)).take 65)) with
                  | err e => rw [hres] at hrec; exact hrec
                  | ok ox' op' =>
                    rw [hres] at hrec
                    exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun _ => hrec.2.2.2 rfl⟩
              · simp only [hg2, Bool.false_eq_true, ↓reduceIte]
                exact ih (kp + 4 + (beU16 bs (kp + 2)).toNat) seen' ox op hox hop
    · simp only [hlt, ↓reduceIte]; exact ⟨hox, hop, id, id⟩

public theorem chpParseExtsGo_fuel_mono (bs : List UInt8) :
    ∀ f1 f2 pos seen f0 f1b f2b f3b ox op, bs.length - pos ≤ f1 → bs.length - pos ≤ f2 →
      chpParseExtsGo bs f1 pos seen f0 f1b f2b f3b ox op =
      chpParseExtsGo bs f2 pos seen f0 f1b f2b f3b ox op := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 pos seen f0 f1b f2b f3b ox op h1 _
    have hge : ¬ pos < bs.length := by omega
    cases f2 <;> simp [chpParseExtsGo, hge]
  | succ k1 ih =>
    intro f2 pos seen f0 f1b f2b f3b ox op h1 h2
    by_cases hlt : pos < bs.length
    · cases f2 with
      | zero => omega
      | succ k2 =>
        simp only [chpParseExtsGo, hlt, ↓reduceIte]
        split; · rfl
        split; · rfl
        split; · rfl
        split
        · split; · rfl
          exact ih k2 _ _ _ _ _ _ _ _ (by omega) (by omega)
        · split
          · split; · rfl
            exact ih k2 _ _ _ _ _ _ _ _ (by omega) (by omega)
          · split
            · split; · rfl
              exact ih k2 _ _ _ _ _ _ _ _ (by omega) (by omega)
            · split
              · split; · rfl
                cases chpFindKsPure _ with
                | err _ => rfl
                | ok _ _ => exact ih k2 _ _ _ _ _ _ _ _ (by omega) (by omega)
              · exact ih k2 _ _ _ _ _ _ _ _ (by omega) (by omega)
    · cases f2 <;> simp [chpParseExtsGo, hlt]

public theorem chpParseExtsGo_props (bs : List UInt8) :
    ∀ fuel pos seen f0 f1 f2 f3 ox op,
      (∀ x, ox = some x → x.length = 32) → (∀ p, op = some p → p.length = 65) →
      match chpParseExtsGo bs fuel pos seen f0 f1 f2 f3 ox op with
      | .err code => code.toInt < 0
      | .ok _ _ _ _ ox' op' =>
        (∀ x, ox' = some x → x.length = 32) ∧ (∀ p, op' = some p → p.length = 65) ∧
        (ox.isSome = true → ox'.isSome = true) ∧ (op.isSome = true → op'.isSome = true) := by
  intro fuel
  induction fuel with
  | zero => intro pos seen f0 f1 f2 f3 ox op hox hop; exact ⟨hox, hop, id, id⟩
  | succ k ih =>
    intro pos seen f0 f1 f2 f3 ox op hox hop
    unfold chpParseExtsGo
    by_cases hlt : pos < bs.length
    · simp only [hlt, ↓reduceIte]
      by_cases h4 : pos + 4 > bs.length
      · simp only [h4, ↓reduceIte]; decide
      · simp only [h4, ↓reduceIte]
        by_cases hel : pos + 4 + (beU16 bs (pos + 2)).toNat > bs.length
        · simp only [hel, ↓reduceIte]; decide
        · simp only [hel, ↓reduceIte]
          by_cases hseen : seen.contains (beU16 bs pos)
          · simp only [hseen, ↓reduceIte]; decide
          · simp only [hseen, Bool.false_eq_true, ↓reduceIte]
            let seen' := if seen.length < 32 then seen ++ [beU16 bs pos] else seen
            let el := (beU16 bs (pos + 2)).toNat
            let extData := (bs.drop (pos + 4)).take el
            by_cases he1 : beU16 bs pos == 0x002b#16
            · simp only [he1, ↓reduceIte]
              by_cases hc1 : (decide (el < 3) || 1 + (bs.getD (pos + 4) 0).toNat != el ||
                  (el - 1) % 2 != 0) = true
              · rw [ite_eq_left hc1]; dsimp only; decide
              · rw [ite_eq_right hc1]
                exact ih (pos + 4 + el) seen' _ f1 f2 f3 ox op hox hop
            · simp only [he1, Bool.false_eq_true, ↓reduceIte]
              by_cases he2 : beU16 bs pos == 0x000a#16
              · simp only [he2, ↓reduceIte]
                by_cases hc2 : (decide (el < 4) || 2 + (beU16 bs (pos + 4)).toNat != el ||
                    (el - 2) % 2 != 0) = true
                · rw [ite_eq_left hc2]; dsimp only; decide
                · rw [ite_eq_right hc2]
                  exact ih (pos + 4 + el) seen' f0 _ f2 f3 ox op hox hop
              · simp only [he2, Bool.false_eq_true, ↓reduceIte]
                by_cases he3 : beU16 bs pos == 0x000d#16
                · simp only [he3, ↓reduceIte]
                  by_cases hc3 : (decide (el < 4) || 2 + (beU16 bs (pos + 4)).toNat != el ||
                      (el - 2) % 2 != 0) = true
                  · rw [ite_eq_left hc3]; dsimp only; decide
                  · rw [ite_eq_right hc3]
                    exact ih (pos + 4 + el) seen' f0 f1 _ f3 ox op hox hop
                · simp only [he3, Bool.false_eq_true, ↓reduceIte]
                  by_cases he4 : beU16 bs pos == 0x0033#16
                  · simp only [he4, ↓reduceIte]
                    by_cases hc4 : (decide (el < 2) || 2 + (beU16 bs (pos + 4)).toNat != el) = true
                    · rw [ite_eq_left hc4]; dsimp only; decide
                    · rw [ite_eq_right hc4]
                      have hks := chpFindKsGo_props (extData.drop 2)
                        (extData.drop 2).length 0 [] none none
                        (by intro _ h; cases h) (by intro _ h; cases h)
                      unfold chpFindKsPure
                      cases hres : chpFindKsGo (extData.drop 2) (extData.drop 2).length 0 [] none
                          none with
                      | err e => rw [hres] at hks; dsimp only at hks ⊢; exact hks
                      | ok ox1 op1 =>
                        rw [hres] at hks; dsimp only at hks ⊢
                        cases ox1 with
                        | none =>
                          cases op1 with
                          | none => exact ih (pos + 4 + el) seen' f0 f1 f2 1#8 ox op hox hop
                          | some p1 =>
                            have hrec := ih (pos + 4 + el) seen' f0 f1 f2 1#8 ox (some p1) hox
                              (fun _ hp => by cases hp; exact hks.2.1 p1 rfl)
                            dsimp only
                            cases h2 : chpParseExtsGo bs k (pos + 4 + el) seen' f0 f1 f2 1#8
                                ox (some p1) with
                            | err e => rw [h2] at hrec; exact hrec
                            | ok g0 g1 g2 g3 ox' op' =>
                              rw [h2] at hrec
                              exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun _ => hrec.2.2.2 rfl⟩
                        | some x1 =>
                          cases op1 with
                          | none =>
                            have hrec := ih (pos + 4 + el) seen' f0 f1 f2 1#8 (some x1) op
                              (fun _ hx => by cases hx; exact hks.1 x1 rfl) hop
                            dsimp only
                            cases h2 : chpParseExtsGo bs k (pos + 4 + el) seen' f0 f1 f2 1#8
                                (some x1) op with
                            | err e => rw [h2] at hrec; exact hrec
                            | ok g0 g1 g2 g3 ox' op' =>
                              rw [h2] at hrec
                              exact ⟨hrec.1, hrec.2.1, fun _ => hrec.2.2.1 rfl, hrec.2.2.2⟩
                          | some p1 =>
                            have hrec := ih (pos + 4 + el) seen' f0 f1 f2 1#8 (some x1) (some p1)
                              (fun _ hx => by cases hx; exact hks.1 x1 rfl)
                              (fun _ hp => by cases hp; exact hks.2.1 p1 rfl)
                            dsimp only
                            cases h2 : chpParseExtsGo bs k (pos + 4 + el) seen' f0 f1 f2 1#8
                                (some x1) (some p1) with
                            | err e => rw [h2] at hrec; exact hrec
                            | ok g0 g1 g2 g3 ox' op' =>
                              rw [h2] at hrec
                              exact ⟨hrec.1, hrec.2.1, fun _ => hrec.2.2.1 rfl,
                                fun _ => hrec.2.2.2 rfl⟩
                  · simp only [he4, Bool.false_eq_true, ↓reduceIte]
                    exact ih (pos + 4 + el) seen' f0 f1 f2 f3 ox op hox hop
    · simp only [hlt, ↓reduceIte]; exact ⟨hox, hop, id, id⟩

public theorem chpParseChCorePure_props (body : List UInt8) :
    match chpParseChCorePure body with
    | .err code => code.toInt < 0
    | .ok cipher sid _ ox op =>
      (cipher = 0x1301#16 ∨ cipher = 0x1302#16 ∨ cipher = 0x1303#16) ∧
      sid.length ≤ 32 ∧
      (∀ x, ox = some x → x.length = 32) ∧
      (∀ p, op = some p → p.length = 65) := by
  unfold chpParseChCorePure
  by_cases h1 : body.length < 42
  · simp only [h1, ↓reduceIte]; decide
  simp only [h1, ↓reduceIte]
  by_cases h2 : beU16 body 0 < 0x0300#16
  · simp only [h2, ↓reduceIte]; decide
  simp only [h2, ↓reduceIte]
  by_cases h3 : (decide ((body.getD 34 0).toNat > 32) ||
      decide (35 + (body.getD 34 0).toNat + 2 > body.length)) = true
  · simp only [h3, ↓reduceIte]; decide
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h3
  let sidLen := (body.getD 34 0).toNat
  let pos0 := 35 + sidLen
  let csLen := (beU16 body pos0).toNat
  let pos1 := pos0 + 2
  by_cases h4 : (decide (csLen < 2) || csLen % 2 != 0 ||
      decide (pos1 + csLen + 1 > body.length)) = true
  · rw [ite_eq_left h4]; dsimp only; decide
  rw [ite_eq_right h4]
  let chosen := chpSelectCipher (chpScanCiphersFrom body pos1 csLen csLen 0 0#8)
  let pos2 := pos1 + csLen
  let compLen := (body.getD pos2 0).toNat
  by_cases h5 : (compLen == 0 || decide (pos2 + 1 + compLen > body.length)) = true
  · rw [ite_eq_left h5]; dsimp only; decide
  rw [ite_eq_right h5]
  let badComp := compLen != 1 || body.getD (pos2 + 1) 0 != 0
  let pos3 := pos2 + 1 + compLen
  by_cases h6 : (pos3 == body.length) = true
  · rw [ite_eq_left h6]; dsimp only; decide
  rw [ite_eq_right h6]
  by_cases h7 : pos3 + 2 > body.length
  · rw [ite_eq_left h7]; dsimp only; decide
  rw [ite_eq_right h7]
  let extsLen := (beU16 body pos3).toNat
  let pos4 := pos3 + 2
  by_cases h8 : (pos4 + extsLen != body.length) = true
  · rw [ite_eq_left h8]; dsimp only; decide
  rw [ite_eq_right h8]
  have hex := chpParseExtsGo_props ((body.drop pos4).take extsLen)
    ((body.drop pos4).take extsLen).length 0 [] 0#8 0#8 0#8 0#8 none none
    (by intro _ h; cases h) (by intro _ h; cases h)
  unfold chpParseExtsPure
  cases hres : chpParseExtsGo ((body.drop pos4).take extsLen)
      ((body.drop pos4).take extsLen).length 0 [] 0#8 0#8 0#8 0#8 none none with
  | err e => rw [hres] at hex; dsimp only at hex ⊢; exact hex
  | ok f0 f1 f2 f3 ox op =>
    rw [hres] at hex; dsimp only at hex ⊢
    by_cases ha : (f0 &&& 2#8 == 0#8) = true
    · rw [ite_eq_left ha]; dsimp only; decide
    rw [ite_eq_right ha]
    by_cases hb : badComp = true
    · rw [ite_eq_left hb]; dsimp only; decide
    rw [ite_eq_right hb]
    by_cases hc : (chosen == 0#16) = true
    · rw [ite_eq_left hc]; dsimp only; decide
    rw [ite_eq_right hc]
    by_cases hd : (f2 == 0#8) = true
    · rw [ite_eq_left hd]; dsimp only; decide
    rw [ite_eq_right hd]
    by_cases he : (f2 &&& 2#8 == 0#8) = true
    · rw [ite_eq_left he]; dsimp only; decide
    rw [ite_eq_right he]
    by_cases hf : (f1 &&& 1#8 == 0#8) = true
    · rw [ite_eq_left hf]; dsimp only; decide
    rw [ite_eq_right hf]
    by_cases hg : (f1 &&& 6#8 == 0#8) = true
    · rw [ite_eq_left hg]; dsimp only; decide
    rw [ite_eq_right hg]
    by_cases hh : (f3 == 0#8) = true
    · rw [ite_eq_left hh]; dsimp only; decide
    rw [ite_eq_right hh]; dsimp only
    refine ⟨?_, ?_, hex.1, hex.2.1⟩
    · simp only [beq_iff_eq] at hc
      dsimp only [chosen] at hc ⊢
      unfold chpSelectCipher at hc ⊢
      let msk := chpScanCiphersFrom body pos1 csLen csLen 0 0#8
      by_cases hm1 : (msk &&& 1#8 != 0#8) = true
      · rw [ite_eq_left hm1]; exact Or.inl rfl
      rw [ite_eq_right hm1] at hc ⊢
      by_cases hm2 : (msk &&& 2#8 != 0#8) = true
      · rw [ite_eq_left hm2]; exact Or.inr (Or.inl rfl)
      rw [ite_eq_right hm2] at hc ⊢
      by_cases hm4 : (msk &&& 4#8 != 0#8) = true
      · rw [ite_eq_left hm4]; exact Or.inr (Or.inr rfl)
      rw [ite_eq_right hm4] at hc
      exact absurd rfl hc
    · rw [List.length_take]; omega

public theorem splitSrvRecordsAux_fuel_mono :
    ∀ f1 f2 (buf : List UInt8), buf.length ≤ f1 → buf.length ≤ f2 →
      splitSrvRecordsAux buf f1 = splitSrvRecordsAux buf f2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 buf h1 _
    have hlt : buf.length < 5 := by omega
    cases f2 <;> simp [splitSrvRecordsAux, hlt]
  | succ k1 ih =>
    intro f2 buf h1 h2
    by_cases hlt : buf.length < 5
    · cases f2 <;> simp [splitSrvRecordsAux, hlt]
    · cases f2 with
      | zero => omega
      | succ k2 =>
        simp only [splitSrvRecordsAux, hlt, ↓reduceIte]
        by_cases hov : (decodeU16BE ((buf.drop 3).take 2)).getD 0 > bsslMaxEncryptedLen
        · simp only [hov, ↓reduceIte]
        · simp only [hov, ↓reduceIte]
          by_cases hgt : 5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0 > buf.length
          · simp only [hgt, ↓reduceIte]
          · simp only [hgt, ↓reduceIte]
            have hdrop : (buf.drop (5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0)).length ≤ k1 ∧
                (buf.drop (5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0)).length ≤ k2 := by
              rw [List.length_drop]; omega
            rw [ih k2 _ hdrop.1 hdrop.2]

/-! ## 6. `#assert_std3` Audits -/

#assert_std3 u8_ofNat_toBitVec
#assert_std3 chp_u16_eval
#assert_std3 fsm_u24_eval
#assert_std3 u16_hi_byte
#assert_std3 u16_lo_byte
#assert_std3 u24_byte_hi
#assert_std3 u24_byte_mid
#assert_std3 u24_byte_lo
#assert_std3 u16BeBytes_eq
#assert_std3 u24BeBytes_eq
#assert_std3 u16BeBytes_length
#assert_std3 u24BeBytes_length
#assert_std3 beU16_toNat_eq_decodeU16BE
#assert_std3 bv32_slt_zext16_false
#assert_std3 bv16_trunc_zext32
#assert_std3 bv8_and2_zext32_ne
#assert_std3 c0ArrToByteList_fromBytes
#assert_std3 c0ArrFromBytes_toByteList
#assert_std3 c0ArrToByteList_zero
#assert_std3 bytes_cons_eq_cell_i8
#assert_std3 bytes_nil_eq_emp
#assert_std3 bytes_append_eq
#assert_std3 bytes_split_n
#assert_std3 bytes_cell1
#assert_std3 cell_i8_eq_bytes
#assert_std3 bytesList_eq
#assert_std3 regionList_eq
#assert_std3 list_splice_id
#assert_std3 sep_of_eq_m
#assert_std3 stackalloc_exit
#assert_std3 stackalloc_exit2
#assert_std3 stackalloc_exit4
#assert_std3 wpRoInd_loop_group
#assert_std3 wpRoInd_intro_disj
#assert_std3 inter_union_empty
#assert_std3 inter_of_union_left
#assert_std3 inter_of_union_right
#assert_std3 at_inter_empty_of_len_eq
#assert_std3 region_inter_empty_of_sep
#assert_std3 sep_preserve_ro_disj
#assert_std3 sep_preserve_ro_disj_reg
#assert_std3 sep_inter_empty_same_region
#assert_std3 inter_symm_empty
#assert_std3 bytesReadable_slice
#assert_std3 bytesReadable_of_disj
#assert_std3 bytesReadableDisj_slice
#assert_std3 bytesReadableDisj_weaken_frame
#assert_std3 load_byte_readable
#assert_std3 bytesReadable_of_two
#assert_std3 bytesReadable_of_three
#assert_std3 recBuffersAlias_false_of_disj
#assert_std3 recBuffersAlias_false_of_sep
#assert_std3 recBuffersAlias_false_of_ro
#assert_std3 ctxPtrValid_hsPtrValid
#assert_std3 ptr_add_ne_zero
#assert_std3 aeadCtxZeroFrom_eq_zeroSslAeadCtx
#assert_std3 srvProtocolMethodRo_loads
#assert_std3 chpHasU16From_fuel_mono
#assert_std3 chpFindKsGo_fuel_mono
#assert_std3 chpFindKsGo_props
#assert_std3 chpParseExtsGo_fuel_mono
#assert_std3 chpParseExtsGo_props
#assert_std3 chpParseChCorePure_props
#assert_std3 splitSrvRecordsAux_fuel_mono

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
