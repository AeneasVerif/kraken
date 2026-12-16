/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_emit_tls13_sh_rec`
(`Proofs.Ssl.Tls13Server.bssl_emit_tls13_sh_rec`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem sh_bit_extract (slh : BitVec 64) :
    let sidLen := (slh &&& 0xff#64).toNat
    let isHrr : Bool := decide (((slh >>> 8) &&& 1#64) ≠ 0#64)
    slh &&& 0xff#64 = BitVec.ofNat 64 sidLen ∧
    BitVec.setWidth 8
      ((slh >>> (BitVec.toNat (BitVec.signExtend 64 8#32) % 64)) &&& 1#64) =
      (if isHrr then 1#8 else 0#8) := by
  refine ⟨?_, ?_⟩
  · simp [BitVec.ofNat_toNat]
  · rw [show BitVec.toNat (BitVec.signExtend 64 8#32) % 64 = 8 from by decide]
    have hle : ((slh >>> 8) &&& 1#64).toNat ≤ 1 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; omega
    by_cases hz : ((slh >>> 8) &&& 1#64) = 0#64
    · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      have h1 : ((slh >>> 8) &&& 1#64).toNat = 1 := by
        have hne : ((slh >>> 8) &&& 1#64).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
        omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
        show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h1 ⊢
      have : (slh.toNat >>> 8 % 2) % 2 ^ 8 = slh.toNat >>> 8 % 2 := Nat.mod_eq_of_lt (by omega)
      rw [this, h1]; rfl

private def shPrefBytes (msgLen : BitVec 16) (bodyLen : BitVec 64) (rand32 sid : List UInt8) :
    List UInt8 :=
  [22, 3, 3] ++ u16BeBytes msgLen ++ [2] ++ u24BeBytes bodyLen ++ [3, 3] ++
    rand32 ++ [UInt8.ofNat sid.length] ++ sid

private theorem shPrefBytes_length (msgLen : BitVec 16) (bodyLen : BitVec 64)
    (rand32 sid : List UInt8) (hrand : rand32.length = 32) :
    (shPrefBytes msgLen bodyLen rand32 sid).length = 44 + sid.length := by
  simp [shPrefBytes, u16BeBytes_length, u24BeBytes_length, hrand]; omega

private theorem sh_region_split_all (p : BitVec 64) (sidLen sufLen : Nat)
    (hsid : sidLen ≤ 32) (hsuf : sufLen ≤ 100) :
    region p (44 + sidLen + sufLen) =
      (region p 1 ⋆ region (p + 1#64) 1 ⋆ region (p + 2#64) 1 ⋆ region (p + 3#64) 2 ⋆
       region (p + 5#64) 1 ⋆ region (p + 6#64) 3 ⋆ region (p + 9#64) 1 ⋆
       region (p + 10#64) 1 ⋆ region (p + 11#64) 32 ⋆ region (p + 43#64) 1 ⋆
       region (p + 44#64) sidLen ⋆ region (p + 44#64 + BitVec.ofNat 64 sidLen) sufLen) := by
  have hsum : ([1, 1, 1, 2, 1, 3, 1, 1, 32, 1, sidLen, sufLen] : List Nat).sum =
      44 + sidLen + sufLen := by simp only [List.sum_cons, List.sum_nil]; omega
  rw [← hsum, ← regionList_eq p _ (by omega)]
  dsimp only [regionList]
  simp only [sep_emp, BitVec.add_assoc, sep_assoc,
    show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl, show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
    show (3#64 : BitVec 64) + 2#64 = 5#64 from rfl, show (5#64 : BitVec 64) + 1#64 = 6#64 from rfl,
    show (6#64 : BitVec 64) + 3#64 = 9#64 from rfl, show (9#64 : BitVec 64) + 1#64 = 10#64 from rfl,
    show (10#64 : BitVec 64) + 1#64 = 11#64 from rfl,
    show (11#64 : BitVec 64) + 32#64 = 43#64 from rfl,
    show (43#64 : BitVec 64) + 1#64 = 44#64 from rfl]

private theorem sh_region_mid (p : BitVec 64) (tailLen : Nat) (ht : tailLen ≤ 80) :
    region p (13 + tailLen) =
      (region p 2 ⋆ region (p + 2#64) 1 ⋆ region (p + 3#64) 2 ⋆ region (p + 5#64) 2 ⋆
       region (p + 7#64) 2 ⋆ region (p + 9#64) 2 ⋆ region (p + 11#64) 2 ⋆
       region (p + 13#64) tailLen) := by
  have hsum : ([2, 1, 2, 2, 2, 2, 2, tailLen] : List Nat).sum = 13 + tailLen := by
    simp only [List.sum_cons, List.sum_nil]; omega
  rw [← hsum, ← regionList_eq p _ (by omega)]
  dsimp only [regionList]
  simp only [sep_emp, BitVec.add_assoc, sep_assoc,
    show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl, show (3#64 : BitVec 64) + 2#64 = 5#64 from rfl,
    show (5#64 : BitVec 64) + 2#64 = 7#64 from rfl, show (7#64 : BitVec 64) + 2#64 = 9#64 from rfl,
    show (9#64 : BitVec 64) + 2#64 = 11#64 from rfl,
    show (11#64 : BitVec 64) + 2#64 = 13#64 from rfl]

private theorem sh_region_tail_hrr (p : BitVec 64) :
    region (p + 13#64) 4 = (region (p + 13#64) 2 ⋆ region (p + 15#64) 2) := by
  have hsum : ([2, 2] : List Nat).sum = 4 := by decide
  rw [← hsum, ← regionList_eq (p + 13#64) _ (by decide)]
  dsimp only [regionList]
  simp only [sep_emp, BitVec.add_assoc, show (13#64 : BitVec 64) + 2#64 = 15#64 from rfl]

private theorem sh_region_tail_sh (p : BitVec 64) (ksLen : Nat) (hks : ksLen ≤ 65) :
    region (p + 13#64) (6 + ksLen) =
      (region (p + 13#64) 2 ⋆ region (p + 15#64) 2 ⋆ region (p + 17#64) 2 ⋆
       region (p + 19#64) ksLen) := by
  have hsum : ([2, 2, 2, ksLen] : List Nat).sum = 6 + ksLen := by
    simp only [List.sum_cons, List.sum_nil]; omega
  rw [← hsum, ← regionList_eq (p + 13#64) _ (by omega)]
  dsimp only [regionList]
  simp only [sep_emp, BitVec.add_assoc, sep_assoc,
    show (13#64 : BitVec 64) + 2#64 = 15#64 from rfl,
    show (15#64 : BitVec 64) + 2#64 = 17#64 from rfl,
    show (17#64 : BitVec 64) + 2#64 = 19#64 from rfl]

private theorem sh_pack_phase1_cells (p : BitVec 64) (msgLen : BitVec 16) (bodyLen : BitVec 64)
    (rand32 sid : List UInt8) (hrand : rand32.length = 32) (hsid : sid.length ≤ 32) :
    (cell (t := i8) p 22#8 ⋆ cell (t := i8) (p + 1#64) 3#8 ⋆ cell (t := i8) (p + 2#64) 3#8 ⋆
     bytes (p + 3#64) (u16BeBytes msgLen) ⋆ cell (t := i8) (p + 5#64) 2#8 ⋆
     bytes (p + 6#64) (u24BeBytes bodyLen) ⋆ cell (t := i8) (p + 9#64) 3#8 ⋆
     cell (t := i8) (p + 10#64) 3#8 ⋆ bytes (p + 11#64) rand32 ⋆
     cell (t := i8) (p + 43#64) (UInt8.ofNat sid.length).toBitVec ⋆ bytes (p + 44#64) sid) =
      bytes p (shPrefBytes msgLen bodyLen rand32 sid) := by
  have hfl : ([[22], [3], [3], u16BeBytes msgLen, [2], u24BeBytes bodyLen,
      [3], [3], rand32, [UInt8.ofNat sid.length], sid] : List (List UInt8)).flatten =
      shPrefBytes msgLen bodyLen rand32 sid := by simp [shPrefBytes, List.append_assoc]
  rw [← hfl, ← bytesList_eq p _ (by rw [hfl, shPrefBytes_length _ _ _ _ hrand]; omega)]
  dsimp only [bytesList]
  simp only [u16BeBytes_length, u24BeBytes_length, hrand, List.length_singleton, cell_i8_eq_bytes,
    BitVec.add_assoc, sep_emp, sep_assoc,
    show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl, show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
    show (3#64 : BitVec 64) + 2#64 = 5#64 from rfl, show (5#64 : BitVec 64) + 1#64 = 6#64 from rfl,
    show (6#64 : BitVec 64) + 3#64 = 9#64 from rfl, show (9#64 : BitVec 64) + 1#64 = 10#64 from rfl,
    show (10#64 : BitVec 64) + 1#64 = 11#64 from rfl,
    show (11#64 : BitVec 64) + 32#64 = 43#64 from rfl,
    show (43#64 : BitVec 64) + 1#64 = 44#64 from rfl]
  rfl

private theorem sh_emit_two_part (grp cipher : BitVec 16) (isHrr : Bool)
    (sid rand32 pubX pubP : List UInt8) :
    let g := if grp == 0x0017#16 then 0x0017#16 else 0x001d#16
    let kp := if g == 0x0017#16 then 65 else 32
    let el := if isHrr then 12 else 14 + kp
    let bl := 40 + sid.length + el
    emitShRecBytes grp cipher isHrr sid rand32 pubX pubP =
      shPrefBytes (BitVec.ofNat 16 (4 + bl)) (BitVec.ofNat 64 bl) rand32 sid ++
      ([u16BeBytes cipher, [0], u16BeBytes (BitVec.ofNat 16 el),
        u16BeBytes 0x002b#16, u16BeBytes 2#16, u16BeBytes 0x0304#16, u16BeBytes 0x0033#16] ++
       if isHrr then [u16BeBytes 2#16, u16BeBytes g]
       else [u16BeBytes (BitVec.ofNat 16 (4 + kp)), u16BeBytes g,
         u16BeBytes (BitVec.ofNat 16 kp), if g == 0x0017#16 then pubP else pubX]).flatten := by
  cases isHrr <;> simp [emitShRecBytes, shPrefBytes, List.append_assoc]

private theorem sh_bytes_eq_pref_list (p : BitVec 64) (bs : List UInt8)
    (msgLen : BitVec 16) (bodyLen : BitVec 64) (rand32 sid : List UInt8)
    (tail : List (List UInt8)) (el : Nat)
    (hsid : sid.length ≤ 32) (hel : el ≤ 100) (hrand : rand32.length = 32)
    (hBlen : bs.length = 5 + (4 + (40 + sid.length + el)))
    (hEmit : bs = shPrefBytes msgLen bodyLen rand32 sid ++ tail.flatten) :
    bytes p bs =
      (bytes p (shPrefBytes msgLen bodyLen rand32 sid) ⋆
        bytesList (p + BitVec.ofNat 64 (44 + sid.length)) tail) := by
  have htl : tail.flatten.length = el + 5 := by
    have h := hEmit ▸ hBlen
    rw [List.length_append, shPrefBytes_length _ _ _ _ hrand] at h; omega
  rw [hEmit, ← bytes_append_eq p _ _ (by rw [← List.length_append, ← hEmit, hBlen]; omega),
    shPrefBytes_length _ _ _ _ hrand, ← bytesList_eq _ _ (by omega)]

private theorem sh_tail_norm (p : BitVec 64) (sidLen k : Nat) (hsid : sidLen ≤ 32) :
    (BitVec.setWidth 8 (BitVec.ofNat 64 sidLen) = (UInt8.ofNat sidLen).toBitVec) ∧
    (40#64 + BitVec.ofNat 64 sidLen + BitVec.ofNat 64 k = BitVec.ofNat 64 (40 + sidLen + k)) ∧
    (p + 5#64 + (4#64 + BitVec.ofNat 64 (40 + sidLen + k)) =
      p + BitVec.ofNat 64 (5 + (4 + (40 + sidLen + k)))) ∧
    (BitVec.setWidth 16 (4#64 + BitVec.ofNat 64 (40 + sidLen + k)) =
      BitVec.ofNat 16 (4 + (40 + sidLen + k))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : sidLen < 256)]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  · simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.add_mod_mod, Nat.mod_add_mod]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 64)]

private theorem load_u16_from_disj {ro : RoState} {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} {len off : Nat} {v : BitVec 16}
    (hlen : bs.length = len) (hfit : off + 2 ≤ len) (hmax : len < 2 ^ 64)
    (hslice : (bs.drop off).take 2 = Int.toBytes 2 v.toInt)
    (hm : (P ⋆ R) m) (hd : BytesReadableDisj ro R m p bs) :
    loadVal (roLoadMem ro.mem m) i16 (p + BitVec.ofNat 64 off) = some v := by
  have hr := bytesReadable_of_disj hm hd
  rcases hr with ⟨F, hmF⟩ | ⟨hdisj, R_ro, hro⟩
  · have h := loadVal_bits_mem_off ro p bs len off 16 v F m hlen hfit hmax hslice hmF
    rwa [bv64_ofInt_eq_ofNat (by omega)] at h
  · have h := loadVal_bits_ro_off ro p bs len off 16 v R_ro m hdisj hlen hfit hmax hslice hro
    rwa [bv64_ofInt_eq_ofNat (by omega)] at h

private theorem sh_pack_hrr_bs (recP pSuf : BitVec 64) (bs : List UInt8)
    (msgLen16 : BitVec 16) (bodyLen64 : BitVec 64) (rand32 sid : List UInt8)
    (cid g : BitVec 16) (extsLen : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hPufOff : pSuf = recP + BitVec.ofNat 64 (44 + sid.length))
    (hSidLe : sid.length ≤ 32) (hElLe : extsLen ≤ 100) (hRandLen : rand32.length = 32)
    (hBlen : bs.length = 5 + (4 + (40 + sid.length + extsLen)))
    (hEmit : bs = shPrefBytes msgLen16 bodyLen64 rand32 sid ++
      [u16BeBytes cid, [0], u16BeBytes (BitVec.ofNat 16 extsLen),
       u16BeBytes 0x002b#16, u16BeBytes 2#16, u16BeBytes 0x0304#16,
       u16BeBytes 0x0033#16, u16BeBytes 2#16, u16BeBytes g].flatten)
    (hm : (bytes recP (shPrefBytes msgLen16 bodyLen64 rand32 sid) ⋆
      bytes pSuf (u16BeBytes cid) ⋆ cell (t := i8) (pSuf + 2#64) 0#8 ⋆
      bytes (pSuf + 3#64) (u16BeBytes (BitVec.ofNat 16 extsLen)) ⋆
      bytes (pSuf + 5#64) (u16BeBytes 0x002b#16) ⋆ bytes (pSuf + 7#64) (u16BeBytes 2#16) ⋆
      bytes (pSuf + 9#64) (u16BeBytes 0x0304#16) ⋆ bytes (pSuf + 11#64) (u16BeBytes 0x0033#16) ⋆
      bytes (pSuf + 13#64) (u16BeBytes 2#16) ⋆ bytes (pSuf + 15#64) (u16BeBytes g) ⋆ R) m) :
    (bytes recP bs ⋆ R) m := by
  have hBsEq : bytes recP bs =
      (bytes recP (shPrefBytes msgLen16 bodyLen64 rand32 sid) ⋆
       bytesList pSuf [u16BeBytes cid, [0], u16BeBytes (BitVec.ofNat 16 extsLen),
         u16BeBytes 0x002b#16, u16BeBytes 2#16, u16BeBytes 0x0304#16, u16BeBytes 0x0033#16,
         u16BeBytes 2#16, u16BeBytes g]) := by
    rw [hPufOff]
    exact sh_bytes_eq_pref_list recP bs msgLen16 bodyLen64 rand32 sid _ extsLen
      hSidLe hElLe hRandLen hBlen hEmit
  simp only [cell_i8_eq_bytes] at hm
  rw [hBsEq]; dsimp only [bytesList]
  simp only [u16BeBytes_length, List.length_singleton, sep_emp, BitVec.add_assoc,
    show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl, show (3#64 : BitVec 64) + 2#64 = 5#64 from rfl,
    show (5#64 : BitVec 64) + 2#64 = 7#64 from rfl, show (7#64 : BitVec 64) + 2#64 = 9#64 from rfl,
    show (9#64 : BitVec 64) + 2#64 = 11#64 from rfl,
    show (11#64 : BitVec 64) + 2#64 = 13#64 from rfl,
    show (13#64 : BitVec 64) + 2#64 = 15#64 from rfl]
  fperm hm

private theorem sh_pack_sh_bs (recP pSuf : BitVec 64) (bs : List UInt8)
    (msgLen16 : BitVec 16) (bodyLen64 : BitVec 64) (rand32 sid pub : List UInt8)
    (cid g : BitVec 16) (extsLen ksPubLen : Nat) (R1 R2 : Mem 64 → Prop) (m : Mem 64)
    (hPufOff : pSuf = recP + BitVec.ofNat 64 (44 + sid.length))
    (hSidLe : sid.length ≤ 32) (hElLe : extsLen ≤ 100) (hRandLen : rand32.length = 32)
    (hBlen : bs.length = 5 + (4 + (40 + sid.length + extsLen)))
    (hEmit : bs = shPrefBytes msgLen16 bodyLen64 rand32 sid ++
      [u16BeBytes cid, [0], u16BeBytes (BitVec.ofNat 16 extsLen),
       u16BeBytes 0x002b#16, u16BeBytes 2#16, u16BeBytes 0x0304#16, u16BeBytes 0x0033#16,
       u16BeBytes (BitVec.ofNat 16 (4 + ksPubLen)), u16BeBytes g,
       u16BeBytes (BitVec.ofNat 16 ksPubLen), pub].flatten)
    (hm : (bytes (pSuf + 19#64) pub ⋆
      (bytes recP (shPrefBytes msgLen16 bodyLen64 rand32 sid) ⋆
       bytes pSuf (u16BeBytes cid) ⋆ cell (t := i8) (pSuf + 2#64) 0#8 ⋆
       bytes (pSuf + 3#64) (u16BeBytes (BitVec.ofNat 16 extsLen)) ⋆
       bytes (pSuf + 5#64) (u16BeBytes 0x002b#16) ⋆ bytes (pSuf + 7#64) (u16BeBytes 2#16) ⋆
       bytes (pSuf + 9#64) (u16BeBytes 0x0304#16) ⋆ bytes (pSuf + 11#64) (u16BeBytes 0x0033#16) ⋆
       bytes (pSuf + 13#64) (u16BeBytes (BitVec.ofNat 16 (4 + ksPubLen))) ⋆
       bytes (pSuf + 15#64) (u16BeBytes g) ⋆
       bytes (pSuf + 17#64) (u16BeBytes (BitVec.ofNat 16 ksPubLen)) ⋆ R1) ⋆ R2) m) :
    (bytes recP bs ⋆ R1 ⋆ R2) m := by
  have hBsEq : bytes recP bs =
      (bytes recP (shPrefBytes msgLen16 bodyLen64 rand32 sid) ⋆
       bytesList pSuf [u16BeBytes cid, [0], u16BeBytes (BitVec.ofNat 16 extsLen),
         u16BeBytes 0x002b#16, u16BeBytes 2#16, u16BeBytes 0x0304#16, u16BeBytes 0x0033#16,
         u16BeBytes (BitVec.ofNat 16 (4 + ksPubLen)), u16BeBytes g,
         u16BeBytes (BitVec.ofNat 16 ksPubLen), pub]) := by
    rw [hPufOff]
    exact sh_bytes_eq_pref_list recP bs msgLen16 bodyLen64 rand32 sid _ extsLen
      hSidLe hElLe hRandLen hBlen hEmit
  simp only [cell_i8_eq_bytes] at hm
  rw [hBsEq]; dsimp only [bytesList]
  simp only [u16BeBytes_length, List.length_singleton, sep_emp, BitVec.add_assoc,
    show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl, show (3#64 : BitVec 64) + 2#64 = 5#64 from rfl,
    show (5#64 : BitVec 64) + 2#64 = 7#64 from rfl, show (7#64 : BitVec 64) + 2#64 = 9#64 from rfl,
    show (9#64 : BitVec 64) + 2#64 = 11#64 from rfl,
    show (11#64 : BitVec 64) + 2#64 = 13#64 from rfl,
    show (13#64 : BitVec 64) + 2#64 = 15#64 from rfl,
    show (15#64 : BitVec 64) + 2#64 = 17#64 from rfl,
    show (17#64 : BitVec 64) + 2#64 = 19#64 from rfl]
  fperm hm

private theorem step_put16_a {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {qArg : Arg Val i64} {vArg : Arg Val i16}
    {q0 : BitVec 64} {v0 : BitVec 16} {k : Tup Val [] → Expr Val Cont rs}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hPut16 : Γ.Has "chp_put_u16" chpPutU16Spec)
    (hq : qArg.val = q0) (hv : vArg.val = v0) (hm : (region q0 2 ⋆ Rest) m)
    (hk : ∀ m', (bytes q0 (u16BeBytes v0) ⋆ Rest) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i16]) (bs := []) "chp_put_u16"
      (qArg, vArg, ()) k) m :=
  ⟨fun _ m' => (bytes q0 (u16BeBytes v0) ⋆ Rest) m', X,
   hPut16 _ m _ X ⟨Rest, by rw [hq]; exact hm, fun _ hm' => by rw [hq, hv] at hm'; exact hm'⟩,
   fun ⟨⟩ m' hm' => hk m' hm', fun _ _ _ _ h => h⟩

private theorem step_put24_a {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {qArg vArg : Arg Val i64}
    {q0 v0 : BitVec 64} {k : Tup Val [] → Expr Val Cont rs}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hPut24 : Γ.Has "chp_put_u24" chpPutU24Spec)
    (hq : qArg.val = q0) (hv : vArg.val = v0) (hm : (region q0 3 ⋆ Rest) m)
    (hk : ∀ m', (bytes q0 (u24BeBytes v0) ⋆ Rest) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := []) "chp_put_u24"
      (qArg, vArg, ()) k) m :=
  ⟨fun _ m' => (bytes q0 (u24BeBytes v0) ⋆ Rest) m', X,
   hPut24 _ m _ X ⟨Rest, by rw [hq]; exact hm, fun _ hm' => by rw [hq, hv] at hm'; exact hm'⟩,
   fun ⟨⟩ m' hm' => hk m' hm', fun _ _ _ _ h => h⟩

private theorem step_memcpy_a {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {dArg sArg nArg : Arg Val i64}
    {d0 s0 : BitVec 64} {srcBs : List UInt8}
    {k : Tup Val [] → Expr Val Cont rs} {F Rtail : Mem 64 → Prop} {m0 m : Mem 64}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hdst : dArg.val = d0) (hsrc : sArg.val = s0) (hlen : srcBs.length = nArg.val.toNat)
    (hm : (region d0 srcBs.length ⋆ F ⋆ Rtail) m)
    (hd : BytesReadableDisj ro Rtail m0 s0 srcBs)
    (hD : m0.inter ro.mem = ∅ → m.inter ro.mem = ∅)
    (hk : ∀ m', (bytes d0 srcBs ⋆ F ⋆ Rtail) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
      (dArg, sArg, nArg, ()) k) m := by
  have hBr : BytesReadableDisj ro (F ⋆ Rtail) m sArg.val srcBs := by
    rw [hsrc]; rcases hd with hR | ⟨hd0, R_ro, hro⟩
    · exact bytesReadableDisj_weaken_frame (ro := ro) (m := m) (P := F) (Or.inl hR)
    · exact Or.inr ⟨hD hd0, R_ro, hro⟩
  exact ⟨fun _ m' => (bytes d0 srcBs ⋆ F ⋆ Rtail) m', X,
    hMemcpy _ m _ X (Or.inr (Or.inr ⟨srcBs, F ⋆ Rtail, hlen,
      by rw [hdst, ← hlen]; fperm hm, hBr, fun _ hm' => by
        rw [hdst] at hm'; change (bytes d0 srcBs ⋆ (F ⋆ Rtail)) _ at hm'; fperm hm'⟩)),
    fun ⟨⟩ m' hm' => hk m' hm', fun _ _ _ _ h => h⟩

private theorem join_group_sh {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {as : List Ty} {Q : Post rs} {X : XPost}
    {body : Tup Cont [as] → Tup Val as → Expr Val Cont rs}
    {entry : Tup Cont [as] → Expr Val Cont rs} {m : Mem 64}
    (P : Tup Val as → Mem 64 → Prop)
    (hbody : ∀ (Js : Tup Cont [as]) xs m', P xs m' → wpRoInd ro Γ Ψ Q X (body Js xs) m')
    (hentry : ∀ (Js : Tup Cont [as]), (∀ xs m', P xs m' → Js.fst xs m') →
      wpRoInd ro Γ Ψ Q X (entry Js) m) :
    wpRoInd ro Γ Ψ Q X (.group (fun Js => Blocks.cons (body Js) Blocks.nil) entry) m := by
  dsimp only [wpRoInd]; intro Js hc
  exact hentry Js fun xs m' hP => hc.1 xs m' (hbody Js xs m' hP)

private theorem store_region_byte {p : BitVec 64} {v : BitVec 8} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 1 ⋆ F) m) :
    storeOk m i8 p ∧ (cell (t := i8) p v ⋆ F) (storeMem m i8 p v) := by
  obtain ⟨bs, hbs, hm'⟩ := region_sep_elim hm
  match bs, hbs with
  | [b], _ =>
    have hc : (cell (t := i8) p b.toBitVec ⋆ F) m := by
      change (bytes p [b] ⋆ F) m at hm'
      rwa [← cell_i8_eq_bytes] at hm'
    exact store_cell (t := i8) (a := p) (v := v) (by decide) hc

private theorem step_jnz_false {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {b : Bool} {e1 e2 : Expr Val Cont rs} {m : Mem 64}
    (hb : b = false) (hk : wpRoInd ro Γ Ψ Q X e2 m) :
    wpRoInd ro Γ Ψ Q X (.jnz (Arg.var b) e1 e2) m := by
  rw [hb]; dsimp only [wpRoInd, Arg.val]; exact ⟨fun h => Bool.noConfusion h, fun _ => hk⟩

private theorem step_jnz_true {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {b : Bool} {e1 e2 : Expr Val Cont rs} {m : Mem 64}
    (hb : b = true) (hk : wpRoInd ro Γ Ψ Q X e1 m) :
    wpRoInd ro Γ Ψ Q X (.jnz (Arg.var b) e1 e2) m := by
  rw [hb]; dsimp only [wpRoInd, Arg.val]; exact ⟨fun _ => hk, fun h => Bool.noConfusion h⟩

private theorem step_store_byte_a {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {aArg : Arg Val i64} {vArg : Arg Val i8}
    {a0 : BitVec 64} {v0 : BitVec 8} {k : Expr Val Cont rs}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (ha : aArg.val = a0) (hv : vArg.val = v0) (hm : (region a0 1 ⋆ Rest) m)
    (hk : ∀ m', (cell (t := i8) a0 v0 ⋆ Rest) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i8) vArg aArg k) m := by
  have hst := store_region_byte (p := aArg.val) (v := vArg.val) (by rw [ha]; exact hm)
  exact ⟨hst.1, hk _ (by rw [← ha, ← hv]; exact hst.2)⟩

private theorem step_store_i64_a {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {aArg vArg : Arg Val i64}
    {a0 vOld v0 : BitVec 64} {k : Expr Val Cont rs}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (ha : aArg.val = a0) (hv : vArg.val = v0) (hm : (cell (t := i64) a0 vOld ⋆ Rest) m)
    (hk : ∀ m', (cell (t := i64) a0 v0 ⋆ Rest) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) vArg aArg k) m := by
  have hst := store_cell (t := i64) (a := aArg.val) (v := vArg.val) (by decide)
    (by rw [ha]; exact hm)
  exact ⟨hst.1, hk _ (by rw [← ha, ← hv]; exact hst.2)⟩

private theorem sh_body_exec (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPut16 : Γ.Has "chp_put_u16" chpPutU16Spec)
    (hPut24 : Γ.Has "chp_put_u24" chpPutU24Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hsPtr sidPtr slh randPtr outWire outPosPtr pos0 recP pSuf : BitVec 64)
    (hs : SSL_HANDSHAKE) (sid rand32 bs : List UInt8)
    (isHrr : Bool) (g msgLen16 : BitVec 16) (bodyLen64 : BitVec 64)
    (ksPubLen extsLen tailLen sufLen : Nat) (m mRtail : Mem 64)
    (hHsNN : hsPtr ≠ 0#64) (hRandNN : randPtr ≠ 0#64) (hOutNN : outWire ≠ 0#64)
    (hPosNN : outPosPtr ≠ 0#64) (hSidLe : sid.length ≤ 32)
    (hSidNN : 0 < sid.length → sidPtr ≠ 0#64)
    (hSidLen : sid.length = (slh &&& 0xff#64).toNat) (hRandLen : rand32.length = 32)
    (hRecEq : recP = outWire + pos0)
    (hPufEq : pSuf = recP + 44#64 + BitVec.ofNat 64 sid.length)
    (hPufOff : pSuf = recP + BitVec.ofNat 64 (44 + sid.length))
    (hG17 : hs.selected_group = 0x0017#16 → g = 0x0017#16)
    (hG1d : hs.selected_group ≠ 0x0017#16 → g = 0x001d#16)
    (hKs65 : g = 0x0017#16 → ksPubLen = 65)
    (hKs32 : g ≠ 0x0017#16 → ksPubLen = 32 ∧ g = 0x001d#16)
    (hEx12 : isHrr = true → extsLen = 12) (hExSh : isHrr = false → extsLen = 14 + ksPubLen)
    (hTl4 : isHrr = true → tailLen = 4) (hTlSh : isHrr = false → tailLen = 6 + ksPubLen)
    (hSuf13 : sufLen = 13 + tailLen) (hTailLe : tailLen ≤ 80) (hElLe : extsLen ≤ 100)
    (hKsLe : ksPubLen ≤ 65) (hMsgEq : msgLen16 = BitVec.ofNat 16 (4 + (40 + sid.length + extsLen)))
    (hBodyEq : bodyLen64 = BitVec.ofNat 64 (40 + sid.length + extsLen))
    (hBlen : bs.length = 5 + (4 + (40 + sid.length + extsLen)))
    (hAnd : slh &&& 0xff#64 = BitVec.ofNat 64 sid.length)
    (hHrrBit : BitVec.setWidth 8
      ((slh >>> (BitVec.toNat (BitVec.signExtend 64 8#32) % 64)) &&& 1#64) =
      if isHrr then 1#8 else 0#8)
    (hLoadGrp : loadVal (roLoadMem ro.mem m) i16 (hsPtr + 2456#64) = some hs.selected_group)
    (hLoadCid : ∀ mC, (region recP bs.length ⋆ cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail) mC →
      loadVal (roLoadMem ro.mem mC) i16 (hsPtr + 8#64) = some hs.cipher_id)
    (hDisjOfRec : ∀ mC, (region recP bs.length ⋆ cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail) mC →
      m.inter ro.mem = ∅ → mC.inter ro.mem = ∅)
    (hRandBr' : BytesReadableDisj ro (Eq mRtail) m randPtr rand32)
    (hSidBr' : 0 < sid.length → BytesReadableDisj ro (Eq mRtail) m sidPtr sid)
    (hPubXBr : BytesReadableDisj ro (Eq mRtail) m (hsPtr + 2136#64)
      (c0ArrToByteList hs.ecdhe_public))
    (hPubPBr : BytesReadableDisj ro (Eq mRtail) m (hsPtr + 2464#64)
      (c0ArrToByteList hs.ecdhe_public_p256))
    (hmEq : (region recP bs.length ⋆ cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail) m)
    (hRegSp : region recP bs.length =
      (region recP 1 ⋆ region (recP + 1#64) 1 ⋆ region (recP + 2#64) 1 ⋆
       region (recP + 3#64) 2 ⋆ region (recP + 5#64) 1 ⋆ region (recP + 6#64) 3 ⋆
       region (recP + 9#64) 1 ⋆ region (recP + 10#64) 1 ⋆ region (recP + 11#64) 32 ⋆
       region (recP + 43#64) 1 ⋆ region (recP + 44#64) sid.length ⋆ region pSuf sufLen))
    (hRecSplit2 : region recP bs.length = (region recP (44 + sid.length) ⋆ region pSuf sufLen))
    (hEmitHrr : isHrr = true → bs = shPrefBytes msgLen16 bodyLen64 rand32 sid ++
      [u16BeBytes hs.cipher_id, [0], u16BeBytes (BitVec.ofNat 16 extsLen),
       u16BeBytes 0x002b#16, u16BeBytes 2#16, u16BeBytes 0x0304#16,
       u16BeBytes 0x0033#16, u16BeBytes 2#16, u16BeBytes g].flatten)
    (hEmitSh : isHrr = false → bs = shPrefBytes msgLen16 bodyLen64 rand32 sid ++
      [u16BeBytes hs.cipher_id, [0], u16BeBytes (BitVec.ofNat 16 extsLen),
       u16BeBytes 0x002b#16, u16BeBytes 2#16, u16BeBytes 0x0304#16, u16BeBytes 0x0033#16,
       u16BeBytes (BitVec.ofNat 16 (4 + ksPubLen)), u16BeBytes g,
       u16BeBytes (BitVec.ofNat 16 ksPubLen),
       if g == 0x0017#16 then c0ArrToByteList hs.ecdhe_public_p256
       else c0ArrToByteList hs.ecdhe_public].flatten)
    (Q : Post [i32]) (X : XPost)
    (hQEq : ∀ m', (Eq (bs.At recP) ⋆
      cell (t := i64) outPosPtr (pos0 + BitVec.ofNat 64 bs.length) ⋆ Eq mRtail) m' →
      Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_emit_tls13_sh_rec_body
      (hsPtr, sidPtr, slh, randPtr, outWire, outPosPtr, ()) m Q X := by
  have hNorm := sh_tail_norm pos0 sid.length extsLen hSidLe
  have hEx16 : BitVec.setWidth 16 (BitVec.ofNat 64 extsLen) = BitVec.ofNat 16 extsLen := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : extsLen < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : extsLen < 2 ^ 64)]
  have hPrefLen := shPrefBytes_length msgLen16 bodyLen64 rand32 sid hRandLen
  have hAnd2 : slh &&& 255 = BitVec.ofNat 64 sid.length := hAnd
  have hHrrBit2 : BitVec.setWidth 8
      (slh >>> ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64) &&& (1 : BitVec 64)) =
      if isHrr then 1#8 else 0#8 := hHrrBit
  have hS1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := rfl
  have hS2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := rfl
  have hS3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := rfl
  have hS4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := rfl
  have hS5 : BitVec.signExtend 64 (5 : BitVec 32) = 5#64 := rfl
  have hS6 : BitVec.signExtend 64 (6 : BitVec 32) = 6#64 := rfl
  have hS38 : BitVec.signExtend 64 (38 : BitVec 32) = 38#64 := rfl
  have hS39 : BitVec.signExtend 64 (39 : BitVec 32) = 39#64 := rfl
  dsimp only [Func.wpRoInd, bssl_emit_tls13_sh_rec_body]
  fsteps_straight
  refine step_jnz_false (by dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; simp [hHsNN]) ?_
  fsteps_straight
  refine step_jnz_false (by dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; simp [hRandNN]) ?_
  fsteps_straight
  refine step_jnz_false (by dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; simp [hOutNN]) ?_
  fsteps_straight
  refine step_jnz_false (by dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; simp [hPosNN]) ?_
  fsteps_straight
  refine step_jnz_false (by
    dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
    rw [hAnd2, BitVec.ult]; simp only [BitVec.toNat_ofNat,
      show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega : sid.length < 2 ^ 64)]
    exact decide_eq_false (by omega)) ?_
  fsteps_straight
  refine join_group_sh (as := []) (fun _ m1 => m1 = m) ?_ (fun Js hJ => by
    by_cases h0 : sid.length = 0
    · fsteps_straight
      refine step_jnz_false (by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]; rw [hAnd2, h0]; rfl) ?_
      exact hJ () m rfl
    · have hne := hSidNN (Nat.pos_of_ne_zero h0)
      fsteps_straight
      refine step_jnz_true (by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
        rw [hAnd2, BitVec.ult]; simp only [BitVec.toNat_ofNat,
          show (0 : BitVec 64).toNat = 0 from rfl,
          Nat.mod_eq_of_lt (by omega : sid.length < 2 ^ 64)]
        exact decide_eq_true (Nat.pos_of_ne_zero h0)) ?_
      fsteps_straight
      refine step_jnz_false (by dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; simp [hne]) ?_
      exact hJ () m rfl)
  rintro _ ⟨⟩ m1 hm1; subst m1
  fsteps_straight
  refine join_group_sh (as := [i32]) (fun r m1 => r = (g.setWidth 32, ()) ∧ m1 = m) ?_ ?_
  · rintro _ ⟨vGrp, ⟨⟩⟩ m1 ⟨hvGrp, hm1⟩; subst m1; cases hvGrp
    fsteps_straight
    refine join_group_sh (as := [i64])
      (fun r m1 => r = (BitVec.ofNat 64 ksPubLen, ()) ∧ m1 = m) ?_ ?_
    · rintro _ ⟨vKs, ⟨⟩⟩ m1 ⟨hvKs, hm1⟩; subst m1; cases hvKs
      fsteps_straight
      refine join_group_sh (as := [i64])
        (fun r m1 => r = (BitVec.ofNat 64 extsLen, ()) ∧ m1 = m) ?_ ?_
      · rintro _ ⟨vEx, ⟨⟩⟩ m1 ⟨hvEx, hm1⟩; subst m1; cases hvEx
        have hmSp : (region recP 1 ⋆ region (recP + 1#64) 1 ⋆
            region (recP + 2#64) 1 ⋆ region (recP + 3#64) 2 ⋆
            region (recP + 5#64) 1 ⋆ region (recP + 6#64) 3 ⋆
            region (recP + 9#64) 1 ⋆ region (recP + 10#64) 1 ⋆
            region (recP + 11#64) 32 ⋆ region (recP + 43#64) 1 ⋆
            region (recP + 44#64) sid.length ⋆ region pSuf sufLen ⋆
            cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail) m := by
          rw [hRegSp] at hmEq; fperm hmEq
        clear hmEq
        have hLoadPos : loadVal (roLoadMem ro.mem m) i64 outPosPtr = some pos0 :=
          loadVal_roLoadMem_of_mem (ro := ro.mem)
            (loadVal_cell (t := i64) (a := outPosPtr) (v := pos0) (by decide) (by fperm hmSp))
        fsteps_straight; refine ⟨pos0, hLoadPos, ?_⟩
        fsteps_straight; refine step_store_byte_a (a0 := recP) (v0 := 22#8)
          (by dsimp only [lift2, Arg.val]; rw [← hRecEq]; simp) rfl (by fperm hmSp) fun m1 hm1 => ?_
        fsteps_straight; refine step_store_byte_a (a0 := recP + 1#64) (v0 := 3#8)
          (by dsimp only [lift2, Arg.val]; rw [← hRecEq, hS1]) rfl (by fperm hm1) fun m2 hm2 => ?_
        fsteps_straight; refine step_store_byte_a (a0 := recP + 2#64) (v0 := 3#8)
          (by dsimp only [lift2, Arg.val]; rw [← hRecEq, hS2]) rfl (by fperm hm2) fun m3 hm3 => ?_
        fsteps_straight; refine step_put16_a (q0 := recP + 3#64) (v0 := msgLen16) hPut16
          (by dsimp only [lift2, Arg.val]; rw [← hRecEq, hS3])
          (by dsimp only [lift2, Arg.val]; rw [hAnd2, show (40 : BitVec 64) = 40#64 from rfl,
                show (4 : BitVec 64) = 4#64 from rfl, hNorm.2.1, hNorm.2.2.2, ← hMsgEq])
          (by fperm hm3) fun m4 hm4 => ?_
        fsteps_straight; refine step_store_byte_a (a0 := recP + 5#64) (v0 := 2#8)
          (by dsimp only [lift2, Arg.val]; rw [← hRecEq, hS5]; simp) rfl
          (by fperm hm4) fun m5 hm5 => ?_
        fsteps_straight; refine step_put24_a (q0 := recP + 6#64) (v0 := bodyLen64) hPut24
          (by dsimp only [lift2, Arg.val]; rw [← hRecEq, hS5, hS1, BitVec.add_assoc]; rfl)
          (by dsimp only [lift2, Arg.val]; rw [hAnd2, show (40 : BitVec 64) = 40#64 from rfl,
                hNorm.2.1, ← hBodyEq])
          (by fperm hm5) fun m6 hm6 => ?_
        fsteps_straight; refine step_store_byte_a (a0 := recP + 9#64) (v0 := 3#8)
          (by dsimp only [lift2, Arg.val]; rw [← hRecEq, hS5, hS4, BitVec.add_assoc]; rfl) rfl
          (by fperm hm6) fun m7 hm7 => ?_
        fsteps_straight; refine step_store_byte_a (a0 := recP + 10#64) (v0 := 3#8)
          (by dsimp only [lift2, Arg.val]; rw [← hRecEq, hS5, BitVec.add_assoc]; rfl) rfl
          (by fperm hm7) fun m8 hm8 => ?_
        have hD8 : m.inter ro.mem = ∅ → m8.inter ro.mem = ∅ :=
          hDisjOfRec m8 (by
            have _ := u16BeBytes_length msgLen16; have _ := u24BeBytes_length bodyLen64
            rw [hRegSp]; framecalc using hm8)
        fsteps_straight
        refine step_memcpy_a (d0 := recP + 11#64) (s0 := randPtr) (srcBs := rand32)
          (Rtail := Eq mRtail) hMemcpy
          (by dsimp only [lift2, Arg.val]; rw [← hRecEq, hS5, hS6, BitVec.add_assoc]; rfl) rfl
          (by simpa using hRandLen)
          (by rw [hRandLen]; change (region (recP + 11#64) 32 ⋆ _ ⋆ _) m8; fperm hm8)
          hRandBr' hD8 fun m9 hm9 => ?_
        fsteps_straight
        refine step_store_byte_a (a0 := recP + 43#64) (v0 := (UInt8.ofNat sid.length).toBitVec)
          (by dsimp only [lift2, Arg.val]; rw [← hRecEq, hS5, hS38, BitVec.add_assoc]; rfl)
          (by dsimp only [lift2, Arg.val]; rw [hAnd2, hNorm.1])
          (by fperm hm9) fun m10 hm10 => ?_
        fsteps_straight
        refine join_group_sh (as := []) (fun _ m11 =>
          (bytes recP (shPrefBytes msgLen16 bodyLen64 rand32 sid) ⋆
           region pSuf sufLen ⋆ cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail) m11) ?_ ?_
        · rintro _ ⟨⟩ m11 hm11
          have hm11Reg : (region recP bs.length ⋆
              cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail) m11 := by
            rw [hRecSplit2]; framecalc using hm11
          fsteps_straight
          refine ⟨hs.cipher_id, hLoadCid m11 hm11Reg, ?_⟩
          rw [hSuf13, sh_region_mid pSuf tailLen hTailLe] at hm11
          have hPufK : ∀ k : BitVec 64,
              outWire + pos0 + BitVec.signExtend 64 (5 : BitVec 32) +
                ((39 : BitVec 64) + (slh &&& 255) + k) = pSuf + k := by
            intro k; rw [hAnd2, hS5, hPufEq, ← hRecEq]; simp only [BitVec.add_assoc]
            rw [← BitVec.add_assoc 5#64 (39 : BitVec 64),
              show (5#64 : BitVec 64) + (39 : BitVec 64) = 44#64 from rfl]
          have hPuf0 : outWire + pos0 + BitVec.signExtend 64 (5 : BitVec 32) +
              ((39 : BitVec 64) + (slh &&& 255)) = pSuf := by
            have := hPufK 0#64; simpa [BitVec.add_zero] using this
          have hPuf5 : outWire + pos0 + BitVec.signExtend 64 (5 : BitVec 32) +
              ((39 : BitVec 64) + (slh &&& 255) + 5) = pSuf + 5#64 := hPufK 5#64
          have hPuf11 : outWire + pos0 + BitVec.signExtend 64 (5 : BitVec 32) +
              ((39 : BitVec 64) + (slh &&& 255) + 5 + 6) = pSuf + 11#64 := by
            rw [hAnd2, hS5, hPufEq, ← hRecEq]; simp only [BitVec.add_assoc]
            rw [← BitVec.add_assoc 5#64 (39 : BitVec 64),
              show (5#64 : BitVec 64) + (39 : BitVec 64) = 44#64 from rfl,
              show (5 : BitVec 64) + (6 : BitVec 64) = 11#64 from rfl]
          fsteps_straight; refine step_put16_a (q0 := pSuf) (v0 := hs.cipher_id) hPut16
            (by dsimp only [lift2, Arg.val]; exact hPuf0) rfl (by fperm hm11) fun m12 hm12 => ?_
          fsteps_straight; refine step_store_byte_a (a0 := pSuf + 2#64) (v0 := 0#8)
            (by dsimp only [lift2, Arg.val]; exact hPufK 2#64) rfl
            (by fperm hm12) fun m13 hm13 => ?_
          fsteps_straight
          refine step_put16_a (q0 := pSuf + 3#64) (v0 := BitVec.ofNat 16 extsLen) hPut16
            (by dsimp only [lift2, Arg.val]; rw [hPuf0]; rfl)
            (by dsimp only [lift2, Arg.val]; exact hEx16) (by fperm hm13) fun m14 hm14 => ?_
          fsteps_straight; refine step_put16_a (q0 := pSuf + 5#64) (v0 := 0x002b#16) hPut16
            (by dsimp only [lift2, Arg.val]; exact hPuf5) rfl (by fperm hm14) fun m15 hm15 => ?_
          fsteps_straight; refine step_put16_a (q0 := pSuf + 7#64) (v0 := 2#16) hPut16
            (by dsimp only [lift2, Arg.val]; rw [hPuf5, BitVec.add_assoc]; rfl) rfl
            (by fperm hm15) fun m16 hm16 => ?_
          fsteps_straight; refine step_put16_a (q0 := pSuf + 9#64) (v0 := 0x0304#16) hPut16
            (by dsimp only [lift2, Arg.val]; rw [hPuf5, BitVec.add_assoc]; rfl) rfl
            (by fperm hm16) fun m17 hm17 => ?_
          fsteps_straight; refine step_put16_a (q0 := pSuf + 11#64) (v0 := 0x0033#16) hPut16
            (by dsimp only [lift2, Arg.val]; exact hPuf11) rfl (by fperm hm17) fun m18 hm18 => ?_
          fsteps_straight
          refine join_group_sh (as := []) (fun _ mFin =>
            (bytes recP bs ⋆ cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail) mFin) ?_ ?_
          · rintro _ ⟨⟩ mFin hmFin
            fsteps_straight
            refine ⟨pos0, loadVal_roLoadMem_of_mem (ro := ro.mem)
              (loadVal_cell (t := i64) (a := outPosPtr) (v := pos0) (by decide) (by fperm hmFin)),
              ?_⟩
            fsteps_straight
            refine step_store_i64_a (a0 := outPosPtr) (vOld := pos0)
              (v0 := pos0 + BitVec.ofNat 64 bs.length)
              (Rest := bytes recP bs ⋆ Eq mRtail) ?_ ?_ ?_ fun mEnd hmEnd => ?_
            · rfl
            · dsimp only [lift2, Arg.val]
              rw [hAnd2, show (40 : BitVec 64) = 40#64 from rfl,
                show (4 : BitVec 64) = 4#64 from rfl, show (5 : BitVec 64) = 5#64 from rfl,
                hNorm.2.1, hNorm.2.2.1, ← hBlen]
            · fperm hmFin
            · fsteps_straight
              exact hQEq mEnd (by dsimp only [bytes] at hmEnd; fperm hmEnd)
          · intro JsH hJH
            by_cases hhrr : isHrr = true
            · rw [hTl4 hhrr, sh_region_tail_hrr pSuf] at hm18
              fsteps_straight
              refine step_jnz_true (by
                dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
                rw [hHrrBit2, hhrr]; rfl) ?_
              fsteps_straight
              refine step_put16_a (q0 := pSuf + 13#64) (v0 := 2#16) hPut16
                (by dsimp only [lift2, Arg.val]; rw [hPuf11, BitVec.add_assoc]; rfl) rfl
                (by fperm hm18) fun m19 hm19 => ?_
              fsteps_straight
              refine step_put16_a (q0 := pSuf + 15#64) (v0 := g) hPut16
                (by dsimp only [lift2, Arg.val]; rw [hPuf11, BitVec.add_assoc]; rfl)
                (by dsimp only [Arg.val]; exact bv16_trunc_zext32 g)
                (by fperm hm19) fun m20 hm20 => ?_
              fsteps_straight
              exact hJH () m20 (by
                have hpk := sh_pack_hrr_bs recP pSuf bs msgLen16 bodyLen64 rand32 sid
                  hs.cipher_id g extsLen (cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail) m20 hPufOff
                  hSidLe hElLe hRandLen hBlen (hEmitHrr hhrr) (by fperm hm20)
                fperm hpk)
            · have hhrrF : isHrr = false := Bool.eq_false_iff.mpr hhrr
              rw [hTlSh hhrrF, sh_region_tail_sh pSuf ksPubLen hKsLe] at hm18
              fsteps_straight
              refine step_jnz_false (by
                dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
                rw [hHrrBit2, hhrrF]; rfl) ?_
              fsteps_straight
              refine step_put16_a (q0 := pSuf + 13#64) (v0 := BitVec.ofNat 16 (4 + ksPubLen)) hPut16
                (by dsimp only [lift2, Arg.val]; rw [hPuf11, BitVec.add_assoc]; rfl)
                (by dsimp only [lift2, Arg.val]; apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
                      show (4 : BitVec 64).toNat = 4 from rfl]; omega)
                (by fperm hm18) fun m19 hm19 => ?_
              fsteps_straight
              refine step_put16_a (q0 := pSuf + 15#64) (v0 := g) hPut16
                (by dsimp only [lift2, Arg.val]; rw [hPuf11, BitVec.add_assoc]; rfl)
                (by dsimp only [Arg.val]; exact bv16_trunc_zext32 g)
                (by fperm hm19) fun m20 hm20 => ?_
              fsteps_straight
              refine step_put16_a (q0 := pSuf + 17#64) (v0 := BitVec.ofNat 16 ksPubLen) hPut16
                (by dsimp only [lift2, Arg.val]; rw [hPuf11, BitVec.add_assoc]; rfl)
                (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
                (by fperm hm20) fun m21 hm21 => ?_
              have hD21 : m.inter ro.mem = ∅ → m21.inter ro.mem = ∅ :=
                hDisjOfRec m21 (by
                  have _ := u16BeBytes_length hs.cipher_id
                  have _ := u16BeBytes_length (BitVec.ofNat 16 extsLen)
                  have _ := u16BeBytes_length 0x002b#16; have _ := u16BeBytes_length 2#16
                  have _ := u16BeBytes_length 0x0304#16; have _ := u16BeBytes_length 0x0033#16
                  have _ := u16BeBytes_length (BitVec.ofNat 16 (4 + ksPubLen))
                  have _ := u16BeBytes_length g
                  have _ := u16BeBytes_length (BitVec.ofNat 16 ksPubLen)
                  rw [hRecSplit2, hSuf13, sh_region_mid pSuf tailLen hTailLe,
                    hTlSh hhrrF, sh_region_tail_sh pSuf ksPubLen hKsLe]
                  framecalc using hm21)
              let F21 : Mem 64 → Prop :=
                bytes recP (shPrefBytes msgLen16 bodyLen64 rand32 sid) ⋆
                bytes pSuf (u16BeBytes hs.cipher_id) ⋆ cell (t := i8) (pSuf + 2#64) 0#8 ⋆
                bytes (pSuf + 3#64) (u16BeBytes (BitVec.ofNat 16 extsLen)) ⋆
                bytes (pSuf + 5#64) (u16BeBytes 0x002b#16) ⋆
                bytes (pSuf + 7#64) (u16BeBytes 2#16) ⋆
                bytes (pSuf + 9#64) (u16BeBytes 0x0304#16) ⋆
                bytes (pSuf + 11#64) (u16BeBytes 0x0033#16) ⋆
                bytes (pSuf + 13#64) (u16BeBytes (BitVec.ofNat 16 (4 + ksPubLen))) ⋆
                bytes (pSuf + 15#64) (u16BeBytes g) ⋆
                bytes (pSuf + 17#64) (u16BeBytes (BitVec.ofNat 16 ksPubLen)) ⋆
                cell (t := i64) outPosPtr pos0
              have hm21F : (region (pSuf + 19#64) ksPubLen ⋆ F21 ⋆ Eq mRtail) m21 := by
                dsimp only [F21]; fperm hm21
              clear hm21
              fsteps_straight
              refine join_group_sh (as := []) (fun _ m22 =>
                (bytes recP bs ⋆ cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail) m22)
                (fun _ _ m22 hm22 => hJH () m22 hm22) (fun JsG hJG => by
                  by_cases hg17 : g = 0x0017#16
                  · have hkp65 := hKs65 hg17
                    fsteps_straight
                    refine step_jnz_true (by
                      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; rw [hg17]; rfl) ?_
                    fsteps_straight
                    refine step_memcpy_a (d0 := pSuf + 19#64) (s0 := hsPtr + 2464#64)
                      (srcBs := c0ArrToByteList hs.ecdhe_public_p256) (F := F21)
                      (Rtail := Eq mRtail) hMemcpy
                      (by dsimp only [lift2, Arg.val]; rw [hPuf11, BitVec.add_assoc]; rfl)
                      (by dsimp only [lift2, Arg.val]
                          simp only [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl,
                            BitVec.add_zero]; rfl)
                      (by simp [c0ArrToByteList_length])
                      (by simp only [c0ArrToByteList_length]; rw [hkp65] at hm21F; exact hm21F)
                      hPubPBr hD21 fun m22 hm22 => ?_
                    fsteps_straight
                    have hEm := hEmitSh hhrrF; simp only [hg17, beq_self_eq_true, ↓reduceIte] at hEm
                    exact hJG () m22 (sh_pack_sh_bs recP pSuf bs msgLen16 bodyLen64 rand32 sid
                      (c0ArrToByteList hs.ecdhe_public_p256) hs.cipher_id g extsLen ksPubLen
                      (cell (t := i64) outPosPtr pos0) (Eq mRtail) m22
                      hPufOff hSidLe hElLe hRandLen hBlen (by rw [hg17]; exact hEm) hm22)
                  · obtain ⟨hkp32, hg1d⟩ := hKs32 hg17
                    fsteps_straight
                    refine step_jnz_false (by
                      dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; rw [hg1d]; rfl) ?_
                    fsteps_straight
                    refine step_memcpy_a (d0 := pSuf + 19#64) (s0 := hsPtr + 2136#64)
                      (srcBs := c0ArrToByteList hs.ecdhe_public) (F := F21)
                      (Rtail := Eq mRtail) hMemcpy
                      (by dsimp only [lift2, Arg.val]; rw [hPuf11, BitVec.add_assoc]; rfl)
                      (by dsimp only [lift2, Arg.val]
                          simp only [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl,
                            BitVec.add_zero]; rfl)
                      (by simp [c0ArrToByteList_length])
                      (by simp only [c0ArrToByteList_length]; rw [hkp32] at hm21F; exact hm21F)
                      hPubXBr hD21 fun m22 hm22 => ?_
                    fsteps_straight
                    have hEm := hEmitSh hhrrF
                    simp only [hg1d, show (0x001d#16 == 0x0017#16) = false from rfl,
                      Bool.false_eq_true, ↓reduceIte] at hEm
                    exact hJG () m22 (sh_pack_sh_bs recP pSuf bs msgLen16 bodyLen64 rand32 sid
                      (c0ArrToByteList hs.ecdhe_public) hs.cipher_id g extsLen ksPubLen
                      (cell (t := i64) outPosPtr pos0) (Eq mRtail) m22
                      hPufOff hSidLe hElLe hRandLen hBlen (by rw [hg1d]; exact hEm) hm22))
        · intro JsSid hJSid
          by_cases hsid0 : sid.length = 0
          · have hsn : sid = [] := List.eq_nil_of_length_eq_zero hsid0
            fsteps_straight
            refine step_jnz_false (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]; rw [hAnd2, hsid0]; rfl) ?_
            fsteps_straight
            refine hJSid () m10 ?_
            rw [← sh_pack_phase1_cells recP msgLen16 bodyLen64 rand32 sid hRandLen hSidLe,
              hsn, bytes_nil_eq_emp]
            simp only [hsn, List.length_nil, region_zero] at *; framecalc using hm10
          · have hSidPos : 0 < sid.length := Nat.pos_of_ne_zero hsid0
            have hD10 : m.inter ro.mem = ∅ → m10.inter ro.mem = ∅ :=
              hDisjOfRec m10 (by
                have _ := u16BeBytes_length msgLen16; have _ := u24BeBytes_length bodyLen64
                rw [hRegSp]; framecalc using hm10)
            fsteps_straight
            refine step_jnz_true (by
              dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]
              rw [hAnd2, BitVec.ult, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl,
                Nat.mod_eq_of_lt (by omega : sid.length < 2 ^ 64)]
              exact decide_eq_true hSidPos) ?_
            fsteps_straight
            refine step_memcpy_a (d0 := recP + 44#64) (s0 := sidPtr) (srcBs := sid)
              (Rtail := Eq mRtail) hMemcpy
              (by dsimp only [lift2, Arg.val]; rw [← hRecEq, hS5, hS39, BitVec.add_assoc]; rfl)
              rfl (by dsimp only [lift2, Arg.val]; exact hSidLen)
              (by change (region (recP + 44#64) sid.length ⋆ _ ⋆ _) m10; fperm hm10)
              (hSidBr' hSidPos) hD10 fun m11 hm11 => ?_
            fsteps_straight
            refine hJSid () m11 ?_
            rw [← sh_pack_phase1_cells recP msgLen16 bodyLen64 rand32 sid hRandLen hSidLe]
            fperm hm11
      · intro Js3 hJ3
        by_cases hhrr : isHrr = true
        · fsteps_straight
          refine step_jnz_true (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]; rw [hHrrBit2, hhrr]; rfl) ?_
          fsteps_straight; exact hJ3 _ m ⟨by rw [hEx12 hhrr]; rfl, rfl⟩
        · have hhrrF : isHrr = false := Bool.eq_false_iff.mpr hhrr
          fsteps_straight
          refine step_jnz_false (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val, lift2]; rw [hHrrBit2, hhrrF]; rfl) ?_
          fsteps_straight
          refine hJ3 _ m ⟨?_, rfl⟩
          rw [hExSh hhrrF]; dsimp only [vals, Arg.val, lift2]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (14 : BitVec 64).toNat = 14 from rfl]; omega
    · intro Js2 hJ2
      by_cases hg17 : g = 0x0017#16
      · fsteps_straight
        refine step_jnz_true (by dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; rw [hg17]; rfl) ?_
        fsteps_straight; exact hJ2 _ m ⟨by rw [hKs65 hg17]; rfl, rfl⟩
      · obtain ⟨hkp32, hg1d⟩ := hKs32 hg17
        fsteps_straight
        refine step_jnz_false (by dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; rw [hg1d]; rfl) ?_
        fsteps_straight; exact hJ2 _ m ⟨by rw [hkp32]; rfl, rfl⟩
  · intro Js1 hJ1
    fsteps_straight
    refine ⟨hs.selected_group, hLoadGrp, ?_⟩
    by_cases h17 : hs.selected_group = 0x0017#16
    · fsteps_straight
      refine step_jnz_true (by dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; rw [h17]; rfl) ?_
      fsteps_straight; exact hJ1 _ m ⟨by rw [hG17 h17]; rfl, rfl⟩
    · fsteps_straight
      refine step_jnz_false (by
        dsimp only [liftCmp, CmpOp.evalBits, Arg.val]
        refine decide_eq_false (fun h => h17 ?_)
        have h16 := congrArg (BitVec.setWidth 16) h
        simpa [bv16_trunc_zext32] using h16) ?_
      fsteps_straight; exact hJ1 _ m ⟨by rw [hG1d h17]; rfl, rfl⟩

private theorem sh_body_ok (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPut16 : Γ.Has "chp_put_u16" chpPutU16Spec)
    (hPut24 : Γ.Has "chp_put_u24" chpPutU24Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hsPtr sidPtr slh randPtr outWire outPosPtr pos0 : BitVec 64)
    (hs : SSL_HANDSHAKE) (sid rand32 : List UInt8) (cap : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hHsNN : hsPtr ≠ 0#64) (hRandNN : randPtr ≠ 0#64) (hOutNN : outWire ≠ 0#64)
    (hPosNN : outPosPtr ≠ 0#64) (hSidLe : sid.length ≤ 32)
    (hSidNN : 0 < sid.length → sidPtr ≠ 0#64)
    (hSidLen : sid.length = (slh &&& 0xff#64).toNat) (hRandLen : rand32.length = 32)
    (hCapLe : (emitShRecBytes hs.selected_group hs.cipher_id
      (decide (((slh >>> 8) &&& 1#64) ≠ 0#64)) sid rand32
      (c0ArrToByteList hs.ecdhe_public) (c0ArrToByteList hs.ecdhe_public_p256)).length ≤ cap)
    (hCapMax : cap ≤ 2 ^ 64)
    (hm : (region (outWire + pos0) cap ⋆ cell64 outPosPtr pos0 ⋆ R) m)
    (hHsBr : BytesReadableDisj ro R m hsPtr hs.toBytes)
    (hRandBr : BytesReadableDisj ro R m randPtr rand32)
    (hSidBr : 0 < sid.length → BytesReadableDisj ro R m sidPtr sid)
    (Q : Post [i32]) (X : XPost)
    (hQ : let isHrr : Bool := decide (((slh >>> 8) &&& 1#64) ≠ 0#64)
          let bs := emitShRecBytes hs.selected_group hs.cipher_id isHrr sid rand32
            (c0ArrToByteList hs.ecdhe_public) (c0ArrToByteList hs.ecdhe_public_p256)
          ∀ m', (Eq (bs.At (outWire + pos0)) ⋆
            region (outWire + pos0 + BitVec.ofNat 64 bs.length) (cap - bs.length) ⋆
            cell64 outPosPtr (pos0 + BitVec.ofNat 64 bs.length) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_emit_tls13_sh_rec_body
      (hsPtr, sidPtr, slh, randPtr, outWire, outPosPtr, ()) m Q X := by
  let isHrr : Bool := decide (((slh >>> 8) &&& 1#64) ≠ 0#64)
  let g : BitVec 16 := if hs.selected_group == 0x0017#16 then 0x0017#16 else 0x001d#16
  let ksPubLen : Nat := if g == 0x0017#16 then 65 else 32
  let extsLen : Nat := if isHrr then 12 else 14 + ksPubLen
  let tailLen : Nat := if isHrr then 4 else 6 + ksPubLen
  let sufLen : Nat := 13 + tailLen
  let bs := emitShRecBytes hs.selected_group hs.cipher_id isHrr sid rand32
    (c0ArrToByteList hs.ecdhe_public) (c0ArrToByteList hs.ecdhe_public_p256)
  let recP := outWire + pos0
  let pSuf := recP + 44#64 + BitVec.ofNat 64 sid.length
  let msgLen16 : BitVec 16 := BitVec.ofNat 16 (4 + (40 + sid.length + extsLen))
  let bodyLen64 : BitVec 64 := BitVec.ofNat 64 (40 + sid.length + extsLen)
  have hBlen : bs.length = 5 + (4 + (40 + sid.length + extsLen)) := by
    dsimp only [bs, emitShRecBytes, g, ksPubLen, extsLen]
    by_cases h17 : hs.selected_group = 0x0017#16 <;> cases isHrr <;>
      simp [h17, beq_false_of_ne, u16BeBytes_length, u24BeBytes_length,
        hRandLen, c0ArrToByteList_length] <;> omega
  have hBlenSplit : bs.length = 44 + sid.length + sufLen := by
    rw [hBlen]; dsimp only [sufLen, tailLen, extsLen]; cases isHrr <;> simp <;> omega
  have hTailLe : tailLen ≤ 80 := by
    dsimp only [tailLen, ksPubLen]; cases isHrr <;> by_cases h : g = 0x0017#16 <;> simp [h]
  have hSufLe : sufLen ≤ 100 := by dsimp only [sufLen]; omega
  have hElLe : extsLen ≤ 100 := by
    dsimp only [extsLen, ksPubLen]; cases isHrr <;> by_cases h : g = 0x0017#16 <;> simp [h]
  have hKsLe : ksPubLen ≤ 65 := by
    dsimp only [ksPubLen]; by_cases h : g = 0x0017#16 <;> simp [h]
  have hCapSp : region recP cap =
      (region recP bs.length ⋆ region (recP + BitVec.ofNat 64 bs.length) (cap - bs.length)) := by
    have hLe : bs.length ≤ cap := hCapLe
    conv => lhs; rw [show cap = bs.length + (cap - bs.length) by omega]
    exact region_split (n1 := bs.length) (n2 := cap - bs.length) (by omega)
  change (region recP cap ⋆ cell64 outPosPtr pos0 ⋆ R) m at hm
  rw [hCapSp] at hm
  let Rtail : Mem 64 → Prop :=
    region (recP + BitVec.ofNat 64 bs.length) (cap - bs.length) ⋆ R
  obtain ⟨_, mRest0, hu0, hd0, ⟨bs0, hbs0L, rfl⟩, hRest0⟩ := sep_iff.mp
    (show (region recP bs.length ⋆ (cell (t := i64) outPosPtr pos0 ⋆ Rtail)) m by
      dsimp only [Rtail, cell64] at hm ⊢; framecalc using hm)
  obtain ⟨mPos0, mRtail, huR, hdR, hPos0, hRtail⟩ := sep_iff.mp hRest0
  have hDisjOfRec : ∀ (mC : Mem 64),
      (region recP bs.length ⋆ cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail) mC →
      m.inter ro.mem = ∅ → mC.inter ro.mem = ∅ := by
    intro mC hmC hDm
    obtain ⟨_, m2, hu, _, ⟨bs1, hbs1L, rfl⟩, hm2⟩ := sep_iff.mp
      (show (region recP bs.length ⋆ (cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail)) mC by
        fperm hmC)
    obtain ⟨m2a, _, hu2, _, hm2a, rfl⟩ := sep_iff.mp hm2
    have h1D : (bs1.At recP).inter ro.mem = ∅ :=
      at_inter_empty_of_len_eq (hbs0L.trans hbs1L.symm) (inter_of_union_left (hu0 ▸ hDm))
    have hRestD : mRest0.inter ro.mem = ∅ := inter_of_union_right (hu0 ▸ hDm)
    have hPosD : m2a.inter ro.mem = ∅ := by
      have hEqPos : m2a = mPos0 := by
        change (bytes outPosPtr (Int.toBytes 8 pos0.toInt)) m2a at hm2a
        change (bytes outPosPtr (Int.toBytes 8 pos0.toInt)) mPos0 at hPos0
        rw [← hm2a, ← hPos0]
      rw [hEqPos]; exact inter_of_union_left (huR ▸ hRestD)
    have hRtD : mRtail.inter ro.mem = ∅ := inter_of_union_right (huR ▸ hRestD)
    rw [← hu, ← hu2]; exact inter_union_empty h1D (inter_union_empty hPosD hRtD)
  have hBrLift : ∀ {ptr : BitVec 64} {srcBs : List UInt8},
      BytesReadableDisj ro R m ptr srcBs → BytesReadableDisj ro (Eq mRtail) m ptr srcBs := by
    intro ptr srcBs hbr
    rcases hbr with hR | ⟨hd, R_ro, hro⟩
    · left; intro mr hmr; subst hmr
      obtain ⟨_, mr0, hu, hd, _, hmr0⟩ := sep_iff.mp hRtail
      obtain ⟨R', hR'⟩ := hR mr0 hmr0
      exact ⟨Eq _ ⋆ R', by
        have h1 : (Eq _ ⋆ (Eq (srcBs.At ptr) ⋆ R')) mRtail :=
          sep_iff.mpr ⟨_, mr0, hu, hd, rfl, hR'⟩
        fperm h1⟩
    · exact Or.inr ⟨hd, R_ro, hro⟩
  have hHsBr' := hBrLift hHsBr
  have hmEq : (region recP bs.length ⋆ cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail) m := by
    have h1 : (region recP bs.length ⋆ (cell (t := i64) outPosPtr pos0 ⋆ Eq mRtail)) m :=
      sep_iff.mpr ⟨bs0.At recP, mRest0, hu0, hd0, ⟨bs0, hbs0L, rfl⟩,
        sep_iff.mpr ⟨mPos0, mRtail, huR, hdR, hPos0, rfl⟩⟩
    fperm h1
  obtain ⟨hAnd, hHrrBit⟩ := sh_bit_extract slh
  rw [← hSidLen] at hAnd
  have hEmit := sh_emit_two_part hs.selected_group hs.cipher_id isHrr sid rand32
    (c0ArrToByteList hs.ecdhe_public) (c0ArrToByteList hs.ecdhe_public_p256)
  have hPufOff : pSuf = recP + BitVec.ofNat 64 (44 + sid.length) := by
    dsimp only [pSuf]; simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  exact sh_body_exec ro Γ Ψ hPut16 hPut24 hMemcpy hsPtr sidPtr slh randPtr outWire outPosPtr pos0
    recP pSuf hs sid rand32 bs isHrr g msgLen16 bodyLen64 ksPubLen extsLen tailLen sufLen m mRtail
    hHsNN hRandNN hOutNN hPosNN hSidLe hSidNN hSidLen hRandLen rfl rfl hPufOff
    (fun h => by simp [g, h]) (fun h => by simp [g, beq_false_of_ne h])
    (fun h => by simp [ksPubLen, h])
    (fun h => by
      have hg1d : g = 0x001d#16 := by
        dsimp only [g] at h ⊢; by_cases h17 : hs.selected_group = 0x0017#16
        · simp [h17] at h
        · simp [beq_false_of_ne h17]
      exact ⟨by simp [ksPubLen, hg1d], hg1d⟩)
    (fun h => by dsimp only [extsLen]; rw [h]; rfl)
    (fun h => by dsimp only [extsLen]; rw [h]; rfl)
    (fun h => by dsimp only [tailLen]; rw [h]; rfl)
    (fun h => by dsimp only [tailLen]; rw [h]; rfl)
    rfl hTailLe hElLe hKsLe rfl rfl hBlen hAnd hHrrBit
    (load_u16_from_disj (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_selected_group hs) (by fperm hmEq) hHsBr')
    (fun mC hmC => by
      have hBrC : BytesReadableDisj ro (Eq mRtail) mC hsPtr hs.toBytes := by
        rcases hHsBr' with hL | ⟨hd0, R_ro, hro⟩
        · exact Or.inl hL
        · exact Or.inr ⟨hDisjOfRec mC hmC hd0, R_ro, hro⟩
      exact load_u16_from_disj (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
        (SSL_HANDSHAKE.slice_cipher_id hs) (by fperm hmC) hBrC)
    hDisjOfRec (hBrLift hRandBr) (fun h => hBrLift (hSidBr h))
    (by have h := bytesReadableDisj_slice (off := 2136) (n := 32)
          (by simp [SSL_HANDSHAKE.toBytes_length]) (by simp [SSL_HANDSHAKE.toBytes_length]) hHsBr'
        rw [SSL_HANDSHAKE.slice_ecdhe_public hs] at h; exact h)
    (by have h := bytesReadableDisj_slice (off := 2464) (n := 65)
          (by simp [SSL_HANDSHAKE.toBytes_length]) (by simp [SSL_HANDSHAKE.toBytes_length]) hHsBr'
        rw [SSL_HANDSHAKE.slice_ecdhe_public_p256 hs] at h; exact h)
    hmEq (by rw [hBlenSplit]; exact sh_region_split_all recP sid.length sufLen hSidLe hSufLe)
    (by rw [hBlenSplit, hPufOff]; exact region_split (n1 := 44 + sid.length) (n2 := sufLen)
          (by omega))
    (fun h => by simpa [bs, g, ksPubLen, extsLen, msgLen16, bodyLen64, h] using hEmit)
    (fun h => by simpa [bs, g, ksPubLen, extsLen, msgLen16, bodyLen64, h] using hEmit)
    Q X
    (fun m' hm' => by
      obtain ⟨mA, _, hu, hd, hA, rfl⟩ := sep_iff.mp
        (show ((Eq (bs.At recP) ⋆
          cell (t := i64) outPosPtr (pos0 + BitVec.ofNat 64 bs.length)) ⋆
          Eq mRtail) m' by fperm hm')
      have hFull : (Eq (bs.At recP) ⋆
          cell (t := i64) outPosPtr (pos0 + BitVec.ofNat 64 bs.length) ⋆ Rtail) m' := by
        have h1 := sep_iff.mpr ⟨mA, mRtail, hu, hd, hA, hRtail⟩; fperm h1
      exact hQ m' (by dsimp only [recP, Rtail, cell64] at hFull ⊢; framecalc using hFull))

public theorem bssl_emit_tls13_sh_rec_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPut16 : Γ.Has "chp_put_u16" chpPutU16Spec)
    (hPut24 : Γ.Has "chp_put_u24" chpPutU24Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, bsslEmitTls13ShRecSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_emit_tls13_sh_rec_body xs m Q X := by
  rintro ⟨hsPtr, sidPtr, slh, randPtr, outWire, outPosPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslEmitTls13ShRecSpec] at hPre
  by_cases hbad : hsPtr = 0#64 ∨ randPtr = 0#64 ∨ outWire = 0#64 ∨ outPosPtr = 0#64 ∨
      32 < (slh &&& 0xff#64).toNat ∨ (0 < (slh &&& 0xff#64).toNat ∧ sidPtr = 0#64)
  · rw [ite_eq_left hbad] at hPre
    dsimp only [Func.wpRoInd, bssl_emit_tls13_sh_rec_body]
    rcases hbad with rfl | rfl | rfl | rfl | hgt | ⟨hpos, rfl⟩
    · sym => fsteps_nogrp
    · by_cases h1 : hsPtr = 0#64
      · subst h1; sym => fsteps_nogrp
      · sym => fsteps_nogrp
    · by_cases h1 : hsPtr = 0#64; · subst h1; sym => fsteps_nogrp
      by_cases h2 : randPtr = 0#64; · subst h2; sym => fsteps_nogrp
      sym => fsteps_nogrp
    · by_cases h1 : hsPtr = 0#64; · subst h1; sym => fsteps_nogrp
      by_cases h2 : randPtr = 0#64; · subst h2; sym => fsteps_nogrp
      by_cases h3 : outWire = 0#64; · subst h3; sym => fsteps_nogrp
      sym => fsteps_nogrp
    · by_cases h1 : hsPtr = 0#64; · subst h1; sym => fsteps_nogrp
      by_cases h2 : randPtr = 0#64; · subst h2; sym => fsteps_nogrp
      by_cases h3 : outWire = 0#64; · subst h3; sym => fsteps_nogrp
      by_cases h4 : outPosPtr = 0#64; · subst h4; sym => fsteps_nogrp
      sym => fsteps_nogrp
    · by_cases h1 : hsPtr = 0#64; · subst h1; sym => fsteps_nogrp
      by_cases h2 : randPtr = 0#64; · subst h2; sym => fsteps_nogrp
      by_cases h3 : outWire = 0#64; · subst h3; sym => fsteps_nogrp
      by_cases h4 : outPosPtr = 0#64; · subst h4; sym => fsteps_nogrp
      by_cases h5 : 32 < (slh &&& 0xff#64).toNat
      · sym => fsteps_nogrp
      · sym => fsteps_nogrp
  · rw [ite_eq_right hbad] at hPre
    have hHsNN : hsPtr ≠ 0#64 := fun h => hbad (Or.inl h)
    have hRandNN : randPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hOutNN : outWire ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
    have hPosNN : outPosPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hSidLe32 : (slh &&& 0xff#64).toNat ≤ 32 :=
      Nat.le_of_not_lt (fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hSidNN : 0 < (slh &&& 0xff#64).toNat → sidPtr ≠ 0#64 :=
      fun hp h0 => hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, h0⟩)))))
    obtain ⟨hs, sid, rand32, pos0, cap, R, hSidLen, hRandLen, hCapLe, hCapMax, hm,
      hHsBr, hRandBr, hSidBr, hQ⟩ := hPre
    exact sh_body_ok ro Γ Ψ hPut16 hPut24 hMemcpy hsPtr sidPtr slh randPtr outWire
      outPosPtr pos0 hs sid rand32 cap R m hHsNN hRandNN hOutNN hPosNN
      (by omega) (fun h => hSidNN (by omega)) hSidLen hRandLen hCapLe hCapMax hm
      hHsBr hRandBr (fun h => hSidBr (by omega)) Q X hQ

#assert_std3 bssl_emit_tls13_sh_rec_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
