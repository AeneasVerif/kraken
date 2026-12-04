/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ProofKit
import Kraken.Mem
import Kraken.Separation

/-!
# Shared `BigNum` Limb, `LcnfObj`, and Separation-Logic Helpers
(`Runtime.Proofs.BigNum.LimbHelpers`)

Extracted from legacy `LcnfC0BigNumProof1.lean`: BitVec/array64 slice helpers, `LcnfObj` header
bitpacking lemmas, `mpz` heap focus/restore lemmas, and small-encoding BitVec identities.

Zero `public section`, zero legacy `LcnfC0*Proof/Spec` imports, zero hub imports,
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. BitVec, Alignment, and `array64` Slice Helpers -/

public theorem ptr_add_nat_bn (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

public theorem bv64_and1_eq_zero_of_mod8 {p : BitVec 64} (h : p.toNat % 8 = 0) :
    (p &&& 1#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (p.toNat &&& (2 ^ 1 - 1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
  omega

public theorem bv64_shl3_eq_ofNat (i : BitVec 64) :
    i <<< 3#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  rw [bv64_shl3_eq_mul8, bv64_mul8_eq_ofNat]

public theorem bv64_add_mul8_eq (off k : BitVec 64) :
    (off + k) * 8#64 = BitVec.ofNat 64 (8 * (off.toNat + k.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_add, Nat.mul_mod_mod, Nat.mul_comm]

public theorem bv64_add_shl3_eq (off k : BitVec 64) :
    (off + k) <<< 3#64 = BitVec.ofNat 64 (8 * (off.toNat + k.toNat)) := by
  rw [bv64_shl3_eq_mul8, bv64_add_mul8_eq]

public theorem align8_of_mul8_add16 (n : Nat) : align8 (16 + 8 * n) = 16 + 8 * n := by
  unfold align8
  omega

/-- Split `array64 a xs` at prefix length `k` (`k ≤ xs.length`). -/
public theorem array64_split2 (a : BitVec 64) (xs : List (BitVec 64)) (k : Nat)
    (hk : k ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) (xs.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [array64_append, List.length_take_of_le hk]

/-- Split `array64 a xs` into 3 contiguous slices of lengths `k1`, `k2`, and tail. -/
public theorem array64_split3 (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 : Nat)
    (hk : k1 + k2 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
        array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
        array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) (xs.drop (k1 + k2))) := by
  rw [array64_split2 a xs k1 (by omega)]
  have hk2 : k2 ≤ (xs.drop k1).length := by simp; omega
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * k1)) (xs.drop k1) k2 hk2,
    ptr_add_nat_bn, List.drop_drop]
  have heq : 8 * k1 + 8 * k2 = 8 * (k1 + k2) := by omega
  rw [heq, ← sep_assoc]

/-- Reassemble a 3-slice `array64` partition when slices were replaced with equal-length ones. -/
public theorem array64_join3 (a : BitVec 64) (s1 s2 s3 : List (BitVec 64)) (k1 k2 : Nat)
    (h1 : s1.length = k1) (h2 : s2.length = k2) :
    (array64 a s1 ⋆
      array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
      array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3) =
      array64 a (s1 ++ s2 ++ s3) := by
  rw [array64_append, array64_append, List.length_append, h1, h2, sep_assoc]

/-- Prefix replacement lemma for `bn_copy` loop steps. -/
public theorem replacePrefix_set {src dst : List (BitVec 64)} {i : Nat}
    (his : i < src.length) (hid : i < dst.length) :
    (src.take i ++ dst.drop i).set i src[i] = src.take (i + 1) ++ dst.drop (i + 1) := by
  have hlen : (src.take i).length = i := List.length_take_of_le (Nat.le_of_lt his)
  rw [List.set_append, hlen]
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
  have hdrop : dst.drop i = dst[i] :: dst.drop (i + 1) := List.drop_eq_getElem_cons hid
  rw [hdrop, List.set_cons_zero]
  rw [List.take_add_one, List.getElem?_eq_getElem his, Option.toList_some, List.append_assoc]
  rfl

/-- Prefix zeroing lemma for `bn_zero` loop steps. -/
public theorem zeroPrefix_set {dst : List (BitVec 64)} {i : Nat} (hid : i < dst.length) :
    (List.replicate i 0#64 ++ dst.drop i).set i 0#64 =
      List.replicate (i + 1) 0#64 ++ dst.drop (i + 1) := by
  have hlen : (List.replicate i 0#64).length = i := List.length_replicate
  rw [List.set_append, hlen]
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
  have hdrop : dst.drop i = dst[i] :: dst.drop (i + 1) := List.drop_eq_getElem_cons hid
  rw [hdrop, List.set_cons_zero, List.replicate_succ', List.append_assoc]
  rfl

/-- Any 64-bit array satisfied in finite `Mem 64` has length at most `2 ^ 61`. -/
public theorem array64_length_le_pow61 {a : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 a xs ⋆ R) m) :
    xs.length ≤ 2 ^ 61 := Classical.byContradiction fun hgt => by
  have hlt : 2 ^ 61 < xs.length := Nat.lt_of_not_le hgt
  rw [LeanQbe.T.FC.IsArray.split_mul LeanQbe.T.FC.array64_isArray a xs (2 ^ 61) hlt] at hm
  have h0len : 0 < (xs.take (2 ^ 61)).length := by simp; omega
  rw [LeanQbe.T.FC.IsArray.split_mul LeanQbe.T.FC.array64_isArray
    a (xs.take (2 ^ 61)) 0 h0len] at hm
  have hmul0 : a + BitVec.ofNat 64 (8 * 0) = a := by simp
  have hmul61 : a + BitVec.ofNat 64 (8 * 2 ^ 61) = a := by
    have : BitVec.ofNat 64 (8 * 2 ^ 61) = 0#64 := by decide
    rw [this, BitVec.add_zero]
  rw [hmul0, hmul61] at hm
  have h1 : (cell64 a xs[2 ^ 61] ⋆
      (cell64 a (xs.take (2 ^ 61))[0] ⋆
        ((array64 a ((xs.take (2 ^ 61)).take 0) ⋆
          array64 (a + BitVec.ofNat 64 (8 * 0 + 8)) ((xs.take (2 ^ 61)).drop 1)) ⋆
          array64 (a + BitVec.ofNat 64 (8 * 2 ^ 61 + 8)) (xs.drop (2 ^ 61 + 1)) ⋆ R))) m := by
    framecalc using hm
  have hm1 := (store_cell64 (v := 0#64) h1).2
  have hm1' : (cell64 a (xs.take (2 ^ 61))[0] ⋆
      (cell64 a 0#64 ⋆
        ((array64 a ((xs.take (2 ^ 61)).take 0) ⋆
          array64 (a + BitVec.ofNat 64 (8 * 0 + 8)) ((xs.take (2 ^ 61)).drop 1)) ⋆
          array64 (a + BitVec.ofNat 64 (8 * 2 ^ 61 + 8)) (xs.drop (2 ^ 61 + 1)) ⋆ R)))
      (storeMem m i64 a 0#64) := by
    framecalc using hm1
  have hm2 := (store_cell64 (v := 1#64) hm1').2
  have hl1 : loadVal (storeMem (storeMem m i64 a 0#64) i64 a 1#64) i64 a = some 1#64 :=
    loadVal_cell64 hm2
  have hl0 : loadVal (storeMem (storeMem m i64 a 0#64) i64 a 1#64) i64 a = some 0#64 :=
    loadVal_cell64 (by framecalc using hm2)
  exact absurd (Option.some.inj (hl1.symm.trans hl0)) (by decide)

/-- Exact index recovery from byte offset `(BitVec.ofNat 64 k * 8#64)` when `k < 2 ^ 61`. -/
public theorem bv64_mul8_toNat_div8 {k : Nat} (hk : k < 2 ^ 61) :
    (BitVec.ofNat 64 k * 8#64).toNat / 8 = k := by
  have hlt : k * 8 < 2 ^ 64 := by omega
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), show (8 : Nat) % 2 ^ 64 = 8 by decide,
    Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel k (by decide : 0 < 8)]

/-- Exact predecessor of `BitVec.ofNat 64 k` when `0 < k < 2 ^ 64`. -/
public theorem bv64_ofNat_sub_one {k : Nat} (h0 : 0 < k) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

/-! ## 2. `LcnfObj` Header & `withRc` Helpers (in `LeanQbe.T.LeanLCNF`) -/

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

private theorem header_getLsbD_bn (o : LcnfObj) (hcs : o.csSz < 65536) (hoth : o.other < 256)
    (i : Nat) :
    o.header.getLsbD i =
      if i < 32 then o.rc.toNat.testBit i
      else if i < 48 then o.csSz.testBit (i - 32)
      else if i < 56 then o.other.testBit (i - 48)
      else if i < 64 then o.tag.testBit (i - 56)
      else false := by
  by_cases hi : i < 64
  · simp only [LcnfObj.header, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32, show i < 48 by omega, show i < 56 by omega]
    · have hrcf : o.rc.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le o.rc.isLt
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      by_cases h48 : i < 48
      · simp [h32, h48, show i < 56 by omega, show i - 32 < 64 by omega, hrcf]
      · have hcsf : o.csSz.testBit (i - 32) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show o.csSz < 2 ^ 16 from hcs)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        by_cases h56 : i < 56
        · simp [h32, h48, h56, show i - 32 < 64 by omega, show i - 48 < 64 by omega, hrcf, hcsf]
        · have hothf : o.other.testBit (i - 48) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show o.other < 2 ^ 8 from hoth)
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
          simp [h32, h48, h56, show i - 32 < 64 by omega, show i - 48 < 64 by omega,
            show i - 56 < 64 by omega, hrcf, hcsf, hothf]
  · have hge : ¬(i < 32) ∧ ¬(i < 48) ∧ ¬(i < 56) ∧ ¬(i < 64) := by omega
    have hfalse : o.header.getLsbD i = false := by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le o.header.isLt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    simp [hfalse, hge]

public theorem LcnfObj.header_setWidth32 (o : LcnfObj) (hwf : o.Wf) :
    o.header.setWidth 32 = o.rc := by
  rcases hwf with ⟨_, _, _, hcs, hoth, _⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_setWidth, header_getLsbD_bn o hcs hoth]
  by_cases hi : i < 32
  · simp [hi, BitVec.getLsbD]
  · have hrcf : o.rc.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le o.rc.isLt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    simp [hi, BitVec.getLsbD, hrcf]

public theorem LcnfObj.header_other_byte (o : LcnfObj) (hwf : o.Wf) :
    ((o.header >>> 48#64) &&& 0xff#64) = BitVec.ofNat 64 o.other := by
  rcases hwf with ⟨_, _, _, hcs, hoth, _⟩
  rw [show (o.header >>> 48#64) = (o.header >>> 48) from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    header_getLsbD_bn o hcs hoth]
  have hff : (0xff : Nat) = 2 ^ 8 - 1 := rfl
  rw [hff, Nat.testBit_two_pow_sub_one]
  by_cases hi8 : i < 8
  · simp [show i < 64 by omega, hi8, show ¬(48 + i < 32) by omega,
      show ¬(48 + i < 48) by omega, show 48 + i < 56 by omega]
  · have hof : o.other.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show o.other < 2 ^ 8 from hoth)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    by_cases hi64 : i < 64 <;> simp [hi8, hi64, hof]

public theorem LcnfObj.header_dec_rc (o : LcnfObj) (hwf : o.Wf) (hrc : 1 < o.rc.toInt) :
    ((o.header &&& 0xffffffff00000000#64) |||
        ((BitVec.ofNat 32 (o.rc.toNat - 1)).setWidth 64)) =
      (o.withRc (o.rc - 1#32)).header := by
  rcases hwf with ⟨_, _, _, hcs, hoth, _⟩
  have hrcSub : (o.rc - 1#32).toNat = o.rc.toNat - 1 := by
    have h1 : 1 ≤ o.rc.toNat := by
      have hmsb := BitVec.toInt_eq_msb_cond o.rc
      cases hms : o.rc.msb <;> rw [hms] at hmsb <;> simp at hmsb <;> omega
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h1)]
    rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ofNat, header_getLsbD_bn o hcs hoth,
    header_getLsbD_bn (o.withRc (o.rc - 1#32)) hcs hoth]
  have hmask : (0xffffffff00000000 : Nat).testBit i = decide (32 ≤ i ∧ i < 64) := by
    have heq : (0xffffffff00000000 : Nat) = (2 ^ 32 - 1) <<< 32 := by decide
    rw [heq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h1 : 32 ≤ i <;> by_cases h2 : i < 64 <;> simp [h1, h2] <;> omega
  rw [hmask]
  by_cases hi64 : i < 64
  · by_cases hi32 : i < 32
    · simp [hi64, hi32, show ¬(32 ≤ i) by omega, LcnfObj.withRc, hrcSub]
    · have hrf1 : (o.rc.toNat - 1).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) o.rc.isLt)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      by_cases h48 : i < 48 <;> by_cases h56 : i < 56 <;>
        simp [hi64, hi32, h48, h56, show 32 ≤ i by omega, LcnfObj.withRc, hrf1]
  · simp [hi64]

public theorem LcnfObj.mpzMeta_arrSize (o : LcnfObj) (hcap : o.cap < 2 ^ 32)
    (harr : o.arrSize < 2 ^ 32) :
    o.mpzMeta >>> 32#64 = BitVec.ofNat 64 o.arrSize := by
  rw [show o.mpzMeta >>> 32#64 = o.mpzMeta >>> 32 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have hm : (o.mpzMeta) = BitVec.ofNat 64 o.cap ||| (BitVec.ofNat 64 o.arrSize <<< 32) := rfl
  rw [hm]
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases hi32 : i < 32
  · have hcf : o.cap.testBit (32 + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hcap (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [show i < 64 by omega, show 32 + i < 64 by omega, hcf]
  · have haf : o.arrSize.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le harr (Nat.pow_le_pow_right (by decide) (by omega)))
    have hnot : ¬(32 + i < 64) := by omega
    by_cases hi64 : i < 64 <;> simp [hi64, haf, hnot]

public theorem LcnfObj.header_or_other_one (o : LcnfObj) (hcs : o.csSz < 65536)
    (hoth : o.other = 0) :
    (o.header ||| (1#64 <<< 48#64)) = { o with other := 1 }.header := by
  rw [show (1#64 <<< 48#64) = (1#64 <<< 48) from rfl]
  have hoth1 : ({ o with other := 1 } : LcnfObj).other < 256 := by dsimp; decide
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    header_getLsbD_bn o hcs (by omega),
    header_getLsbD_bn { o with other := 1 } hcs hoth1]
  simp only [BitVec.getLsbD_ofNat]
  by_cases hi64 : i < 64
  · by_cases hi48 : i = 48
    · subst hi48; simp [hoth]
    · by_cases h48 : i < 48
      · by_cases h32 : i < 32 <;> simp [hi64, h48, h32]
      · have hzero : (1 : Nat).testBit (i - 48) = false := by
          cases h : i - 48 with
          | zero => omega
          | succ k => simp [Nat.testBit, Nat.shiftRight_succ_inside]
        by_cases h56 : i < 56 <;>
          simp [hi64, h48, show ¬(i < 32) by omega, h56, hoth, hzero]
  · simp [hi64, show ¬(i < 32) by omega, show ¬(i < 48) by omega, show ¬(i < 56) by omega]

public theorem LcnfObj.withRc_wf {o : LcnfObj} (hwf : o.Wf) {rc' : BitVec 32}
    (hnn : 0 ≤ rc'.toInt) :
    (o.withRc rc').Wf := by
  rcases hwf with ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h1, h2, hnn, h4, h5, h6, h7, h8, h9, h10⟩

@[simp] public theorem LcnfObj.withRc_cloMeta (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').cloMeta = o.cloMeta := rfl

@[simp] public theorem LcnfObj.withRc_mpzMeta (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').mpzMeta = o.mpzMeta := rfl

@[simp] public theorem LcnfObj.withRc_totalBytes (o : LcnfObj) (rc' : BitVec 32) :
    (o.withRc rc').totalBytes = o.totalBytes := rfl

end LeanQbe.T.LeanLCNF

/-! ## 3. `lcnfObjMem`, MPZ Region, and Limb-Representation Helpers -/

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

@[expose] public def lcnfObjMemTail (o : LcnfObj) : Mem 64 → Prop :=
  if o.tag = closureTag then
    cell64 (o.addr + 8#64) o.funId ⋆
    cell64 (o.addr + 16#64) o.cloMeta ⋆
    array64 (o.addr + 24#64) o.fields ⋆
    region (o.addr + BitVec.ofNat 64 (24 + 8 * o.fields.length))
      (o.csSz - (24 + 8 * o.fields.length))
  else if o.tag = arrayTag then
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.fields.length) ⋆
    cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
    array64 (o.addr + 24#64) o.fields ⋆
    region (o.addr + BitVec.ofNat 64 (24 + 8 * o.fields.length))
      (8 * (o.cap - o.fields.length))
  else if o.tag = sarrayTag then
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.arrSize) ⋆
    cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
    bytes (o.addr + 24#64) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (24 + o.scalarData.length))
      (o.totalBytes - (24 + o.scalarData.length))
  else if o.tag = stringTag then
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.arrSize) ⋆
    cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
    cell64 (o.addr + 24#64) (BitVec.ofNat 64 o.strLen) ⋆
    bytes (o.addr + 32#64) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (32 + o.scalarData.length))
      (o.totalBytes - (32 + o.scalarData.length))
  else if o.tag = mpzTag then
    cell64 (o.addr + 8#64) o.mpzMeta ⋆
    array64 (o.addr + 16#64) o.limbs
  else
    let soff := 8 + 8 * o.fields.length
    array64 (o.addr + 8#64) o.fields ⋆
    bytes (o.addr + BitVec.ofNat 64 soff) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (soff + o.scalarData.length))
      (o.csSz - (soff + o.scalarData.length))

public theorem lcnfObjMem_eq_header_tail (o : LcnfObj) :
    lcnfObjMem o = (cell64 o.addr o.header ⋆ lcnfObjMemTail o) := by
  unfold lcnfObjMem lcnfObjMemTail
  iterate 5 (split; · simp [*, sep_assoc])
  simp [*, sep_assoc]

public theorem lcnfObjMem_load_header {o : LcnfObj} (_hwf : o.Wf) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (lcnfObjMem o ⋆ R) m) : loadVal m i64 o.addr = some o.header := by
  rw [lcnfObjMem_eq_header_tail, sep_assoc] at hm
  exact loadVal_cell64 hm

public theorem lcnfObjMem_store_header {o : LcnfObj} (_hwf : o.Wf) (rc' : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfObjMem o ⋆ R) m) :
    storeOk m i64 o.addr ∧
      (lcnfObjMem (o.withRc rc') ⋆ R) (storeMem m i64 o.addr (o.withRc rc').header) := by
  rw [lcnfObjMem_eq_header_tail, sep_assoc] at hm
  obtain ⟨hok, hs⟩ := store_cell64 (o.withRc rc').header hm
  rw [lcnfObjMem_eq_header_tail,
    show lcnfObjMemTail (o.withRc rc') = lcnfObjMemTail o from rfl, sep_assoc]
  exact ⟨hok, hs⟩

public theorem lcnfObjMem_mpz_eq {o : LcnfObj} (htag : o.tag = mpzTag) :
    lcnfObjMem o = (cell64 o.addr o.header ⋆ cell64 (o.addr + 8#64) o.mpzMeta ⋆
      array64 (o.addr + 16#64) o.limbs) := by
  simp [lcnfObjMem, htag, mpzTag, closureTag, arrayTag, sarrayTag, stringTag]

public theorem lcnfObjMem_mpz_elim {o : LcnfObj} (htag : o.tag = mpzTag) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (lcnfObjMem o ⋆ R) m) :
    (cell64 o.addr o.header ⋆ cell64 (o.addr + 8#64) o.mpzMeta ⋆
      array64 (o.addr + 16#64) o.limbs ⋆ R) m := by
  rw [lcnfObjMem_mpz_eq htag] at hm
  exact sep_ac hm

public theorem lcnfObjMem_mpz_intro {o : LcnfObj} (htag : o.tag = mpzTag) {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (cell64 o.addr o.header ⋆ cell64 (o.addr + 8#64) o.mpzMeta ⋆
      array64 (o.addr + 16#64) o.limbs ⋆ R) m) :
    (lcnfObjMem o ⋆ R) m := by
  rw [lcnfObjMem_mpz_eq htag]
  exact sep_ac hm

public theorem region_to_cell64_bn {a : BitVec 64} {m : Mem 64} (h : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m := by
  obtain ⟨xs, hlen, harr⟩ := bn_region_to_array64 1 (by decide) h
  rcases xs with _ | ⟨v, _ | _⟩ <;> simp at hlen
  rw [array64_cons, array64_nil, sep_emp] at harr
  exact ⟨v, harr⟩

public theorem region_to_mpz_parts {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn1 : 1 ≤ n) (hnmax : n ≤ mpzMaxLimbs)
    (hm : (region p (16 + 8 * n) ⋆ R) m) :
    ∃ (w0 w1 : BitVec 64) (limbs : List (BitVec 64)),
      limbs.length = n ∧
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ array64 (p + 16#64) limbs ⋆ R) m := by
  have hfit : 16 + 8 * n ≤ 2 ^ 64 := by unfold mpzMaxLimbs at hnmax; omega
  have ⟨w0, w1, hm1⟩ : ∃ w0 w1 : BitVec 64,
      (region (p + 16#64) (8 * n) ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R)) m := by
    framecalc
  obtain ⟨limbs, hm2⟩ := sep_ex_l.mp <|
    sep_mono (fun _ => bn_region_to_array64 n (by omega)) hm1
  obtain ⟨hlen, hm3⟩ := sep_pure_l.mp hm2
  exact ⟨w0, w1, limbs, hlen, sep_ac hm3⟩

public theorem intSmallEnc_sshiftRight1 {z : Int} (hlo : -(2 ^ 62 : Int) ≤ z)
    (hhi : z < (2 ^ 62 : Int)) :
    let w := BitVec.ofInt 64 (2 * z + 1)
    (w &&& 1#64) = 1#64 ∧ w.sshiftRight 1 = BitVec.ofInt 64 z := by
  obtain ⟨h1, h2⟩ := intSmallEnc_toInt hlo hhi
  refine ⟨h1, ?_⟩
  apply BitVec.eq_of_toInt_eq
  rw [h2]
  have hmod : (z : Int).bmod (2 ^ 64) = z := by
    by_cases hz : 0 ≤ z
    · rw [Int.bmod_def, Int.emod_eq_of_lt (by omega) (by omega)]
      split <;> omega
    · have h1 := Int.add_mul_emod_self_right z 1 (↑(2 ^ 64 : Nat) : Int)
      rw [Int.one_mul] at h1
      rw [Int.bmod_def, ← h1, Int.emod_eq_of_lt (by omega) (by omega)]
      split <;> omega
  simpa [BitVec.toInt_ofInt] using hmod.symm

public theorem bv64_ne_of_and1 {w : BitVec 64} (h : (w &&& 1#64) = 1#64) : w ≠ 0#64 := by
  intro hw; rw [hw] at h; simp at h

public theorem wp_call_of {Γ : Env} {rs as bs : List Ty} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Γ f as bs (vals args) m (fun res m' => wp Γ Q X (k res) m') X) :
    wp Γ Q X (Expr.call f args k) m := by
  unfold wp
  exact ⟨_, X, h, fun _ _ hp => hp, fun _ _ _ _ hx => hx⟩

public theorem sep_mpz_swap2 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ (A ⋆ C ⋆ D)) m := sep_ac h

public theorem sep_mpz_swap3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (C ⋆ (A ⋆ B ⋆ D)) m := sep_ac h

public theorem sep_pick2_3 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := sep_ac h

public theorem sep_unpick2_3 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := sep_ac h

public theorem lcnfHeap_cons_eq (o : LcnfObj) (os : List LcnfObj) :
    lcnfHeap (o :: os) = (lcnfObjMem o ⋆ lcnfHeap os) := rfl

public theorem lcnfHeap_mpz_focus {objs : List LcnfObj} {obj : LcnfObj}
    (hIn : obj ∈ objs) (htag : obj.tag = mpzTag) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfHeap objs ⋆ R) m) :
    ∃ idx : Nat, ∃ hlt : idx < objs.length, objs[idx] = obj ∧
      (cell64 obj.addr obj.header ⋆ cell64 (obj.addr + 8#64) obj.mpzMeta ⋆
        array64 (obj.addr + 16#64) obj.limbs ⋆
        ((lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1))) ⋆ R)) m := by
  obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hIn
  refine ⟨idx, hlt, heq, ?_⟩
  rw [lcnfHeap_focus objs hlt, heq, lcnfObjMem_mpz_eq htag] at hm
  framecalc using hm

public theorem lcnfHeap_mpz_restore {objs : List LcnfObj} {obj : LcnfObj} {idx : Nat}
    (hlt : idx < objs.length) (heq : objs[idx] = obj) (htag : obj.tag = mpzTag)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 obj.addr obj.header ⋆ cell64 (obj.addr + 8#64) obj.mpzMeta ⋆
      array64 (obj.addr + 16#64) obj.limbs ⋆
      ((lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1))) ⋆ R)) m) :
    (lcnfHeap objs ⋆ R) m := by
  rw [lcnfHeap_focus objs hlt, heq, lcnfObjMem_mpz_eq htag]
  framecalc using hm

public theorem nat_lor_two_mul_one (k : Nat) : (2 * k) ||| 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    have h2 : (2 * k + 1).testBit (i + 1) = (2 * k).testBit (i + 1) := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ]
      have hd : (2 * k + 1) / (2 ^ i * 2) = (2 * k) / (2 ^ i * 2) := by
        rw [Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1; omega
      rw [hd]
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide : 1 < 2))]
    rw [h1, h2, Bool.or_false]

public theorem bv64_shl1_or1 (x : BitVec 64) :
    (x <<< 1 ||| 1#64) = BitVec.ofNat 64 (2 * (x.toNat % 2 ^ 63) + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (x <<< 1).toNat = 2 * (x.toNat % 2 ^ 63) := by
    rw [BitVec.toNat_shiftLeft, show (1 : Nat) = 1 from rfl, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mul_comm x.toNat 2, show (2 ^ 64 : Nat) = 2 * 2 ^ 63 from rfl, Nat.mul_mod_mul_left]
  have hlt : 2 * (x.toNat % 2 ^ 63) + 1 < 2 ^ 64 := by
    have := Nat.mod_lt x.toNat (by decide : 0 < 2 ^ 63); omega
  rw [BitVec.toNat_or, h1, show (1#64 : BitVec 64).toNat = 1 from rfl,
    nat_lor_two_mul_one, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

public theorem bv64_ofNat_small_enc {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< 1 ||| 1#64) = BitVec.ofNat 64 (2 * x.toNat + 1) := by
  rw [bv64_shl1_or1, Nat.mod_eq_of_lt hx]

public theorem bv64_ofInt_pos_enc {x : BitVec 64} (hx : x.toNat < 2 ^ 62) :
    (x <<< 1 ||| 1#64) = BitVec.ofInt 64 (2 * (x.toNat : Int) + 1) := by
  rw [bv64_ofNat_small_enc (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hlt : 2 * x.toNat + 1 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

public theorem bv64_ofInt_neg_enc {x : BitVec 64} (hx : x.toNat ≤ 2 ^ 62) :
    ((0#64 - x) <<< 1 ||| 1#64) = BitVec.ofInt 64 (2 * (-(x.toNat : Int)) + 1) := by
  by_cases hx0 : x.toNat = 0
  · have : x = 0#64 := BitVec.eq_of_toNat_eq hx0
    subst this; decide
  · apply BitVec.eq_of_toNat_eq
    rw [bv64_shl1_or1]
    have hsub : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
    have hmod : (2 ^ 64 - x.toNat) % 2 ^ 63 = 2 ^ 63 - x.toNat := by omega
    rw [hsub, hmod, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    have hlt : 2 * (2 ^ 63 - x.toNat) + 1 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

public theorem natSmallEnc_ushiftRight1 {v : Nat} (hv : v < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * v + 1)) >>> 1 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  have hlt : 2 * v + 1 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64),
    Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

public theorem natSmallEnc_and1 {v : Nat} (hv : v < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * v + 1) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * v + 1 < 2 ^ 64),
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

public theorem limbLenNat_eq_one {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    limbLenNat n = 1 :=
  limbLenNat_eq_one_of_pos_lt hpos hlt

public theorem bv64_sub1_idx {k' : Nat} (hk : k' + 1 < 2 ^ 64) :
    (2 ^ 64 - BitVec.toNat (1 : BitVec 64) + (k' + 1)) % 2 ^ 64 = k' := by
  rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
    show 2 ^ 64 - 1 + (k' + 1) = 2 ^ 64 + k' from by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

public theorem mpz_wf_bounds {o : LcnfObj} (hwf : o.Wf) (htag : o.tag = mpzTag) :
    o.cap < 2 ^ 32 ∧ o.arrSize < 2 ^ 32 := by
  rcases hwf with ⟨_, _, _, _, _, _, _, _, _, h10⟩
  rw [htag] at h10
  simp only [mpzTag, closureTag, arrayTag, sarrayTag, stringTag] at h10
  have hmpz : o.limbs.length = o.cap ∧ o.cap ≤ 33554429 ∧ o.arrSize < 2 ^ 32 := by
    revert h10; simp
  omega

public theorem preservesMeta_refl (st : RtC0State) : st.PreservesMeta st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem getLast_eq_getLast! {α : Type} [Inhabited α] (l : List α) (h : l ≠ []) :
    l.getLast h = l.getLast! := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => exact ih y (by simp)

public theorem totalBytes_mpz {o : LcnfObj} (h : o.tag = mpzTag) :
    o.totalBytes = 16 + 8 * o.cap := by
  simp [LcnfObj.totalBytes, h, mpzTag, arrayTag, sarrayTag, stringTag]

public theorem mpz_wf_of_limbs {o o' : LcnfObj} (hwf : o.Wf)
    (htag : o.tag = mpzTag) (htag' : o'.tag = mpzTag)
    (h1 : o'.addr = o.addr) (h2 : o'.rc = o.rc) (h3 : o'.csSz = o.csSz)
    (h4 : o'.other < 256) (h5 : o'.cap = o.cap) (h6 : o'.arrSize = o.arrSize)
    (h7 : o'.limbs.length = o'.cap) : o'.Wf := by
  have hb := mpz_wf_bounds hwf htag
  rcases hwf with ⟨w1, w2, w3, w4, _, w6, w7, w8, w9, w10⟩
  have hcap : o.cap ≤ 33554429 := by
    rw [htag] at w10
    have hmpz : o.limbs.length = o.cap ∧ o.cap ≤ 33554429 ∧ o.arrSize < 2 ^ 32 := by
      revert w10; simp [mpzTag, closureTag, arrayTag, sarrayTag, stringTag]
    exact hmpz.2.1
  refine ⟨by rw [h1]; exact w1, by rw [h1]; exact w2, by rw [h2]; exact w3,
    by rw [h3]; exact w4, h4, by rw [htag']; rw [htag] at w6; exact w6, ?_, ?_, ?_, ?_⟩
  · rw [totalBytes_mpz htag] at w7; rw [totalBytes_mpz htag', h5]; exact w7
  · rw [totalBytes_mpz htag] at w8; rw [totalBytes_mpz htag', h5]; exact w8
  · rw [totalBytes_mpz htag] at w9; rw [totalBytes_mpz htag', h5]; exact w9
  · rw [htag']
    have hres : o'.limbs.length = o'.cap ∧ o'.cap ≤ 33554429 ∧ o'.arrSize < 2 ^ 32 :=
      ⟨h7, by rw [h5]; exact hcap, by rw [h6]; exact hb.2⟩
    simpa [mpzTag, closureTag, arrayTag, sarrayTag, stringTag] using hres

public theorem natRep_small_of_odd {a : BitVec 64} {val : Nat} {objs : List LcnfObj}
    (hrep : natRep a val objs) (ha : (a &&& 1#64) ≠ 0#64) :
    val < 2 ^ 63 ∧ a = BitVec.ofNat 64 (2 * val + 1) := by
  have hsm : val < 2 ^ 63 := Classical.byContradiction fun hge => by
    simp only [natRep, hge, ↓reduceIte] at hrep; exact ha hrep.1
  simp only [natRep, hsm, ↓reduceIte] at hrep
  exact ⟨hsm, hrep⟩

public theorem natRep_big_of_even {a : BitVec 64} {val : Nat} {objs : List LcnfObj}
    (hrep : natRep a val objs) (ha : (a &&& 1#64) = 0#64) : ¬ val < 2 ^ 63 := by
  intro hsm; simp only [natRep, hsm, ↓reduceIte] at hrep; subst hrep
  exact absurd (natSmallEnc_and1 hsm) (by rw [ha]; decide)

public theorem intRep_small_of_odd {a : BitVec 64} {val : Int} {objs : List LcnfObj}
    (hrep : intRep a val objs) (ha : (a &&& 1#64) ≠ 0#64) :
    (-2 ^ 62 ≤ val ∧ val < 2 ^ 62) ∧ a = BitVec.ofInt 64 (2 * val + 1) := by
  have hsm : -2 ^ 62 ≤ val ∧ val < 2 ^ 62 := Classical.byContradiction fun hnb => by
    simp only [intRep, hnb, ↓reduceIte] at hrep; exact ha hrep.1
  simp only [intRep, hsm] at hrep
  exact ⟨hsm, hrep⟩

public theorem intRep_big_of_even {a : BitVec 64} {val : Int} {objs : List LcnfObj}
    (hrep : intRep a val objs) (ha : (a &&& 1#64) = 0#64) :
    ¬ (-2 ^ 62 ≤ val ∧ val < 2 ^ 62) := by
  intro hsm; simp only [intRep, hsm] at hrep; subst hrep
  exact absurd ha (by rw [(intSmallEnc_toInt hsm.1 hsm.2).1]; decide)

public theorem mpz_focus_meta {objs : List LcnfObj} {obj : LcnfObj} {a : BitVec 64} {mag : Nat}
    {R' : Mem 64 → Prop} {m : Mem 64}
    (hIn : obj ∈ objs) (haddr : obj.addr = a) (hwf : obj.Wf) (htag : obj.tag = mpzTag)
    (hsz : obj.limbs.length = obj.arrSize) (hpos : 0 < obj.arrSize)
    (htrim : obj.limbs.getLast! ≠ 0#64) (hval : limbsVal obj.limbs = mag)
    (hm : (lcnfHeap objs ⋆ R') m) :
    ∃ idx, ∃ hlt : idx < objs.length, objs[idx] = obj ∧
      limbLenNat mag = obj.arrSize ∧ obj.arrSize < 2 ^ 64 ∧
      obj.mpzMeta >>> 32#64 = BitVec.ofNat 64 obj.arrSize ∧
      (cell64 (a + 8#64) obj.mpzMeta ⋆ cell64 a obj.header ⋆ array64 (a + 16#64) obj.limbs ⋆
        ((lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1))) ⋆ R')) m := by
  obtain ⟨idx, hlt, heq, hmObj⟩ := lcnfHeap_mpz_focus hIn htag hm
  rw [haddr] at hmObj
  have hbounds := mpz_wf_bounds hwf htag
  have hne : obj.limbs ≠ [] := by intro he; rw [he, List.length_nil] at hsz; omega
  have hlen : limbLenNat mag = obj.arrSize := by
    rw [← hval, ← hsz]; exact limbLenNat_eq_length_of_trimmed hne htrim
  exact ⟨idx, hlt, heq, hlen, by omega,
    LcnfObj.mpzMeta_arrSize obj hbounds.1 hbounds.2, sep_ac hmObj⟩

public theorem limbsVal_take_ge_pow64 {bufXs : List (BitVec 64)} {n tn : Nat}
    (hnle : n ≤ bufXs.length) (htn : tn = trimLenLoop bufXs n) (hge2 : 2 ≤ tn) :
    2 ^ 64 ≤ limbsVal (bufXs.take tn) := by
  have htnLe : tn ≤ n := htn ▸ trimLenLoop_le bufXs n
  have hlastNe := getLast_take_ne_zero bufXs n (by omega) hnle
  have htakeLen : (bufXs.take tn).length = tn := List.length_take_of_le (le_trans htnLe hnle)
  have htakeNe : bufXs.take tn ≠ [] := by intro h; rw [h, List.length_nil] at htakeLen; omega
  have hge := limbsVal_ge_pow_of_nonzero_last htakeNe
    (by rw [getLast_eq_getLast! _ htakeNe, htn]; exact hlastNe)
  have hpow1 : 2 ^ 64 ≤ 2 ^ (64 * (tn - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [htakeLen] at hge; omega

public theorem cmpResult64_cases {a b : Nat} {r : Int}
    (hm1 : r = -1 ↔ a < b) (hz : r = 0 ↔ a = b) (hp1 : r = 1 ↔ b < a) :
    (r = -1 → -1#64 = cmpResult64 a b) ∧
    (r = 1 → 1#64 = cmpResult64 a b) ∧
    (r = 0 → 0#64 = cmpResult64 a b) := by
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
  · simp [cmpResult64, hm1.mp hr]
  · have hgt := hp1.mp hr
    simp [cmpResult64, show ¬a < b by omega, hgt]
  · simp [cmpResult64, hz.mp hr]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
