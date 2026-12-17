/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha384.BoringCtx
public import LeanQbe.T.Examples.Crypto.Sha384.ProofsCt
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Crypto.ArithKit
import LeanQbe.T.Examples.Crypto.WpKit

/-!
# Functional WP, DOIT Safety, & `ObsSem.ct` Proofs for `BoringCtx` (`Sha384.BoringCtxProofs`)

Proves (`<= std3`, `0` sorry, `0` ISA imports):
1. `.rodata` `k512RodataDef384` byte-size (`640`), alignment, and equality to `Sha512.Spec.K512`.
2. Exact 208B `SHA512_CTX` predicate `BsslSha384CtxMem` (`h[8]`, `num:u16`, `md_len:u16`,
   `bytes_so_far_high:u32`, `bytes_so_far_low:u64`, `p[128]`), 96-bit carry counter, and `Nh`/`Nl`.
3. Functional `Func.wp` contracts for `bssl_sha384_init`, `bssl_sha384_update` (with `NULL+0`
   guard), `bssl_sha384_final` (with 208B `OPENSSL_cleanse`), `bssl_sha384_oneshot`,
   `bssl_hkdf_extract_sha384` (`secret` before `salt`, writes `*out_len = 48`), and
   `bssl_hkdf_expand_sha384` (permitting `prk_len < 48`).
4. Closed `boringSha384Mod_ok : ModuleOk boringSha384Env boringSha384Mod`, `doitSafe`,
   and closed 24/24 `boringSha384Mod_ct_ok : ModuleOkG ObsSem.ct boringSha384CtEnv boringSha384Mod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha384

open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.Sha512 LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha384.Spec Std.ExtHashMap
open LeanQbe.T.Examples.Crypto.ArithKit (n_sub_mul_div)
open LeanQbe.T.Examples.Crypto.WpKit (wp_jnz_var)

private theorem n_mod128_add_zero {a b : Nat} (h : a % 128 = 0) : (a + b) % 128 = b % 128 := by
  rw [Nat.add_mod, h, Nat.zero_add, Nat.mod_mod]
private theorem n_mod128_short {a b : Nat} (h : a % 128 + b < 128) :
    (a + b) % 128 = a % 128 + b := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left b _) h),
    Nat.mod_eq_of_lt h]
private theorem add_div_2p64_no_carry {a b : Nat} (hc : a % 2 ^ 64 + b < 2 ^ 64) :
    (a + b) / 2 ^ 64 = a / 2 ^ 64 := by
  conv => lhs; rw [← Nat.div_add_mod a (2 ^ 64), Nat.add_assoc]
  rw [Nat.mul_add_div (by decide : 0 < 2 ^ 64), Nat.div_eq_of_lt hc, Nat.add_zero]
private theorem add_div_2p64_carry {a b : Nat} (hb : b < 2 ^ 64) (hge : 2 ^ 64 ≤ a % 2 ^ 64 + b) :
    (a + b) / 2 ^ 64 = a / 2 ^ 64 + 1 := by
  have hlt : a % 2 ^ 64 + b - 2 ^ 64 < 2 ^ 64 :=
    Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add (Nat.mod_lt a (by decide)) hb)
  conv => lhs; rw [← Nat.div_add_mod a (2 ^ 64), Nat.add_assoc]
  rw [Nat.mul_add_div (by decide : 0 < 2 ^ 64), Nat.div_eq_sub_div (by decide) hge,
    Nat.div_eq_of_lt hlt]
private theorem add_mod_2p64_lt_of_carry {a b : Nat} (hb : b < 2 ^ 64)
    (hge : 2 ^ 64 ≤ a % 2 ^ 64 + b) : (a % 2 ^ 64 + b) % 2 ^ 64 < b := by
  have hlt : a % 2 ^ 64 + b - 2 ^ 64 < 2 ^ 64 :=
    Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add (Nat.mod_lt a (by decide)) hb)
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
  exact Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add_right (Nat.mod_lt a (by decide)) b)
private theorem div_2p64_lt_2p32 {a : Nat} (ha : a < 2 ^ 96) : a / 2 ^ 64 < 2 ^ 32 :=
  Nat.div_lt_of_lt_mul ha
private theorem mod128_sub_add_mod {num len : Nat} (hnum : num < 128) (hcan : 128 - num ≤ len) :
    (num + len) % 128 = (len - (128 - num)) % 128 := by
  have h : num + len = 128 + (len - (128 - num)) := by
    conv => lhs; rw [← Nat.add_sub_of_le hcan]
    rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hnum)]
  rw [h, Nat.add_mod_left]

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (h : loadVal m t p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs} (h : storeOk m t p)
    (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (t := t) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs} (h : storeOk m t p)
    (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (t := t) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

/-! ## 1. `.rodata` `K512[80]` & 96-Bit `SHA512_CTX` Bit-Level Lemmas -/

private theorem foldl_push8_size (xs : List UInt64) (acc : ByteArray) :
    (xs.foldl (fun acc w =>
      let n := w.toNat
      acc.push (UInt8.ofNat (n &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 8) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 16) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 24) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 32) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 40) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 48) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 56) &&& 0xFF))) acc).size =
      acc.size + 8 * xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]; simp only [ByteArray.size_push]
    rw [show acc.size + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = acc.size + 8 from rfl,
      Nat.add_assoc, Nat.add_comm 8, ← Nat.mul_succ]

private theorem push8_word_eq (w : UInt64) :
    [UInt8.ofNat (w.toNat &&& 0xFF), UInt8.ofNat ((w.toNat >>> 8) &&& 0xFF),
      UInt8.ofNat ((w.toNat >>> 16) &&& 0xFF), UInt8.ofNat ((w.toNat >>> 24) &&& 0xFF),
      UInt8.ofNat ((w.toNat >>> 32) &&& 0xFF), UInt8.ofNat ((w.toNat >>> 40) &&& 0xFF),
      UInt8.ofNat ((w.toNat >>> 48) &&& 0xFF), UInt8.ofNat ((w.toNat >>> 56) &&& 0xFF)] =
      Int.toBytes 8 (w.toBitVec.setWidth 64).toInt := by
  have hmod : Int.toBytes 8 (w.toBitVec.setWidth 64).toInt = Int.toBytes 8 (w.toNat : Int) := by
    rw [BitVec.setWidth_eq, ← Int.toBytes_emod, ← Int.toBytes_emod (x := (w.toNat : Int))]
    congr 1
    simp only [Int.take, BitVec.toInt_eq_toNat_cond, show w.toBitVec.toNat = w.toNat from rfl]
    split
    · rfl
    · exact Int.sub_emod_right _ _
  rw [hmod]
  have hb : ∀ (k : Nat), UInt8.ofNat ((w.toNat >>> k) &&& 0xFF) =
      UInt8.ofNat ((w.toNat / 2 ^ k) % 256) := fun k => by
    rw [Nat.shiftRight_eq_div_pow, show (0xFF : Nat) = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h0 : UInt8.ofNat (w.toNat &&& 0xFF) = UInt8.ofNat (w.toNat % 256) := by
    rw [show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [h0, hb 8, hb 16, hb 24, hb 32, hb 40, hb 48, hb 56]
  have hdiv : ∀ (m : Nat), ((m : Int) / 256 : Int) = ((m / 256 : Nat) : Int) := fun _ => rfl
  simp only [Int.toBytes, hdiv, Nat.div_div_eq_div_mul]
  rfl

private theorem foldl_push8_toList (xs : List UInt64) (acc : ByteArray) :
    (xs.foldl (fun acc w =>
      let n := w.toNat
      acc.push (UInt8.ofNat (n &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 8) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 16) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 24) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 32) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 40) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 48) &&& 0xFF))
        |>.push (UInt8.ofNat ((n >>> 56) &&& 0xFF))) acc).data.toList =
      acc.data.toList ++ bytesOf (t := i64) (xs.map UInt64.toBitVec) := by
  induction xs generalizing acc with
  | nil => simp [bytesOf]
  | cons w ws ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    have hcons : bytesOf (t := i64) (w.toBitVec :: ws.map UInt64.toBitVec) =
        Int.toBytes 8 (w.toBitVec.setWidth 64).toInt ++
          bytesOf (t := i64) (ws.map UInt64.toBitVec) := rfl
    rw [hcons, ← push8_word_eq w]
    simp only [ByteArray.push, Array.toList_push, List.append_assoc, List.cons_append,
      List.nil_append]

public theorem k512RodataDef384_byteSize : k512RodataDef384.byteSize = 640 := by
  have hsz := foldl_push8_size k512UInt64List384 ByteArray.empty
  have hlen : k512UInt64List384.length = 80 := by simp [k512UInt64List384]
  rw [hlen] at hsz
  have h640 : ByteArray.empty.size + 8 * 80 = 640 := rfl
  rw [h640] at hsz
  simpa only [k512RodataDef384, RodataDef.ofU64s, RodataDef.ofBytes, RodataDef.byteSize,
    RodataItem.listByteSize, RodataItem.byteSize, Nat.add_zero] using hsz

public theorem k512RodataDef384_alignOk : k512RodataDef384.alignOk = true := by decide

public theorem k512RodataDef384_evalBytes_eq :
    k512RodataDef384.evalBytes = bytesOf (t := i64) k512Words := by
  have h := foldl_push8_toList k512UInt64List384 ByteArray.empty
  have hmap : k512UInt64List384.map UInt64.toBitVec = k512Words := by decide
  rw [hmap] at h
  have hemp : ByteArray.empty.data.toList = [] := rfl
  rw [hemp, List.nil_append] at h
  simpa only [k512RodataDef384, RodataDef.ofU64s, RodataDef.ofBytes, RodataDef.evalBytes,
    RodataItem.listEvalBytes, RodataItem.evalBytes, List.append_nil] using h

private theorem testBit_eq_false_of_lt {n i : Nat} (h : n < 2 ^ i) : n.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; rfl

/-- Any read-only segment holding `k512RodataDef384` at `p` equals `array64 p k512Words`. -/
public theorem k512RodataDef384_at_eq_array64 (p : BitVec 64) :
    bytes p k512RodataDef384.evalBytes = array64 p k512Words := by
  rw [k512RodataDef384_evalBytes_eq,
    ← array64_eq_bytesOf_At p k512Words (by rw [k512Words_length]; decide)]

private theorem packSha512CtxMeta_num {num mdLen high : Nat} (hn : num < 65536) :
    packSha512CtxMeta num mdLen high &&& 65535#64 = BitVec.ofNat 64 num := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [packSha512CtxMeta, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · have hm : (65535 : Nat).testBit i = true := by
      have : 65535 = 2 ^ 16 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h16
    simp [h16, hm, Nat.not_le.mpr (Nat.lt_trans h16 (by decide : 16 < 32)), Nat.mod_eq_of_lt hn]
  · have hm : (65535 : Nat).testBit i = false := by
      have : 65535 = 2 ^ 16 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h16
    have hn0 : num.testBit i = false := testBit_eq_false_of_lt
      (Nat.lt_of_lt_of_le (m := 2 ^ 16) hn (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp h16)))
    simp [hm, hn0]

private theorem packSha512CtxMeta_mdMask (num high : Nat) :
    packSha512CtxMeta num 48 high &&& 0x00000000ffff0000#64 = BitVec.ofNat 64 48 <<< 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [packSha512CtxMeta, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h1 : i < 16
  · have hm : (0x00000000ffff0000 : Nat).testBit i = false := by
      have : 0x00000000ffff0000 = (2 ^ 16 - 1) * 2 ^ 16 := by decide
      rw [this, Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [Nat.not_le.mpr h1]
    simp [hm, Nat.not_le.mpr h1]
  · have hge16 : 16 ≤ i := Nat.not_lt.mp h1
    by_cases h2 : i < 32
    · have hm : (0x00000000ffff0000 : Nat).testBit i = true := by
        have : 0x00000000ffff0000 = (2 ^ 16 - 1) * 2 ^ 16 := by decide
        rw [this, Nat.mul_comm, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
        simp [hge16, Nat.sub_lt_left_of_lt_add hge16 (show i < 16 + 16 from h2)]
      have hn0 : (num % 65536).testBit i = false := testBit_eq_false_of_lt
        (Nat.lt_of_lt_of_le (m := 2 ^ 16) (Nat.mod_lt _ (by decide))
          (Nat.pow_le_pow_right (by decide) hge16))
      simp [hm, hn0, hge16, Nat.not_le.mpr h2]
    · have hsub16 : 16 ≤ i - 16 := Nat.le_sub_of_add_le' (Nat.not_lt.mp h2)
      have hm : (0x00000000ffff0000 : Nat).testBit i = false := by
        have : 0x00000000ffff0000 = (2 ^ 16 - 1) * 2 ^ 16 := by decide
        rw [this, Nat.mul_comm, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
        simp [hge16, Nat.not_lt.mpr hsub16]
      have h48 : (48 : Nat).testBit (i - 16) = false := testBit_eq_false_of_lt
        (Nat.lt_of_lt_of_le (by decide : 48 < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hsub16))
      simp [hm, h48]

private theorem packSha512CtxMeta_mdLen {num mdLen high : Nat} (hm : mdLen < 65536) :
    (packSha512CtxMeta num mdLen high >>> 16) &&& 65535#64 = BitVec.ofNat 64 mdLen := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [packSha512CtxMeta, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and]
  by_cases h16 : i < 16
  · have hmask : (65535 : Nat).testBit i = true := by
      have : 65535 = 2 ^ 16 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h16
    have hn0 : (num % 65536).testBit (16 + i) = false := testBit_eq_false_of_lt
      (Nat.lt_of_lt_of_le (m := 2 ^ 16) (Nat.mod_lt _ (by decide))
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 16 i)))
    have hlt32 : 16 + i < 32 := Nat.add_lt_add_left h16 16
    simp [hmask, hn0, hi, Nat.lt_trans hlt32 (by decide : 32 < 64),
      Nat.not_lt.mpr (Nat.le_add_right 16 i), hlt32, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hm]
  · have hmask : (65535 : Nat).testBit i = false := by
      have : 65535 = 2 ^ 16 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h16
    have hm0 : mdLen.testBit i = false := testBit_eq_false_of_lt
      (Nat.lt_of_lt_of_le (m := 2 ^ 16) hm (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp h16)))
    simp [hmask, hm0]

private theorem packSha512CtxMeta_high {num mdLen high : Nat} (hh : high < 2 ^ 32) :
    packSha512CtxMeta num mdLen high >>> 32 = BitVec.ofNat 64 high := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [packSha512CtxMeta, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · have hn0 : (num % 65536).testBit (32 + i) = false := testBit_eq_false_of_lt
      (Nat.lt_of_lt_of_le (m := 2 ^ 16) (Nat.mod_lt _ (by decide))
        (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) (Nat.le_add_right 32 i))))
    have hm0 : (mdLen % 65536).testBit (32 + i - 16) = false := testBit_eq_false_of_lt
      (Nat.lt_of_lt_of_le (m := 2 ^ 16) (Nat.mod_lt _ (by decide))
        (Nat.pow_le_pow_right (by decide) (Nat.le_sub_of_add_le' (Nat.le_add_right 32 i))))
    simp [hn0, hm0, hi, Nat.add_lt_add_left h32 32, Nat.not_lt.mpr (Nat.le_add_right 32 i),
      Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hh]
  · have hge32 : 32 ≤ i := Nat.not_lt.mp h32
    have hh0 : high.testBit i = false := testBit_eq_false_of_lt
      (Nat.lt_of_lt_of_le hh (Nat.pow_le_pow_right (by decide) hge32))
    simp [Nat.not_lt.mpr (Nat.add_le_add_left hge32 32), hh0]

private theorem packSha512CtxMeta_repack {num high : Nat} (hn : num < 65536) (hh : high < 2 ^ 32) :
    (BitVec.ofNat 64 num ||| (BitVec.ofNat 64 48 <<< 16)) ||| (BitVec.ofNat 64 high <<< 32) =
      packSha512CtxMeta num 48 high := by
  simp only [packSha512CtxMeta, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hh,
    show 48 % 65536 = 48 by decide]

private theorem counter96_ovf_iff (a b : Nat) (ha : a < 2 ^ 96) (hb : b < 2 ^ 64) :
    (0x100000000#64).ule
      (BitVec.ofNat 64 (a / 2 ^ 64) +
        if (BitVec.ofNat 64 a + BitVec.ofNat 64 b).ult (BitVec.ofNat 64 b) = true then
          (1 : Val i64) else (0 : Val i64)) = decide (2 ^ 96 ≤ a + b) := by
  have hnl : (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = (a % 2 ^ 64 + b) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hlb : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hh : a / 2 ^ 64 < 2 ^ 32 := div_2p64_lt_2p32 ha
  have hlt64 : a / 2 ^ 64 < 2 ^ 64 := Nat.lt_trans hh (by decide)
  by_cases hc : a % 2 ^ 64 + b < 2 ^ 64
  · have hult : (BitVec.ofNat 64 a + BitVec.ofNat 64 b).ult (BitVec.ofNat 64 b) = false := by
      simp [BitVec.ult, hnl, hlb, Nat.mod_eq_of_lt hc]
    have hzero : (BitVec.ofNat 64 (a / 2 ^ 64) + (0 : Val i64)).toNat = a / 2 ^ 64 := by
      change (BitVec.ofNat 64 (a / 2 ^ 64) + 0#64).toNat = a / 2 ^ 64
      rw [BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.ule, hzero]
    have hno : ¬ (2 ^ 96 ≤ a + b) := fun hle =>
      Nat.not_le.mpr hh (add_div_2p64_no_carry hc ▸ (Nat.le_div_iff_mul_le (by decide)).mpr hle)
    rw [show (0x100000000#64).toNat = 2 ^ 32 from rfl,
      decide_eq_false (Nat.not_le.mpr hh), decide_eq_false hno]
  · have hge : 2 ^ 64 ≤ a % 2 ^ 64 + b := Nat.not_lt.mp hc
    have hult : (BitVec.ofNat 64 a + BitVec.ofNat 64 b).ult (BitVec.ofNat 64 b) = true := by
      rw [BitVec.ult, hnl, hlb]; exact decide_eq_true (add_mod_2p64_lt_of_carry hb hge)
    have hsum : (BitVec.ofNat 64 (a / 2 ^ 64) + (1 : Val i64)).toNat = a / 2 ^ 64 + 1 := by
      change (BitVec.ofNat 64 (a / 2 ^ 64) + 1#64).toNat = a / 2 ^ 64 + 1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hh) (by decide))]
    simp only [hult, ↓reduceIte, BitVec.ule, hsum]
    rw [show (0x100000000#64).toNat = 2 ^ 32 from rfl]
    have hq := add_div_2p64_carry hb hge
    by_cases hhi : 2 ^ 32 ≤ a / 2 ^ 64 + 1
    · rw [decide_eq_true hhi,
        decide_eq_true (show 2 ^ 32 * 2 ^ 64 ≤ a + b from
          (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 64)).mp (hq.symm ▸ hhi))]
    · rw [decide_eq_false hhi, decide_eq_false fun hle =>
        hhi (hq ▸ (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 64)).mpr hle)]

private theorem counter96_add_carry (a b : Nat) (hb : b < 2 ^ 64) (hab : a + b < 2 ^ 96) :
    let oldLow := BitVec.ofNat 64 a
    let lenBv := BitVec.ofNat 64 b
    let newLow := oldLow + lenBv
    let carry : BitVec 64 := if newLow.ult lenBv then 1#64 else 0#64
    newLow = BitVec.ofNat 64 (a + b) ∧
      BitVec.ofNat 64 (a / 2 ^ 64) + carry = BitVec.ofNat 64 ((a + b) / 2 ^ 64) := by
  refine ⟨(BitVec.ofNat_add a b).symm, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 96 := Nat.lt_of_le_of_lt (Nat.le_add_right a b) hab
  have hqA : a / 2 ^ 64 < 2 ^ 64 := Nat.lt_trans (div_2p64_lt_2p32 ha) (by decide)
  have hqAB : (a + b) / 2 ^ 64 < 2 ^ 64 := Nat.lt_trans (div_2p64_lt_2p32 hab) (by decide)
  have hnl : (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = (a % 2 ^ 64 + b) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hlb : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  by_cases hc : a % 2 ^ 64 + b < 2 ^ 64
  · have hult : (BitVec.ofNat 64 a + BitVec.ofNat 64 b).ult (BitVec.ofNat 64 b) = false := by
      simp [BitVec.ult, hnl, hlb, Nat.mod_eq_of_lt hc]
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hqA, Nat.mod_eq_of_lt hqAB, add_div_2p64_no_carry hc]
  · have hge : 2 ^ 64 ≤ a % 2 ^ 64 + b := Nat.not_lt.mp hc
    have hult : (BitVec.ofNat 64 a + BitVec.ofNat 64 b).ult (BitVec.ofNat 64 b) = true := by
      rw [BitVec.ult, hnl, hlb]; exact decide_eq_true (add_mod_2p64_lt_of_carry hb hge)
    have hq := add_div_2p64_carry hb hge
    simp only [hult, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hqA, Nat.mod_eq_of_lt hqAB,
      show (1 : Nat) % 2 ^ 64 = 1 by decide, Nat.mod_eq_of_lt (hq ▸ hqAB), hq]

private theorem bitlen96_nh_nl (n : Nat) (_hn : n < 2 ^ 96) :
    let high := BitVec.ofNat 64 (n / 2 ^ 64)
    let low := BitVec.ofNat 64 n
    ((high <<< 3) ||| (low >>> 61)) = BitVec.ofNat 64 ((8 * n) / 2 ^ 64) ∧
      (low <<< 3) = BitVec.ofNat 64 (8 * n) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    have hdiv : (8 * n) / 2 ^ 64 = n / 2 ^ 61 := by
      rw [show (2 ^ 64 : Nat) = 8 * 2 ^ 61 from rfl, Nat.mul_div_mul_left n _ (by decide)]
    rw [hdiv, Nat.testBit_div_two_pow]
    by_cases h3 : i < 3
    · rw [Nat.testBit_div_two_pow]
      simp only [h3, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
        Nat.add_lt_add_right h3 61, Bool.true_and, Nat.add_comm 61 i]
    · have hge3 : 3 ≤ i := Nat.not_lt.mp h3
      have hsub : i - 3 + 64 = i + 61 := by
        rw [show (64 : Nat) = 3 + 61 from rfl, ← Nat.add_assoc, Nat.sub_add_cancel hge3]
      simp only [h3, decide_false, Bool.not_false, Bool.true_and,
        Nat.lt_of_le_of_lt (Nat.sub_le i 3) hi, decide_true,
        Nat.not_lt.mpr (Nat.add_le_add_left hge3 61), Bool.false_and, Bool.or_false,
        Nat.testBit_div_two_pow, hsub]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm _ 8, Nat.mul_mod_mod]

/-! ## 2. Live 208B `SHA512_CTX` Memory Predicate (`BsslSha384CtxMem`) -/

/-- Exact 208B live BoringSSL `SHA512_CTX` separation-logic invariant for accumulated `acc`. -/
@[expose] public def BsslSha384CtxMem (acc : List UInt8) (ctx : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 128
  let metaW := packSha512CtxMeta r 48 (acc.length / 2 ^ 64)
  let lowW := BitVec.ofNat 64 acc.length
  array64 ctx (sha384Chain acc).toList ⋆
    array64 (ctx + 64) [metaW, lowW] ⋆
    bytes (ctx + 80) (sha384Tail acc) ⋆
    region (ctx + 80 + BitVec.ofNat 64 r) (128 - r)

public theorem bsslSha384CtxMem_aligned {acc : List UInt8} {ctx : BitVec 64}
    (hal : acc.length % 128 = 0) :
    BsslSha384CtxMem acc ctx =
      (array64 ctx (sha384Chain acc).toList ⋆
        array64 (ctx + 64) [packSha512CtxMeta 0 48 (acc.length / 2 ^ 64),
          BitVec.ofNat 64 acc.length] ⋆
        region (ctx + 80) 128) := by
  have hnil : sha384Tail acc = [] :=
    List.eq_nil_of_length_eq_zero (by rw [sha384Tail_length]; exact hal)
  dsimp only [BsslSha384CtxMem]; rw [hal, hnil]; unfold bytes
  rw [← eq_nil_At (ctx + 80), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  sep_perm!

private theorem collapse_bsslCtx208 {ctx : BitVec 64} {stW metaWs : List (BitVec 64)}
    {blkBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : stW.length = 8) (hmeta : metaWs.length = 2) (hblk : blkBs.length = 128)
    (hm : (array64 ctx stW ⋆ array64 (ctx + 64) metaWs ⋆ bytes (ctx + 80) blkBs ⋆ R) m) :
    (region ctx bsslSha512CtxBytes ⋆ R) m := by
  have h1 := sep_array64_to_region (a := ctx) (n := 8)
    (R := array64 (ctx + 64) metaWs ⋆ bytes (ctx + 80) blkBs ⋆ R) hst (by decide) (fperm% hm)
  have h2 := sep_array64_to_region (a := ctx + 64) (n := 2)
    (R := region ctx 64 ⋆ bytes (ctx + 80) blkBs ⋆ R) hmeta (by decide) (fperm% h1)
  have h3 := sep_bytes_to_region (a := ctx + 80) (n := 128)
    (R := region ctx 64 ⋆ region (ctx + 64) 16 ⋆ R) hblk (fperm% h2)
  have h4 := sep_region_merge (a := ctx) (n1 := 64) (n2 := 16)
    (R := region (ctx + 80) 128 ⋆ R) (by decide)
    (by rw [show BitVec.ofNat 64 64 = 64#64 from rfl]; exact fperm% h3)
  rw [show (64 + 16 : Nat) = 80 from rfl] at h4
  exact sep_region_merge (a := ctx) (n1 := 80) (n2 := 128) (R := R) (by decide)
    (by rw [show BitVec.ofNat 64 80 = 80#64 from rfl]; exact fperm% h4)

private theorem split_bsslCtx208 (ctx : BitVec 64) :
    region ctx bsslSha512CtxBytes =
      (region ctx 64 ⋆ region (ctx + 64) 16 ⋆ region (ctx + 80) 128) := by
  rw [show bsslSha512CtxBytes = 64 + (16 + 128) from rfl,
    region_split (by decide), region_split (by decide),
    show ctx + BitVec.ofNat 64 64 + BitVec.ofNat 64 16 = ctx + 80 from by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl,
    show ctx + BitVec.ofNat 64 64 = ctx + 64 from rfl]
  sep_perm!

/-! ## 3. Functional WP Specifications & Proofs for the 6 BoringSSL Entrypoints -/

@[expose] public def bsslSha384InitSpec : Spec [i64] [i64] :=
  fun (ctx, ()) m Q _ =>
    ∃ R, (region ctx bsslSha512CtxBytes ⋆ R) m ∧
      ∀ m', (BsslSha384CtxMem [] ctx ⋆ R) m' → Q (1#64, ()) m'

public theorem bsslSha384Init_wp {Γ : Env} (hIv : Γ.Has "sha384_init_iv" sha384InitIvSpec) :
    ∀ xs m Q X, bsslSha384InitSpec xs m Q X → Func.wp Γ bsslSha384InitFn.body xs m Q X := by
  rintro ⟨ctx, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, bsslSha384InitFn]
  rw [split_bsslCtx208 ctx] at hm
  refine wp_call_has hIv (fun _ m1 => (array64 ctx initState384.toList ⋆
      region (ctx + 64) 16 ⋆ region (ctx + 80) 128 ⋆ R) m1)
    ⟨region (ctx + 64) 16 ⋆ region (ctx + 80) 128 ⋆ R, fperm% hm,
      fun _ h => by dsimp only [vals, Arg.val] at h ⊢; exact fperm% h⟩ fun _ m1 hm1 => ?_
  fsteps_straight
  obtain ⟨mws, hmws, hm1a⟩ := sep_region_to_array64 (a := ctx + 64) (k := 2)
    (R := array64 ctx initState384.toList ⋆ region (ctx + 80) 128 ⋆ R) (by decide)
    (by rw [show (8 * 2 : Nat) = 16 from rfl]; exact fperm% hm1)
  rcases mws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try (simp at hmws; done)
  obtain ⟨hok0, hm2⟩ := store_array64 (a := ctx + 64) (i := 0) bsslSha512CtxMetaInit384
    (by simp) hm1a
  rw [show ctx + 64 + BitVec.ofNat 64 (8 * 0) = ctx + 64 from BitVec.add_zero _] at hok0 hm2
  obtain ⟨hok1, hm3⟩ := store_array64 (a := ctx + 64) (i := 1) 0#64 (by simp) hm2
  rw [show ctx + 64 + BitVec.ofNat 64 (8 * 1) = ctx + 72 from by
    rw [BitVec.add_assoc]; rfl] at hok1 hm3
  refine wp_st_imm hok0 ?_; fsteps_straight; refine wp_st_imm hok1 ?_; fsteps_straight
  refine hQ _ ?_
  rw [bsslSha384CtxMem_aligned rfl]
  dsimp only [List.set, bsslSha512CtxMetaInit384] at hm3 ⊢
  rw [show sha384Chain [] = initState384 from rfl]
  exact fperm% hm3

@[expose] public def bsslSha384UpdateSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, data, len, kptr, wptr, ()) m Q _ =>
    ∃ (acc : List UInt8) (R : Mem 64 → Prop),
      acc.length < 2 ^ 96 ∧
      if len = 0#64 then
        (BsslSha384CtxMem acc ctx ⋆ R) m ∧ Q (1#64, ()) m
      else if acc.length + len.toNat < 2 ^ 96 then
        ∃ sbs : List UInt8, len.toNat ≤ sbs.length ∧ sbs.length ≤ 2 ^ 64 ∧
          (BsslSha384CtxMem acc ctx ⋆ bytes data sbs ⋆ array64 kptr k512Words ⋆
            region wptr 128 ⋆ R) m ∧
          ∀ m', (BsslSha384CtxMem (acc ++ sbs.take len.toNat) ctx ⋆ bytes data sbs ⋆
            array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → Q (1#64, ()) m'
      else
        (BsslSha384CtxMem acc ctx ⋆ R) m ∧ Q (0#64, ()) m

/-- Fail-closed runtime guard: corrupted `num ≥ 128` in `SHA512_CTX` is rejected (`ret 0`)
without mutating memory or dereferencing `data`. -/
public theorem bsslSha384Update_reject_badNum_wp (Γ : Env) {ctx data len kptr wptr mhdr low :
    BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hbad : 128 ≤ (mhdr &&& 65535#64).toNat)
    (hm : (array64 (ctx + 64) [mhdr, low] ⋆ R) m) (hQ : Q (0#64, ()) m) :
    Func.wp Γ bsslSha384UpdateFn.body (ctx, data, len, kptr, wptr, ()) m Q X := by
  dsimp only [Func.wp, bsslSha384UpdateFn]; fsteps_straight
  have hld : loadVal m i64 (ctx + 64) = some mhdr := by
    simpa using loadVal_array64 (a := ctx + 64) (i := 0) (by simp) hm
  refine wp_ld hld ?_; fsteps_straight
  rw [show (128 : BitVec 64).ule (mhdr &&& 65535) = true by
    simp [BitVec.ule, BitVec.toNat_ofNat]; exact hbad]
  exact wp_jnz_var (fun _ => by fsteps_straight; exact hQ) (fun hf => Bool.noConfusion hf)

public theorem bsslSha384Update_wp {Γ : Env}
    (hCopy : Γ.Has "sha384_copy_bytes" sha384CopyBytesSpec)
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    (hCompB : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec) :
    ∀ xs m Q X, bsslSha384UpdateSpec xs m Q X → Func.wp Γ bsslSha384UpdateFn.body xs m Q X := by
  rintro ⟨ctx, data, len, kptr, wptr, ⟨⟩⟩ m Q X ⟨acc, R, hacc96, hspec⟩
  dsimp only [Func.wp, bsslSha384UpdateFn]; fsteps_straight
  let r := acc.length % 128
  have hrLt : r < 128 := Nat.mod_lt _ (by decide)
  let metaW := packSha512CtxMeta r 48 (acc.length / 2 ^ 64)
  let lowW := BitVec.ofNat 64 acc.length
  have hbadF : (128 : BitVec 64).ule (metaW &&& 65535) = false := by
    dsimp only [metaW]; rw [show (65535 : BitVec 64) = 65535#64 from rfl,
      packSha512CtxMeta_num (Nat.lt_trans hrLt (by decide))]
    simp [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hrLt (by decide : 128 < 2 ^ 64)), Nat.not_le.mpr hrLt]
  by_cases hlen0 : len = 0#64
  · rw [ite_eq_left hlen0] at hspec; rcases hspec with ⟨hm, hQ⟩
    have hmMeta : (array64 (ctx + 64) [metaW, lowW] ⋆ (array64 ctx (sha384Chain acc).toList ⋆
        bytes (ctx + 80) (sha384Tail acc) ⋆ region (ctx + 80 + BitVec.ofNat 64 r) (128 - r) ⋆
        R)) m := by dsimp only [BsslSha384CtxMem] at hm; exact fperm% hm
    have hldMeta : loadVal m i64 (ctx + 64) = some metaW := by
      simpa using loadVal_array64 (a := ctx + 64) (i := 0) (by simp) hmMeta
    refine wp_ld hldMeta ?_; fsteps_straight
    rw [hbadF]; refine wp_jnz_var (fun hf => Bool.noConfusion hf) (fun _ => ?_); fsteps_straight
    subst hlen0
    exact wp_jnz_var (fun _ => by fsteps_straight; exact hQ) (fun hne => Bool.noConfusion hne)
  · rw [ite_eq_right hlen0] at hspec
    by_cases h96 : acc.length + len.toNat < 2 ^ 96
    · rw [ite_eq_left h96] at hspec
      rcases hspec with ⟨sbs, hlenLe, hsFit, hm, hQ⟩
      let bs := sbs.take len.toNat; let sbsRest := sbs.drop len.toNat
      have hbsLen : bs.length = len.toNat := List.length_take_of_le hlenLe
      have hlenBv : len = BitVec.ofNat 64 bs.length :=
        BitVec.eq_of_toNat_eq (by rw [hbsLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt len.isLt])
      have hEqSbs : bytes data sbs =
          (bytes data bs ⋆ bytes (data + BitVec.ofNat 64 bs.length) sbsRest) := by
        conv => lhs; rw [← List.take_append_drop len.toNat sbs]
        exact bytes_append_sep data bs sbsRest (by
          rw [← List.length_append]; dsimp only [bs, sbsRest]
          rw [List.take_append_drop]; exact hsFit)
      let R0 := bytes (data + BitVec.ofNat 64 bs.length) sbsRest ⋆ R
      have hm0 : (BsslSha384CtxMem acc ctx ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
          region wptr 128 ⋆ R0) m := by rw [hEqSbs] at hm; dsimp only [R0]; exact fperm% hm
      have hQ0 : ∀ m', (BsslSha384CtxMem (acc ++ bs) ctx ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
          region wptr 128 ⋆ R0) m' → Q (1#64, ()) m' := by
        intro m' hm'
        have hmRe : (BsslSha384CtxMem (acc ++ bs) ctx ⋆ (bytes data bs ⋆
            bytes (data + BitVec.ofNat 64 bs.length) sbsRest) ⋆ array64 kptr k512Words ⋆
            region wptr 128 ⋆ R) m' := by dsimp only [R0] at hm'; exact fperm% hm'
        rw [← hEqSbs] at hmRe; exact hQ m' hmRe
      have hmMeta : (array64 (ctx + 64) [metaW, lowW] ⋆ (array64 ctx (sha384Chain acc).toList ⋆
          bytes (ctx + 80) (sha384Tail acc) ⋆ region (ctx + 80 + BitVec.ofNat 64 r) (128 - r) ⋆
          bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R0)) m := by
        dsimp only [BsslSha384CtxMem] at hm0; exact fperm% hm0
      have hldMeta : loadVal m i64 (ctx + 64) = some metaW := by
        simpa using loadVal_array64 (a := ctx + 64) (i := 0) (by simp) hmMeta
      have hldLow : loadVal m i64 (ctx + 72) = some lowW := by
        have h := loadVal_array64 (a := ctx + 64) (i := 1) (by simp) hmMeta
        rwa [show ctx + 64 + BitVec.ofNat 64 (8 * 1) = ctx + 72 from by
          rw [BitVec.add_assoc]; rfl] at h
      refine wp_ld hldMeta ?_; fsteps_straight
      rw [hbadF]; refine wp_jnz_var (fun hf => Bool.noConfusion hf) (fun _ => ?_); fsteps_straight
      refine wp_jnz_var (fun heq => absurd (beq_iff_eq.mp heq) hlen0) (fun _ => ?_)
      fsteps_straight; refine wp_ld hldLow ?_; fsteps_straight
      dsimp only [metaW]
      have hbsLt : bs.length < 2 ^ 64 := hbsLen.symm ▸ len.isLt
      have hsum96 : acc.length + bs.length < 2 ^ 96 := hbsLen.symm ▸ h96
      rw [show (65535 : BitVec 64) = 65535#64 from rfl,
        packSha512CtxMeta_num (Nat.lt_trans hrLt (by decide)), packSha512CtxMeta_mdMask,
        packSha512CtxMeta_high (div_2p64_lt_2p32 hacc96), hlenBv]
      have hovfF := counter96_ovf_iff acc.length bs.length hacc96 hbsLt
      rw [decide_eq_false (Nat.not_le.mpr hsum96)] at hovfF
      dsimp only [lowW]
      refine wp_jnz_var (fun ht => Bool.noConfusion (ht.symm.trans hovfF)) (fun _ => ?_)
      have ⟨hnlow, hnhigh⟩ := counter96_add_carry acc.length bs.length hbsLt hsum96
      obtain ⟨hokLow, hmLow⟩ := store_array64 (a := ctx + 64) (i := 1)
        (lowW + BitVec.ofNat 64 bs.length) (by simp) hmMeta
      rw [show ctx + 64 + BitVec.ofNat 64 (8 * 1) = ctx + 72 from by
        rw [BitVec.add_assoc]; rfl] at hokLow hmLow
      refine wp_st hokLow ?_; fsteps_straight
      rw [hnlow] at hmLow ⊢
      dsimp only [List.set] at hmLow
      have hnhigh' : BitVec.ofNat 64 (acc.length / 2 ^ 64) +
          (if (BitVec.ofNat 64 (acc.length + bs.length)).ult (BitVec.ofNat 64 bs.length) = true then
            (1 : BitVec 64) else (0 : BitVec 64)) =
          BitVec.ofNat 64 ((acc.length + bs.length) / 2 ^ 64) := by
        rw [← hnlow]
        simpa [show (1 : BitVec 64) = 1#64 from rfl, show (0 : BitVec 64) = 0#64 from rfl]
          using hnhigh
      let newLow := BitVec.ofNat 64 (acc.length + bs.length)
      let newHigh := (acc.length + bs.length) / 2 ^ 64
      have hnewHighLt : newHigh < 2 ^ 32 := div_2p64_lt_2p32 hsum96
      change (array64 (ctx + 64) [metaW, newLow] ⋆ _) _ at hmLow
      refine wp_join_group (fun (datA, lenA, ()) mA =>
        ∃ (accA bsA : List UInt8) (RA : Mem 64 → Prop),
          accA.length % 128 = 0 ∧ lenA = BitVec.ofNat 64 bsA.length ∧ bsA.length < 2 ^ 64 ∧
          accA ++ bsA = acc ++ bs ∧
          (array64 ctx (sha384Chain accA).toList ⋆ array64 (ctx + 64) [metaW, newLow] ⋆
            region (ctx + 80) 128 ⋆ bytes datA bsA ⋆ array64 kptr k512Words ⋆
            region wptr 128 ⋆ RA) mA ∧
          ∀ m', (BsslSha384CtxMem (accA ++ bsA) ctx ⋆ bytes datA bsA ⋆ array64 kptr k512Words ⋆
            region wptr 128 ⋆ RA) m' →
            (BsslSha384CtxMem (acc ++ bs) ctx ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
              region wptr 128 ⋆ R0) m') ?_ ?_
      · rintro _ ⟨datA, lenA, ⟨⟩⟩ mA ⟨accA, bsA, RA, halA, rfl, hbsALt, happA, hmA, hcA⟩
        dsimp only [Blocks.get_here]; fsteps_straight
        let q := bsA.length / 128; let rA := bsA.length % 128
        have hrALt : rA < 128 := Nat.mod_lt _ (by decide)
        have hbsAFit : bsA.length ≤ 2 ^ 64 := Nat.le_of_lt hbsALt
        rw [bv64_lshr7_nat bsA.length hbsALt, bv64_and127_nat bsA.length hbsALt]
        have hqbv : (BitVec.ofNat 64 q).toNat = q := by
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hbsALt)]
        refine stepCompB384_wp hCompB (init := sha384Chain accA) (bs := bsA) hqbv
          (Nat.mul_div_le _ 128) hbsAFit
          (R := array64 (ctx + 64) [metaW, newLow] ⋆ region (ctx + 80) 128 ⋆ RA)
          (fperm% hmA) fun m1 hm1 => ?_
        fsteps_straight; rw [bv64_shl7_nat q (Nat.lt_of_le_of_lt (Nat.mul_div_le _ 128) hbsALt)]
        let fullA := bsA.take (128 * q); let tailA := bsA.drop (128 * q)
        have hfullALen : fullA.length = 128 * q := List.length_take_of_le (Nat.mul_div_le _ 128)
        have htailALen : tailA.length = rA := by
          dsimp only [tailA, q, rA]; rw [List.length_drop, n_sub_mul_div]
        have hEqBsA : bytes datA bsA =
            (bytes datA fullA ⋆ bytes (datA + BitVec.ofNat 64 (128 * q)) tailA) := by
          conv => lhs; rw [← List.take_append_drop (128 * q) bsA]
          rw [bytes_append_sep datA fullA tailA
            (by rw [← List.length_append]; dsimp only [fullA, tailA]
                rw [List.take_append_drop]; exact hbsAFit), hfullALen]
        have hreg128 : region (ctx + 80) 128 =
            (region (ctx + 80) rA ⋆ region (ctx + 80 + BitVec.ofNat 64 rA) (128 - rA)) := by
          have hadd := Nat.add_sub_of_le (Nat.le_of_lt hrALt)
          have hs := region_split (a := ctx + 80) (n1 := rA) (n2 := 128 - rA)
            (hadd.symm ▸ by decide)
          rwa [hadd] at hs
        have hrbv : (BitVec.ofNat 64 rA).toNat = rA := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hrALt (by decide))]
        refine stepCopy384_wp hCopy hrbv (by rw [htailALen]; exact Nat.le_refl _)
          (htailALen ▸ Nat.le_of_lt (Nat.lt_trans hrALt (by decide)))
          (R := region (ctx + 80 + BitVec.ofNat 64 rA) (128 - rA) ⋆
            array64 ctx (sha512CompressBlocks q (sha384Chain accA) bsA 0).toList ⋆
            array64 (ctx + 64) [metaW, newLow] ⋆ bytes datA fullA ⋆ array64 kptr k512Words ⋆
            region wptr 128 ⋆ RA)
          (by rw [hEqBsA, hreg128] at hm1; exact fperm% hm1) fun m2 hm2 => ?_
        fsteps_straight; rw [List.take_of_length_le (by rw [htailALen]; exact Nat.le_refl _)] at hm2
        have hmetaEq : (BitVec.ofNat 64 (bsA.length % 128) ||| 48#64 <<< 16 |||
            (BitVec.ofNat 64 (acc.length / 2 ^ 64) +
              if (BitVec.ofNat 64 (acc.length + bs.length)).ult (BitVec.ofNat 64 bs.length) = true
              then (1 : BitVec 64) else (0 : BitVec 64)) <<< 32) =
            packSha512CtxMeta rA 48 newHigh := by
          rw [hnhigh', packSha512CtxMeta_repack (Nat.lt_trans hrALt (by decide)) hnewHighLt]
        have hm2a : (array64 (ctx + 64) [metaW, newLow] ⋆ (bytes (ctx + 80) tailA ⋆
            bytes (datA + BitVec.ofNat 64 (128 * q)) tailA ⋆
            region (ctx + 80 + BitVec.ofNat 64 rA) (128 - rA) ⋆
            array64 ctx (sha512CompressBlocks q (sha384Chain accA) bsA 0).toList ⋆
            bytes datA fullA ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ RA)) m2 := fperm% hm2
        obtain ⟨hokM, hm3⟩ := store_array64 (a := ctx + 64) (i := 0)
          (packSha512CtxMeta rA 48 newHigh) (by simp) hm2a
        rw [show ctx + 64 + BitVec.ofNat 64 (8 * 0) = ctx + 64 from BitVec.add_zero _] at hokM hm3
        refine wp_st hokM ?_; fsteps_straight
        refine (congrArg (fun v => Q (1, ()) (storeMem m2 i64 (ctx + 64) v)) hmetaEq).mpr ?_
        refine hQ0 _ (hcA _ ?_)
        dsimp only [List.set] at hm3
        have ⟨hCh, hTl⟩ := sha384Chain_append_aligned accA bsA halA
        have hlenEq : (accA ++ bsA).length = acc.length + bs.length := by
          rw [happA, List.length_append]
        have hmodEq : (accA ++ bsA).length % 128 = rA := by
          rw [List.length_append]; exact n_mod128_add_zero halA
        dsimp only [BsslSha384CtxMem]; rw [hmodEq, hlenEq, hCh, hTl, hEqBsA]
        dsimp only [newLow, newHigh, tailA, q, rA] at hm3 ⊢; exact fperm% hm3
      · intro J hJ; fsteps_straight
        by_cases hr0 : r = 0
        · refine wp_jnz_var (fun _ => ?_)
            (fun hne => by rw [hr0] at hne; exact Bool.noConfusion hne)
          fsteps_straight
          have hnil : sha384Tail acc = [] :=
            List.eq_nil_of_length_eq_zero (by rw [sha384Tail_length]; exact hr0)
          have hnilB : bytes (ctx + 80) [] = emp := by unfold bytes; exact (eq_nil_At _).symm
          rw [hr0, hnil, hnilB, show (128 - 0 : Nat) = 128 from rfl,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hmLow
          exact hJ (data, BitVec.ofNat 64 bs.length, ()) _
            ⟨acc, bs, R0, hr0, rfl, hbsLt, rfl, fperm% hmLow, fun _ h => h⟩
        · have hrNe : BitVec.ofNat 64 r ≠ 0 := fun h => hr0 (by
            have := congrArg BitVec.toNat h
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hrLt (by decide))] at this)
          refine wp_jnz_var (fun heq => absurd (beq_iff_eq.mp heq) hrNe) (fun _ => ?_)
          fsteps_straight
          let need := 128 - r
          have hneedLt : need < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le 128 r) (by decide)
          rw [show (128 : BitVec 64) - BitVec.ofNat 64 r = BitVec.ofNat 64 need from
            bv64_sub_nat 128 r (Nat.le_of_lt hrLt) (by decide)]
          by_cases hcan : need ≤ bs.length
          · rw [bv64_ule_nat need bs.length hneedLt hbsLt, decide_eq_true hcan]
            refine wp_jnz_var (fun _ => ?_) (fun hf => Bool.noConfusion hf); fsteps_straight
            have hneedBv : (BitVec.ofNat 64 need).toNat = need := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hneedLt]
            refine stepCopy384_wp hCopy hneedBv hcan (Nat.le_of_lt hbsLt)
              (R := array64 ctx (sha384Chain acc).toList ⋆ array64 (ctx + 64) [metaW, newLow] ⋆
                bytes (ctx + 80) (sha384Tail acc) ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R0)
              (fperm% hmLow) fun m1 hm1 => ?_
            let fullBlk := sha384Tail acc ++ bs.take need
            have hfullLen : fullBlk.length = 128 := by
              rw [List.length_append, sha384Tail_length, List.length_take_of_le hcan]
              exact Nat.add_sub_of_le (Nat.le_of_lt hrLt)
            have hEqFull : bytes (ctx + 80) fullBlk = (bytes (ctx + 80) (sha384Tail acc) ⋆
                bytes (ctx + 80 + BitVec.ofNat 64 r) (bs.take need)) := by
              dsimp only [fullBlk]
              rw [bytes_append_sep (ctx + 80) (sha384Tail acc) (bs.take need)
                (by rw [← List.length_append, hfullLen]; decide), sha384Tail_length]
            refine wp_compressW_call hCompW ctx (ctx + 80) kptr wptr (sha384Chain acc) fullBlk
              (array64 (ctx + 64) [metaW, newLow] ⋆ bytes data bs ⋆ R0) hfullLen
              (by rw [hEqFull]; exact fperm% hm1) fun m2 hm2 => ?_
            fsteps_straight; let acc1 := acc ++ bs.take need; let bs1 := bs.drop need
            have ⟨hal1, hCh1, happ1⟩ := sha384Chain_fill_partial acc bs hcan
            have hbs1Len : bs1.length = bs.length - need := by simp [bs1]
            rw [bv64_sub_nat bs.length need hcan hbsLt, ← hbs1Len]
            have hEqBs1 : bytes data bs =
                (bytes data (bs.take need) ⋆ bytes (data + BitVec.ofNat 64 need) bs1) := by
              conv => lhs; rw [← List.take_append_drop need bs]
              rw [bytes_append_sep data (bs.take need) bs1
                (by rw [← List.length_append]; dsimp only [bs1]; rw [List.take_append_drop]
                    exact Nat.le_of_lt hbsLt),
                List.length_take_of_le hcan]
            have hm2b : (bytes (ctx + 80) fullBlk ⋆
                (array64 ctx (sha512Compress (sha384Chain acc)
                    (Block512.ofBytesBE fullBlk 0)).toList
                  ⋆ array64 (ctx + 64) [metaW, newLow] ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
                  region wptr 128 ⋆ R0)) m2 := by
              exact fperm% hm2
            have hmReg := sep_bytes_to_region (a := ctx + 80) (n := 128) hfullLen hm2b
            have hCh : sha384Chain acc1 =
                sha512Compress (sha384Chain acc) (Block512.ofBytesBE fullBlk 0) := by
              dsimp only [acc1, fullBlk, need, r]; exact hCh1
            rw [← hCh, hEqBs1] at hmReg
            exact hJ _ m2 ⟨acc1, bs1, bytes data (bs.take need) ⋆ R0, hal1, rfl,
              hbs1Len ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hbsLt,
              by dsimp only [acc1, bs1, need, r]; exact happ1, fperm% hmReg, fun m3 hm3 => by
                rw [show acc1 ++ bs1 = acc ++ bs by
                  dsimp only [acc1, bs1, need, r]; exact happ1] at hm3
                have hm3' : (BsslSha384CtxMem (acc ++ bs) ctx ⋆ (bytes data (bs.take need) ⋆
                  bytes (data + BitVec.ofNat 64 need) bs1) ⋆ array64 kptr k512Words ⋆
                  region wptr 128 ⋆ R0) m3 := fperm% hm3
                rwa [← hEqBs1] at hm3'⟩
          · rw [bv64_ule_nat need bs.length hneedLt hbsLt, decide_eq_false hcan]
            refine wp_jnz_var (fun hf => Bool.noConfusion hf) (fun _ => ?_); fsteps_straight
            have hbsLtNeed : bs.length < need := Nat.lt_of_not_le hcan
            have hrBsLt128 : r + bs.length < 128 := by
              have := Nat.add_lt_add_left hbsLtNeed r
              rwa [Nat.add_sub_of_le (Nat.le_of_lt hrLt)] at this
            have hbsBv : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsLt]
            have hregSp : region (ctx + 80 + BitVec.ofNat 64 r) (128 - r) =
                (region (ctx + 80 + BitVec.ofNat 64 r) bs.length ⋆
                  region (ctx + 80 + BitVec.ofNat 64 (r + bs.length))
                    (128 - (r + bs.length))) := by
              have hadd : bs.length + (128 - (r + bs.length)) = 128 - r := by
                rw [← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_of_lt hbsLtNeed)]
              have hs := region_split (a := ctx + 80 + BitVec.ofNat 64 r) (n1 := bs.length)
                (n2 := 128 - (r + bs.length))
                (hadd.symm ▸ Nat.le_trans (Nat.sub_le 128 r) (by decide))
              rw [hadd, BitVec.add_assoc (ctx + 80), ← BitVec.ofNat_add] at hs; exact hs
            rw [hregSp] at hmLow
            refine stepCopy384_wp hCopy (n := bs.length) hbsBv (Nat.le_refl _) (Nat.le_of_lt hbsLt)
              (R := region (ctx + 80 + BitVec.ofNat 64 (r + bs.length)) (128 - (r + bs.length)) ⋆
                array64 ctx (sha384Chain acc).toList ⋆ array64 (ctx + 64) [metaW, newLow] ⋆
                bytes (ctx + 80) (sha384Tail acc) ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R0)
              (fperm% hmLow) fun m1 hm1 => ?_
            fsteps_straight; rw [List.take_of_length_le (Nat.le_refl _)] at hm1
            rw [bv64_add_nat r bs.length (Nat.lt_trans hrBsLt128 (by decide))]
            have hmetaEq : (BitVec.ofNat 64 (r + bs.length) ||| 48#64 <<< 16 |||
                (BitVec.ofNat 64 (acc.length / 2 ^ 64) +
                  if (BitVec.ofNat 64 (acc.length + bs.length)).ult (BitVec.ofNat 64 bs.length) =
                    true
                  then (1 : BitVec 64) else (0 : BitVec 64)) <<< 32) =
                packSha512CtxMeta (r + bs.length) 48 newHigh := by
              rw [hnhigh', packSha512CtxMeta_repack (Nat.lt_trans hrBsLt128 (by decide)) hnewHighLt]
            have hm1a : (array64 (ctx + 64) [metaW, newLow] ⋆ (bytes (ctx + 80 + BitVec.ofNat 64 r)
                bs ⋆ bytes data bs ⋆
                region (ctx + 80 + BitVec.ofNat 64 (r + bs.length)) (128 - (r + bs.length)) ⋆
                array64 ctx (sha384Chain acc).toList ⋆ bytes (ctx + 80) (sha384Tail acc) ⋆
                array64 kptr k512Words ⋆ region wptr 128 ⋆ R0)) m1 := fperm% hm1
            obtain ⟨hokM, hm2⟩ := store_array64 (a := ctx + 64) (i := 0)
              (packSha512CtxMeta (r + bs.length) 48 newHigh) (by simp) hm1a
            rw [show ctx + 64 + BitVec.ofNat 64 (8 * 0) = ctx + 64 from BitVec.add_zero _]
              at hokM hm2
            refine wp_st hokM ?_; fsteps_straight
            refine (congrArg (fun v => Q (1, ()) (storeMem m1 i64 (ctx + 64) v)) hmetaEq).mpr ?_
            refine hQ0 _ ?_
            dsimp only [List.set] at hm2
            have ⟨hChS, hTlS⟩ := sha384Chain_append_short acc bs hrBsLt128
            have hmodS : (acc ++ bs).length % 128 = r + bs.length := by
              rw [List.length_append]; exact n_mod128_short hrBsLt128
            have hEqTailS : bytes (ctx + 80) (sha384Tail (acc ++ bs)) =
                (bytes (ctx + 80) (sha384Tail acc) ⋆ bytes (ctx + 80 + BitVec.ofNat 64 r) bs) := by
              rw [hTlS, bytes_append_sep (ctx + 80) (sha384Tail acc) bs
                (by rw [sha384Tail_length]
                    exact Nat.le_of_lt (Nat.lt_trans hrBsLt128 (by decide))), sha384Tail_length]
            dsimp only [BsslSha384CtxMem]; rw [hmodS, List.length_append, hChS, hEqTailS]
            dsimp only [newLow, newHigh, r] at hm2 ⊢; exact fperm% hm2
    · rw [ite_eq_right h96] at hspec; rcases hspec with ⟨hm, hQ⟩
      have hmMeta : (array64 (ctx + 64) [metaW, lowW] ⋆ (array64 ctx (sha384Chain acc).toList ⋆
          bytes (ctx + 80) (sha384Tail acc) ⋆ region (ctx + 80 + BitVec.ofNat 64 r) (128 - r) ⋆
          R)) m := by dsimp only [BsslSha384CtxMem] at hm; exact fperm% hm
      have hldMeta : loadVal m i64 (ctx + 64) = some metaW := by
        simpa using loadVal_array64 (a := ctx + 64) (i := 0) (by simp) hmMeta
      have hldLow : loadVal m i64 (ctx + 72) = some lowW := by
        have h := loadVal_array64 (a := ctx + 64) (i := 1) (by simp) hmMeta
        rwa [show ctx + 64 + BitVec.ofNat 64 (8 * 1) = ctx + 72 from by
          rw [BitVec.add_assoc]; rfl] at h
      refine wp_ld hldMeta ?_; fsteps_straight
      rw [hbadF]; refine wp_jnz_var (fun hf => Bool.noConfusion hf) (fun _ => ?_); fsteps_straight
      refine wp_jnz_var (fun heq => absurd (beq_iff_eq.mp heq) hlen0) (fun _ => ?_)
      fsteps_straight; refine wp_ld hldLow ?_; fsteps_straight
      have hlenBv : len = BitVec.ofNat 64 len.toNat := BitVec.eq_of_toNat_eq (by simp)
      dsimp only [metaW, lowW]
      rw [show (65535 : BitVec 64) = 65535#64 from rfl,
        packSha512CtxMeta_num (Nat.lt_trans hrLt (by decide)), packSha512CtxMeta_mdMask,
        packSha512CtxMeta_high (div_2p64_lt_2p32 hacc96), hlenBv]
      have hovfT := counter96_ovf_iff acc.length len.toNat hacc96 len.isLt
      rw [decide_eq_true (Nat.not_lt.mp h96)] at hovfT
      exact wp_jnz_var (fun _ => by fsteps_straight; exact hQ)
        (fun hf => Bool.noConfusion (hf.symm.trans hovfT))

private theorem bsslFinal_finish_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    (hStoreBe : Γ.Has "sha384_store_be" sha384StoreBeSpec)
    (hZero : Γ.Has "sha384_memzero" sha384MemzeroSpec)
    {out ctx kptr wptr : BitVec 64} {s1 : State512} {metaWs : List (BitVec 64)}
    {pfx sfx : List UInt8} {hi lo : BitVec 64} {acc : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hmeta : metaWs.length = 2) (hp : pfx.length = 112) (hs : sfx.length = 16)
    (hfin : sha512Compress s1 (Block512.ofBytesBE (pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo)) =
      sha384State acc)
    (hm : (bytes (ctx + 80) (pfx ++ sfx) ⋆ (array64 ctx s1.toList ⋆ array64 (ctx + 64) metaWs ⋆
      array64 kptr k512Words ⋆ region wptr 128 ⋆ region out 48 ⋆ R)) m)
    (hQ : ∀ m', (bytes out (sha384 acc) ⋆ bytes ctx (List.replicate bsslSha512CtxBytes 0) ⋆
      array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (.store (t := i64) (.var (bswapBits hi)) (.var (ctx + 80#64 + 112#64))
      (.store (t := i64) (.var (bswapBits lo)) (.var (ctx + 80#64 + 120#64))
      (.call (as := [i64, i64, i64, i64]) (bs := []) "sha512_compress_w" (.var ctx, .var (ctx +
        80#64), .var kptr, .var wptr, ()) fun _ => .call (as := [i64, i64]) (bs := [])
        "sha384_store_be" (.var out, .var ctx, ()) fun _ => .call (as := [i64, i64]) (bs := [])
        "sha384_memzero" (.var ctx, .imm 208, ()) fun _ => .ret (.imm 1, ())))) m := by
  obtain ⟨hok1, hok2, hm3⟩ := store_u64_be_112_120 (buf := ctx + 80#64) hp hs (hi := hi) (lo := lo)
    hm
  let blk := pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo
  have hblkLen : blk.length = 128 := by simp [blk, hp, u64ToBytesBE_length]
  refine wp_st hok1 (wp_st hok2 (wp_compressW_call hCompW ctx (ctx + 80#64) kptr wptr s1 blk
    (array64 (ctx + 64) metaWs ⋆ region out 48 ⋆ R) hblkLen
    (by dsimp only [blk]; exact fperm% hm3) fun m4 hm4 => ?_))
  rw [hfin] at hm4
  refine wp_call_has hStoreBe (fun () m5 => (bytes out (sha384 acc) ⋆ array64 ctx (sha384State
      acc).toList ⋆ (array64 (ctx + 64) metaWs ⋆ bytes (ctx + 80) blk ⋆ region wptr 128 ⋆
      array64 kptr k512Words ⋆ R)) m5)
    ⟨sha384State acc, array64 (ctx + 64) metaWs ⋆ bytes (ctx + 80) blk ⋆ region wptr 128 ⋆
      array64 kptr k512Words ⋆ R, by dsimp only [vals, Arg.val]; exact fperm% hm4, fun _ h => h⟩
    fun () m5 hm5 => ?_
  have hm5r := collapse_bsslCtx208 (ctx := ctx) (state512_toList_length _) hmeta hblkLen
    (R := bytes out (sha384 acc) ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (fperm% hm5)
  refine stepMemzero384_wp hZero (n := bsslSha512CtxBytes) rfl hm5r fun m6 hm6 => ?_
  fsteps_straight; exact hQ m6 (fperm% hm6)

@[expose] public def bsslSha384FinalSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, ctx, kptr, wptr, ()) m Q _ =>
    ∃ (acc : List UInt8) (R : Mem 64 → Prop), acc.length < 2 ^ 96 ∧
      (region out 48 ⋆ BsslSha384CtxMem acc ctx ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m ∧
      ∀ m', (bytes out (sha384 acc) ⋆ bytes ctx (List.replicate bsslSha512CtxBytes 0) ⋆
        array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → Q (1#64, ()) m'

public theorem bsslSha384Final_wp {Γ : Env}
    (hStoreBe : Γ.Has "sha384_store_be" sha384StoreBeSpec)
    (hZero : Γ.Has "sha384_memzero" sha384MemzeroSpec)
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec) :
    ∀ xs m Q X, bsslSha384FinalSpec xs m Q X → Func.wp Γ bsslSha384FinalFn.body xs m Q X := by
  rintro ⟨out, ctx, kptr, wptr, ⟨⟩⟩ m Q X ⟨acc, R, h96, hm, hQ⟩
  let r := acc.length % 128; let tail := sha384Tail acc
  have htailLen : tail.length = r := sha384Tail_length acc
  have hrLt : r < 128 := Nat.mod_lt _ (by decide)
  let metaW := packSha512CtxMeta r 48 (acc.length / 2 ^ 64)
  let lowW := BitVec.ofNat 64 acc.length
  let hi := BitVec.ofNat 64 ((8 * acc.length) / 2 ^ 64)
  let lo := BitVec.ofNat 64 (8 * acc.length)
  have hmMeta : (array64 (ctx + 64) [metaW, lowW] ⋆ (region out 48 ⋆
      array64 ctx (sha384Chain acc).toList ⋆ bytes (ctx + 80) tail ⋆
      region (ctx + 80 + BitVec.ofNat 64 r) (128 - r) ⋆ array64 kptr k512Words ⋆
      region wptr 128 ⋆ R)) m := by
    dsimp only [BsslSha384CtxMem] at hm; exact fperm% hm
  have hldMeta : loadVal m i64 (ctx + 64) = some metaW := by
    simpa using loadVal_array64 (a := ctx + 64) (i := 0) (by simp) hmMeta
  have hldLow : loadVal m i64 (ctx + 72) = some lowW := by
    have h := loadVal_array64 (a := ctx + 64) (i := 1) (by simp) hmMeta
    rwa [show ctx + 64 + BitVec.ofNat 64 (8 * 1) = ctx + 72 from by
      rw [BitVec.add_assoc]; rfl] at h
  dsimp only [Func.wp, bsslSha384FinalFn]; fsteps_straight
  refine wp_ld hldMeta ?_; fsteps_straight; refine wp_ld hldLow ?_; fsteps_straight
  dsimp only [metaW]
  have hrLe127 : r ≤ 127 := Nat.lt_succ_iff.mp hrLt
  have hrLt64 : r < 2 ^ 64 := Nat.lt_trans hrLt (by decide)
  rw [show (65535 : BitVec 64) = 65535#64 from rfl,
    packSha512CtxMeta_num (Nat.lt_trans hrLt (by decide)), packSha512CtxMeta_mdLen (by decide),
    packSha512CtxMeta_high (div_2p64_lt_2p32 h96)]
  refine wp_jnz_var (fun _ => ?_) (fun hne => Bool.noConfusion hne); fsteps_straight
  rw [show (BitVec.ofNat 64 r).ult 128 = true by
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLt64, hrLt]]
  refine wp_jnz_var (fun _ => ?_) (fun hf => Bool.noConfusion hf); fsteps_straight
  have hreg1 : region (ctx + 80 + BitVec.ofNat 64 r) (128 - r) =
      (region (ctx + 80 + BitVec.ofNat 64 r) 1 ⋆
        region (ctx + 80 + BitVec.ofNat 64 r + 1) (127 - r)) := by
    have hadd : 1 + (127 - r) = 128 - r := by rw [Nat.add_comm 1, ← Nat.sub_add_comm hrLe127]
    have hs := region_split (a := ctx + 80 + BitVec.ofNat 64 r) (n1 := 1) (n2 := 127 - r)
      (hadd.symm ▸ Nat.le_trans (Nat.sub_le 128 r) (by decide))
    rwa [hadd] at hs
  rw [hreg1] at hmMeta
  have hmMeta1 : (region (ctx + 80 + BitVec.ofNat 64 r) 1 ⋆
      (region (ctx + 80 + BitVec.ofNat 64 r + 1) (127 - r) ⋆ array64 (ctx + 64) [metaW, lowW] ⋆
        region out 48 ⋆ array64 ctx (sha384Chain acc).toList ⋆ bytes (ctx + 80) tail ⋆
        array64 kptr k512Words ⋆ region wptr 128 ⋆ R)) m := fperm% hmMeta
  obtain ⟨hok80, hm1⟩ := store_region1_u8 0x80 hmMeta1
  rw [show (0x80 : UInt8).toBitVec = 128#8 from rfl] at hm1
  refine wp_st_imm hok80 ?_; fsteps_straight
  have ⟨hnh, hnl⟩ := bitlen96_nh_nl acc.length h96
  rw [show (BitVec.ofNat 64 (acc.length / 2 ^ 64) <<< 3 ||| lowW >>> 61) = hi from hnh,
    show (lowW <<< 3) = lo from hnl,
    show (BitVec.ofNat 64 r).ult 112 = decide (r < 112) by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLt64]]
  have hstream := sha384_eq_stream_final acc; dsimp only at hstream
  rw [show sha384Tail acc = tail from rfl, show tail.length = r from htailLen] at hstream
  have hpad80 : ∀ k, tail.length + 1 + k ≤ 128 → bytes (ctx + 80) (tail ++ [0x80] ++
      List.replicate k 0) = (bytes (ctx + 80) tail ⋆ bytes (ctx + 80 + BitVec.ofNat 64 r) [0x80] ⋆
      bytes (ctx + 80 + BitVec.ofNat 64 r + 1) (List.replicate k 0)) := fun k hk => by
    have hlen1 : (tail ++ [0x80]).length = r + 1 := by simp [htailLen]
    have hr1Lt : r + 1 < 2 ^ 64 := Nat.lt_trans (Nat.succ_lt_succ hrLt) (by decide)
    have haddr1 : ctx + 80 + BitVec.ofNat 64 (r + 1) = ctx + 80 + BitVec.ofNat 64 r + 1 := by
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc (ctx + 80),
        bv64_add_nat r 1 hr1Lt]
    rw [bytes_append_sep (ctx + 80) (tail ++ [0x80]) (List.replicate k 0)
        (by rw [hlen1, List.length_replicate, ← htailLen]; exact Nat.le_trans hk (by decide)),
      hlen1, haddr1, bytes_append_sep (ctx + 80) tail [0x80]
        (by rw [htailLen, List.length_singleton]; exact Nat.le_of_lt hr1Lt), htailLen]
  by_cases hr112 : r < 112
  · rw [decide_eq_true hr112]
    refine wp_jnz_var (fun _ => ?_) (fun hf => Bool.noConfusion hf); fsteps_straight
    have hrLe111 : r ≤ 111 := Nat.lt_succ_iff.mp hr112
    have hr1_111 : r + 1 + (111 - r) = 112 := by
      rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc, Nat.add_sub_of_le hrLe111]
    rw [show (111 : BitVec 64) = BitVec.ofNat 64 111 from rfl, bv64_sub_nat 111 r hrLe111
      (by decide)]
    have hz1Bv : (BitVec.ofNat 64 (111 - r)).toNat = 111 - r := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 111 r) (by decide))]
    have hreg111 : region (ctx + 80 + BitVec.ofNat 64 r + 1) (127 - r) =
        (region (ctx + 80 + BitVec.ofNat 64 r + 1) (111 - r) ⋆ region (ctx + 80 + 112) 16) := by
      have h16 : 111 - r + 16 = 127 - r := (Nat.sub_add_comm hrLe111).symm
      have hs := region_split (a := ctx + 80 + BitVec.ofNat 64 r + 1) (n1 := 111 - r) (n2 := 16)
        (h16.symm ▸ Nat.le_trans (Nat.sub_le 127 r) (by decide))
      have hp112 : ctx + 80 + BitVec.ofNat 64 r + 1 + BitVec.ofNat 64 (111 - r) =
          ctx + 80 + 112 := by
        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc (ctx + 80),
          bv64_add_nat r 1 (Nat.lt_trans (Nat.succ_lt_succ hrLt) (by decide)),
          BitVec.add_assoc (ctx + 80),
          bv64_add_nat (r + 1) (111 - r) (hr1_111.symm ▸ by decide), hr1_111]; rfl
      rw [h16, hp112] at hs; exact hs
    rw [hreg111] at hm1
    refine stepMemzero384_wp hZero hz1Bv (R := region (ctx + 80 + 112) 16 ⋆
        bytes (ctx + 80 + BitVec.ofNat 64 r) [0x80] ⋆ bytes (ctx + 80) tail ⋆
        array64 (ctx + 64) [metaW, lowW] ⋆ region out 48 ⋆ array64 ctx (sha384Chain acc).toList ⋆
        array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (fperm% hm1) fun m2 hm2 => ?_
    fsteps_straight
    have hm2' : (region (ctx + 80 + 112) 16 ⋆
        (bytes (ctx + 80 + BitVec.ofNat 64 r + 1) (List.replicate (111 - r) 0) ⋆
          bytes (ctx + 80 + BitVec.ofNat 64 r) [0x80] ⋆ bytes (ctx + 80) tail ⋆
          array64 (ctx + 64) [metaW, lowW] ⋆ region out 48 ⋆ array64 ctx (sha384Chain acc).toList ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R)) m2 := fperm% hm2
    obtain ⟨sfx, hsfxLen, hm2s⟩ := sep_region_to_bytes (a := ctx + 80 + 112) (n := 16) hm2'
    let rawPfx := tail ++ [0x80] ++ List.replicate (111 - r) 0
    have hrawP : rawPfx.length = 112 := by
      dsimp only [rawPfx]; rw [List.length_append, List.length_append, htailLen,
        List.length_singleton, List.length_replicate]; exact hr1_111
    have hEqPfx : bytes (ctx + 80) (rawPfx ++ sfx) =
        (bytes (ctx + 80) tail ⋆ bytes (ctx + 80 + BitVec.ofNat 64 r) [0x80] ⋆
          bytes (ctx + 80 + BitVec.ofNat 64 r + 1) (List.replicate (111 - r) 0) ⋆
          bytes (ctx + 80 + 112) sfx) := by
      rw [bytes_append_sep (ctx + 80) rawPfx sfx (by simp [hrawP, hsfxLen]), hrawP,
        hpad80 (111 - r) (by rw [htailLen, hr1_111]; decide),
        show ctx + 80 + BitVec.ofNat 64 112 = ctx + 80 + 112 from rfl]
    exact bsslFinal_finish_wp hCompW hStoreBe hZero (metaWs := [metaW, lowW]) rfl hrawP hsfxLen
      (by have hf := finalizeTail_bytes_short tail (htailLen.symm ▸ hr112) hi lo
          dsimp only at hf; rw [show 111 - tail.length = 111 - r by rw [htailLen]] at hf
          change sha512Compress (sha384Chain acc) (Block512.ofBytesBE (rawPfx ++ u64ToBytesBE hi ++
            u64ToBytesBE lo) 0) = _; rw [hf, ← hstream, ite_eq_left hr112])
      (by rw [hEqPfx]; exact fperm% hm2s) hQ
  · rw [decide_eq_false hr112]
    refine wp_jnz_var (fun hf => Bool.noConfusion hf) (fun _ => ?_); fsteps_straight
    have hr1_127 : r + 1 + (127 - r) = 128 := by
      rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc, Nat.add_sub_of_le hrLe127]
    rw [show (127 : BitVec 64) = BitVec.ofNat 64 127 from rfl, bv64_sub_nat 127 r hrLe127
      (by decide)]
    have hz2Bv : (BitVec.ofNat 64 (127 - r)).toNat = 127 - r := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 127 r) (by decide))]
    refine stepMemzero384_wp hZero hz2Bv (R := bytes (ctx + 80 + BitVec.ofNat 64 r) [0x80] ⋆
        bytes (ctx + 80) tail ⋆ array64 (ctx + 64) [metaW, lowW] ⋆ region out 48 ⋆
        array64 ctx (sha384Chain acc).toList ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R)
      (fperm% hm1) fun m2 hm2 => ?_
    let blk1 := tail ++ [0x80] ++ List.replicate (127 - r) 0
    have hblk1Len : blk1.length = 128 := by
      dsimp only [blk1]; rw [List.length_append, List.length_append, htailLen,
        List.length_singleton, List.length_replicate]; exact hr1_127
    refine wp_compressW_call hCompW ctx (ctx + 80) kptr wptr (sha384Chain acc) blk1
      (array64 (ctx + 64) [metaW, lowW] ⋆ region out 48 ⋆ R) hblk1Len
      (by rw [show bytes (ctx + 80) blk1 = _ from
            hpad80 (127 - r) (by rw [htailLen, hr1_127]; decide)]; exact fperm% hm2)
      fun m3 hm3 => ?_
    let st1 := sha512Compress (sha384Chain acc) (Block512.ofBytesBE blk1)
    have hm3r := sep_bytes_to_region (a := ctx + 80) (n := 128)
      (R := array64 ctx st1.toList ⋆ array64 (ctx + 64) [metaW, lowW] ⋆ array64 kptr k512Words ⋆
        region wptr 128 ⋆ region out 48 ⋆ R) hblk1Len (fperm% hm3)
    have hreg112 := sep_region_split (a := ctx + 80) (n1 := 112) (n2 := 16)
      (R := array64 ctx st1.toList ⋆ array64 (ctx + 64) [metaW, lowW] ⋆ array64 kptr k512Words ⋆
        region wptr 128 ⋆ region out 48 ⋆ R) (by decide)
      (by rw [show (112 + 16 : Nat) = 128 from rfl]; exact hm3r)
    refine stepMemzero384_wp hZero (n := 112) rfl
      (R := region (ctx + 80 + 112) 16 ⋆ array64 ctx st1.toList ⋆
        array64 (ctx + 64) [metaW, lowW] ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆
        region out 48 ⋆ R)
      (by rw [show ctx + 80 + BitVec.ofNat 64 112 = ctx + 80 + 112 from rfl] at hreg112
          exact fperm% hreg112) fun m4 hm4 => ?_
    fsteps_straight
    obtain ⟨sfx2, hsfx2Len, hm4s⟩ := sep_region_to_bytes (a := ctx + 80 + 112) (n := 16)
      (R := bytes (ctx + 80) (List.replicate 112 0) ⋆ array64 ctx st1.toList ⋆
        array64 (ctx + 64) [metaW, lowW] ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆
        region out 48 ⋆ R) (fperm% hm4)
    have hEqPfx2 : bytes (ctx + 80) (List.replicate 112 0 ++ sfx2) =
        (bytes (ctx + 80) (List.replicate 112 0) ⋆ bytes (ctx + 80 + 112) sfx2) := by
      rw [bytes_append_sep (ctx + 80) (List.replicate 112 0) sfx2 (by simp [hsfx2Len]),
        List.length_replicate]; rfl
    exact bsslFinal_finish_wp hCompW hStoreBe hZero (metaWs := [metaW, lowW]) rfl
      List.length_replicate hsfx2Len
      (by have hf1 := finalizeTail_bytes_long tail (htailLen.symm ▸ hrLt)
          have hf2 := lenOnlyBlock_ofBytesBE hi lo; dsimp only at hf1 hf2
          rw [show 127 - tail.length = 127 - r by rw [htailLen]] at hf1
          change sha512Compress (sha512Compress (sha384Chain acc) (Block512.ofBytesBE blk1 0))
            (Block512.ofBytesBE (List.replicate 112 (0 : UInt8) ++ u64ToBytesBE hi ++
              u64ToBytesBE lo) 0) = _
          rw [hf1, hf2, ← hstream, ite_eq_right hr112])
      (by rw [hEqPfx2]; exact fperm% hm4s) hQ

@[expose] public def bsslSha384OneshotSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, work, ()) m Q _ =>
    if mlen.toNat < maxMsgBytes then
      ∃ bs R, bs.length = mlen.toNat ∧
        (region out 48 ⋆ bytes msg bs ⋆ region work bsslSha384OneshotWorkBytes ⋆ R) m ∧
        ∀ m', (bytes out (sha384 bs) ⋆ bytes msg bs ⋆
          bytes work (List.replicate bsslSha384OneshotWorkBytes 0) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem split_oneshotWork976 (wk : BitVec 64) :
    region wk bsslSha384OneshotWorkBytes =
      (region wk 640 ⋆ region (wk + 640) bsslSha512CtxBytes ⋆ region (wk + 848) 128) := by
  rw [show bsslSha384OneshotWorkBytes = 640 + (bsslSha512CtxBytes + 128) from rfl,
    region_split (by decide), region_split (by decide),
    show wk + BitVec.ofNat 64 640 + BitVec.ofNat 64 bsslSha512CtxBytes = wk + 848 from by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl,
    show wk + BitVec.ofNat 64 640 = wk + 640 from rfl]
  sep_perm!

public theorem bsslSha384Oneshot_wp {Γ : Env}
    (hInitK : Γ.Has "sha512_init_k" sha512InitKSpec)
    (hInit : Γ.Has "bssl_sha384_init" bsslSha384InitSpec)
    (hUpd : Γ.Has "bssl_sha384_update" bsslSha384UpdateSpec)
    (hFin : Γ.Has "bssl_sha384_final" bsslSha384FinalSpec)
    (hZero : Γ.Has "sha384_memzero" sha384MemzeroSpec) :
    ∀ xs m Q X, bsslSha384OneshotSpec xs m Q X → Func.wp Γ bsslSha384OneshotFn.body xs m Q X := by
  rintro ⟨out, msg, mlen, work, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, bsslSha384OneshotFn]; fsteps_straight
  refine wp_jnz_var (fun hge => ?_) (fun hlt => ?_)
  · fsteps_straight
    rwa [bsslSha384OneshotSpec, ite_eq_right ((bv64_ule_maxMsg mlen).1 hge)] at hspec
  · have hok := (bv64_ule_maxMsg mlen).2 hlt
    rw [bsslSha384OneshotSpec, ite_eq_left hok] at hspec
    rcases hspec with ⟨bs, R, hbs, hm, hQ⟩
    rw [split_oneshotWork976 work] at hm
    refine wp_call_has hInitK (fun _ m1 => (array64 work k512Words ⋆
        region (work + 640) bsslSha512CtxBytes ⋆ region (work + 848) 128 ⋆
        region out 48 ⋆ bytes msg bs ⋆ R) m1)
      ⟨region (work + 640) bsslSha512CtxBytes ⋆ region (work + 848) 128 ⋆ region out 48 ⋆
        bytes msg bs ⋆ R, by dsimp only [vals, Arg.val]; exact fperm% hm,
        fun _ h => by dsimp only [vals, Arg.val] at h ⊢; exact fperm% h⟩ fun _ m1 hm1 => ?_
    fsteps_straight
    refine wp_call_has hInit (fun r m2 => r = (1#64, ()) ∧ (BsslSha384CtxMem [] (work + 640) ⋆
        array64 work k512Words ⋆ region (work + 848) 128 ⋆ region out 48 ⋆ bytes msg bs ⋆ R) m2)
      ⟨array64 work k512Words ⋆ region (work + 848) 128 ⋆ region out 48 ⋆ bytes msg bs ⋆ R,
        by dsimp only [vals, Arg.val]; exact fperm% hm1,
        fun _ h => ⟨rfl, by dsimp only [vals, Arg.val] at h; exact fperm% h⟩⟩
      fun _ m2 ⟨_, hm2⟩ => ?_
    refine wp_call_has hUpd (fun r m3 => r = (1#64, ()) ∧ (BsslSha384CtxMem bs (work + 640) ⋆
        array64 work k512Words ⋆ region (work + 848) 128 ⋆ region out 48 ⋆ bytes msg bs ⋆ R) m3)
      (by dsimp only [bsslSha384UpdateSpec, vals, Arg.val]
          by_cases h0 : mlen = 0#64
          · refine ⟨[], array64 work k512Words ⋆ region (work + 848) 128 ⋆ region out 48 ⋆
              bytes msg bs ⋆ R, by decide, ?_⟩
            rw [ite_eq_left h0]
            have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hbs, h0]; rfl)
            exact ⟨fperm% hm2, rfl, hnil ▸ hm2⟩
          · refine ⟨[], region out 48 ⋆ R, by decide, ?_⟩
            rw [ite_eq_right h0, ite_eq_left (by
              rw [List.length_nil, Nat.zero_add]; exact Nat.lt_trans hok (by decide))]
            refine ⟨bs, Nat.le_of_eq hbs.symm, hbs ▸ Nat.le_of_lt mlen.isLt, fperm% hm2,
              fun m3 hm3 => ⟨rfl, ?_⟩⟩
            rw [List.nil_append, List.take_of_length_le (Nat.le_of_eq hbs)] at hm3
            exact fperm% hm3)
      fun _ m3 ⟨_, hm3⟩ => ?_
    refine wp_call_has hFin (fun r m4 => r = (1#64, ()) ∧ (bytes out (sha384 bs) ⋆
        bytes (work + 640) (List.replicate bsslSha512CtxBytes 0) ⋆ array64 work k512Words ⋆
        region (work + 848) 128 ⋆ bytes msg bs ⋆ R) m4)
      ⟨bs, bytes msg bs ⋆ R, hbs ▸ Nat.lt_trans hok (by decide),
        by dsimp only [vals, Arg.val]; exact fperm% hm3,
        fun _ h => ⟨rfl, by dsimp only [vals, Arg.val] at h; exact fperm% h⟩⟩
      fun ⟨r, ⟨⟩⟩ m4 ⟨hr, hm4⟩ => ?_
    cases hr
    have h4a := sep_array64_to_region (a := work) (n := 80)
      (R := bytes out (sha384 bs) ⋆ bytes (work + 640) (List.replicate bsslSha512CtxBytes 0) ⋆
        region (work + 848) 128 ⋆ bytes msg bs ⋆ R)
      k512Words_length (by decide) (fperm% hm4)
    have h4b := sep_bytes_to_region (a := work + 640) (n := bsslSha512CtxBytes)
      (R := region work 640 ⋆ bytes out (sha384 bs) ⋆ region (work + 848) 128 ⋆ bytes msg bs ⋆ R)
      List.length_replicate (by rw [show (8 * 80 : Nat) = 640 from rfl] at h4a; exact fperm% h4a)
    have hm4w : (region work bsslSha384OneshotWorkBytes ⋆ (bytes out (sha384 bs) ⋆
        bytes msg bs ⋆ R)) m4 := by rw [split_oneshotWork976 work]; exact fperm% h4b
    refine stepMemzero384_wp hZero (n := bsslSha384OneshotWorkBytes) rfl hm4w fun m5 hm5 => ?_
    fsteps_straight; exact hQ m5 (fperm% hm5)

@[expose] public def bsslHkdfExtractSha384Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, outLen, secret, slen, salt, saltLen, ()) m Q _ =>
    if saltLen.toNat < maxMsgBytes ∧ slen.toNat < maxMsgBytes then
      ∃ (secBs saltBs : List UInt8) (R : Mem 64 → Prop),
        secBs.length = slen.toNat ∧ saltBs.length = saltLen.toNat ∧
        (region outWs (48 + hmacSha384WorkBytes) ⋆
          (if outLen = 0#64 then emp else region outLen 8) ⋆
          bytes secret secBs ⋆ bytes salt saltBs ⋆ R) m ∧
        ∀ m', (bytes outWs (hkdfExtractSha384 saltBs secBs) ⋆
          bytes (outWs + 48) (List.replicate hmacSha384WorkBytes 0) ⋆
          (if outLen = 0#64 then emp else array64 outLen [48#64]) ⋆
          bytes secret secBs ⋆ bytes salt saltBs ⋆ R) m' →
          Q (1#64, ()) m'
    else Q (0#64, ()) m

public theorem bsslHkdfExtractSha384_wp {Γ : Env}
    (hHmac : Γ.Has "hmac_sha384" hmacSha384Spec) :
    ∀ xs m Q X, bsslHkdfExtractSha384Spec xs m Q X →
      Func.wp Γ bsslHkdfExtractSha384Fn.body xs m Q X := by
  rintro ⟨outWs, outLen, secret, slen, salt, saltLen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, bsslHkdfExtractSha384Fn]; fsteps_straight
  dsimp only [bsslHkdfExtractSha384Spec] at hspec
  by_cases hok : saltLen.toNat < maxMsgBytes ∧ slen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec
    rcases hspec with ⟨secBs, saltBs, R, hsecL, hsaltL, hm, hQ⟩
    let Rlen := (if outLen = 0#64 then emp else region outLen 8) ⋆ R
    have hsp := sep_region_split (a := outWs) (n1 := 48) (n2 := hmacSha384WorkBytes)
      (R := bytes secret secBs ⋆ bytes salt saltBs ⋆ Rlen) (by decide)
      (by dsimp only [Rlen]; exact fperm% hm)
    refine wp_call_has hHmac (fun r m1 => r = (1#64, ()) ∧ (bytes outWs (hmacSha384 saltBs secBs) ⋆
        bytes salt saltBs ⋆ bytes secret secBs ⋆
        bytes (outWs + 48) (List.replicate hmacSha384WorkBytes 0) ⋆ Rlen) m1)
      (by dsimp only [hmacSha384Spec, vals, Arg.val]; rw [ite_eq_left hok]
          rw [show outWs + BitVec.ofNat 64 48 = outWs + 48 from rfl] at hsp
          exact ⟨saltBs, secBs, Rlen, hsaltL, hsecL, fperm% hsp,
            fun _ h => ⟨rfl, h⟩⟩) fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_
    cases hr; dsimp only [Rlen] at hm1
    fsteps_straight; refine wp_jnz_var (fun _ => ?_) (fun hne => Bool.noConfusion hne)
    fsteps_straight
    by_cases hnull : outLen = 0#64
    · subst hnull; simp only [↓reduceIte] at hm1 hQ ⊢
      refine wp_jnz_var (fun hne => Bool.noConfusion hne) (fun _ => ?_); fsteps_straight
      exact hQ m1 (by rw [hkdfExtractSha384_eq_hmacSha384]; exact fperm% hm1)
    · simp only [hnull, ↓reduceIte] at hm1 hQ ⊢
      refine wp_jnz_var (fun _ => ?_) (fun heq => absurd (bne_eq_false_iff_eq.mp heq) hnull)
      obtain ⟨olw, holw, hm1a⟩ := sep_region_to_array64 (a := outLen) (k := 1)
        (R := bytes outWs (hmacSha384 saltBs secBs) ⋆ bytes salt saltBs ⋆ bytes secret secBs ⋆
          bytes (outWs + 48) (List.replicate hmacSha384WorkBytes 0) ⋆ R) (by decide)
        (by rw [show (8 * 1 : Nat) = 8 from rfl]; exact fperm% hm1)
      rcases olw with _ | ⟨w0, _ | _⟩ <;> try (simp at holw; done)
      obtain ⟨hokSt, hm2⟩ := store_array64 (a := outLen) (i := 0) 48#64 (by simp) hm1a
      rw [show outLen + BitVec.ofNat 64 (8 * 0) = outLen from BitVec.add_zero _] at hokSt hm2
      refine wp_st_imm hokSt ?_; fsteps_straight; refine hQ _ ?_
      rw [hkdfExtractSha384_eq_hmacSha384]; exact fperm% hm2
  · rw [ite_eq_right hok] at hspec
    refine wp_call_has hHmac (fun r m1 => r = (0#64, ()) ∧ m1 = m)
      (by dsimp only [hmacSha384Spec, vals, Arg.val]; rw [ite_eq_right hok]; exact ⟨rfl, rfl⟩)
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => by
        cases hr; cases hm1; fsteps_straight
        exact wp_jnz_var (fun h => Bool.noConfusion h) (fun _ => by fsteps_straight; exact hspec)

public theorem bsslHkdfExpandSha384_wp {Γ : Env}
    (hExp : Γ.Has "hkdf_expand_sha384" hkdfExpandSha384Spec) :
    ∀ xs m Q X, hkdfExpandSha384Spec xs m Q X →
      Func.wp Γ bsslHkdfExpandSha384Fn.body xs m Q X := by
  rintro ⟨outWs, okmLen, prk, prkLen, info, infoLen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, bsslHkdfExpandSha384Fn]
  exact wp_call_has hExp Q hspec (fun ⟨r, ⟨⟩⟩ m' hm' => by fsteps_straight; exact hm')

/-! ## 4. Module Well-Formedness, DOIT Safety, & `boringSha384Mod_ok` -/

public theorem boringSha384Mod_fn_wf : AllFns Fn.Wf boringSha384Mod.fns :=
  ⟨by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify,
    by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify,
    by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify,
    by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify, by t_wf_reify,
    trivial⟩

public theorem boringSha384Mod_acyclic : boringSha384Mod.checkAcyclic = true := by t_kernel_rfl
public theorem boringSha384Mod_acyclicTrie :
    boringSha384Mod.checkAcyclicTrie = true := by t_kernel_rfl
public theorem boringSha384Mod_doitSafe :
    boringSha384Mod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

@[expose] public def boringSha384SpecTbl : List SpecEntry :=
  [ .ofFn Sha512.sha512InitKFn sha512InitKSpec false
  , .ofFn Sha512.sha512CompressWFn sha512CompressWSpec false
  , .ofFn Sha512.sha512CompressBlocksFn sha512CompressBlocksSpec false
  , .ofFn Sha512.sha512FinalizeTailFn sha512FinalizeTailSpec false
  , .ofFn sha384InitIvFn sha384InitIvSpec false
  , .ofFn sha384StoreBeFn sha384StoreBeSpec false
  , .ofFn ctEq48Fn ctEq48Spec false
  , .ofFn sha384MemzeroFn sha384MemzeroSpec false
  , .ofFn sha384CopyBytesFn sha384CopyBytesSpec false
  , .ofFn sha384XorPad128Fn sha384XorPad128Spec false
  , .ofFn sha384CtxUpdateFn sha384CtxUpdateSpec false
  , .ofFn sha384CtxFinalFn sha384CtxFinalSpec false
  , .ofFn sha384HashKFn sha384HashKSpec false
  , .ofFn hmacNormKey384Fn hmacNormKey384Spec false
  , .ofFn hmacOuterHash384Fn hmacOuterHash384Spec false
  , .ofFn hmacSha384Fn hmacSha384Spec false
  , .ofFn hmacSha384VerifyFn hmacSha384VerifySpec false
  , .ofFn hkdfExpandSha384Fn hkdfExpandSha384Spec false
  , .ofFn bsslSha384InitFn bsslSha384InitSpec false
  , .ofFn bsslSha384UpdateFn bsslSha384UpdateSpec false
  , .ofFn bsslSha384FinalFn bsslSha384FinalSpec false
  , .ofFn bsslSha384OneshotFn bsslSha384OneshotSpec false
  , .ofFn bsslHkdfExtractSha384Fn bsslHkdfExtractSha384Spec false
  , .ofFn bsslHkdfExpandSha384Fn hkdfExpandSha384Spec false ]

@[expose] public def boringSha384Env : Env := Env.ofTable boringSha384SpecTbl

private theorem bsat_has0 {Γ : Env} {e : SpecEntry} {es : List SpecEntry}
    (h : Γ.Sat (e :: es)) (hn : e.noExit = false) : Γ.Has e.name e.spec :=
  h.has_of_noExit_false (.head _) hn
private theorem bsat_tail {Γ : Env} {e : SpecEntry} {es : List SpecEntry}
    (h : Γ.Sat (e :: es)) : Γ.Sat es := fun x hx => h x (.tail _ hx)
private theorem bsat_drop5 {Γ : Env} {a b c d e : SpecEntry} {es : List SpecEntry}
    (h : Γ.Sat (a :: b :: c :: d :: e :: es)) : Γ.Sat es :=
  bsat_tail (bsat_tail (bsat_tail (bsat_tail (bsat_tail h))))

public theorem boringSha384Mod_ok : ModuleOk boringSha384Env boringSha384Mod := by
  refine ModuleOk.ofCanonicalTrie boringSha384Mod_acyclicTrie boringSha384Mod_fn_wf rfl
    fun Γ hsat => ?_
  let h0 := bsat_has0 hsat rfl; let s1 := bsat_tail hsat
  let h1 := bsat_has0 s1 rfl; let s2 := bsat_tail s1; let h2 := bsat_has0 s2 rfl
  let s3 := bsat_tail s2; let h3 := bsat_has0 s3 rfl; let s4 := bsat_tail s3
  let h4 := bsat_has0 s4 rfl; let s5 := bsat_tail s4; let h5 := bsat_has0 s5 rfl
  let s6 := bsat_tail s5; let h6 := bsat_has0 s6 rfl; let s7 := bsat_tail s6
  let h7 := bsat_has0 s7 rfl; let s8 := bsat_tail s7; let h8 := bsat_has0 s8 rfl
  let s9 := bsat_tail s8; let h9 := bsat_has0 s9 rfl; let s10 := bsat_tail s9
  let h10 := bsat_has0 s10 rfl; let s11 := bsat_tail s10; let h11 := bsat_has0 s11 rfl
  let s12 := bsat_tail s11; let h12 := bsat_has0 s12 rfl; let s13 := bsat_tail s12
  let h13 := bsat_has0 s13 rfl; let s14 := bsat_tail s13; let h14 := bsat_has0 s14 rfl
  let s15 := bsat_tail s14; let h15 := bsat_has0 s15 rfl; let s16 := bsat_tail s15
  let s17 := bsat_tail s16; let h17 := bsat_has0 s17 rfl; let s18 := bsat_tail s17
  let h18 := bsat_has0 s18 rfl; let s19 := bsat_tail s18; let h19 := bsat_has0 s19 rfl
  let s20 := bsat_tail s19; let h20 := bsat_has0 s20 rfl
  exact ⟨SpecEntry.Impl.of (sha512InitK_wp Γ), SpecEntry.Impl.of (sha512CompressW_wp Γ),
    SpecEntry.Impl.of (sha512CompressBlocks_wp h1), SpecEntry.Impl.of (sha512FinalizeTail_wp h1),
    SpecEntry.Impl.of (sha384InitIv_wp Γ), SpecEntry.Impl.of (sha384StoreBe_wp Γ),
    SpecEntry.Impl.of (ctEq48_wp Γ), SpecEntry.Impl.of (sha384Memzero_wp Γ),
    SpecEntry.Impl.of (sha384CopyBytes_wp Γ), SpecEntry.Impl.of (sha384XorPad128_wp Γ),
    SpecEntry.Impl.of (sha384CtxUpdate_wp h8 h1 h2), SpecEntry.Impl.of (sha384CtxFinal_wp h5 h7 h1),
    SpecEntry.Impl.of (sha384HashK_wp h4 h2 h3 h5),
    SpecEntry.Impl.of (hmacNormKey384_wp h7 h12 h8),
    SpecEntry.Impl.of (hmacOuterHash384_wp h4 h10 h11),
    SpecEntry.Impl.of (hmacSha384_wp h0 h13 h9 h4 h1 h2 h3 h5 h7),
    SpecEntry.Impl.of (hmacSha384Verify_wp h15 h6 h7),
    SpecEntry.Impl.of (hkdfExpandSha384_wp h0 h13 h9 h4 h10 h11 h14 h8 h7),
    SpecEntry.Impl.of (bsslSha384Init_wp h4),
    SpecEntry.Impl.of (bsslSha384Update_wp h8 h1 h2),
    SpecEntry.Impl.of (bsslSha384Final_wp h5 h7 h1),
    SpecEntry.Impl.of (bsslSha384Oneshot_wp h0 h18 h19 h20 h7),
    SpecEntry.Impl.of (bsslHkdfExtractSha384_wp h15),
    SpecEntry.Impl.of (bsslHkdfExpandSha384_wp h17), trivial⟩

public theorem boringSha384Env_sat : boringSha384Env.Sat boringSha384SpecTbl :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie boringSha384Mod_acyclicTrie rfl)

public theorem boringSha384Env_has_hmac :
    boringSha384Env.Has "hmac_sha384" hmacSha384Spec :=
  bsat_has0 (bsat_drop5 (bsat_drop5 (bsat_drop5 boringSha384Env_sat))) rfl
public theorem boringSha384Env_has_verify :
    boringSha384Env.Has "hmac_sha384_verify" hmacSha384VerifySpec :=
  bsat_has0 (bsat_tail (bsat_drop5 (bsat_drop5 (bsat_drop5 boringSha384Env_sat)))) rfl
public theorem boringSha384Env_has_oneshot :
    boringSha384Env.Has "bssl_sha384_oneshot" bsslSha384OneshotSpec :=
  bsat_has0 (bsat_tail (bsat_drop5 (bsat_drop5 (bsat_drop5 (bsat_drop5 boringSha384Env_sat))))) rfl
public theorem boringSha384Env_has_extract :
    boringSha384Env.Has "bssl_hkdf_extract_sha384" bsslHkdfExtractSha384Spec :=
  bsat_has0 (bsat_tail (bsat_tail
    (bsat_drop5 (bsat_drop5 (bsat_drop5 (bsat_drop5 boringSha384Env_sat)))))) rfl
public theorem boringSha384Env_has_expand :
    boringSha384Env.Has "bssl_hkdf_expand_sha384" hkdfExpandSha384Spec :=
  bsat_has0 (bsat_tail (bsat_tail (bsat_tail
    (bsat_drop5 (bsat_drop5 (bsat_drop5 (bsat_drop5 boringSha384Env_sat))))))) rfl

/-! ## 5. `ObsSem.ct` Contracts & Closed 24/24 `boringSha384Mod_ct_ok` -/

@[expose] public def bsslSha384InitLeak (ctx : BitVec 64) : LeakTrace :=
  [.call "sha384_init_iv"] ++ sha384InitIvLeak ctx ++
    [.store i64 (ctx + 64), .store i64 (ctx + 72)]

@[expose] public def bsslSha384AlignLeak (ctx data len kptr wptr : BitVec 64) : LeakTrace :=
  [.call "sha512_compress_blocks"] ++
    sha512CompressBlocksLeak ctx data (len >>> (7 : Nat)) kptr wptr ++
  [.call "sha384_copy_bytes"] ++
    sha384CopyBytesLeak (ctx + 80) (data + ((len >>> (7 : Nat)) <<< (7 : Nat))) (len &&& 127#64) ++
  [.store i64 (ctx + 64)]

@[expose] public def bsslSha384UpdateOvf (high : Nat) (low len : BitVec 64) : Bool :=
  decide (2 ^ 32 ≤ high + if (low + len).ult len = true then 1 else 0)

@[expose] public def bsslSha384UpdateLeak (ctx data len kptr wptr : BitVec 64) (num : Nat)
    (ovf : Bool) : LeakTrace :=
  if 128 ≤ num then [.load i64 (ctx + 64), .branch true]
  else if len = 0#64 then [.load i64 (ctx + 64), .branch false, .branch true]
  else if ovf then
    [.load i64 (ctx + 64), .branch false, .branch false, .load i64 (ctx + 72), .branch true]
  else
    let numBv := BitVec.ofNat 64 num
    [.load i64 (ctx + 64), .branch false, .branch false, .load i64 (ctx + 72), .branch false,
      .store i64 (ctx + 72)] ++
    if num = 0 then [.branch true] ++ bsslSha384AlignLeak ctx data len kptr wptr
    else
      let need := 128#64 - numBv
      if need.ule len then
        [.branch false, .branch true, .call "sha384_copy_bytes"] ++
          sha384CopyBytesLeak (ctx + 80 + numBv) data need ++
        [.call "sha512_compress_w"] ++ sha512CompressWLeak ctx (ctx + 80) kptr wptr ++
          bsslSha384AlignLeak ctx (data + need) (len - need) kptr wptr
      else
        [.branch false, .branch false, .call "sha384_copy_bytes"] ++
          sha384CopyBytesLeak (ctx + 80 + numBv) data len ++
        [.store i64 (ctx + 64)]

@[expose] public def bsslSha384FinalLeak (out ctx kptr wptr : BitVec 64) (num : Nat) : LeakTrace :=
  let buf := ctx + 80; let numBv := BitVec.ofNat 64 num
  let p80 := buf + numBv; let zp := p80 + 1
  [.load i64 (ctx + 64), .load i64 (ctx + 72), .branch true, .branch true, .store i8 p80] ++
  (if num < 112 then
    [.branch true, .call "sha384_memzero"] ++ sha384MemzeroLeak zp (111#64 - numBv) ++
    [.store i64 (buf + 112), .store i64 (buf + 120), .call "sha512_compress_w"] ++
      sha512CompressWLeak ctx buf kptr wptr ++
    [.call "sha384_store_be"] ++ sha384StoreBeLeak out ctx ++
    [.call "sha384_memzero"] ++ sha384MemzeroLeak ctx 208#64
  else
    [.branch false, .call "sha384_memzero"] ++ sha384MemzeroLeak zp (127#64 - numBv) ++
    [.call "sha512_compress_w"] ++ sha512CompressWLeak ctx buf kptr wptr ++
    [.call "sha384_memzero"] ++ sha384MemzeroLeak buf 112#64 ++
    [.store i64 (buf + 112), .store i64 (buf + 120), .call "sha512_compress_w"] ++
      sha512CompressWLeak ctx buf kptr wptr ++
    [.call "sha384_store_be"] ++ sha384StoreBeLeak out ctx ++
    [.call "sha384_memzero"] ++ sha384MemzeroLeak ctx 208#64)

@[expose] public def bsslSha384OneshotLeak (out msg mlen wk : BitVec 64) : LeakTrace :=
  if mlen.toNat < maxMsgBytes then
    [.branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
    [.call "bssl_sha384_init"] ++ bsslSha384InitLeak (wk + 640) ++
    [.call "bssl_sha384_update"] ++
      bsslSha384UpdateLeak (wk + 640) msg mlen wk (wk + 848) 0 false ++
    [.call "bssl_sha384_final"] ++
      bsslSha384FinalLeak out (wk + 640) wk (wk + 848) (mlen.toNat % 128) ++
    [.call "sha384_memzero"] ++ sha384MemzeroLeak wk 976#64
  else [.branch true]

@[expose] public def bsslHkdfExtractSha384Leak
    (outWs outLen secret slen salt saltLen : BitVec 64) : LeakTrace :=
  [.call "hmac_sha384"] ++ hmacSha384Leak outWs salt saltLen secret slen (outWs + 48) ++
  (if saltLen.toNat < maxMsgBytes ∧ slen.toNat < maxMsgBytes then
    if outLen = 0#64 then [.branch true, .branch false]
    else [.branch true, .branch true, .store i64 outLen]
  else [.branch false])

@[expose] public def bsslHkdfExpandSha384Leak
    (outWs okmLen prk prkLen info infoLen : BitVec 64) : LeakTrace :=
  [.call "hkdf_expand_sha384"] ++ hkdfExpandSha384Leak outWs okmLen prk prkLen info infoLen

@[expose] public def bsslSha384InitCtSpec : SpecG LeakTrace [i64] [i64] :=
  fun (ctx, ()) m tr Q _ =>
    ∃ R, (region ctx bsslSha512CtxBytes ⋆ R) m ∧
      ∀ m', (region ctx 64 ⋆ array64 (ctx + 64) [bsslSha512CtxMetaInit384, 0#64] ⋆
        region (ctx + 80) 128 ⋆ R) m' → Q (1#64, ()) m' (tr ++ bsslSha384InitLeak ctx)

@[expose] public def bsslSha384UpdateCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, data, len, kptr, wptr, ()) m tr Q _ =>
    ∃ (num high : Nat) (low : BitVec 64) (R : Mem 64 → Prop),
      num < 65536 ∧ high < 2 ^ 32 ∧
      let ovf := bsslSha384UpdateOvf high low len
      if 128 ≤ num then
        (array64 (ctx + 64) [packSha512CtxMeta num 48 high, low] ⋆ R) m ∧
        Q (0#64, ()) m (tr ++ bsslSha384UpdateLeak ctx data len kptr wptr num ovf)
      else if len = 0#64 then
        (array64 (ctx + 64) [packSha512CtxMeta num 48 high, low] ⋆ R) m ∧
        Q (1#64, ()) m (tr ++ bsslSha384UpdateLeak ctx data len kptr wptr num ovf)
      else if ovf then
        (array64 (ctx + 64) [packSha512CtxMeta num 48 high, low] ⋆ R) m ∧
        Q (0#64, ()) m (tr ++ bsslSha384UpdateLeak ctx data len kptr wptr num ovf)
      else
        (region ctx 64 ⋆ array64 (ctx + 64) [packSha512CtxMeta num 48 high, low] ⋆
          region (ctx + 80) 128 ⋆ region data len.toNat ⋆ region kptr 640 ⋆
          region wptr 128 ⋆ R) m ∧
        ∀ (high' : Nat) (low' : BitVec 64) (m' : Mem 64),
          (region ctx 64 ⋆
            array64 (ctx + 64) [packSha512CtxMeta ((num + len.toNat) % 128) 48 high', low'] ⋆
            region (ctx + 80) 128 ⋆ region data len.toNat ⋆ region kptr 640 ⋆
            region wptr 128 ⋆ R) m' →
            Q (1#64, ()) m' (tr ++ bsslSha384UpdateLeak ctx data len kptr wptr num ovf)

@[expose] public def bsslSha384FinalCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (out, ctx, kptr, wptr, ()) m tr Q _ =>
    ∃ (num high : Nat) (low : BitVec 64) (R : Mem 64 → Prop),
      num < 128 ∧ high < 2 ^ 32 ∧
      (region out 48 ⋆ region ctx 64 ⋆ array64 (ctx + 64) [packSha512CtxMeta num 48 high, low] ⋆
        region (ctx + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R) m ∧
      ∀ m', (region out 48 ⋆ region ctx bsslSha512CtxBytes ⋆ region kptr 640 ⋆
        region wptr 128 ⋆ R) m' →
        Q (1#64, ()) m' (tr ++ bsslSha384FinalLeak out ctx kptr wptr num)

@[expose] public def bsslSha384OneshotCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, work, ()) m tr Q _ =>
    ctSpecCond (mlen.toNat < maxMsgBytes)
      (region out 48 ⋆ region msg mlen.toNat ⋆ region work bsslSha384OneshotWorkBytes)
      (bsslSha384OneshotLeak out msg mlen work) Q m tr

@[expose] public def bsslHkdfExtractSha384CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, outLen, secret, slen, salt, saltLen, ()) m tr Q _ =>
    ctSpecCond (saltLen.toNat < maxMsgBytes ∧ slen.toNat < maxMsgBytes)
      (region outWs (48 + hmacSha384WorkBytes) ⋆
        (if outLen = 0#64 then emp else region outLen 8) ⋆
        region secret slen.toNat ⋆ region salt saltLen.toNat)
      (bsslHkdfExtractSha384Leak outWs outLen secret slen salt saltLen) Q m tr

@[expose] public def bsslHkdfExpandSha384CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, okmLen, prk, prkLen, info, infoLen, ()) m tr Q _ =>
    ctSpecCond (hkdfExpandValid384 okmLen prkLen infoLen)
      (region outWs (okmLen.toNat + hkdfExpandWorkBytes384) ⋆ region prk prkLen.toNat ⋆
        region info infoLen.toNat)
      (bsslHkdfExpandSha384Leak outWs okmLen prk prkLen info infoLen) Q m tr

@[expose] public def boringSha384CtEnv : WpEnvG LeakTrace where
  call f as bs := match f, as, bs with
    | "bssl_sha384_init", [Ty.bits 64], [Ty.bits 64] => bsslSha384InitCtSpec
    | "bssl_sha384_update",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        bsslSha384UpdateCtSpec
    | "bssl_sha384_final", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        bsslSha384FinalCtSpec
    | "bssl_sha384_oneshot", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        bsslSha384OneshotCtSpec
    | "bssl_hkdf_extract_sha384",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        bsslHkdfExtractSha384CtSpec
    | "bssl_hkdf_expand_sha384",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        bsslHkdfExpandSha384CtSpec
    | f', as', bs' => sha384CtEnv.call f' as' bs'

private theorem sha384CtEnv_refines_boring : sha384CtEnv.Refines boringSha384CtEnv := by
  intro f as bs xs m tr Q X h
  dsimp only [boringSha384CtEnv]
  split
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact h

public theorem bsslSha384Init_ct : ∀ xs m tr Q X, bsslSha384InitCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct boringSha384CtEnv bsslSha384InitFn.body xs m tr Q X := by
  rintro ⟨ctx, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, bsslSha384InitFn, bsslSha384InitLeak]
  rw [split_bsslCtx208 ctx] at hm
  refine wpGen_ct_call_has (fun _ m1 tr1 => (region ctx 64 ⋆ region (ctx + 64) 16 ⋆
      region (ctx + 80) 128 ⋆ R) m1 ∧ tr1 = tr ++ [.call "sha384_init_iv"] ++ sha384InitIvLeak ctx)
    ⟨region (ctx + 64) 16 ⋆ region (ctx + 80) 128 ⋆ R,
      by dsimp only [vals, Arg.val]; exact fperm% hm,
      fun m1 hm1 => ⟨by dsimp only [vals, Arg.val] at hm1; exact fperm% hm1,
        by simp only [Arg.val, List.append_assoc, List.cons_append,
          List.nil_append]⟩⟩ fun _ m1 tr1 ⟨hm1, htr1⟩ => ?_
  subst htr1
  t_ct_unfold_raw
  obtain ⟨mws, hmws, hm1a⟩ := sep_region_to_array64 (a := ctx + 64) (k := 2)
    (R := region ctx 64 ⋆ region (ctx + 80) 128 ⋆ R) (by decide)
    (by rw [show (8 * 2 : Nat) = 16 from rfl]; exact fperm% hm1)
  rcases mws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try (simp at hmws; done)
  obtain ⟨hok0, hm2⟩ := store_array64 (a := ctx + 64) (i := 0) bsslSha512CtxMetaInit384
    (by simp) hm1a
  rw [show ctx + 64 + BitVec.ofNat 64 (8 * 0) = ctx + 64 from BitVec.add_zero _] at hok0 hm2
  obtain ⟨hok1, hm3⟩ := store_array64 (a := ctx + 64) (i := 1) 0#64 (by simp) hm2
  rw [show ctx + 64 + BitVec.ofNat 64 (8 * 1) = ctx + 72 from by
    rw [BitVec.add_assoc]; rfl] at hok1 hm3
  refine ⟨hok0, hok1, ?_⟩
  dsimp only [List.set] at hm3
  dsimp only [bsslSha384InitLeak] at hQ
  simpa only [show (1 : BitVec 64) = 1#64 from rfl, show (0 : BitVec 64) = 0#64 from rfl,
    List.cons_append, List.nil_append, List.append_assoc] using hQ _ (fperm% hm3)

public theorem bsslSha384Update_ct : ∀ xs m tr Q X, bsslSha384UpdateCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct boringSha384CtEnv bsslSha384UpdateFn.body xs m tr Q X := by
  rintro ⟨ctx, data, len, kptr, wptr, ⟨⟩⟩ m tr Q X ⟨num, high, low, R, hnum65, hhighLt, hpre⟩
  dsimp only [Func.wpGen, bsslSha384UpdateFn]; t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
  let metaW := packSha512CtxMeta num 48 high
  let ovf := bsslSha384UpdateOvf high low len
  have hnumMask : metaW &&& 65535#64 = BitVec.ofNat 64 num := packSha512CtxMeta_num hnum65
  have hnumLt64 : num < 2 ^ 64 := Nat.lt_trans hnum65 (by decide)
  have hbadEq : (128 : BitVec 64).ule (BitVec.ofNat 64 num) = decide (128 ≤ num) := by
    simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnumLt64]
  by_cases hbad : 128 ≤ num
  · rw [ite_eq_left hbad] at hpre; rcases hpre with ⟨hm, hQ⟩
    have hldMeta : loadVal m i64 (ctx + 64) = some metaW := by
      simpa using loadVal_array64 (a := ctx + 64) (i := 0) (by simp) hm
    refine ⟨metaW, hldMeta, ?_⟩
    rw [show (65535 : BitVec 64) = 65535#64 from rfl, hnumMask, hbadEq, decide_eq_true hbad]
    refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    dsimp only [bsslSha384UpdateLeak] at hQ; rw [ite_eq_left hbad] at hQ
    simpa only [show (0 : BitVec 64) = 0#64 from rfl, List.cons_append, List.nil_append,
      List.append_assoc] using hQ
  · rw [ite_eq_right hbad] at hpre
    have hnumLt : num < 128 := Nat.lt_of_not_le hbad
    by_cases hlen0 : len = 0#64
    · rw [ite_eq_left hlen0] at hpre; rcases hpre with ⟨hm, hQ⟩
      have hldMeta : loadVal m i64 (ctx + 64) = some metaW := by
        simpa using loadVal_array64 (a := ctx + 64) (i := 0) (by simp) hm
      refine ⟨metaW, hldMeta, ?_⟩
      rw [show (65535 : BitVec 64) = 65535#64 from rfl, hnumMask, hbadEq, decide_eq_false hbad]
      refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
      rw [show decide (len = 0) = true from decide_eq_true hlen0]
      refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
      dsimp only [bsslSha384UpdateLeak] at hQ; rw [ite_eq_right hbad, ite_eq_left hlen0] at hQ
      simpa only [show (1 : BitVec 64) = 1#64 from rfl, List.cons_append, List.nil_append,
        List.append_assoc] using hQ
    · rw [ite_eq_right hlen0] at hpre
      let nlow := low + len
      let carry : BitVec 64 := if nlow.ult len = true then 1#64 else 0#64
      let nhigh := BitVec.ofNat 64 high + carry
      have hnhighEq : nhigh = BitVec.ofNat 64 (high + if nlow.ult len = true then 1 else 0) := by
        dsimp [nhigh, carry]; split <;> simp [BitVec.ofNat_add]
      have hovfBv : (0x100000000#64).ule nhigh = ovf := by
        rw [hnhighEq]; dsimp only [ovf, bsslSha384UpdateOvf, nlow]
        have hlt64 : high + (if (low + len).ult len = true then 1 else 0) < 2 ^ 64 := by
          split
          · exact Nat.lt_trans (Nat.succ_lt_succ hhighLt) (by decide)
          · exact Nat.lt_trans hhighLt (by decide)
        simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      by_cases hovf : ovf = true
      · rw [ite_eq_left hovf] at hpre; rcases hpre with ⟨hm, hQ⟩
        have hldMeta : loadVal m i64 (ctx + 64) = some metaW := by
          simpa using loadVal_array64 (a := ctx + 64) (i := 0) (by simp) hm
        have hldLow : loadVal m i64 (ctx + 72) = some low := by
          have h := loadVal_array64 (a := ctx + 64) (i := 1) (by simp) hm
          rwa [show ctx + 64 + BitVec.ofNat 64 (8 * 1) = ctx + 72 from by
            rw [BitVec.add_assoc]; rfl] at h
        refine ⟨metaW, hldMeta, ?_⟩
        rw [show (65535 : BitVec 64) = 65535#64 from rfl, hnumMask, hbadEq, decide_eq_false hbad]
        refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        rw [show decide (len = 0) = false from decide_eq_false hlen0]
        refine ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨low, hldLow, ?_⟩⟩
        dsimp only [metaW]
        rw [show (BitVec.toNat (32 : BitVec 64) % 64) = 32 from rfl,
          packSha512CtxMeta_mdMask, packSha512CtxMeta_high hhighLt]
        refine ⟨fun ht => ?_, fun hf => Bool.noConfusion (hf.symm.trans (hovfBv.trans hovf))⟩
        rw [ht]
        dsimp only [bsslSha384UpdateLeak] at hQ
        rw [ite_eq_right hbad, ite_eq_right hlen0, ite_eq_left hovf] at hQ
        simpa only [show (0 : BitVec 64) = 0#64 from rfl, List.cons_append, List.nil_append,
          List.append_assoc] using hQ
      · rw [ite_eq_right hovf] at hpre; rcases hpre with ⟨hm, hQ⟩
        have hovfF : ovf = false := Bool.eq_false_iff.mpr hovf
        have hmMeta : (array64 (ctx + 64) [metaW, low] ⋆ (region ctx 64 ⋆ region (ctx + 80) 128 ⋆
            region data len.toNat ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)) m := fperm% hm
        have hldMeta : loadVal m i64 (ctx + 64) = some metaW := by
          simpa using loadVal_array64 (a := ctx + 64) (i := 0) (by simp) hmMeta
        have hldLow : loadVal m i64 (ctx + 72) = some low := by
          have h := loadVal_array64 (a := ctx + 64) (i := 1) (by simp) hmMeta
          rwa [show ctx + 64 + BitVec.ofNat 64 (8 * 1) = ctx + 72 from by
            rw [BitVec.add_assoc]; rfl] at h
        refine ⟨metaW, hldMeta, ?_⟩
        rw [show (65535 : BitVec 64) = 65535#64 from rfl, hnumMask, hbadEq, decide_eq_false hbad]
        refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        rw [show decide (len = 0) = false from decide_eq_false hlen0]
        refine ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨low, hldLow, ?_⟩⟩
        dsimp only [metaW]
        rw [show (BitVec.toNat (32 : BitVec 64) % 64) = 32 from rfl,
          packSha512CtxMeta_mdMask, packSha512CtxMeta_high hhighLt]
        refine ⟨fun ht => Bool.noConfusion (ht.symm.trans (hovfBv.trans hovfF)), fun hf => ?_⟩
        rw [hf]
        let nhighNat := (high + if nlow.ult len = true then 1 else 0) % 2 ^ 32
        have hnhighSh : nhigh <<< (32 : Nat) = BitVec.ofNat 64 nhighNat <<< 32 := by
          rw [hnhighEq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
          by_cases h32 : i < 32
          · simp [h32]
          · simp only [h32, decide_false, Bool.not_false, Bool.true_and,
              Nat.lt_of_le_of_lt (Nat.sub_le i 32) hi, decide_true, nhighNat,
              Nat.testBit_mod_two_pow,
              Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h32) (show i < 32 + 32 from hi)]
        obtain ⟨hokLow, hmLow⟩ := store_array64 (a := ctx + 64) (i := 1) nlow (by simp) hmMeta
        rw [show ctx + 64 + BitVec.ofNat 64 (8 * 1) = ctx + 72 from by
          rw [BitVec.add_assoc]; rfl] at hokLow hmLow
        refine ⟨hokLow, ?_⟩
        refine wpGen_ct_join_group (ts := [i64, i64])
          (fun (datA, lenA, ()) mA trA => ∃ (slenA : Nat) (RA : Mem 64 → Prop),
            lenA.toNat ≤ slenA ∧ slenA ≤ 2 ^ 64 ∧
            (num + len.toNat) % 128 = lenA.toNat % 128 ∧
            (region ctx 64 ⋆ array64 (ctx + 64) [metaW, nlow] ⋆ region (ctx + 80) 128 ⋆
              region datA slenA ⋆ region kptr 640 ⋆ region wptr 128 ⋆ RA) mA ∧
            (∀ m', (region ctx 64 ⋆
              array64 (ctx + 64) [packSha512CtxMeta ((num + len.toNat) % 128) 48 nhighNat, nlow] ⋆
              region (ctx + 80) 128 ⋆ region datA slenA ⋆ region kptr 640 ⋆ region wptr 128 ⋆ RA)
              m' → (region ctx 64 ⋆
                array64 (ctx + 64) [packSha512CtxMeta ((num + len.toNat) % 128) 48 nhighNat, nlow] ⋆
                region (ctx + 80) 128 ⋆ region data len.toNat ⋆ region kptr 640 ⋆
                region wptr 128 ⋆ R) m') ∧
            trA ++ bsslSha384AlignLeak ctx datA lenA kptr wptr =
              tr ++ bsslSha384UpdateLeak ctx data len kptr wptr num ovf) ?_ ?_
        · rintro _ ⟨datA, lenA, ⟨⟩⟩ mA trA ⟨slenA, RA, hleA, hsleA, hmodA, hmA, hcA, htrA⟩
          dsimp only [Blocks.get_here]; t_ct_unfold_raw
          obtain ⟨hq, hrem, _⟩ := bv64_stream_split lenA
          have hmulLe : 128 * (lenA.toNat / 128) ≤ slenA :=
            Nat.le_trans (Nat.mul_div_le lenA.toNat 128) hleA
          have hnb : 128 * (lenA >>> (7 : Nat) : BitVec 64).toNat ≤ slenA := hq.symm ▸ hmulLe
          refine wpGen_ct_call_has (fun _ m1 tr1 => (region ctx 64 ⋆ region datA slenA ⋆
              region kptr 640 ⋆ region wptr 128 ⋆
              (array64 (ctx + 64) [metaW, nlow] ⋆ region (ctx + 80) 128 ⋆ RA)) m1 ∧
              tr1 = trA ++ [.call "sha512_compress_blocks"] ++
                sha512CompressBlocksLeak ctx datA (lenA >>> (7 : Nat)) kptr wptr)
            ⟨slenA, array64 (ctx + 64) [metaW, nlow] ⋆ region (ctx + 80) 128 ⋆ RA,
              by dsimp only [vals, Arg.val]
                 rw [show (BitVec.toNat (7 : BitVec 64) % 64) = 7 from rfl]; exact hnb,
              hsleA, by dsimp only [vals, Arg.val]; exact fperm% hmA,
              fun m1 hm1 => ⟨by dsimp only [vals, Arg.val] at hm1; exact fperm% hm1,
                by rw [show (BitVec.toNat (7 : BitVec 64) % 64) = 7 from rfl]
                   simp [List.append_assoc]⟩⟩
            fun _ m1 tr1 ⟨hm1, htr1⟩ => ?_
          subst htr1
          t_ct_unfold_raw
          have haddD := Nat.add_sub_of_le hmulLe
          have hspD := sep_region_split (a := datA) (n1 := 128 * (lenA.toNat / 128))
            (n2 := slenA - 128 * (lenA.toNat / 128))
            (R := region ctx 64 ⋆ region kptr 640 ⋆ region wptr 128 ⋆
              array64 (ctx + 64) [metaW, nlow] ⋆ region (ctx + 80) 128 ⋆ RA) (haddD.symm ▸ hsleA)
            (by rw [haddD]; exact fperm% hm1)
          have hsh7 : lenA >>> (7 : Nat) <<< (7 : Nat) =
              BitVec.ofNat 64 (128 * (lenA.toNat / 128)) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_shiftLeft, hq, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
              show (2 ^ 7 : Nat) = 128 from rfl, Nat.mul_comm,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_div_le lenA.toNat 128) lenA.isLt)]
          have hremEq : (lenA &&& 127#64).toNat = lenA.toNat % 128 := by
            simpa using hrem
          refine wpGen_ct_call_has (fun _ m2 tr2 => (region (ctx + 80) 128 ⋆
              region (datA + (lenA >>> (7 : Nat) <<< (7 : Nat)))
                (slenA - 128 * (lenA.toNat / 128)) ⋆
              (region ctx 64 ⋆ array64 (ctx + 64) [metaW, nlow] ⋆
                region datA (128 * (lenA.toNat / 128)) ⋆ region kptr 640 ⋆
                region wptr 128 ⋆ RA)) m2 ∧
              tr2 = trA ++ [.call "sha512_compress_blocks"] ++
                sha512CompressBlocksLeak ctx datA (lenA >>> (7 : Nat)) kptr wptr ++
                [.call "sha384_copy_bytes"] ++
                sha384CopyBytesLeak (ctx + 80) (datA + (lenA >>> (7 : Nat) <<< (7 : Nat)))
                  (lenA &&& 127#64))
            ⟨128, slenA - 128 * (lenA.toNat / 128),
              region ctx 64 ⋆ array64 (ctx + 64) [metaW, nlow] ⋆
                region datA (128 * (lenA.toNat / 128)) ⋆ region kptr 640 ⋆ region wptr 128 ⋆ RA,
              by dsimp only [vals, Arg.val]
                 rw [show (127 : BitVec 64) = 127#64 from rfl, hremEq]
                 exact Nat.le_of_lt (Nat.mod_lt _ (by decide)),
              by dsimp only [vals, Arg.val]
                 rw [show (127 : BitVec 64) = 127#64 from rfl, hremEq, ← n_sub_mul_div]
                 exact Nat.sub_le_sub_right hleA _,
              by decide, Nat.le_trans (Nat.sub_le _ _) hsleA,
              by dsimp only [vals, Arg.val]
                 rw [show (BitVec.toNat (7 : BitVec 64) % 64) = 7 from rfl, hsh7]
                 exact fperm% hspD,
              fun m2 hm2 => ⟨by
                dsimp only [vals, Arg.val] at hm2
                rw [show (BitVec.toNat (7 : BitVec 64) % 64) = 7 from rfl] at hm2
                exact fperm% hm2,
                by rw [show (BitVec.toNat (7 : BitVec 64) % 64) = 7 from rfl,
                     show (127 : BitVec 64) = 127#64 from rfl]
                   simp only [Arg.val, List.append_assoc, List.cons_append, List.nil_append]⟩⟩
            fun _ m2 tr2 ⟨hm2, htr2⟩ => ?_
          subst htr2
          t_ct_unfold_raw
          have hm2_d := sep_region_merge (a := datA) (n1 := 128 * (lenA.toNat / 128))
            (n2 := slenA - 128 * (lenA.toNat / 128))
            (R := region (ctx + 80) 128 ⋆ region ctx 64 ⋆ array64 (ctx + 64) [metaW, nlow] ⋆
              region kptr 640 ⋆ region wptr 128 ⋆ RA) (haddD.symm ▸ hsleA)
            (by rw [← hsh7]
                exact fperm% hm2)
          rw [haddD] at hm2_d
          have hremBv : lenA &&& 127#64 = BitVec.ofNat 64 ((num + len.toNat) % 128) := by
            apply BitVec.eq_of_toNat_eq
            have hlt128 : (num + len.toNat) % 128 < 128 := Nat.mod_lt _ (by decide)
            have hlt64 : (num + len.toNat) % 128 < 2 ^ 64 := Nat.lt_trans hlt128 (by decide)
            rw [hremEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, hmodA]
          have hnhighEq' : BitVec.ofNat 64 high +
              (if (low + len).ult len = true then (1 : BitVec 64) else (0 : BitVec 64)) =
              nhigh := by
            dsimp only [nhigh, carry, nlow]
            rw [show (1 : BitVec 64) = 1#64 from rfl, show (0 : BitVec 64) = 0#64 from rfl]
          have hmetaEq : (BitVec.ofNat 64 ((num + len.toNat) % 128) ||| 48#64 <<< 16 |||
              (BitVec.ofNat 64 high +
                if (low + len).ult len = true then (1 : BitVec 64) else (0 : BitVec 64)) <<< 32) =
              packSha512CtxMeta ((num + len.toNat) % 128) 48 nhighNat := by
            rw [hnhighEq', hnhighSh,
              packSha512CtxMeta_repack (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
                (Nat.mod_lt _ (by decide))]
          rw [show (127 : BitVec 64) = 127#64 from rfl, hremBv]
          refine (congrArg (fun v => storeOk m2 i64 (ctx + 64) ∧
              Q (1, ()) (storeMem m2 i64 (ctx + 64) v) _) hmetaEq).mpr ?_
          have hm2_a : (array64 (ctx + 64) [metaW, nlow] ⋆ (region datA slenA ⋆
              region (ctx + 80) 128 ⋆ region ctx 64 ⋆ region kptr 640 ⋆
              region wptr 128 ⋆ RA)) m2 := fperm% hm2_d
          obtain ⟨hokM, hm3⟩ := store_array64 (a := ctx + 64) (i := 0)
            (packSha512CtxMeta ((num + len.toNat) % 128) 48 nhighNat) (by simp) hm2_a
          rw [show ctx + 64 + BitVec.ofNat 64 (8 * 0) = ctx + 64 from BitVec.add_zero _]
            at hokM hm3
          refine ⟨hokM, ?_⟩
          dsimp only [List.set] at hm3
          have hq := hQ nhighNat nlow _ (hcA _ (fperm% hm3))
          rw [← htrA] at hq
          simpa only [show (1 : BitVec 64) = 1#64 from rfl, bsslSha384AlignLeak, hremBv,
            List.cons_append, List.nil_append, List.append_assoc] using hq
        · intro J hJ; t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
          dsimp only [List.set] at hmLow
          by_cases hn0 : num = 0
          · rw [show decide (BitVec.ofNat 64 num = 0) = true by rw [hn0]; rfl]
            refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
            refine hJ (data, len, ()) _ _ ⟨len.toNat, R, Nat.le_refl _, Nat.le_of_lt len.isLt,
              by rw [hn0, Nat.zero_add], fperm% hmLow, fun _ h => h, ?_⟩
            dsimp only [bsslSha384UpdateLeak]
            rw [ite_eq_right hbad, ite_eq_right hlen0, ite_eq_right hovf, ite_eq_left hn0]
            simp only [List.cons_append, List.nil_append, List.append_assoc]
          · have hne : BitVec.ofNat 64 num ≠ 0 := fun h => hn0 (by
              have := congrArg BitVec.toNat h
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnumLt64] at this)
            rw [show decide (BitVec.ofNat 64 num = 0) = false from decide_eq_false hne]
            refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
            let need := 128#64 - BitVec.ofNat 64 num
            have hneedEq : need.toNat = 128 - num := by
              have hle : BitVec.ofNat 64 num ≤ 128#64 := by
                rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnumLt64]
                exact Nat.le_of_lt hnumLt
              rw [show need = 128#64 - BitVec.ofNat 64 num from rfl,
                BitVec.toNat_sub_of_le hle, show (128#64 : BitVec 64).toNat = 128 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnumLt64]
            have haddN := Nat.add_sub_of_le (Nat.le_of_lt hnumLt)
            have hbufSp := region_split (a := ctx + 80) (n1 := num) (n2 := 128 - num)
              (haddN.symm ▸ by decide)
            rw [haddN] at hbufSp
            rw [show (128 : BitVec 64) - BitVec.ofNat 64 num = need from rfl]
            by_cases hcan : need.ule len = true
            · rw [hcan]
              refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
              have hneedLe : need.toNat ≤ len.toNat := by
                have := BitVec.ule_iff_le.mp hcan; simp [BitVec.le_def] at this; exact this
              have hmS := hmLow; rw [hbufSp] at hmS
              have hmS' : (region (ctx + 80 + BitVec.ofNat 64 num) (128 - num) ⋆
                  region data len.toNat ⋆ (region ctx 64 ⋆ array64 (ctx + 64) [metaW, nlow] ⋆
                    region (ctx + 80) num ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R))
                  (storeMem m i64 (ctx + 72) nlow) := by
                exact fperm% hmS
              refine wpGen_ct_call_has (fun _ m1 tr1 => (region (ctx + 80 + BitVec.ofNat 64 num)
                  (128 - num) ⋆ region data len.toNat ⋆ (region ctx 64 ⋆ array64 (ctx + 64)
                    [metaW, nlow] ⋆ region (ctx + 80) num ⋆ region kptr 640 ⋆
                    region wptr 128 ⋆ R)) m1 ∧ tr1 = tr ++ [.load i64 (ctx + 64), .branch false,
                    .branch false, .load i64 (ctx + 72), .branch false, .store i64 (ctx + 72),
                    .branch false, .branch true, .call "sha384_copy_bytes"] ++
                    sha384CopyBytesLeak (ctx + 80 + BitVec.ofNat 64 num) data need)
                ⟨128 - num, len.toNat,
                  region ctx 64 ⋆ array64 (ctx + 64) [metaW, nlow] ⋆ region (ctx + 80) num ⋆
                    region kptr 640 ⋆ region wptr 128 ⋆ R,
                  by dsimp only [vals, Arg.val]; exact Nat.le_of_eq hneedEq,
                  by dsimp only [vals, Arg.val]; exact hneedLe,
                  Nat.le_trans (Nat.sub_le 128 num) (by decide), Nat.le_of_lt len.isLt,
                  by dsimp only [vals, Arg.val]; exact hmS',
                  fun m1 hm1 => ⟨by dsimp only [vals, Arg.val] at hm1; exact hm1,
                    by simp only [Arg.val, List.append_assoc, List.cons_append,
                         List.nil_append]⟩⟩
                fun _ m1 tr1 ⟨hm1, htr1⟩ => ?_
              subst htr1
              have hm1_b : (region (ctx + 80) 128 ⋆ (region ctx 64 ⋆
                  array64 (ctx + 64) [metaW, nlow] ⋆ region data len.toNat ⋆ region kptr 640 ⋆
                  region wptr 128 ⋆ R)) m1 := by
                rw [hbufSp]
                exact fperm% hm1
              refine wpGen_ct_call_has (fun _ m2 tr2 => (region ctx 64 ⋆ region (ctx + 80) 128 ⋆
                  region kptr 640 ⋆ region wptr 128 ⋆ (array64 (ctx + 64) [metaW, nlow] ⋆
                    region data len.toNat ⋆ R)) m2 ∧ tr2 = tr ++ [.load i64 (ctx + 64),
                    .branch false, .branch false, .load i64 (ctx + 72), .branch false,
                    .store i64 (ctx + 72), .branch false, .branch true,
                    .call "sha384_copy_bytes"] ++
                    sha384CopyBytesLeak (ctx + 80 + BitVec.ofNat 64 num) data need ++
                    [.call "sha512_compress_w"] ++ sha512CompressWLeak ctx (ctx + 80) kptr wptr)
                ⟨array64 (ctx + 64) [metaW, nlow] ⋆ region data len.toNat ⋆ R,
                  by dsimp only [vals, Arg.val]; exact fperm% hm1_b,
                  fun m2 hm2 => ⟨by dsimp only [vals, Arg.val] at hm2; exact fperm% hm2,
                    by simp only [Arg.val, List.append_assoc, List.cons_append,
                         List.nil_append]⟩⟩
                fun _ m2 tr2 ⟨hm2, htr2⟩ => ?_
              subst htr2
              t_ct_unfold_raw
              have haddL := Nat.add_sub_of_le hneedLe
              have hdatSp := sep_region_split (a := data) (n1 := need.toNat)
                (n2 := len.toNat - need.toNat)
                (R := region ctx 64 ⋆ region (ctx + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆
                  array64 (ctx + 64) [metaW, nlow] ⋆ R) (haddL.symm ▸ Nat.le_of_lt len.isLt)
                (by rw [haddL]; exact fperm% hm2)
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hdatSp
              refine hJ (data + need, len - need, ()) m2 _ ⟨len.toNat - need.toNat,
                region data need.toNat ⋆ R,
                by rw [BitVec.toNat_sub_of_le (BitVec.ule_iff_le.mp hcan)]; exact Nat.le_refl _,
                Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt len.isLt),
                by rw [BitVec.toNat_sub_of_le (BitVec.ule_iff_le.mp hcan), hneedEq]
                   exact mod128_sub_add_mod hnumLt (hneedEq ▸ hneedLe),
                fperm% hdatSp,
                fun m' hm' => ?_, ?_⟩
              · have hm'_d := sep_region_merge (a := data) (n1 := need.toNat)
                  (n2 := len.toNat - need.toNat)
                  (R := region ctx 64 ⋆
                    array64 (ctx + 64)
                      [packSha512CtxMeta ((num + len.toNat) % 128) 48 nhighNat, nlow] ⋆
                    region (ctx + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)
                  (haddL.symm ▸ Nat.le_of_lt len.isLt)
                  (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                      exact fperm% hm')
                rw [haddL] at hm'_d
                exact fperm% hm'_d
              · dsimp only [bsslSha384UpdateLeak]
                rw [ite_eq_right hbad, ite_eq_right hlen0, ite_eq_right hovf, ite_eq_right hn0,
                  ite_eq_left hcan]
                simp only [need, List.cons_append, List.nil_append, List.append_assoc]
            · have hcanF : need.ule len = false := Bool.eq_false_iff.mpr hcan
              rw [hcanF]
              refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
              have hltNeed : len.toNat < need.toNat := by
                have : ¬ need ≤ len := fun h => hcan (BitVec.ule_iff_le.mpr h)
                rw [BitVec.le_def] at this; exact Nat.lt_of_not_le this
              have hmS := hmLow; rw [hbufSp] at hmS
              have hmS' : (region (ctx + 80 + BitVec.ofNat 64 num) (128 - num) ⋆
                  region data len.toNat ⋆ (region ctx 64 ⋆ array64 (ctx + 64) [metaW, nlow] ⋆
                    region (ctx + 80) num ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R))
                  (storeMem m i64 (ctx + 72) nlow) := by
                exact fperm% hmS
              refine wpGen_ct_call_has (fun _ m1 tr1 => (region (ctx + 80 + BitVec.ofNat 64 num)
                  (128 - num) ⋆ region data len.toNat ⋆ (region ctx 64 ⋆ array64 (ctx + 64)
                    [metaW, nlow] ⋆ region (ctx + 80) num ⋆ region kptr 640 ⋆
                    region wptr 128 ⋆ R)) m1 ∧ tr1 = tr ++ [.load i64 (ctx + 64), .branch false,
                    .branch false, .load i64 (ctx + 72), .branch false, .store i64 (ctx + 72),
                    .branch false, .branch false, .call "sha384_copy_bytes"] ++
                    sha384CopyBytesLeak (ctx + 80 + BitVec.ofNat 64 num) data len)
                ⟨128 - num, len.toNat,
                  region ctx 64 ⋆ array64 (ctx + 64) [metaW, nlow] ⋆ region (ctx + 80) num ⋆
                    region kptr 640 ⋆ region wptr 128 ⋆ R,
                  by dsimp only [vals, Arg.val]; exact Nat.le_of_lt (hneedEq ▸ hltNeed),
                  by dsimp only [vals, Arg.val]; exact Nat.le_refl _,
                  Nat.le_trans (Nat.sub_le 128 num) (by decide), Nat.le_of_lt len.isLt,
                  by dsimp only [vals, Arg.val]; exact hmS',
                  fun m1 hm1 => ⟨by dsimp only [vals, Arg.val] at hm1; exact hm1,
                    by simp only [Arg.val, List.append_assoc, List.cons_append,
                         List.nil_append]⟩⟩
                fun _ m1 tr1 ⟨hm1, htr1⟩ => ?_
              subst htr1
              t_ct_unfold_raw
              have hm1_b : (array64 (ctx + 64) [metaW, nlow] ⋆ (region ctx 64 ⋆
                  region (ctx + 80) 128 ⋆ region data len.toNat ⋆ region kptr 640 ⋆
                  region wptr 128 ⋆ R)) m1 := by
                rw [hbufSp]
                exact fperm% hm1
              have hnumLenLt128 : num + len.toNat < 128 := by
                have := Nat.add_lt_add_left (hneedEq ▸ hltNeed) num
                rwa [Nat.add_sub_of_le (Nat.le_of_lt hnumLt)] at this
              have hnumLenLt64 : num + len.toNat < 2 ^ 64 := Nat.lt_trans hnumLenLt128 (by decide)
              have hsumEq : BitVec.ofNat 64 num + len =
                  BitVec.ofNat 64 ((num + len.toNat) % 128) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hnumLt64, Nat.mod_eq_of_lt hnumLenLt64,
                  Nat.mod_eq_of_lt hnumLenLt128, Nat.mod_eq_of_lt hnumLenLt64]
              have hnhighEq' : BitVec.ofNat 64 high +
                  (if (low + len).ult len = true then (1 : BitVec 64) else (0 : BitVec 64)) =
                  nhigh := by
                dsimp only [nhigh, carry, nlow]
                rw [show (1 : BitVec 64) = 1#64 from rfl, show (0 : BitVec 64) = 0#64 from rfl]
              have hmetaEq : (BitVec.ofNat 64 ((num + len.toNat) % 128) ||| 48#64 <<< 16 |||
                  (BitVec.ofNat 64 high +
                    if (low + len).ult len = true then (1 : BitVec 64) else (0 : BitVec 64)) <<<
                      32) =
                  packSha512CtxMeta ((num + len.toNat) % 128) 48 nhighNat := by
                rw [hnhighEq', hnhighSh,
                  packSha512CtxMeta_repack (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
                    (Nat.mod_lt _ (by decide))]
              rw [hsumEq]
              refine (congrArg (fun v => storeOk m1 i64 (ctx + 64) ∧
                  Q (1, ()) (storeMem m1 i64 (ctx + 64) v) _) hmetaEq).mpr ?_
              obtain ⟨hokM, hm2⟩ := store_array64 (a := ctx + 64) (i := 0)
                (packSha512CtxMeta ((num + len.toNat) % 128) 48 nhighNat) (by simp) hm1_b
              rw [show ctx + 64 + BitVec.ofNat 64 (8 * 0) = ctx + 64 from BitVec.add_zero _]
                at hokM hm2
              refine ⟨hokM, ?_⟩
              dsimp only [List.set] at hm2
              have hq := hQ nhighNat nlow _ (fperm% hm2)
              dsimp only [bsslSha384UpdateLeak] at hq
              rw [ite_eq_right hbad, ite_eq_right hlen0, ite_eq_right hovf, ite_eq_right hn0,
                ite_eq_right hcan] at hq
              simpa only [show (1 : BitVec 64) = 1#64 from rfl, need, List.cons_append,
                List.nil_append, List.append_assoc] using hq

public theorem bsslSha384Final_ct : ∀ xs m tr Q X, bsslSha384FinalCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct boringSha384CtEnv bsslSha384FinalFn.body xs m tr Q X := by
  rintro ⟨out, ctx, kptr, wptr, ⟨⟩⟩ m tr Q X ⟨num, high, low, R, hnumLt, hhighLt, hm, hQ⟩
  let metaW := packSha512CtxMeta num 48 high
  have hmMeta : (array64 (ctx + 64) [metaW, low] ⋆ (region out 48 ⋆ region ctx 64 ⋆
      region (ctx + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)) m := fperm% hm
  have hldMeta : loadVal m i64 (ctx + 64) = some metaW := by
    simpa using loadVal_array64 (a := ctx + 64) (i := 0) (by simp) hmMeta
  have hldLow : loadVal m i64 (ctx + 72) = some low := by
    have h := loadVal_array64 (a := ctx + 64) (i := 1) (by simp) hmMeta
    rwa [show ctx + 64 + BitVec.ofNat 64 (8 * 1) = ctx + 72 from by
      rw [BitVec.add_assoc]; rfl] at h
  dsimp only [Func.wpGen, bsslSha384FinalFn]; t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
  refine ⟨metaW, hldMeta, low, hldLow, ?_⟩
  dsimp only [metaW]
  have hnumLt64 : num < 2 ^ 64 := Nat.lt_trans hnumLt (by decide)
  rw [show (65535 : BitVec 64) = 65535#64 from rfl,
    show (BitVec.toNat (16 : BitVec 64) % 64) = 16 from rfl,
    show (BitVec.toNat (32 : BitVec 64) % 64) = 32 from rfl,
    packSha512CtxMeta_num (Nat.lt_trans hnumLt (by decide)), packSha512CtxMeta_mdLen (by decide),
    packSha512CtxMeta_high hhighLt]
  refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
  rw [show (BitVec.ofNat 64 num).ult 128 = true by
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnumLt64, hnumLt]]
  refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
  have hmMeta80 : (region (ctx + 80) 128 ⋆ (array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆
      region ctx 64 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)) m := fperm% hmMeta
  have hst80 := store_region_bits (b := 1) 128#8 (by decide) (base := ctx + 80) (len := 128)
    (off := num) hnumLt (by decide) hmMeta80
  refine ⟨hst80.1, ?_⟩
  rw [show (BitVec.ofNat 64 num).ult 112 = decide (num < 112) by
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnumLt64]]
  let numBv := BitVec.ofNat 64 num
  by_cases h112 : num < 112
  · rw [decide_eq_true h112]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    have hle111 : num ≤ 111 := Nat.lt_succ_iff.mp h112
    have hadd112 : num + 1 + (111 - num) = 112 := by
      rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc, Nat.add_sub_of_le hle111]
    have hspZ := region_split (a := ctx + 80) (n1 := num + 1) (n2 := 111 - num)
      (hadd112.symm ▸ by decide)
    have hsp16 := region_split (a := ctx + 80) (n1 := 112) (n2 := 16) (by decide)
    rw [hadd112, BitVec.ofNat_add, ← BitVec.add_assoc,
      show (1#64 : BitVec 64) = 1 from rfl] at hspZ
    rw [show 112 + 16 = 128 by decide] at hsp16
    have hmZ := hst80.2; rw [hsp16, hspZ] at hmZ
    have hzLen : (111#64 - numBv).toNat = 111 - num := by
      have hle : numBv ≤ 111#64 := by
        rw [BitVec.le_def, show numBv.toNat = num by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnumLt64]]; exact hle111
      rw [BitVec.toNat_sub_of_le hle, show (111#64 : BitVec 64).toNat = 111 from rfl,
        show numBv.toNat = num by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnumLt64]]
    refine wpGen_ct_call_has (fun _ m1 tr1 => (region (ctx + 80 + numBv + 1) (111 - num) ⋆
        (region (ctx + 80) (num + 1) ⋆ region (ctx + 80 + BitVec.ofNat 64 112) 16 ⋆
          array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ region ctx 64 ⋆
          region kptr 640 ⋆ region wptr 128 ⋆ R)) m1 ∧
        tr1 = tr ++ [.load i64 (ctx + 64), .load i64 (ctx + 72), .branch true, .branch true,
          .store i8 (ctx + 80 + numBv), .branch true, .call "sha384_memzero"] ++
          sha384MemzeroLeak (ctx + 80 + numBv + 1) (111#64 - numBv))
      ⟨region (ctx + 80) (num + 1) ⋆ region (ctx + 80 + BitVec.ofNat 64 112) 16 ⋆
          array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ region ctx 64 ⋆
          region kptr 640 ⋆ region wptr 128 ⋆ R,
        by dsimp only [vals, Arg.val]
           rw [show (111 : BitVec 64) - BitVec.ofNat 64 num = 111#64 - numBv from rfl, hzLen]
           exact fperm% hmZ,
        fun m1 hm1 => ⟨by
          dsimp only [vals, Arg.val] at hm1
          rw [show (111 : BitVec 64) - BitVec.ofNat 64 num = 111#64 - numBv from rfl, hzLen] at hm1
          exact hm1,
          by rw [show (111 : BitVec 64) - BitVec.ofNat 64 num = 111#64 - numBv from rfl,
                 show decide ((48#64 : BitVec 64) = 48) = true from rfl]
             simp only [Arg.val, numBv, List.append_assoc, List.cons_append,
               List.nil_append]⟩⟩
      fun _ m1 tr1 ⟨hm1, htr1⟩ => ?_
    subst htr1
    have hm1_m : (region (ctx + 80) 128 ⋆ (array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆
        region ctx 64 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)) m1 := by
      rw [hsp16, hspZ]; dsimp only [numBv] at hm1
      exact fperm% hm1
    t_ct_unfold_raw
    have h112s := store_region_bits (b := 8) (bswapBits ((BitVec.ofNat 64 high <<< 3) |||
      (low >>> 61))) (by decide) (base := ctx + 80) (len := 128) (off := 112) (by decide)
      (by decide) hm1_m
    have h120s := store_region_bits (b := 8) (bswapBits (low <<< 3)) (by decide) (base := ctx + 80)
      (len := 128) (off := 120) (by decide) (by decide) h112s.2
    refine ⟨h112s.1, h120s.1, ?_⟩
    refine wpGen_ct_call_has (fun _ m2 tr2 => (region ctx 64 ⋆ region (ctx + 80) 128 ⋆
        region kptr 640 ⋆ region wptr 128 ⋆ (array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ R))
        m2 ∧ tr2 = tr ++ [.load i64 (ctx + 64), .load i64 (ctx + 72), .branch true, .branch true,
          .store i8 (ctx + 80 + numBv), .branch true, .call "sha384_memzero"] ++
          sha384MemzeroLeak (ctx + 80 + numBv + 1) (111#64 - numBv) ++
          [.store i64 (ctx + 80 + 112), .store i64 (ctx + 80 + 120), .call "sha512_compress_w"] ++
          sha512CompressWLeak ctx (ctx + 80) kptr wptr)
      ⟨array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ R,
        by dsimp only [vals, Arg.val]
           exact (fperm% h120s.2 : (region ctx 64 ⋆ region (ctx + 80) 128 ⋆ region kptr 640 ⋆
             region wptr 128 ⋆ (array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ R)) _),
        fun m2 hm2 => ⟨by dsimp only [vals, Arg.val] at hm2; exact fperm% hm2,
          by simp only [Arg.val, List.append_assoc, List.cons_append, List.nil_append]⟩⟩
      fun _ m2 tr2 ⟨hm2, htr2⟩ => ?_
    subst htr2
    refine wpGen_ct_call_has (fun _ m3 tr3 => (region out 48 ⋆ region ctx 64 ⋆
        (region (ctx + 80) 128 ⋆ array64 (ctx + 64) [metaW, low] ⋆ region kptr 640 ⋆
          region wptr 128 ⋆ R)) m3 ∧
        tr3 = tr ++ [.load i64 (ctx + 64), .load i64 (ctx + 72), .branch true, .branch true,
          .store i8 (ctx + 80 + numBv), .branch true, .call "sha384_memzero"] ++
          sha384MemzeroLeak (ctx + 80 + numBv + 1) (111#64 - numBv) ++
          [.store i64 (ctx + 80 + 112), .store i64 (ctx + 80 + 120), .call "sha512_compress_w"] ++
          sha512CompressWLeak ctx (ctx + 80) kptr wptr ++
          [.call "sha384_store_be"] ++ sha384StoreBeLeak out ctx)
      ⟨region (ctx + 80) 128 ⋆ array64 (ctx + 64) [metaW, low] ⋆ region kptr 640 ⋆
          region wptr 128 ⋆ R,
        by dsimp only [vals, Arg.val]; exact fperm% hm2,
        fun m3 hm3 => ⟨by dsimp only [vals, Arg.val] at hm3; exact fperm% hm3,
          by simp only [Arg.val, List.append_assoc, List.cons_append, List.nil_append]⟩⟩
      fun _ m3 tr3 ⟨hm3, htr3⟩ => ?_
    subst htr3
    have hm3a := sep_array64_to_region (a := ctx + 64) (n := 2)
      (R := region out 48 ⋆ region ctx 64 ⋆ region (ctx + 80) 128 ⋆ region kptr 640 ⋆
        region wptr 128 ⋆ R) rfl (by decide) (fperm% hm3)
    have hm3c : (region ctx bsslSha512CtxBytes ⋆ (region out 48 ⋆ region kptr 640 ⋆
        region wptr 128 ⋆ R)) m3 := by
      rw [split_bsslCtx208 ctx]; rw [show (8 * 2 : Nat) = 16 from rfl] at hm3a; exact fperm% hm3a
    refine wpGen_ct_call_has (fun _ m4 tr4 => (region ctx bsslSha512CtxBytes ⋆
        (region out 48 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)) m4 ∧
        tr4 = tr ++ bsslSha384FinalLeak out ctx kptr wptr num)
      ⟨region out 48 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R,
        by dsimp only [vals, Arg.val]
           rw [show (208 : BitVec 64).toNat = bsslSha512CtxBytes from rfl]; exact hm3c,
        fun m4 hm4 => ⟨by
          dsimp only [vals, Arg.val] at hm4
          rw [show (208 : BitVec 64).toNat = bsslSha512CtxBytes from rfl] at hm4; exact hm4, by
          dsimp only [bsslSha384FinalLeak]; rw [ite_eq_left h112]
          simp only [Arg.val, numBv, show (208 : BitVec 64) = 208#64 from rfl,
            List.cons_append, List.nil_append, List.append_assoc]⟩⟩
      fun _ m4 tr4 ⟨hm4, htr4⟩ => by
        subst htr4; t_ct_unfold_raw
        simpa only [show (1 : BitVec 64) = 1#64 from rfl] using hQ m4 (fperm% hm4)
  · rw [decide_eq_false h112]; refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    have hle127 : num ≤ 127 := Nat.lt_succ_iff.mp hnumLt
    have hadd128 : num + 1 + (127 - num) = 128 := by
      rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc, Nat.add_sub_of_le hle127]
    have hspZ := region_split (a := ctx + 80) (n1 := num + 1) (n2 := 127 - num)
      (hadd128.symm ▸ by decide)
    rw [hadd128, BitVec.ofNat_add, ← BitVec.add_assoc,
      show (1#64 : BitVec 64) = 1 from rfl] at hspZ
    have hmZ := hst80.2; rw [hspZ] at hmZ
    have hzLen : (127#64 - numBv).toNat = 127 - num := by
      have hle : numBv ≤ 127#64 := by
        rw [BitVec.le_def, show numBv.toNat = num by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnumLt64]]; exact hle127
      rw [BitVec.toNat_sub_of_le hle, show (127#64 : BitVec 64).toNat = 127 from rfl,
        show numBv.toNat = num by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnumLt64]]
    refine wpGen_ct_call_has (fun _ m1 tr1 => (region (ctx + 80 + numBv + 1) (127 - num) ⋆
        (region (ctx + 80) (num + 1) ⋆ array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆
          region ctx 64 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)) m1 ∧
        tr1 = tr ++ [.load i64 (ctx + 64), .load i64 (ctx + 72), .branch true, .branch true,
          .store i8 (ctx + 80 + numBv), .branch false, .call "sha384_memzero"] ++
          sha384MemzeroLeak (ctx + 80 + numBv + 1) (127#64 - numBv))
      ⟨region (ctx + 80) (num + 1) ⋆ array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆
          region ctx 64 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R,
        by dsimp only [vals, Arg.val]
           rw [show (127 : BitVec 64) - BitVec.ofNat 64 num = 127#64 - numBv from rfl, hzLen]
           exact fperm% hmZ,
        fun m1 hm1 => ⟨by
          dsimp only [vals, Arg.val] at hm1
          rw [show (127 : BitVec 64) - BitVec.ofNat 64 num = 127#64 - numBv from rfl, hzLen] at hm1
          exact hm1,
          by rw [show (127 : BitVec 64) - BitVec.ofNat 64 num = 127#64 - numBv from rfl,
                 show decide ((48#64 : BitVec 64) = 48) = true from rfl]
             simp only [Arg.val, numBv, List.append_assoc, List.cons_append,
               List.nil_append]⟩⟩
      fun _ m1 tr1 ⟨hm1, htr1⟩ => ?_
    subst htr1
    have hm1_m : (region (ctx + 80) 128 ⋆ (array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆
        region ctx 64 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)) m1 := by
      rw [hspZ]; dsimp only [numBv] at hm1
      exact fperm% hm1
    refine wpGen_ct_call_has (fun _ m2 tr2 => (region ctx 64 ⋆ region (ctx + 80) 128 ⋆
        region kptr 640 ⋆ region wptr 128 ⋆ (array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ R))
        m2 ∧ tr2 = tr ++ [.load i64 (ctx + 64), .load i64 (ctx + 72), .branch true, .branch true,
          .store i8 (ctx + 80 + numBv), .branch false, .call "sha384_memzero"] ++
          sha384MemzeroLeak (ctx + 80 + numBv + 1) (127#64 - numBv) ++
          [.call "sha512_compress_w"] ++ sha512CompressWLeak ctx (ctx + 80) kptr wptr)
      ⟨array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ R,
        by dsimp only [vals, Arg.val]; exact fperm% hm1_m,
        fun m2 hm2 => ⟨by dsimp only [vals, Arg.val] at hm2; exact fperm% hm2,
          by simp only [Arg.val, List.append_assoc, List.cons_append, List.nil_append]⟩⟩
      fun _ m2 tr2 ⟨hm2, htr2⟩ => ?_
    subst htr2
    have hsp112 := region_split (a := ctx + 80) (n1 := 112) (n2 := 16) (by decide)
    rw [show 112 + 16 = 128 by decide] at hsp112
    have hm2' := hm2; rw [hsp112] at hm2'
    refine wpGen_ct_call_has (fun _ m3 tr3 => (region (ctx + 80) 112 ⋆
        (region (ctx + 80 + BitVec.ofNat 64 112) 16 ⋆ region ctx 64 ⋆ region kptr 640 ⋆
          region wptr 128 ⋆ array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ R)) m3 ∧
        tr3 = tr ++ [.load i64 (ctx + 64), .load i64 (ctx + 72), .branch true, .branch true,
          .store i8 (ctx + 80 + numBv), .branch false, .call "sha384_memzero"] ++
          sha384MemzeroLeak (ctx + 80 + numBv + 1) (127#64 - numBv) ++
          [.call "sha512_compress_w"] ++ sha512CompressWLeak ctx (ctx + 80) kptr wptr ++
          [.call "sha384_memzero"] ++ sha384MemzeroLeak (ctx + 80) 112#64)
      ⟨region (ctx + 80 + BitVec.ofNat 64 112) 16 ⋆ region ctx 64 ⋆ region kptr 640 ⋆
          region wptr 128 ⋆ array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ R,
        by dsimp only [vals, Arg.val]; rw [show (112 : BitVec 64).toNat = 112 from rfl]
           exact fperm% hm2',
        fun m3 hm3 => ⟨by
          dsimp only [vals, Arg.val] at hm3
          rw [show (112 : BitVec 64).toNat = 112 from rfl] at hm3; exact hm3,
          by simp only [Arg.val, show (112 : BitVec 64) = 112#64 from rfl,
            List.append_assoc, List.cons_append, List.nil_append]⟩⟩
      fun _ m3 tr3 ⟨hm3, htr3⟩ => ?_
    subst htr3
    have hm3_m : (region (ctx + 80) 128 ⋆ (array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆
        region ctx 64 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)) m3 := by
      rw [hsp112]
      exact fperm% hm3
    t_ct_unfold_raw
    have h112s := store_region_bits (b := 8) (bswapBits ((BitVec.ofNat 64 high <<< 3) |||
      (low >>> 61))) (by decide) (base := ctx + 80) (len := 128) (off := 112) (by decide)
      (by decide) hm3_m
    have h120s := store_region_bits (b := 8) (bswapBits (low <<< 3)) (by decide) (base := ctx + 80)
      (len := 128) (off := 120) (by decide) (by decide) h112s.2
    refine ⟨h112s.1, h120s.1, ?_⟩
    refine wpGen_ct_call_has (fun _ m4 tr4 => (region ctx 64 ⋆ region (ctx + 80) 128 ⋆
        region kptr 640 ⋆ region wptr 128 ⋆ (array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ R))
        m4 ∧ tr4 = tr ++ [.load i64 (ctx + 64), .load i64 (ctx + 72), .branch true, .branch true,
          .store i8 (ctx + 80 + numBv), .branch false, .call "sha384_memzero"] ++
          sha384MemzeroLeak (ctx + 80 + numBv + 1) (127#64 - numBv) ++
          [.call "sha512_compress_w"] ++ sha512CompressWLeak ctx (ctx + 80) kptr wptr ++
          [.call "sha384_memzero"] ++ sha384MemzeroLeak (ctx + 80) 112#64 ++
          [.store i64 (ctx + 80 + 112), .store i64 (ctx + 80 + 120), .call "sha512_compress_w"] ++
          sha512CompressWLeak ctx (ctx + 80) kptr wptr)
      ⟨array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ R,
        by dsimp only [vals, Arg.val]
           exact (fperm% h120s.2 : (region ctx 64 ⋆ region (ctx + 80) 128 ⋆ region kptr 640 ⋆
             region wptr 128 ⋆ (array64 (ctx + 64) [metaW, low] ⋆ region out 48 ⋆ R)) _),
        fun m4 hm4 => ⟨by dsimp only [vals, Arg.val] at hm4; exact fperm% hm4,
          by simp only [Arg.val, List.append_assoc, List.cons_append, List.nil_append]⟩⟩
      fun _ m4 tr4 ⟨hm4, htr4⟩ => ?_
    subst htr4
    refine wpGen_ct_call_has (fun _ m5 tr5 => (region out 48 ⋆ region ctx 64 ⋆
        (region (ctx + 80) 128 ⋆ array64 (ctx + 64) [metaW, low] ⋆ region kptr 640 ⋆
          region wptr 128 ⋆ R)) m5 ∧
        tr5 = tr ++ [.load i64 (ctx + 64), .load i64 (ctx + 72), .branch true, .branch true,
          .store i8 (ctx + 80 + numBv), .branch false, .call "sha384_memzero"] ++
          sha384MemzeroLeak (ctx + 80 + numBv + 1) (127#64 - numBv) ++
          [.call "sha512_compress_w"] ++ sha512CompressWLeak ctx (ctx + 80) kptr wptr ++
          [.call "sha384_memzero"] ++ sha384MemzeroLeak (ctx + 80) 112#64 ++
          [.store i64 (ctx + 80 + 112), .store i64 (ctx + 80 + 120), .call "sha512_compress_w"] ++
          sha512CompressWLeak ctx (ctx + 80) kptr wptr ++
          [.call "sha384_store_be"] ++ sha384StoreBeLeak out ctx)
      ⟨region (ctx + 80) 128 ⋆ array64 (ctx + 64) [metaW, low] ⋆ region kptr 640 ⋆
          region wptr 128 ⋆ R,
        by dsimp only [vals, Arg.val]; exact fperm% hm4,
        fun m5 hm5 => ⟨by dsimp only [vals, Arg.val] at hm5; exact fperm% hm5,
          by simp only [Arg.val, List.append_assoc, List.cons_append, List.nil_append]⟩⟩
      fun _ m5 tr5 ⟨hm5, htr5⟩ => ?_
    subst htr5
    have hm5a := sep_array64_to_region (a := ctx + 64) (n := 2)
      (R := region out 48 ⋆ region ctx 64 ⋆ region (ctx + 80) 128 ⋆ region kptr 640 ⋆
        region wptr 128 ⋆ R) rfl (by decide) (fperm% hm5)
    have hm5c : (region ctx bsslSha512CtxBytes ⋆ (region out 48 ⋆ region kptr 640 ⋆
        region wptr 128 ⋆ R)) m5 := by
      rw [split_bsslCtx208 ctx]; rw [show (8 * 2 : Nat) = 16 from rfl] at hm5a; exact fperm% hm5a
    refine wpGen_ct_call_has (fun _ m6 tr6 => (region ctx bsslSha512CtxBytes ⋆
        (region out 48 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)) m6 ∧
        tr6 = tr ++ bsslSha384FinalLeak out ctx kptr wptr num)
      ⟨region out 48 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R,
        by dsimp only [vals, Arg.val]
           rw [show (208 : BitVec 64).toNat = bsslSha512CtxBytes from rfl]; exact hm5c,
        fun m6 hm6 => ⟨by
          dsimp only [vals, Arg.val] at hm6
          rw [show (208 : BitVec 64).toNat = bsslSha512CtxBytes from rfl] at hm6; exact hm6, by
          dsimp only [bsslSha384FinalLeak]; rw [ite_eq_right h112]
          simp only [Arg.val, numBv, show (208 : BitVec 64) = 208#64 from rfl,
            List.cons_append, List.nil_append, List.append_assoc]⟩⟩
      fun _ m6 tr6 ⟨hm6, htr6⟩ => by
        subst htr6; t_ct_unfold_raw
        simpa only [show (1 : BitVec 64) = 1#64 from rfl] using hQ m6 (fperm% hm6)

public theorem bsslSha384Oneshot_ct : ∀ xs m tr Q X, bsslSha384OneshotCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct boringSha384CtEnv bsslSha384OneshotFn.body xs m tr Q X := by
  rintro ⟨out, msg, mlen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, bsslSha384OneshotFn]; dsimp only [bsslSha384OneshotCtSpec] at hpre
  t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
  have hule := bv64_ule_maxMsg mlen
  refine ⟨fun hge => by
      dsimp only [bsslSha384OneshotLeak, ctSpecCond] at hpre
      rw [ite_eq_right (hule.1 hge), ite_eq_right (hule.1 hge)] at hpre
      rw [hge]
      simpa only [show (0 : BitVec 64) = 0#64 from rfl, List.append_assoc] using hpre,
    fun hlt => ?_⟩
  have hmok := hule.2 hlt; simp only [ctSpecCond, hmok, ite_true] at hpre
  rcases hpre with ⟨R, hm, hQ⟩
  rw [split_oneshotWork976 wk] at hm; rw [hlt]
  refine wpGen_ct_call_has (fun _ m1 tr1 => (region wk 640 ⋆
      region (wk + 640) bsslSha512CtxBytes ⋆ region (wk + 848) 128 ⋆ region out 48 ⋆
      region msg mlen.toNat ⋆ R) m1 ∧
      tr1 = tr ++ [.branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk)
    ⟨region (wk + 640) bsslSha512CtxBytes ⋆ region (wk + 848) 128 ⋆ region out 48 ⋆
      region msg mlen.toNat ⋆ R, by dsimp only [vals, Arg.val]; exact fperm% hm,
      fun m1 hm1 => ⟨by dsimp only [vals, Arg.val] at hm1; exact fperm% hm1,
        by simp only [Arg.val, List.append_assoc, List.cons_append, List.nil_append]⟩⟩
    fun _ m1 tr1 ⟨hm1, htr1⟩ => ?_
  subst htr1
  refine wpGen_ct_call_has (fun _ m2 tr2 => (region (wk + 640) 64 ⋆
      array64 (wk + 640 + 64) [bsslSha512CtxMetaInit384, 0#64] ⋆ region (wk + 640 + 80) 128 ⋆
      region wk 640 ⋆ region (wk + 848) 128 ⋆ region out 48 ⋆ region msg mlen.toNat ⋆ R) m2 ∧
      tr2 = tr ++ [.branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
        [.call "bssl_sha384_init"] ++ bsslSha384InitLeak (wk + 640))
    ⟨region wk 640 ⋆ region (wk + 848) 128 ⋆ region out 48 ⋆ region msg mlen.toNat ⋆ R,
      by dsimp only [vals, Arg.val]; exact fperm% hm1,
      fun m2 hm2 => ⟨by dsimp only [vals, Arg.val] at hm2; exact fperm% hm2,
        by simp only [Arg.val, List.append_assoc, List.cons_append, List.nil_append]⟩⟩
    fun _ m2 tr2 ⟨hm2, htr2⟩ => ?_
  subst htr2
  refine wpGen_ct_call_has (fun _ m3 tr3 => (∃ (high' : Nat) (low' : BitVec 64),
      high' < 2 ^ 32 ∧ (region (wk + 640) 64 ⋆
        array64 (wk + 640 + 64) [packSha512CtxMeta (mlen.toNat % 128) 48 high', low'] ⋆
        region (wk + 640 + 80) 128 ⋆ region msg mlen.toNat ⋆ region wk 640 ⋆
        region (wk + 848) 128 ⋆ region out 48 ⋆ R) m3) ∧
      tr3 = tr ++ [.branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
        [.call "bssl_sha384_init"] ++ bsslSha384InitLeak (wk + 640) ++
        [.call "bssl_sha384_update"] ++
          bsslSha384UpdateLeak (wk + 640) msg mlen wk (wk + 848) 0 false)
    (by rw [show boringSha384CtEnv.call "bssl_sha384_update" [i64, i64, i64, i64, i64] [i64] =
          bsslSha384UpdateCtSpec from rfl]
        dsimp only [bsslSha384UpdateCtSpec, vals, Arg.val]
        dsimp only [bsslSha512CtxMetaInit384] at hm2
        have hovf0 : bsslSha384UpdateOvf 0 0#64 mlen = false := by
          dsimp only [bsslSha384UpdateOvf]; split <;> decide
        by_cases h0 : mlen = 0#64
        · refine ⟨0, 0, 0#64, region (wk + 640) 64 ⋆ region (wk + 640 + 80) 128 ⋆
            region wk 640 ⋆ region (wk + 848) 128 ⋆ region out 48 ⋆ region msg mlen.toNat ⋆ R,
            by decide, by decide, ?_⟩
          rw [ite_eq_right (by decide : ¬ 128 ≤ 0), ite_eq_left h0, hovf0]
          exact ⟨fperm% hm2, ⟨0, 0#64, by decide,
            by rw [h0, show (0#64 : BitVec 64).toNat % 128 = 0 from rfl]
               rw [h0] at hm2; exact fperm% hm2⟩,
            by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
        · refine ⟨0, 0, 0#64, region out 48 ⋆ R, by decide, by decide, ?_⟩
          rw [ite_eq_right (by decide : ¬ 128 ≤ 0), ite_eq_right h0, hovf0,
            ite_eq_right Bool.false_ne_true]
          refine ⟨fperm% hm2, fun high' low' m3 hm3 => ⟨⟨high' % 2 ^ 32, low',
              Nat.mod_lt _ (by decide), ?_⟩,
            by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩⟩
          have hmeta : packSha512CtxMeta (mlen.toNat % 128) 48 (high' % 2 ^ 32) =
              packSha512CtxMeta ((0 + mlen.toNat) % 128) 48 high' := by
            simp only [packSha512CtxMeta, Nat.zero_add, Nat.mod_mod]
          rw [hmeta]; exact fperm% hm3)
    fun _ m3 tr3 ⟨⟨high', low', hh', hm3⟩, htr3⟩ => ?_
  subst htr3
  refine wpGen_ct_call_has (fun r m4 tr4 => r = (1#64, ()) ∧ (region out 48 ⋆
      region (wk + 640) bsslSha512CtxBytes ⋆ region wk 640 ⋆ region (wk + 848) 128 ⋆
      region msg mlen.toNat ⋆ R) m4 ∧
      tr4 = tr ++ [.branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
        [.call "bssl_sha384_init"] ++ bsslSha384InitLeak (wk + 640) ++
        [.call "bssl_sha384_update"] ++
          bsslSha384UpdateLeak (wk + 640) msg mlen wk (wk + 848) 0 false ++
        [.call "bssl_sha384_final"] ++
        bsslSha384FinalLeak out (wk + 640) wk (wk + 848) (mlen.toNat % 128))
    ⟨mlen.toNat % 128, high', low', region msg mlen.toNat ⋆ R, Nat.mod_lt _ (by decide), hh',
      by dsimp only [vals, Arg.val]; exact fperm% hm3,
      fun m4 hm4 => ⟨rfl, by dsimp only [vals, Arg.val] at hm4; exact fperm% hm4,
        by simp only [Arg.val, List.append_assoc, List.cons_append, List.nil_append]⟩⟩
    fun ⟨r, ⟨⟩⟩ m4 tr4 ⟨hr, hm4, htr4⟩ => ?_
  cases hr; subst htr4
  have hm4w : (region wk bsslSha384OneshotWorkBytes ⋆ (region out 48 ⋆
      region msg mlen.toNat ⋆ R)) m4 := by rw [split_oneshotWork976 wk]; exact fperm% hm4
  refine wpGen_ct_call_has (fun _ m5 tr5 => (region wk bsslSha384OneshotWorkBytes ⋆
      (region out 48 ⋆ region msg mlen.toNat ⋆ R)) m5 ∧
      tr5 = tr ++ bsslSha384OneshotLeak out msg mlen wk)
    ⟨region out 48 ⋆ region msg mlen.toNat ⋆ R,
      by dsimp only [vals, Arg.val]
         rw [show (976 : BitVec 64).toNat = bsslSha384OneshotWorkBytes from rfl]; exact hm4w,
      fun m5 hm5 => ⟨by
        dsimp only [vals, Arg.val] at hm5
        rw [show (976 : BitVec 64).toNat = bsslSha384OneshotWorkBytes from rfl] at hm5; exact hm5,
        by dsimp only [bsslSha384OneshotLeak]; rw [ite_eq_left hmok]
           simp only [Arg.val, show (640 : BitVec 64) = 640#64 from rfl,
             show (848 : BitVec 64) = 848#64 from rfl, show (976 : BitVec 64) = 976#64 from rfl,
             List.cons_append, List.nil_append, List.append_assoc]⟩⟩
    fun _ m5 tr5 ⟨hm5, htr5⟩ => by
      subst htr5; t_ct_unfold_raw
      simpa only [show (1 : BitVec 64) = 1#64 from rfl] using hQ m5 (fperm% hm5)

public theorem bsslHkdfExtractSha384_ct : ∀ xs m tr Q X, bsslHkdfExtractSha384CtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct boringSha384CtEnv bsslHkdfExtractSha384Fn.body xs m tr Q X := by
  rintro ⟨outWs, outLen, secret, slen, salt, saltLen, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, bsslHkdfExtractSha384Fn]; dsimp only [bsslHkdfExtractSha384CtSpec] at hpre
  t_ct_unfold_raw
  by_cases hok : saltLen.toNat < maxMsgBytes ∧ slen.toNat < maxMsgBytes
  · dsimp only [ctSpecCond] at hpre; rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    let Rlen := (if outLen = 0#64 then emp else region outLen 8) ⋆ R
    have hsp := sep_region_split (a := outWs) (n1 := 48) (n2 := hmacSha384WorkBytes)
      (R := region secret slen.toNat ⋆ region salt saltLen.toNat ⋆ Rlen)
      (by decide) (by dsimp only [Rlen]; exact fperm% hm)
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (1#64, ()) ∧ (region outWs 48 ⋆
        region salt saltLen.toNat ⋆ region secret slen.toNat ⋆
        region (outWs + 48) hmacSha384WorkBytes ⋆ Rlen) m1 ∧
        tr1 = tr ++ [.call "hmac_sha384"] ++
          hmacSha384Leak outWs salt saltLen secret slen (outWs + 48))
      (by rw [show boringSha384CtEnv.call "hmac_sha384"
            [i64, i64, i64, i64, i64, i64] [i64] = hmacSha384CtSpec from rfl]
          dsimp only [hmacSha384CtSpec, ctSpecCond, vals, Arg.val]
          rw [ite_eq_left hok]
          rw [show outWs + BitVec.ofNat 64 48 = outWs + 48 from rfl] at hsp
          exact ⟨Rlen, fperm% hsp,
            fun m1 hm1 => ⟨rfl, hm1,
              by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩⟩)
      fun ⟨r, ⟨⟩⟩ m1 tr1 ⟨hr, hm1, htr1⟩ => ?_
    cases hr; subst htr1; dsimp only [Rlen] at hm1
    t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
    rw [show decide (1#64 = (1 : BitVec 64)) = true from rfl]
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    by_cases hnull : outLen = 0#64
    · subst hnull
      simp only [↓reduceIte, decide_eq_false (by decide : ¬ ((0#64 : BitVec 64) ≠ 0))] at hm1 hQ ⊢
      refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      have hm2 := sep_region_merge (a := outWs) (n1 := 48) (n2 := hmacSha384WorkBytes)
        (R := emp ⋆ region secret slen.toNat ⋆ region salt saltLen.toNat ⋆ R) (by decide)
        (by rw [show outWs + BitVec.ofNat 64 48 = outWs + 48 from rfl]; exact fperm% hm1)
      dsimp only [bsslHkdfExtractSha384Leak] at hQ; rw [ite_eq_left hok, ite_eq_left rfl] at hQ
      simpa only [show (1 : BitVec 64) = 1#64 from rfl, List.cons_append, List.nil_append,
        List.append_assoc] using hQ _ (fperm% hm2)
    · simp only [hnull, ↓reduceIte, decide_eq_true (show outLen ≠ 0 from hnull)] at hm1 hQ ⊢
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      have hm1ol : (region outLen 8 ⋆ (region outWs 48 ⋆ region salt saltLen.toNat ⋆
          region secret slen.toNat ⋆ region (outWs + 48) hmacSha384WorkBytes ⋆ R)) m1 := fperm% hm1
      have hst := store_region_bits (b := 8) 48#64 (by decide) (base := outLen) (len := 8)
        (off := 0) (by decide) (by decide) hm1ol
      rw [show outLen + BitVec.ofNat 64 0 = outLen from BitVec.add_zero _] at hst
      refine ⟨hst.1, ?_⟩
      have hm2 := sep_region_merge (a := outWs) (n1 := 48) (n2 := hmacSha384WorkBytes)
        (R := region outLen 8 ⋆ region secret slen.toNat ⋆ region salt saltLen.toNat ⋆ R)
        (by decide)
        (by rw [show outWs + BitVec.ofNat 64 48 = outWs + 48 from rfl]; exact fperm% hst.2)
      dsimp only [bsslHkdfExtractSha384Leak] at hQ; rw [ite_eq_left hok, ite_eq_right hnull] at hQ
      rw [show (1 : BitVec 64) = 1#64 from rfl,
        show storeMem m1 i64 outLen (48 : BitVec 64) =
          storeMem m1 (Ty.bits (8 * 8)) outLen 48#64 from rfl]
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hQ _ (fperm% hm2)
  · dsimp only [ctSpecCond] at hpre; rw [ite_eq_right hok] at hpre
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (0#64, ()) ∧ m1 = m ∧
        tr1 = tr ++ [.call "hmac_sha384"] ++
          hmacSha384Leak outWs salt saltLen secret slen (outWs + 48))
      (by rw [show boringSha384CtEnv.call "hmac_sha384"
            [i64, i64, i64, i64, i64, i64] [i64] = hmacSha384CtSpec from rfl]
          dsimp only [hmacSha384CtSpec, ctSpecCond, vals, Arg.val]
          rw [ite_eq_right hok]
          exact ⟨rfl, rfl, by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩)
      fun ⟨r, ⟨⟩⟩ m1 tr1 ⟨hr, hm1, htr1⟩ => ?_
    cases hr; cases hm1; subst htr1
    t_ct_unfold_raw; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    dsimp only [bsslHkdfExtractSha384Leak] at hpre; rw [ite_eq_right hok] at hpre
    simpa only [show (0 : BitVec 64) = 0#64 from rfl,
      show CmpOp.eq.evalBits 0#64 1 = false from rfl,
      List.cons_append, List.nil_append, List.append_assoc] using hpre

public theorem bsslHkdfExpandSha384_ct : ∀ xs m tr Q X, bsslHkdfExpandSha384CtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct boringSha384CtEnv bsslHkdfExpandSha384Fn.body xs m tr Q X := by
  rintro ⟨outWs, okmLen, prk, prkLen, info, infoLen, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, bsslHkdfExpandSha384Fn, bsslHkdfExpandSha384Leak]
  dsimp only [bsslHkdfExpandSha384CtSpec] at hpre
  by_cases hok : hkdfExpandValid384 okmLen prkLen infoLen
  · dsimp only [ctSpecCond] at hpre; rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (1#64, ()) ∧ Q (1#64, ()) m1 tr1 ∧
        tr1 = tr ++ bsslHkdfExpandSha384Leak outWs okmLen prk prkLen info infoLen)
      (by rw [show boringSha384CtEnv.call "hkdf_expand_sha384"
            [i64, i64, i64, i64, i64, i64] [i64] = hkdfExpandSha384CtSpec from rfl]
          dsimp only [hkdfExpandSha384CtSpec, ctSpecCond, vals, Arg.val]; rw [ite_eq_left hok]
          exact ⟨R, hm, fun m1 hm1 => ⟨rfl, List.append_assoc _ _ _ ▸ hQ m1 hm1,
            by simp [bsslHkdfExpandSha384Leak, List.append_assoc]⟩⟩)
      fun _ m1 _ ⟨rfl, hQ, rfl⟩ => by t_ct_unfold_raw; exact hQ
  · dsimp only [ctSpecCond] at hpre; rw [ite_eq_right hok] at hpre
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (0#64, ()) ∧ Q (0#64, ()) m1 tr1 ∧
        tr1 = tr ++ bsslHkdfExpandSha384Leak outWs okmLen prk prkLen info infoLen)
      (by rw [show boringSha384CtEnv.call "hkdf_expand_sha384"
            [i64, i64, i64, i64, i64, i64] [i64] = hkdfExpandSha384CtSpec from rfl]
          dsimp only [hkdfExpandSha384CtSpec, ctSpecCond, vals, Arg.val]; rw [ite_eq_right hok]
          exact ⟨rfl, List.append_assoc _ _ _ ▸ hpre,
            by simp [bsslHkdfExpandSha384Leak, List.append_assoc]⟩)
      fun _ m1 _ ⟨rfl, hQ, rfl⟩ => by t_ct_unfold_raw; exact hQ

private theorem boringAllFns_mem {P : Fn → Prop} : ∀ {fs : List Fn}, AllFns P fs → ∀ f ∈ fs, P f
  | [], _, _, h => nomatch h
  | _ :: _, ⟨hp, _⟩, _, .head _ => hp
  | _ :: _, ⟨_, hrest⟩, f, .tail _ h => boringAllFns_mem hrest f h

/-- Complete `ModuleOkG ObsSem.ct boringSha384CtEnv boringSha384Mod` certificate covering ALL
`24/24` functions (`0` sorry, `<= std3`). -/
public theorem boringSha384Mod_ct_ok :
    ModuleOkG ObsSem.ct boringSha384CtEnv boringSha384Mod := by
  have hwfAll : ∀ fn ∈ boringSha384Mod.fns, fn.Wf := boringAllFns_mem boringSha384Mod_fn_wf
  refine moduleOkG_of_checkAcyclic boringSha384Mod_acyclic hwfAll fun fn hmem xs m tr Q X hc => ?_
  have hwf := hwfAll fn hmem
  dsimp only [boringSha384Mod, boringSha384Fns] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases xs with ⟨kptr, ⟨⟩⟩; rcases hc with ⟨R, hm, hQ⟩
    exact sha512InitK_ct boringSha384CtEnv hm hQ
  · rcases xs with ⟨st, blk, kptr, wk, ⟨⟩⟩; rcases hc with ⟨R, hm, hQ⟩
    exact sha512CompressW_ct boringSha384CtEnv hm hQ
  · exact Func.wpGen_env_mono ObsSem.ct_mono sha384CtEnv_refines_boring hwf
      (sha512CompressBlocks_ct xs m tr Q X hc)
  · exact Func.wpGen_env_mono ObsSem.ct_mono sha384CtEnv_refines_boring hwf
      (sha512FinalizeTail_ct xs m tr Q X hc)
  · exact sha384InitIv_ct boringSha384CtEnv xs m tr Q X hc
  · exact sha384StoreBe_ct boringSha384CtEnv xs m tr Q X hc
  · exact ctEq48_ct boringSha384CtEnv xs m tr Q X hc
  · exact sha384Memzero_ct boringSha384CtEnv xs m tr Q X hc
  · exact sha384CopyBytes_ct boringSha384CtEnv xs m tr Q X hc
  · exact sha384XorPad128_ct boringSha384CtEnv xs m tr Q X hc
  · exact Func.wpGen_env_mono ObsSem.ct_mono sha384CtEnv_refines_boring hwf
      (sha384CtxUpdate_ct xs m tr Q X hc)
  · exact Func.wpGen_env_mono ObsSem.ct_mono sha384CtEnv_refines_boring hwf
      (sha384CtxFinal_ct xs m tr Q X hc)
  · exact Func.wpGen_env_mono ObsSem.ct_mono sha384CtEnv_refines_boring hwf
      (sha384HashK_ct xs m tr Q X hc)
  · exact Func.wpGen_env_mono ObsSem.ct_mono sha384CtEnv_refines_boring hwf
      (hmacNormKey384_ct xs m tr Q X hc)
  · exact Func.wpGen_env_mono ObsSem.ct_mono sha384CtEnv_refines_boring hwf
      (hmacOuterHash384_ct xs m tr Q X hc)
  · exact Func.wpGen_env_mono ObsSem.ct_mono sha384CtEnv_refines_boring hwf
      (hmacSha384_ct xs m tr Q X hc)
  · exact Func.wpGen_env_mono ObsSem.ct_mono sha384CtEnv_refines_boring hwf
      (hmacSha384Verify_ct xs m tr Q X hc)
  · exact Func.wpGen_env_mono ObsSem.ct_mono sha384CtEnv_refines_boring hwf
      (hkdfExpandSha384_ct xs m tr Q X hc)
  · exact bsslSha384Init_ct xs m tr Q X hc
  · exact bsslSha384Update_ct xs m tr Q X hc
  · exact bsslSha384Final_ct xs m tr Q X hc
  · exact bsslSha384Oneshot_ct xs m tr Q X hc
  · exact bsslHkdfExtractSha384_ct xs m tr Q X hc
  · exact bsslHkdfExpandSha384_ct xs m tr Q X hc

#assert_std3 k512RodataDef384_evalBytes_eq
#assert_std3 k512RodataDef384_at_eq_array64
#assert_std3 boringSha384Mod_ok
#assert_std3 boringSha384Mod_doitSafe
#assert_std3 boringSha384Mod_ct_ok

end LeanQbe.T.Examples.Crypto.Sha384
