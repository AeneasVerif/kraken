/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesGcm.Functional
public import LeanQbe.T.Examples.Crypto.AesBitsliced.Proofs
public import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Core Constant-Time Proofs, `ModuleOkG`, & Leakage Traces (`AesGcm.CtCoreProofs`)

Formally verifies dynamic DOIT constant-time noninterference over `ObsSem.ct` (`<= std3`,
completeness-verified, `0` ISA imports) for all `20` functions in `aesGcmMod`:
1. Generalized acyclic soundness `ModuleOkG` and shared `wp_and_ct_of` / region helpers.
2. Exact microarchitectural `LeakTrace` descriptors for all `11` new functions and complete
   `20`-function `aesGcmCtEnv : WpEnvG LeakTrace` preserving all secret/public memory regions.
3. `ObsSem.ct` soundness for all `9` reused `AesBitsliced` kernels and all `11` new functions.
4. SmoothCT `Func.IsCT`, 2-run trace noninterference `Func.ct_noninterference`, conjoined
   functional + constant-time `Func.wp_and_ct_conj`, and closed `aesGcmMod_ct_ok`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Crypto.AesGcm

open Std.ExtHashMap LeanQbe.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.CtKit (ModuleOkG moduleOkG_of_checkAcyclic wp_and_ct_of
  ctEnvEntry ct_call_inv)
open scoped LeanQbe.T.FC

/-! ## 1. `ObsSem.ct` Region & BitVec Helpers -/

private theorem dec_sub1_lt {n k : Nat} (hk1 : k + 1 < n) : n - 1 - (k + 1) < n - 1 - k := by
  rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm 1 (k + 1), Nat.add_comm 1 k]
  exact Nat.sub_succ_lt_self n (k + 1) hk1
private theorem sub_add2_add1 {m k : Nat} (h : k + 2 ≤ m) : m - (k + 2) + 1 = m - (k + 1) := by
  rw [show k + 2 = (k + 1) + 1 from rfl, Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
private theorem bv64_ne_zero_of_pos {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := fun h => by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
  exact Nat.ne_of_gt hpos h1
private theorem mid64_le_u64 {midN : Nat} (h : midN ≤ 32) : 64 * (midN + 2) ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.mul_le_mul_left 64 (Nat.add_le_add_right h 2)) (by decide)
private theorem mul16_succ_le_of_lt_div {k n : Nat} (h : k < n / 16) : 16 * k + 16 ≤ n :=
  Nat.mul_succ 16 k ▸ Nat.le_trans (Nat.mul_le_mul_left 16 h) (Nat.mul_div_le n 16)
private theorem mul16_lt_of_lt_ceil {k n : Nat} (h : k < (n + 15) / 16) : 16 * k < n := by
  have h1 : 16 * k + 1 + 15 ≤ n + 15 := by
    rw [Nat.add_assoc, ← Nat.mul_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left 16 h) (Nat.mul_div_le _ 16)
  exact Nat.le_of_add_le_add_right h1
private theorem lt_ceil_of_lt_sub {k n : Nat} (h : 16 < n - 16 * k) : k + 1 < (n + 15) / 16 := by
  have h1 : 16 * (k + 1) < n := Nat.mul_succ 16 k ▸ Nat.add_lt_of_lt_sub' h
  have h2 : (k + 2) * 16 ≤ n + 15 := by
    rw [Nat.mul_comm, Nat.mul_succ, show (16 : Nat) = 1 + 15 from rfl, ← Nat.add_assoc]
    exact Nat.add_le_add_right h1 15
  exact (Nat.le_div_iff_mul_le (by decide)).mpr h2
private theorem sub16_gt_of_lt_ceil {k n : Nat} (h : k + 1 < (n + 15) / 16) :
    16 < n - 16 * k :=
  Nat.lt_sub_of_add_lt (Nat.add_comm (16 * k) 16 ▸ Nat.mul_succ 16 k ▸ mul16_lt_of_lt_ceil h)
private theorem decide_sub_ne_zero (a b : Nat) : decide (a - b ≠ 0) = decide (b < a) :=
  decide_eq_decide.mpr ⟨fun h => Nat.lt_of_not_le fun hle => h (Nat.sub_eq_zero_of_le hle),
    fun h => Nat.ne_of_gt (Nat.sub_pos_of_lt h)⟩
private theorem decide_sub_min16_ne_zero (k n : Nat) :
    decide (n - 16 * k - min (n - 16 * k) 16 ≠ 0) = decide (k + 1 < (n + 15) / 16) :=
  decide_eq_decide.mpr
    ⟨fun h => lt_ceil_of_lt_sub (Nat.lt_of_not_le fun hle =>
       h (Nat.sub_eq_zero_of_le (Nat.le_min.mpr ⟨Nat.le_refl _, hle⟩))),
     fun h => by
       have hgt := sub16_gt_of_lt_ceil h
       rw [Nat.min_eq_right (Nat.le_of_lt hgt)]
       exact Nat.ne_of_gt (Nat.sub_pos_of_lt hgt)⟩

private theorem word8Array_to_region_sep {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : 8 * xs.length ≤ 2 ^ 64)
    (hm : (word8Array p xs ⋆ R) m) :
    (region p (8 * xs.length) ⋆ R) m := by
  rw [word8Array_eq p xs hfit] at hm
  exact eq_At_to_region_sep (bytesN_length 8 xs) hm

theorem eq_At_to_region4 {p0 p1 p2 p3 : BitVec 64} {n0 n1 n2 n3 : Nat}
    {b0 b1 b2 b3 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : b0.length = n0) (h1 : b1.length = n1) (h2 : b2.length = n2) (h3 : b3.length = n3)
    (hm : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ Eq (b3.At p3) ⋆ R) m) :
    (region p0 n0 ⋆ region p1 n1 ⋆ region p2 n2 ⋆ region p3 n3 ⋆ R) m := by
  have r0 := eq_At_to_region_sep h0 (fperm% hm :
    (Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ Eq (b3.At p3) ⋆ R)) m)
  have r1 := eq_At_to_region_sep h1 (fperm% r0 :
    (Eq (b1.At p1) ⋆ (region p0 n0 ⋆ Eq (b2.At p2) ⋆ Eq (b3.At p3) ⋆ R)) m)
  have r2 := eq_At_to_region_sep h2 (fperm% r1 :
    (Eq (b2.At p2) ⋆ (region p0 n0 ⋆ region p1 n1 ⋆ Eq (b3.At p3) ⋆ R)) m)
  have r3 := eq_At_to_region_sep h3 (fperm% r2 :
    (Eq (b3.At p3) ⋆ (region p0 n0 ⋆ region p1 n1 ⋆ region p2 n2 ⋆ R)) m)
  exact fperm% r3

theorem load2x64_reg {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : 16 ≤ n) (h64 : n ≤ 2 ^ 64) (hm : (region p n ⋆ R) m) :
    ∃ v0 v1 : BitVec 64, loadVal m i64 p = some v0 ∧ loadVal m i64 (p + 8) = some v1 := by
  obtain ⟨v0, h0⟩ := load_region_bits (b := 8) (by decide) (off := 0)
    (Nat.le_trans (by decide) hn) h64 hm
  obtain ⟨v1, h1⟩ := load_region_bits (b := 8) (by decide) (off := 8) hn h64 hm
  simp only [BitVec.add_zero] at h0
  exact ⟨v0, v1, h0, h1⟩

theorem store2x64_reg {p : BitVec 64} {n : Nat} (v0 v1 : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hn : 16 ≤ n) (h64 : n ≤ 2 ^ 64)
    (hm : (region p n ⋆ R) m) :
    storeOk m i64 p ∧ storeOk (storeMem m i64 p v0) i64 (p + 8) ∧
      (region p n ⋆ R) (storeMem (storeMem m i64 p v0) i64 (p + 8) v1) := by
  obtain ⟨s0, hm1⟩ := store_region_bits (b := 8) v0 (by decide) (off := 0)
    (Nat.le_trans (by decide) hn) h64 hm
  simp only [BitVec.add_zero] at s0 hm1
  obtain ⟨s1, hm2⟩ := store_region_bits (b := 8) v1 (by decide) (off := 8) hn h64 hm1
  exact ⟨s0, s1, hm2⟩

theorem bv64_ult_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    CmpOp.ult.evalBits (BitVec.ofNat 64 x) (BitVec.ofNat 64 k) = decide (x < k) := by
  rw [CmpOp.evalBits, Bool.eq_iff_iff, decide_eq_true_eq, BitVec.ult_iff_toNat_lt,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk]

theorem bv64_ugt_const_iff (a : BitVec 64) {k : Nat} (hk : k < 2 ^ 64) :
    CmpOp.ugt.evalBits a (BitVec.ofNat 64 k) = decide (k < a.toNat) := by
  rw [CmpOp.evalBits, Bool.eq_iff_iff, decide_eq_true_eq, BitVec.ult_iff_toNat_lt,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem bv64_ofNat_ugt_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    CmpOp.ugt.evalBits (BitVec.ofNat 64 x) (BitVec.ofNat 64 k) = decide (k < x) := by
  rw [bv64_ugt_const_iff _ hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem bv64_eq_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    CmpOp.eq.evalBits (BitVec.ofNat 64 x) (BitVec.ofNat 64 k) = decide (x = k) := by
  rw [CmpOp.evalBits, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hnat := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk] at hnat

theorem bv64_ne_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    CmpOp.ne.evalBits (BitVec.ofNat 64 x) (BitVec.ofNat 64 k) = decide (x ≠ k) := by
  rw [CmpOp.evalBits, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk]

private theorem bv64_decide_ne_eq_bne (x y : BitVec 64) :
    decide (x ≠ y) = (x != y) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne]

private theorem bv64_add_ofNat_nat' (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_add_assoc_ofNat (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, bv64_add_ofNat_nat']

theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hle ha
  apply BitVec.eq_of_toNat_eq
  have hle' : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]; exact hle
  rw [BitVec.toNat_sub_of_le hle', BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]

/-! ## 2. Exact Microarchitectural `LeakTrace` Descriptors & `aesGcmCtEnv` -/

/-- Exact CT leakage trace of `$gcm_ct_eq16(pa, pb)`: 4 fixed 64-bit loads, `0` branches. -/
@[expose] def gcmCtEq16Leak (pa pb : BitVec 64) : LeakTrace :=
  [.load i64 pa, .load i64 (pa + 8), .load i64 pb, .load i64 (pb + 8)]

/-- Exact CT leakage trace of `$gcm_memzero(buf, len)`. -/
@[expose] def gcmMemzeroLeak (buf : BitVec 64) (len : Nat) : LeakTrace :=
  [.branch (decide (len = 0))] ++
    if len = 0 then [] else doWhileLeak 0 len fun k => [.store i8 (buf + BitVec.ofNat 64 k)]

/-- Exact CT leakage trace of `$gcm_ct_mask_bytes(buf, len, keep)`: independent of `keep`! -/
@[expose] def gcmCtMaskBytesLeak (buf : BitVec 64) (len : Nat) : LeakTrace :=
  [.branch (decide (len = 0))] ++
    if len = 0 then []
    else doWhileLeak 0 len fun k =>
      [.load i8 (buf + BitVec.ofNat 64 k), .store i8 (buf + BitVec.ofNat 64 k)]

/-- Exact CT leakage trace of `$gcm_ghash_step(acc16, h16, blk16, tmp16)`. -/
@[expose] def gcmGhashStepLeak (acc16 h16 blk16 tmp16 : BitVec 64) : LeakTrace :=
  [.load i64 acc16, .load i64 (acc16 + 8), .load i64 blk16, .load i64 (blk16 + 8),
   .store i64 tmp16, .store i64 (tmp16 + 8), .call "ghash_blocks"] ++
    ghashBlocksLeak acc16 h16 tmp16 1

/-- Exact CT leakage trace of `$gcm_ghash_feed(acc16, h16, data, dataLen, tmp32)`. -/
@[expose] def gcmGhashFeedLeak (acc16 h16 data : BitVec 64) (len : Nat) (tmp32 : BitVec 64) :
    LeakTrace :=
  let nblk := len / 16
  let rem := len % 16
  [.branch (decide (nblk ≠ 0))] ++
  (if nblk = 0 then []
   else doWhileLeak 0 nblk fun k =>
     [.call "gcm_ghash_step"] ++
       gcmGhashStepLeak acc16 h16 (data + BitVec.ofNat 64 (16 * k)) tmp32) ++
  [.branch (decide (rem ≠ 0))] ++
  (if rem = 0 then []
   else [.store i64 tmp32, .store i64 (tmp32 + 8)] ++
     (doWhileLeak 0 rem fun k =>
       [.load i8 (data + BitVec.ofNat 64 (16 * nblk) + BitVec.ofNat 64 k),
        .store i8 (tmp32 + BitVec.ofNat 64 k)]) ++
     [.call "gcm_ghash_step"] ++ gcmGhashStepLeak acc16 h16 tmp32 (tmp32 + 16))

/-- Exact CT leakage trace of `$gcm_gctr_core(out, inp, len, rk_buf, j0_ws144, midN)`. -/
@[expose] def gcmGctrCoreLeak (out inp : BitVec 64) (len : Nat)
    (rk_buf j0_ws144 : BitVec 64) (midN : Nat) : LeakTrace :=
  let in64 := j0_ws144 + 16
  let out64 := j0_ws144 + 80
  let nChunks := (len + 15) / 16
  [.branch (decide (len = 0))] ++
  (if len = 0 then []
   else
     [.load i64 j0_ws144, .load i32 (j0_ws144 + 8), .load i32 (j0_ws144 + 12),
      .store i64 in64, .store i32 (in64 + 8), .store i64 (in64 + 16),
      .store i64 (in64 + 24), .store i64 (in64 + 32), .store i64 (in64 + 40),
      .store i64 (in64 + 48), .store i64 (in64 + 56)] ++
     doWhileLeak 0 nChunks fun k =>
       let off := 16 * k
       let chunk := min (len - off) 16
       [.store i32 (in64 + 12), .call "aes_encrypt_4blocks_rounds"] ++
         aesEncrypt4RoundsLeak out64 rk_buf in64 midN ++
         doWhileLeak 0 chunk fun i =>
           [.load i8 ((inp + BitVec.ofNat 64 off) + BitVec.ofNat 64 i),
            .load i8 (out64 + BitVec.ofNat 64 i),
            .store i8 ((out + BitVec.ofNat 64 off) + BitVec.ofNat 64 i)])

/-- Exact CT leakage trace of `$gcm_tag_core(tag_out16, ws80, aad, aadLen, ct, ctLen)`. -/
@[expose] def gcmTagCoreLeak (tag_out16 ws80 aad : BitVec 64) (aadLen : Nat)
    (ct : BitVec 64) (ctLen : Nat) : LeakTrace :=
  let s0_16 := ws80 + 16
  let acc16 := ws80 + 32
  let tmp32 := ws80 + 48
  [.store i64 acc16, .store i64 (acc16 + 8), .call "gcm_ghash_feed"] ++
    gcmGhashFeedLeak acc16 ws80 aad aadLen tmp32 ++
  [.call "gcm_ghash_feed"] ++ gcmGhashFeedLeak acc16 ws80 ct ctLen tmp32 ++
  [.store i64 tmp32, .store i64 (tmp32 + 8), .call "gcm_ghash_step"] ++
    gcmGhashStepLeak acc16 ws80 tmp32 (tmp32 + 16) ++
  [.load i64 acc16, .load i64 (acc16 + 8), .load i64 s0_16, .load i64 (s0_16 + 8),
   .store i64 tag_out16, .store i64 (tag_out16 + 8)]

/-- Exact CT leakage trace of `gcmInitWsK(iv12, rk_buf, j0_ws, tag_ws, midN)`. -/
@[expose] def gcmInitWsLeak (iv12 rk_buf j0_ws tag_ws : BitVec 64) (midN : Nat) : LeakTrace :=
  let in64 := j0_ws + 16
  let out64 := j0_ws + 80
  [.load i64 iv12, .load i32 (iv12 + 8),
   .store i64 in64, .store i64 (in64 + 8), .store i64 (in64 + 16),
   .store i32 (in64 + 24), .store i32 (in64 + 28), .store i64 (in64 + 32),
   .store i64 (in64 + 40), .store i64 (in64 + 48), .store i64 (in64 + 56),
   .call "aes_encrypt_4blocks_rounds"] ++ aesEncrypt4RoundsLeak out64 rk_buf in64 midN ++
  [.load i64 out64, .load i64 (out64 + 8), .load i64 (out64 + 16), .load i64 (out64 + 24),
   .store i64 tag_ws, .store i64 (tag_ws + 8), .store i64 (tag_ws + 16),
   .store i64 (tag_ws + 24), .store i64 j0_ws, .store i32 (j0_ws + 8), .store i32 (j0_ws + 12)]

/-- Exact CT leakage trace of `$aes128_gcm_seal` (`is256 = false`) / `$aes256_gcm_seal` (`true`). -/
@[expose] def aesGcmSealLeakAux (is256 : Bool)
    (out_ws key_iv aad : BitVec 64) (aadLen : Nat) (pt : BitVec 64) (ptLen : Nat) : LeakTrace :=
  if gcmMaxAadBytes < aadLen then [.branch true]
  else if gcmMaxPtBytes < ptLen then [.branch false, .branch true]
  else
    let tag_p := out_ws + BitVec.ofNat 64 ptLen
    let ws := tag_p + 16
    let iv12 := key_iv + (if is256 then 32#64 else 16#64)
    let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let midN := if is256 then 13 else 9
    let workBytes := if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes
    let j0_ws := ws + BitVec.ofNat 64 rkBytes
    let tag_ws := j0_ws + 144
    [.branch false, .branch false] ++
    (if is256 then [.call "aes256_expand_key"] ++ aes256ExpandKeyLeak ws key_iv
     else [.call "aes128_expand_key"] ++ aes128ExpandKeyLeak ws key_iv) ++
    gcmInitWsLeak iv12 ws j0_ws tag_ws midN ++
    [.call "gcm_gctr_core"] ++ gcmGctrCoreLeak out_ws pt ptLen ws j0_ws midN ++
    [.call "gcm_tag_core"] ++ gcmTagCoreLeak tag_p tag_ws aad aadLen out_ws ptLen ++
    [.call "gcm_memzero"] ++ gcmMemzeroLeak ws workBytes

/-- Public inputs to `aes128_gcm_seal` / `aes256_gcm_seal`: pointers + public lengths. -/
structure AesGcmSealPub where
  out_ws : BitVec 64
  key_iv : BitVec 64
  aad    : BitVec 64
  aadLen : Nat
  pt     : BitVec 64
  ptLen  : Nat

/-- Exact public leakage trace of `$aes128_gcm_seal` / `$aes256_gcm_seal`. -/
@[expose] def aesGcmSealLeak (is256 : Bool) (p : AesGcmSealPub) : LeakTrace :=
  aesGcmSealLeakAux is256 p.out_ws p.key_iv p.aad p.aadLen p.pt p.ptLen

/-- Exact CT leakage trace of `$aes128_gcm_open` (`is256 = false`) / `$aes256_gcm_open` (`true`):
completely independent of secret key, IV, AAD/CT bytes, and tag verification outcome! -/
@[expose] def aesGcmOpenLeakAux (is256 : Bool)
    (out_ws key_iv aad : BitVec 64) (aadLen : Nat) (ct_tag : BitVec 64) (ctTagLen : Nat) :
    LeakTrace :=
  if ctTagLen < 16 then [.branch true]
  else
    let ctLen := ctTagLen - 16
    if gcmMaxAadBytes < aadLen then [.branch false, .branch true]
    else if gcmMaxPtBytes < ctLen then [.branch false, .branch false, .branch true]
    else
      let tag_in := ct_tag + BitVec.ofNat 64 ctLen
      let ws := out_ws + BitVec.ofNat 64 ctLen
      let rk_buf := ws + 16
      let iv12 := key_iv + (if is256 then 32#64 else 16#64)
      let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
      let midN := if is256 then 13 else 9
      let openWorkBytes := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
      let j0_ws := rk_buf + BitVec.ofNat 64 rkBytes
      let tag_ws := j0_ws + 144
      [.branch false, .branch false, .branch false] ++
      (if is256 then [.call "aes256_expand_key"] ++ aes256ExpandKeyLeak rk_buf key_iv
       else [.call "aes128_expand_key"] ++ aes128ExpandKeyLeak rk_buf key_iv) ++
      gcmInitWsLeak iv12 rk_buf j0_ws tag_ws midN ++
      [.call "gcm_tag_core"] ++ gcmTagCoreLeak ws tag_ws aad aadLen ct_tag ctLen ++
      [.call "gcm_ct_eq16"] ++ gcmCtEq16Leak tag_in ws ++
      [.call "gcm_gctr_core"] ++ gcmGctrCoreLeak out_ws ct_tag ctLen rk_buf j0_ws midN ++
      [.call "gcm_ct_mask_bytes"] ++ gcmCtMaskBytesLeak out_ws ctLen ++
      [.call "gcm_memzero"] ++ gcmMemzeroLeak ws openWorkBytes

/-- Public inputs to `aes128_gcm_open` / `aes256_gcm_open`: pointers + public lengths. -/
structure AesGcmOpenPub where
  out_ws : BitVec 64
  key_iv : BitVec 64
  aad    : BitVec 64
  aadLen : Nat
  ct_tag : BitVec 64
  ctLen  : Nat

/-- Exact public leakage trace of `$aes128_gcm_open` / `$aes256_gcm_open`. -/
@[expose] def aesGcmOpenLeak (is256 : Bool) (p : AesGcmOpenPub) : LeakTrace :=
  aesGcmOpenLeakAux is256 p.out_ws p.key_iv p.aad p.aadLen p.ct_tag (p.ctLen + 16)

@[expose] def expandKeyCtSpec (rkBytes keyBytes : Nat) (leak : BitVec 64 → BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64] [] :=
  fun (rk_buf, key_ptr, ()) m tr Q _ =>
    ∃ R : Mem 64 → Prop,
      (region rk_buf rkBytes ⋆ region key_ptr keyBytes ⋆ R) m ∧
      ∀ m', (region rk_buf rkBytes ⋆ region key_ptr keyBytes ⋆ R) m' →
        Q () m' (tr ++ leak rk_buf key_ptr)

@[expose] def aesEncrypt4CtSpec (midConst : Nat) : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (out_ptr, rk_buf, pt_ptr, ()) m tr Q _ =>
    ∃ R : Mem 64 → Prop,
      (region out_ptr 64 ⋆ region rk_buf (64 * (midConst + 2)) ⋆ region pt_ptr 64 ⋆ R) m ∧
      ∀ m',
        (region out_ptr 64 ⋆ region rk_buf (64 * (midConst + 2)) ⋆ region pt_ptr 64 ⋆ R) m' →
        Q () m' (tr ++ [.call "aes_encrypt_4blocks_rounds"] ++
          aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr midConst)

@[expose] def aesGcmSealCtSpec (is256 : Bool) :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  let keyBytes := if is256 then 32 else 16
  let workBytes := if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes
  fun (out_ws, key_iv, aad, aad_len, pt, pt_len, ()) m tr Q _ =>
    ((gcmMaxAadBytes < aad_len.toNat ∨ gcmMaxPtBytes < pt_len.toNat) ∧ ∀ rc,
      Q (rc, ()) m (tr ++ aesGcmSealLeakAux is256 out_ws key_iv aad aad_len.toNat pt
        pt_len.toNat)) ∨
    ∃ (aadLen ptLen : Nat) (R : Mem 64 → Prop), aadLen ≤ gcmMaxAadBytes ∧ ptLen ≤ gcmMaxPtBytes ∧
      aad_len = BitVec.ofNat 64 aadLen ∧ pt_len = BitVec.ofNat 64 ptLen ∧
      (region out_ws (ptLen + 16 + workBytes) ⋆ region key_iv (keyBytes + 12) ⋆
        region aad aadLen ⋆ region pt ptLen ⋆ R) m ∧
      ∀ (rc : BitVec 64) m', (region out_ws (ptLen + 16 + workBytes) ⋆
        region key_iv (keyBytes + 12) ⋆ region aad aadLen ⋆ region pt ptLen ⋆ R) m' →
        Q (rc, ()) m' (tr ++ aesGcmSealLeakAux is256 out_ws key_iv aad aadLen pt ptLen)

@[expose] def aesGcmOpenCtSpec (is256 : Bool) :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  let keyBytes := if is256 then 32 else 16
  let openWorkBytes := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  fun (out_ws, key_iv, aad, aad_len, ct_tag, ct_tag_len, ()) m tr Q _ =>
    ((ct_tag_len.toNat < 16 ∨ gcmMaxAadBytes < aad_len.toNat ∨
        gcmMaxPtBytes < ct_tag_len.toNat - 16) ∧ ∀ rc,
      Q (rc, ()) m (tr ++ aesGcmOpenLeakAux is256 out_ws key_iv aad aad_len.toNat ct_tag
        ct_tag_len.toNat)) ∨
    ∃ (aadLen ctLen : Nat) (R : Mem 64 → Prop), aadLen ≤ gcmMaxAadBytes ∧ ctLen ≤ gcmMaxPtBytes ∧
      aad_len = BitVec.ofNat 64 aadLen ∧ ct_tag_len = BitVec.ofNat 64 (ctLen + 16) ∧
      (region out_ws (ctLen + openWorkBytes) ⋆ region key_iv (keyBytes + 12) ⋆
        region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m ∧
      ∀ (rc : BitVec 64) m', (region out_ws (ctLen + openWorkBytes) ⋆
        region key_iv (keyBytes + 12) ⋆ region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m' →
        Q (rc, ()) m' (tr ++ aesGcmOpenLeakAux is256 out_ws key_iv aad aadLen ct_tag (ctLen + 16))

/-- Complete, exact compositional CT environment `aesGcmCtEnv` covering all `20/20` functions in
`aesGcmMod` with real microarchitectural leakage traces (`0` stubs). -/
@[expose] def aesGcmCtEnv : WpEnvG LeakTrace where
  call
    | "aes_sbox_bs", as, rs => ctEnvEntry [i64] []
        (fun (q_ptr, ()) m tr Q _ => ∃ (q : BsWords) (R : Mem 64 → Prop),
          (word8Array q_ptr q.toList ⋆ R) m ∧
          ∀ m', Q () m' (tr ++ load8Leak q_ptr ++ store8Leak q_ptr)) as rs
    | "aes_sub_word_ct", as, rs => ctEnvEntry [i64] [i64]
        (fun (_w, ()) m tr Q _ => ∀ r : BitVec 64, Q (r, ()) m tr) as rs
    | "aes_store_rk_bs", as, rs => ctEnvEntry [i64, i64, i64] []
        (fun (rk_dst, _w01, _w23, ()) m tr Q _ => ∃ R : Mem 64 → Prop, (region rk_dst 64 ⋆ R) m ∧
          ∀ m', (region rk_dst 64 ⋆ R) m' → Q () m' (tr ++ store8Leak rk_dst)) as rs
    | "aes128_expand_key", as, rs =>
        ctEnvEntry [i64, i64] [] (expandKeyCtSpec 704 16 aes128ExpandKeyLeak) as rs
    | "aes256_expand_key", as, rs =>
        ctEnvEntry [i64, i64] [] (expandKeyCtSpec 960 32 aes256ExpandKeyLeak) as rs
    | "aes_encrypt_4blocks_rounds", as, rs => ctEnvEntry [i64, i64, i64, i64] []
        (fun (out_ptr, rk_buf, pt_ptr, mid_rounds, ()) m tr Q _ =>
          ∃ (midN : Nat) (R : Mem 64 → Prop),
            1 ≤ midN ∧ midN ≤ 32 ∧ mid_rounds = BitVec.ofNat 64 midN ∧
            (region out_ptr 64 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region pt_ptr 64 ⋆ R) m ∧
            ∀ m', (region out_ptr 64 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region pt_ptr 64 ⋆ R) m' →
              Q () m' (tr ++ aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr midN)) as rs
    | "aes128_encrypt_4blocks", as, rs =>
        ctEnvEntry [i64, i64, i64] [] (aesEncrypt4CtSpec 9) as rs
    | "aes256_encrypt_4blocks", as, rs =>
        ctEnvEntry [i64, i64, i64] [] (aesEncrypt4CtSpec 13) as rs
    | "ghash_blocks", as, rs => ctEnvEntry [i64, i64, i64, i64] []
        (fun (out16, h16, data_ptr, n_blocks, ()) m tr Q _ =>
          ∃ (nBlk : Nat) (R : Mem 64 → Prop),
            nBlk ≤ maxNativeArenaBytes ∧ n_blocks = BitVec.ofNat 64 nBlk ∧
            (region out16 16 ⋆ region h16 16 ⋆ region data_ptr (16 * nBlk) ⋆ R) m ∧
            ∀ m', (region out16 16 ⋆ region h16 16 ⋆ region data_ptr (16 * nBlk) ⋆ R) m' →
              Q () m' (tr ++ ghashBlocksLeak out16 h16 data_ptr nBlk)) as rs
    | "gcm_ct_eq16", as, rs => ctEnvEntry [i64, i64] [i64]
        (fun (pa, pb, ()) m tr Q _ => ∃ R : Mem 64 → Prop, (region pa 16 ⋆ region pb 16 ⋆ R) m ∧
          ∀ (rc : BitVec 64) m', (region pa 16 ⋆ region pb 16 ⋆ R) m' →
            Q (rc, ()) m' (tr ++ gcmCtEq16Leak pa pb)) as rs
    | "gcm_memzero", as, rs => ctEnvEntry [i64, i64] []
        (fun (buf, len, ()) m tr Q _ => ∃ (n : Nat) (R : Mem 64 → Prop),
          n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧ (region buf n ⋆ R) m ∧
          ∀ m', (region buf n ⋆ R) m' → Q () m' (tr ++ gcmMemzeroLeak buf n)) as rs
    | "gcm_ct_mask_bytes", as, rs => ctEnvEntry [i64, i64, .bool] []
        (fun (buf, len, _, ()) m tr Q _ => ∃ (n : Nat) (R : Mem 64 → Prop),
          n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧ (region buf n ⋆ R) m ∧
          ∀ m', (region buf n ⋆ R) m' → Q () m' (tr ++ gcmCtMaskBytesLeak buf n)) as rs
    | "gcm_ghash_step", as, rs => ctEnvEntry [i64, i64, i64, i64] []
        (fun (acc16, h16, blk16, tmp16, ()) m tr Q _ => ∃ R : Mem 64 → Prop,
          (region acc16 16 ⋆ region h16 16 ⋆ region blk16 16 ⋆ region tmp16 16 ⋆ R) m ∧
          ∀ m', (region acc16 16 ⋆ region h16 16 ⋆ region blk16 16 ⋆ region tmp16 16 ⋆ R) m' →
            Q () m' (tr ++ gcmGhashStepLeak acc16 h16 blk16 tmp16)) as rs
    | "gcm_ghash_feed", as, rs => ctEnvEntry [i64, i64, i64, i64, i64] []
        (fun (acc16, h16, data, data_len, tmp32, ()) m tr Q _ => ∃ (n : Nat) (R : Mem 64 → Prop),
          n < 2 ^ 64 ∧ data_len = BitVec.ofNat 64 n ∧
          (region acc16 16 ⋆ region h16 16 ⋆ region data n ⋆ region tmp32 32 ⋆ R) m ∧
          ∀ m', (region acc16 16 ⋆ region h16 16 ⋆ region data n ⋆ region tmp32 32 ⋆ R) m' →
            Q () m' (tr ++ gcmGhashFeedLeak acc16 h16 data n tmp32)) as rs
    | "gcm_gctr_core", as, rs => ctEnvEntry [i64, i64, i64, i64, i64, i64] []
        (fun (out, inp, len, rk_buf, j0_ws144, mid_rounds, ()) m tr Q _ =>
          ∃ (n midN : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ 1 ≤ midN ∧ midN ≤ 32 ∧
            len = BitVec.ofNat 64 n ∧ mid_rounds = BitVec.ofNat 64 midN ∧
            (region out n ⋆ region inp n ⋆ region rk_buf (64 * (midN + 2)) ⋆
              region j0_ws144 144 ⋆ R) m ∧
            ∀ m', (region out n ⋆ region inp n ⋆ region rk_buf (64 * (midN + 2)) ⋆
              region j0_ws144 144 ⋆ R) m' →
              Q () m' (tr ++ gcmGctrCoreLeak out inp n rk_buf j0_ws144 midN)) as rs
    | "gcm_tag_core", as, rs => ctEnvEntry [i64, i64, i64, i64, i64, i64] []
        (fun (tag_out16, ws80, aad, aad_len, ct, ct_len, ()) m tr Q _ =>
          ∃ (aadLen ctLen : Nat) (R : Mem 64 → Prop), aadLen ≤ gcmMaxAadBytes ∧
            ctLen ≤ gcmMaxPtBytes ∧ aad_len = BitVec.ofNat 64 aadLen ∧
            ct_len = BitVec.ofNat 64 ctLen ∧
            (region tag_out16 16 ⋆ region ws80 80 ⋆ region aad aadLen ⋆ region ct ctLen ⋆ R) m ∧
            ∀ m',
              (region tag_out16 16 ⋆ region ws80 80 ⋆ region aad aadLen ⋆ region ct ctLen ⋆ R) m' →
              Q () m' (tr ++ gcmTagCoreLeak tag_out16 ws80 aad aadLen ct ctLen)) as rs
    | "aes128_gcm_seal", as, rs =>
        ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] (aesGcmSealCtSpec false) as rs
    | "aes128_gcm_open", as, rs =>
        ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] (aesGcmOpenCtSpec false) as rs
    | "aes256_gcm_seal", as, rs =>
        ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] (aesGcmSealCtSpec true) as rs
    | "aes256_gcm_open", as, rs =>
        ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] (aesGcmOpenCtSpec true) as rs
    | _, _, _ => fun _ _ _ _ _ => False

/-! ## 3. CT Soundness Under `aesGcmCtEnv` for All `9` Reused `AesBitsliced` Kernels -/

private theorem spread32K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x : BitVec 64) {k} (hk : ∀ r, wpGen ObsSem.ct Γ Q X (k r) m tr) :
    wpGen ObsSem.ct Γ Q X (spread32K x k) m tr := by
  dsimp only [spread32K]
  repeat refine ⟨rfl, ?_⟩
  exact hk _

private theorem compact32K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x : BitVec 64) {k} (hk : ∀ r, wpGen ObsSem.ct Γ Q X (k r) m tr) :
    wpGen ObsSem.ct Γ Q X (compact32K x k) m tr := by
  dsimp only [compact32K]
  repeat refine ⟨rfl, ?_⟩
  exact hk _

private theorem interleaveInK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (lo hi : BitVec 64) {k} (hk : ∀ ev od, wpGen ObsSem.ct Γ Q X (k ev od) m tr) :
    wpGen ObsSem.ct Γ Q X (interleaveInK lo hi k) m tr := by
  dsimp only [interleaveInK]
  exact spread32K_ct lo fun _ => ⟨rfl, spread32K_ct _ fun _ =>
    spread32K_ct hi fun _ => ⟨rfl, spread32K_ct _ fun _ => ⟨rfl, rfl, rfl, rfl, hk _ _⟩⟩⟩

private theorem interleaveOutK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (ev od : BitVec 64) {k} (hk : ∀ lo hi, wpGen ObsSem.ct Γ Q X (k lo hi) m tr) :
    wpGen ObsSem.ct Γ Q X (interleaveOutK ev od k) m tr := by
  dsimp only [interleaveOutK]
  exact compact32K_ct ev fun _ => ⟨rfl, compact32K_ct _ fun _ =>
    compact32K_ct od fun _ => ⟨rfl, compact32K_ct _ fun _ => ⟨rfl, rfl, rfl, rfl, hk _ _⟩⟩⟩

private theorem orthoPairK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (d mask a b : BitVec 64) {k}
    (hk : ∀ x y, wpGen ObsSem.ct Γ Q X (k x y) m tr) :
    wpGen ObsSem.ct Γ Q X (orthoPairK d mask a b k) m tr := by
  dsimp only [orthoPairK]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hk _ _⟩

private theorem ortho8K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64) {k}
    (hk : ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      wpGen ObsSem.ct Γ Q X (k a0 a1 a2 a3 a4 a5 a6 a7) m tr) :
    wpGen ObsSem.ct Γ Q X (ortho8K q0 q1 q2 q3 q4 q5 q6 q7 k) m tr := by
  dsimp only [ortho8K]
  repeat refine orthoPairK_ct _ _ _ _ fun _ _ => ?_
  exact hk _ _ _ _ _ _ _ _

private theorem evalBpGatesK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (reg : RegTree (BitVec 64)) (gs : List BpGate)
    (k : RegTree (BitVec 64) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r, wpGen ObsSem.ct Γ Q X (k r) m tr) :
    wpGen ObsSem.ct Γ Q X (evalBpGatesK reg gs k) m tr := by
  induction gs generalizing reg with
  | nil => exact hk _
  | cons g gs ih => cases g <;> exact ⟨rfl, ih _⟩

private theorem bpSboxK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64) {k}
    (hk : ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      wpGen ObsSem.ct Γ Q X (k a0 a1 a2 a3 a4 a5 a6 a7) m tr) :
    wpGen ObsSem.ct Γ Q X (bpSboxK q0 q1 q2 q3 q4 q5 q6 q7 k) m tr := by
  dsimp only [bpSboxK, bpSboxKOf]; exact evalBpGatesK_ct _ bpSboxGates _ fun _ => hk _ _ _ _ _ _ _ _

private theorem shiftRowsWordK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x : BitVec 64) {k} (hk : ∀ r, wpGen ObsSem.ct Γ Q X (k r) m tr) :
    wpGen ObsSem.ct Γ Q X (shiftRowsWordK x k) m tr := by
  dsimp only [shiftRowsWordK]
  repeat refine ⟨rfl, ?_⟩
  exact hk _

private theorem shiftRowsK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64) {k}
    (hk : ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      wpGen ObsSem.ct Γ Q X (k a0 a1 a2 a3 a4 a5 a6 a7) m tr) :
    wpGen ObsSem.ct Γ Q X (shiftRowsK q0 q1 q2 q3 q4 q5 q6 q7 k) m tr := by
  dsimp only [shiftRowsK]
  repeat refine shiftRowsWordK_ct _ fun _ => ?_
  exact hk _ _ _ _ _ _ _ _

private theorem wpGen_let_xor64_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b : BitVec 64) (k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.xor i64) (.var a, .var b, ())) k) m tr :=
  ⟨rfl, hk _⟩

private theorem wpGen_let_rotr64_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a s : BitVec 64) (k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.rotr i64) (.var a, .imm s, ())) k) m tr :=
  ⟨rfl, hk _⟩

private theorem mixColumnsK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64) {k}
    (hk : ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      wpGen ObsSem.ct Γ Q X (k a0 a1 a2 a3 a4 a5 a6 a7) m tr) :
    wpGen ObsSem.ct Γ Q X (mixColumnsK q0 q1 q2 q3 q4 q5 q6 q7 k) m tr := by
  dsimp only [mixColumnsK]
  repeat (first
    | refine wpGen_let_rotr64_ct _ _ _ fun _ => ?_
    | refine wpGen_let_xor64_ct _ _ _ fun _ => ?_)
  exact hk _ _ _ _ _ _ _ _

private theorem load8K_region_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (p : BitVec 64) {R : Mem 64 → Prop} (hm : (region p 64 ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v0 v1 v2 v3 v4 v5 v6 v7,
      wpGen ObsSem.ct Γ Q X (k v0 v1 v2 v3 v4 v5 v6 v7) m (tr ++ load8Leak p)) :
    wpGen ObsSem.ct Γ Q X (load8K p k) m tr := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, h0, h1, h2, h3, h4, h5, h6, h7⟩ :=
    load8_region_bits (b := 8) (by decide) (by decide) p hm
  dsimp only [load8K]
  simp only [wpGen_ct_load, wpGen_ct_let, Op.wp, vals, Arg.val, isDoitSafe_add, Ty.hasFloat,
    Bool.not_false, OpCode.wp_add, lift2, BitVec.ofNat_eq_ofNat, true_and]
  refine ⟨v0, h0, v1, h1, v2, h2, v3, h3, v4, h4, v5, h5, v6, h6, v7, h7, ?_⟩
  simpa [load8Leak, List.append_assoc] using hk v0 v1 v2 v3 v4 v5 v6 v7

private theorem store8K_region_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (p v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) {R : Mem 64 → Prop}
    (hm : (region p 64 ⋆ R) m) (k : Expr Val (ContG LeakTrace) rs)
    (hk : ∀ m', (region p 64 ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ store8Leak p)) :
    wpGen ObsSem.ct Γ Q X (store8K p v0 v1 v2 v3 v4 v5 v6 v7 k) m tr := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hm'⟩ :=
    store8_region_bits (b := 8) (by decide) (by decide) p v0 v1 v2 v3 v4 v5 v6 v7 hm
  dsimp only [store8K]
  simp only [wpGen_ct_store, wpGen_ct_let, Op.wp, vals, Arg.val, isDoitSafe_add, Ty.hasFloat,
    Bool.not_false, OpCode.wp_add, lift2, BitVec.ofNat_eq_ofNat, true_and]
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, ?_⟩
  simpa [store8Leak, List.append_assoc] using hk _ hm'

private theorem xorRkMemK_region_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (q0 q1 q2 q3 q4 q5 q6 q7 rk_p : BitVec 64) {R : Mem 64 → Prop}
    (hm : (region rk_p 64 ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      wpGen ObsSem.ct Γ Q X (k a0 a1 a2 a3 a4 a5 a6 a7) m (tr ++ load8Leak rk_p)) :
    wpGen ObsSem.ct Γ Q X (xorRkMemK q0 q1 q2 q3 q4 q5 q6 q7 rk_p k) m tr := by
  dsimp only [xorRkMemK]
  refine load8K_region_ct rk_p hm _ fun _ _ _ _ _ _ _ _ => ?_
  repeat refine wpGen_let_xor64_ct _ _ _ fun _ => ?_
  exact hk _ _ _ _ _ _ _ _

/-- 1. CT soundness of `$aes_sbox_bs`. -/
theorem aesSboxBs_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, aesGcmCtEnv.call "aes_sbox_bs" [i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ aesSboxBsFn.body args m tr Q X := by
  rintro ⟨q_ptr, ⟨⟩⟩ m tr Q X ⟨q, R, hm, hQ⟩
  have hmR : (region q_ptr 64 ⋆ R) m := by
    have h := word8Array_to_region_sep (by rw [BsWords.toList_length]; decide) hm
    rwa [BsWords.toList_length] at h
  dsimp only [Func.wpGen, aesSboxBsFn]
  refine load8K_region_ct q_ptr hmR _ fun q0 q1 q2 q3 q4 q5 q6 q7 => ?_
  refine bpSboxK_ct q0 q1 q2 q3 q4 q5 q6 q7 fun s0 s1 s2 s3 s4 s5 s6 s7 => ?_
  refine store8K_region_ct q_ptr s0 s1 s2 s3 s4 s5 s6 s7 hmR _ fun m' _ => ?_
  dsimp only [wpGen]; simpa only [List.append_assoc] using hQ m'

/-- 2. CT soundness of `$aes_sub_word_ct`. -/
theorem aesSubWordCt_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, aesGcmCtEnv.call "aes_sub_word_ct" [i64] [i64] args m tr Q X →
      Func.wpGen ObsSem.ct Γ aesSubWordCtFn.body args m tr Q X := by
  rintro ⟨w, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, aesSubWordCtFn]
  refine ⟨rfl, rfl, ?_⟩
  refine interleaveInK_ct _ _ fun _ _ => ortho8K_ct _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ _ _ => ?_
  refine bpSboxK_ct _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ _ _ => ?_
  refine ortho8K_ct _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ _ _ => ?_
  refine interleaveOutK_ct _ _ fun _ _ => ?_
  exact ⟨rfl, hQ _⟩

/-- 3. CT soundness of `$aes_store_rk_bs`. -/
theorem aesStoreRkBs_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, aesGcmCtEnv.call "aes_store_rk_bs" [i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ aesStoreRkBsFn.body args m tr Q X := by
  rintro ⟨rk_dst, w01, w23, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, aesStoreRkBsFn]
  refine interleaveInK_ct w01 w23 fun ev od => ?_
  refine ortho8K_ct ev ev ev ev od od od od fun q0 q1 q2 q3 q4 q5 q6 q7 => ?_
  refine store8K_region_ct rk_dst q0 q1 q2 q3 q4 q5 q6 q7 hm _ fun m' hm' => ?_
  exact hQ m' hm'

private theorem callStoreRk_region_ct {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (rk_buf : BitVec 64) (off total : Nat) (w01 w23 : BitVec 64) {R : Mem 64 → Prop}
    (hoff : off + 64 ≤ total) (htot : total ≤ 2 ^ 64)
    (hm : (region rk_buf total ⋆ R) m) (k : Unit → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ m', (region rk_buf total ⋆ R) m' →
      wpGen ObsSem.ct aesGcmCtEnv Q X (k ()) m'
        (tr ++ [.call "aes_store_rk_bs"] ++ store8Leak (rk_buf + BitVec.ofNat 64 off))) :
    wpGen ObsSem.ct aesGcmCtEnv Q X
      (.call "aes_store_rk_bs" (as := [i64, i64, i64]) (bs := [])
        (.var (rk_buf + BitVec.ofNat 64 off), .var w01, .var w23, ()) k) m tr := by
  have hsp := region_slice rk_buf hoff htot
  have hmS : (region (rk_buf + BitVec.ofNat 64 off) 64 ⋆
      (region rk_buf off ⋆ region (rk_buf + BitVec.ofNat 64 (off + 64)) (total - off - 64) ⋆
        R)) m := by rw [hsp] at hm; exact fperm% hm
  refine wpGen_ct_call_has (fun _ m' tr' => (region rk_buf total ⋆ R) m' ∧
      tr' = (tr ++ [.call "aes_store_rk_bs"]) ++ store8Leak (rk_buf + BitVec.ofNat 64 off))
    (by dsimp only [vals, Arg.val]
        exact ⟨_, hmS, fun m' hm' => ⟨by rw [hsp]; exact fperm% hm', rfl⟩⟩)
    fun () m' _ ⟨hm', htr'⟩ => by simpa [htr', List.append_assoc] using hk m' hm'

private theorem callStoreRk0_region_ct {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (rk_buf : BitVec 64) (total : Nat) (w01 w23 : BitVec 64) {R : Mem 64 → Prop}
    (hoff : 64 ≤ total) (htot : total ≤ 2 ^ 64)
    (hm : (region rk_buf total ⋆ R) m) (k : Unit → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ m', (region rk_buf total ⋆ R) m' →
      wpGen ObsSem.ct aesGcmCtEnv Q X (k ()) m'
        (tr ++ [.call "aes_store_rk_bs"] ++ store8Leak rk_buf)) :
    wpGen ObsSem.ct aesGcmCtEnv Q X
      (.call "aes_store_rk_bs" (as := [i64, i64, i64]) (bs := [])
        (.var rk_buf, .var w01, .var w23, ()) k) m tr := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    callStoreRk_region_ct rk_buf 0 total w01 w23 hoff htot hm k (by simpa using hk)

private theorem keyStepA_region_ct {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (rk_buf : BitVec 64) (idx total : Nat) (rcon w0 w1 w2 w3 w7 : BitVec 64)
    {R : Mem 64 → Prop} (hfit : 64 * idx + 64 ≤ total) (htot : total ≤ 2 ^ 64)
    (hm : (region rk_buf total ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ u0 u1 u2 u3 m', (region rk_buf total ⋆ R) m' →
      wpGen ObsSem.ct aesGcmCtEnv Q X (k u0 u1 u2 u3) m'
        (tr ++ [.call "aes_sub_word_ct", .call "aes_store_rk_bs"] ++
          store8Leak (rk_buf + BitVec.ofNat 64 (64 * idx)))) :
    wpGen ObsSem.ct aesGcmCtEnv Q X
      (aes256KeyStepAStoreK rk_buf (BitVec.ofNat 64 (64 * idx)) rcon w0 w1 w2 w3 w7 k) m tr := by
  dsimp only [aes256KeyStepAStoreK, callStoreRk4K]
  refine ⟨rfl, rfl, rfl, rfl, rfl,
    wpGen_ct_call_has (fun _ m1 tr1 => m1 = m ∧ tr1 = tr ++ [.call "aes_sub_word_ct"])
      (fun _ => ⟨rfl, rfl⟩) fun ⟨_, ⟨⟩⟩ _ _ ⟨hm1, htr1⟩ => ?_⟩
  rw [hm1, htr1]
  repeat refine ⟨rfl, ?_⟩
  refine callStoreRk_region_ct rk_buf (64 * idx) total _ _ hfit htot hm _ fun m' hm' => ?_
  simpa only [List.append_assoc, List.singleton_append] using hk _ _ _ _ m' hm'

private theorem keyStepB_region_ct {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (rk_buf : BitVec 64) (idx total : Nat) (w4 w5 w6 w7 u3 : BitVec 64)
    {R : Mem 64 → Prop} (hfit : 64 * idx + 64 ≤ total) (htot : total ≤ 2 ^ 64)
    (hm : (region rk_buf total ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ u4 u5 u6 u7 m', (region rk_buf total ⋆ R) m' →
      wpGen ObsSem.ct aesGcmCtEnv Q X (k u4 u5 u6 u7) m'
        (tr ++ [.call "aes_sub_word_ct", .call "aes_store_rk_bs"] ++
          store8Leak (rk_buf + BitVec.ofNat 64 (64 * idx)))) :
    wpGen ObsSem.ct aesGcmCtEnv Q X
      (aes256KeyStepBStoreK rk_buf (BitVec.ofNat 64 (64 * idx)) w4 w5 w6 w7 u3 k) m tr := by
  dsimp only [aes256KeyStepBStoreK, callStoreRk4K]
  refine wpGen_ct_call_has (fun _ m1 tr1 => m1 = m ∧ tr1 = tr ++ [.call "aes_sub_word_ct"])
    (fun _ => ⟨rfl, rfl⟩) fun ⟨_, ⟨⟩⟩ _ _ ⟨hm1, htr1⟩ => ?_
  rw [hm1, htr1]
  repeat refine ⟨rfl, ?_⟩
  refine callStoreRk_region_ct rk_buf (64 * idx) total _ _ hfit htot hm _ fun m' hm' => ?_
  simpa only [List.append_assoc, List.singleton_append] using hk _ _ _ _ m' hm'

private theorem aes128KeyStepStoreK_eq {rs : List Ty} (rk_buf off rcon w0 w1 w2 w3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs) :
    aes128KeyStepStoreK (V := Val) (L := ContG LeakTrace) rk_buf off rcon w0 w1 w2 w3 k =
      aes256KeyStepAStoreK (V := Val) (L := ContG LeakTrace) rk_buf off rcon w0 w1 w2 w3 w3 k :=
  rfl

local macro "ct_gcm_kstepA" rkb:ident tot:num idx:num hm:ident : tactic =>
  `(tactic| (
      try rw [aes128KeyStepStoreK_eq]
      refine keyStepA_region_ct $rkb $idx $tot _ _ _ _ _ _ (by decide) (by decide) $hm _
        fun _ _ _ _ _ $hm => ?_))

local macro "ct_gcm_kstepB" rkb:ident tot:num idx:num hm:ident : tactic =>
  `(tactic|
      refine keyStepB_region_ct $rkb $idx $tot _ _ _ _ _ (by decide) (by decide) $hm _
        fun _ _ _ _ _ $hm => ?_)

/-- 4. CT soundness of `$aes128_expand_key` under `aesGcmCtEnv`. -/
theorem aes128ExpandKey_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "aes128_expand_key" [i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmCtEnv aes128ExpandKeyFn.body args m tr Q X := by
  rintro ⟨rk_buf, key_ptr, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  obtain ⟨k0, k1, hk0, hk1⟩ := load2x64_reg (by decide) (by decide)
    (fperm% hm : (region key_ptr 16 ⋆ (region rk_buf 704 ⋆ R)) m)
  dsimp only [Func.wpGen, aes128ExpandKeyFn]; t_ct_unfold
  refine ⟨k0, hk0, k1, hk1, ?_⟩
  refine callStoreRk0_region_ct (rs := []) (Q := Q) (X := X)
    (tr := (tr ++ [.load i64 key_ptr]) ++ [.load i64 (key_ptr + 8)])
    rk_buf 704 k0 k1 (by decide) (by decide)
    (fperm% hm : (region rk_buf 704 ⋆ (region key_ptr 16 ⋆ R)) m) _ fun _ hm => ?_
  ct_gcm_kstepA rk_buf 704 1 hm; ct_gcm_kstepA rk_buf 704 2 hm
  ct_gcm_kstepA rk_buf 704 3 hm; ct_gcm_kstepA rk_buf 704 4 hm
  ct_gcm_kstepA rk_buf 704 5 hm; ct_gcm_kstepA rk_buf 704 6 hm
  ct_gcm_kstepA rk_buf 704 7 hm; ct_gcm_kstepA rk_buf 704 8 hm
  ct_gcm_kstepA rk_buf 704 9 hm; ct_gcm_kstepA rk_buf 704 10 hm
  t_ct_unfold
  simpa [aes128ExpandKeyLeak, aes128KeyStepsLeak, List.append_assoc] using
    hQ _ (fperm% hm)

/-- 5. CT soundness of `$aes256_expand_key` under `aesGcmCtEnv`. -/
theorem aes256ExpandKey_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "aes256_expand_key" [i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmCtEnv aes256ExpandKeyFn.body args m tr Q X := by
  rintro ⟨rk_buf, key_ptr, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  have hmKey : (region key_ptr 32 ⋆ (region rk_buf 960 ⋆ R)) m := fperm% hm
  obtain ⟨k0, k1, hk0, hk1⟩ := load2x64_reg (by decide) (by decide) hmKey
  obtain ⟨k2, hk2⟩ := load_region_bits (b := 8) (by decide) (off := 16)
    (by decide) (by decide) hmKey
  obtain ⟨k3, hk3⟩ := load_region_bits (b := 8) (by decide) (off := 24)
    (by decide) (by decide) hmKey
  dsimp only [Func.wpGen, aes256ExpandKeyFn]; t_ct_unfold
  refine ⟨k0, hk0, k1, hk1, k2, hk2, k3, hk3, ?_⟩
  refine callStoreRk0_region_ct (rs := []) (Q := Q) (X := X)
    (tr := (((tr ++ [.load i64 key_ptr]) ++ [.load i64 (key_ptr + 8)]) ++
      [.load i64 (key_ptr + 16)]) ++ [.load i64 (key_ptr + 24)])
    rk_buf 960 k0 k1 (by decide) (by decide)
    (fperm% hm : (region rk_buf 960 ⋆ (region key_ptr 32 ⋆ R)) m) _ fun _ hm => ?_
  t_ct_unfold
  refine callStoreRk_region_ct (rs := []) (Q := Q) (X := X)
    rk_buf 64 960 k2 k3 (by decide) (by decide) hm _ fun _ hm => ?_
  ct_gcm_kstepA rk_buf 960 2 hm; ct_gcm_kstepB rk_buf 960 3 hm
  ct_gcm_kstepA rk_buf 960 4 hm; ct_gcm_kstepB rk_buf 960 5 hm
  ct_gcm_kstepA rk_buf 960 6 hm; ct_gcm_kstepB rk_buf 960 7 hm
  ct_gcm_kstepA rk_buf 960 8 hm; ct_gcm_kstepB rk_buf 960 9 hm
  ct_gcm_kstepA rk_buf 960 10 hm; ct_gcm_kstepB rk_buf 960 11 hm
  ct_gcm_kstepA rk_buf 960 12 hm; ct_gcm_kstepB rk_buf 960 13 hm
  ct_gcm_kstepA rk_buf 960 14 hm
  t_ct_unfold
  simpa [aes256ExpandKeyLeak, aes128KeyStepsLeak, List.append_assoc] using
    hQ _ (fperm% hm)

private theorem ct_countdown_branch {Ptrue Pfalse : Prop} {n : Nat}
    (hn1 : 1 ≤ n) (hnLt : n < 2 ^ 64)
    (hCont : ∀ k, n = k + 2 → (BitVec.ofNat 64 n - 1 != 0) = true →
      BitVec.ofNat 64 n - 1 = BitVec.ofNat 64 (k + 1) → Ptrue)
    (hDone : n = 1 → (BitVec.ofNat 64 n - 1 != 0) = false → Pfalse) :
    ((BitVec.ofNat 64 n - 1 != 0) = true → Ptrue) ∧
    ((BitVec.ofNat 64 n - 1 != 0) = false → Pfalse) := by
  have hsub : BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 (n - 1) :=
    bv64_sub_ofNat hn1 hnLt
  have hnz : ∀ k, k + 1 < 2 ^ 64 → BitVec.ofNat 64 (k + 1) ≠ 0 := fun k hk hz => by
    have := congrArg BitVec.toNat hz; simp [Nat.mod_eq_of_lt hk] at this
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · rcases n with _ | _ | k
    · cases hn1
    · exact absurd rfl (bne_iff_ne.mp hne)
    · exact hCont k rfl hne hsub
  · rcases n with _ | _ | k
    · cases hn1
    · exact hDone rfl heq
    · exact absurd (by rw [hsub] at heq; exact bne_eq_false_iff_eq.mp heq)
        (hnz k (Nat.lt_trans (Nat.lt_succ_self _) hnLt))

/-- 6. CT soundness of `$aes_encrypt_4blocks_rounds` preserving all `region`s. -/
theorem aesEncrypt4BlocksRounds_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X,
      aesGcmCtEnv.call "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ aesEncrypt4BlocksRoundsFn.body args m tr Q X := by
  rintro ⟨out_ptr, rk_buf, pt_ptr, mid_rounds, ⟨⟩⟩ m tr₀ Q X
    ⟨midN, R, hge1, hle32, rfl, hm, hQ⟩
  have hrkTot : 64 * (midN + 2) ≤ 2 ^ 64 := mid64_le_u64 hle32
  have hmPt : (region pt_ptr 64 ⋆ (region out_ptr 64 ⋆ region rk_buf (64 * (midN + 2)) ⋆ R)) m :=
    fperm% hm
  dsimp only [Func.wpGen, aesEncrypt4BlocksRoundsFn]
  refine load8K_region_ct pt_ptr hmPt _ fun p0 p1 p2 p3 p4 p5 p6 p7 => ?_
  refine interleaveInK_ct p0 p1 fun _ _ => interleaveInK_ct p2 p3 fun _ _ =>
    interleaveInK_ct p4 p5 fun _ _ => interleaveInK_ct p6 p7 fun _ _ =>
    ortho8K_ct _ _ _ _ _ _ _ _ fun q0 q1 q2 q3 q4 q5 q6 q7 => ?_
  have hmRk0 : (region rk_buf 64 ⋆ (region out_ptr 64 ⋆
      region (rk_buf + 64) (64 * (midN + 1)) ⋆ region pt_ptr 64 ⋆ R)) m := by
    have hm' := hm
    have hsum : 64 + 64 * (midN + 1) = 64 * (midN + 2) := by rw [Nat.add_comm, ← Nat.mul_succ]
    rw [← hsum, region_split (a := rk_buf) (n1 := 64) (n2 := 64 * (midN + 1)) (hsum ▸ hrkTot)]
      at hm'
    exact fperm% hm'
  refine xorRkMemK_region_ct q0 q1 q2 q3 q4 q5 q6 q7 rk_buf hmRk0 _ fun _ _ _ _ _ _ _ _ => ?_
  refine ⟨rfl, ?_⟩
  let trInit := (tr₀ ++ load8Leak pt_ptr) ++ load8Leak rk_buf
  refine wpGen_ct_loop_break_group
    (fun (_, _, _, _, _, _, _, _, rk_fin, ()) m' tr' =>
      (region out_ptr 64 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region pt_ptr 64 ⋆ R) m' ∧
      rk_fin = rk_buf + BitVec.ofNat 64 (64 * (midN + 1)) ∧
      tr' = trInit ++ aesMidRoundsLeak midN (rk_buf + 64))
    (fun n (_, _, _, _, _, _, _, _, rkp, rem, ()) m' tr' =>
      1 ≤ n ∧ n ≤ midN ∧ rem = BitVec.ofNat 64 n ∧
      rkp = rk_buf + BitVec.ofNat 64 (64 * (midN - n + 1)) ∧
      (region out_ptr 64 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region pt_ptr 64 ⋆ R) m' ∧
      tr' ++ aesMidRoundsLeak n rkp = trInit ++ aesMidRoundsLeak midN (rk_buf + 64))
    (by
      rintro _ ⟨f0, f1, f2, f3, f4, f5, f6, f7, rk_fin, ⟨⟩⟩ m' tr' ⟨hm', rfl, rfl⟩
      dsimp only [Blocks.get_here]
      refine bpSboxK_ct f0 f1 f2 f3 f4 f5 f6 f7 fun s0 s1 s2 s3 s4 s5 s6 s7 =>
        shiftRowsK_ct s0 s1 s2 s3 s4 s5 s6 s7 fun r0 r1 r2 r3 r4 r5 r6 r7 => ?_
      have hmFin : (region (rk_buf + BitVec.ofNat 64 (64 * (midN + 1))) 64 ⋆
          (region out_ptr 64 ⋆ region rk_buf (64 * (midN + 1)) ⋆
            region (rk_buf + BitVec.ofNat 64 (64 * (midN + 1) + 64))
              (64 * (midN + 2) - 64 * (midN + 1) - 64) ⋆
            region pt_ptr 64 ⋆ R)) m' := by
        have h1 := hm'; rw [region_slice rk_buf (off := 64 * (midN + 1)) (slice := 64)
          (len := 64 * (midN + 2)) (Nat.mul_succ 64 _ ▸ Nat.le_refl _) hrkTot] at h1
        exact fperm% h1
      refine xorRkMemK_region_ct r0 r1 r2 r3 r4 r5 r6 r7
        (rk_buf + BitVec.ofNat 64 (64 * (midN + 1))) hmFin _ fun g0 g1 g2 g3 g4 g5 g6 g7 =>
        ortho8K_ct g0 g1 g2 g3 g4 g5 g6 g7 fun u0 u1 u2 u3 u4 u5 u6 u7 =>
        interleaveOutK_ct u0 u4 fun c0l c0h => interleaveOutK_ct u1 u5 fun c1l c1h =>
        interleaveOutK_ct u2 u6 fun c2l c2h => interleaveOutK_ct u3 u7 fun c3l c3h =>
        store8K_region_ct out_ptr c0l c0h c1l c1h c2l c2h c3l c3h
          (fperm% hm' : (region out_ptr 64 ⋆
            (region rk_buf (64 * (midN + 2)) ⋆ region pt_ptr 64 ⋆ R)) m') _ fun m'' hm'' => ?_
      dsimp only [wpGen]
      simpa only [trInit, aesEncrypt4RoundsLeak, List.append_assoc] using
        hQ m'' (fperm% hm''))
    ?_ (fun _ L _ hL => by
      t_ct_unfold; exact hL midN _ m trInit ⟨hge1, Nat.le_refl _, rfl, by simp, hm, rfl⟩)
  rintro B L n ⟨r0, r1, r2, r3, r4, r5, r6, r7, rkp, rem, ⟨⟩⟩ m' tr' hB hL
    ⟨hn1, hnLe, rfl, rfl, hm', htrInv⟩
  dsimp only [Blocks.get_here]; let done := midN - n
  refine bpSboxK_ct r0 r1 r2 r3 r4 r5 r6 r7 fun s0 s1 s2 s3 s4 s5 s6 s7 =>
    shiftRowsK_ct s0 s1 s2 s3 s4 s5 s6 s7 fun sr0 sr1 sr2 sr3 sr4 sr5 sr6 sr7 =>
    mixColumnsK_ct sr0 sr1 sr2 sr3 sr4 sr5 sr6 sr7 fun m0 m1 m2 m3 m4 m5 m6 m7 => ?_
  have hmCur : (region (rk_buf + BitVec.ofNat 64 (64 * (done + 1))) 64 ⋆
      (region out_ptr 64 ⋆ region rk_buf (64 * (done + 1)) ⋆
        region (rk_buf + BitVec.ofNat 64 (64 * (done + 1) + 64))
          (64 * (midN + 2) - 64 * (done + 1) - 64) ⋆
        region pt_ptr 64 ⋆ R)) m' := by
    have h1 := hm'; rw [region_slice rk_buf (off := 64 * (done + 1)) (slice := 64)
      (len := 64 * (midN + 2))
      (Nat.mul_succ 64 _ ▸ Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.sub_le midN n) 2))
      hrkTot] at h1
    exact fperm% h1
  refine xorRkMemK_region_ct m0 m1 m2 m3 m4 m5 m6 m7
    (rk_buf + BitVec.ofNat 64 (64 * (done + 1))) hmCur _ fun _ _ _ _ _ _ _ _ => ?_
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, vals, Arg.val, lift2, liftCmp, Ty.hasFloat]
  simp only [CmpOp.evalBits]
  have hptr : rk_buf + BitVec.ofNat 64 (64 * (done + 1)) + (64 : BitVec 64) =
      rk_buf + BitVec.ofNat 64 (64 * (done + 2)) := by
    rw [BitVec.add_assoc]; congr 1
    rw [Nat.mul_succ 64 (done + 1), BitVec.ofNat_add]; rfl
  rw [bv64_decide_ne_eq_bne]
  refine ⟨rfl, rfl, rfl,
    ct_countdown_branch hn1 (Nat.lt_of_le_of_lt (Nat.le_trans hnLe hle32) (by decide)) ?_ ?_⟩
  · intro k hk hcond hsub; subst hk; rw [hcond, hsub, hptr]
    refine hL (k + 1) _ m' _ (Nat.lt_succ_self _)
      ⟨Nat.succ_pos k, Nat.le_of_succ_le hnLe, rfl, ?_, hm', ?_⟩
    · rw [show done + 2 = midN - (k + 1) + 1 from congrArg (· + 1) (sub_add2_add1 hnLe)]
    · rw [show aesMidRoundsLeak (k + 2) (rk_buf + BitVec.ofNat 64 (64 * (done + 1))) =
          load8Leak (rk_buf + BitVec.ofNat 64 (64 * (done + 1))) ++ [.branch true] ++
            aesMidRoundsLeak (k + 1) (rk_buf + BitVec.ofNat 64 (64 * (done + 1)) + 64)
          from rfl] at htrInv
      rw [hptr] at htrInv
      simpa only [List.append_assoc] using htrInv
  · intro hk hcond; subst hk; rw [hcond, hptr]
    refine hB _ m' _ ⟨hm', ?_, ?_⟩
    · rw [show done + 2 = midN + 1 by
        dsimp only [done]
        rw [show (2 : Nat) = 1 + 1 from rfl, ← Nat.add_assoc, Nat.sub_add_cancel hnLe]]
    · dsimp only [aesMidRoundsLeak] at htrInv; simpa only [List.append_assoc] using htrInv

private theorem aesEncrypt4_ct_call_aux {midConst : Nat}
    (h1 : 1 ≤ midConst) (h32 : midConst ≤ 32)
    {out_ptr rk_buf pt_ptr : BitVec 64} {m : Mem 64} {tr : LeakTrace}
    {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    (h : aesEncrypt4CtSpec midConst (out_ptr, rk_buf, pt_ptr, ()) m tr Q X) :
    wpGen ObsSem.ct aesGcmCtEnv Q X
      (.call "aes_encrypt_4blocks_rounds" (as := [i64, i64, i64, i64]) (bs := [])
        (.var out_ptr, .var rk_buf, .var pt_ptr, .imm (BitVec.ofNat 64 midConst), ())
        fun _ => .ret ()) m tr := by
  rcases h with ⟨R, hm, hQ⟩
  exact wpGen_ct_call_has (fun _ m' tr' =>
      (region out_ptr 64 ⋆ region rk_buf (64 * (midConst + 2)) ⋆ region pt_ptr 64 ⋆ R) m' ∧
      tr' = (tr ++ [.call "aes_encrypt_4blocks_rounds"]) ++
        aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr midConst)
    (by dsimp only [vals, Arg.val]; exact ⟨midConst, R, h1, h32, rfl, hm, fun m' hm' => ⟨hm', rfl⟩⟩)
    fun () m' _ ⟨hm', htr'⟩ => by simpa [wpGen, htr', List.append_assoc] using hQ m' hm'

/-- 7. CT soundness of `$aes128_encrypt_4blocks`. -/
theorem aes128Encrypt4Blocks_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "aes128_encrypt_4blocks" [i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmCtEnv aes128Encrypt4BlocksFn.body args m tr Q X := by
  rintro ⟨out_ptr, rk_buf, pt_ptr, ⟨⟩⟩ m tr Q X h
  dsimp only [Func.wpGen, aes128Encrypt4BlocksFn]
  exact aesEncrypt4_ct_call_aux (by decide) (by decide) h

/-- 8. CT soundness of `$aes256_encrypt_4blocks`. -/
theorem aes256Encrypt4Blocks_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "aes256_encrypt_4blocks" [i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmCtEnv aes256Encrypt4BlocksFn.body args m tr Q X := by
  rintro ⟨out_ptr, rk_buf, pt_ptr, ⟨⟩⟩ m tr Q X h
  dsimp only [Func.wpGen, aes256Encrypt4BlocksFn]
  exact aesEncrypt4_ct_call_aux (by decide) (by decide) h

private theorem gf128StepK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (xh xl vh vl zh zl : BitVec 64) {k}
    (hk : ∀ a b c d e f, wpGen ObsSem.ct Γ Q X (k a b c d e f) m tr) :
    wpGen ObsSem.ct Γ Q X (gf128StepK xh xl vh vl zh zl k) m tr := by
  dsimp only [gf128StepK]
  repeat refine ⟨rfl, ?_⟩
  exact hk _ _ _ _ _ _

private theorem gf128Step8K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (xh xl vh vl zh zl : BitVec 64) {k}
    (hk : ∀ a b c d e f, wpGen ObsSem.ct Γ Q X (k a b c d e f) m tr) :
    wpGen ObsSem.ct Γ Q X (gf128Step8K xh xl vh vl zh zl k) m tr := by
  dsimp only [gf128Step8K]
  repeat refine gf128StepK_ct _ _ _ _ _ _ fun _ _ _ _ _ _ => ?_
  exact hk _ _ _ _ _ _

/-- 9. CT soundness of `$ghash_blocks` preserving all `region`s. -/
theorem ghashBlocks_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, aesGcmCtEnv.call "ghash_blocks" [i64, i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ ghashBlocksFn.body args m tr Q X := by
  rintro ⟨out16, h16, data_ptr, n_blocks, ⟨⟩⟩ m tr₀ Q X ⟨nBlk, R, hmax, rfl, hm, hQ⟩
  have h16n : 16 * nBlk ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left 16 hmax) (by unfold maxNativeArenaBytes; decide)
  have hnBlkLt : nBlk < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hmax (by unfold maxNativeArenaBytes; decide)
  obtain ⟨h0, h1, hh0, hh1⟩ := load2x64_reg (by decide) (by decide) (fperm% hm :
    (region h16 16 ⋆ (region out16 16 ⋆ region data_ptr (16 * nBlk) ⋆ R)) m)
  dsimp only [Func.wpGen, ghashBlocksFn]; t_ct_unfold
  refine ⟨h0, hh0, h1, hh1, ?_⟩
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    bv64_eq_const_iff nBlk 0 hnBlkLt (by decide)]
  let trLd := (tr₀ ++ [.load i64 h16]) ++ [.load i64 (h16 + 8)]
  rcases Nat.eq_zero_or_pos nBlk with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    obtain ⟨s0, s1, hm2⟩ := store2x64_reg 0#64 0#64 (by decide) (by decide) (fperm% hm :
      (region out16 16 ⋆ (region h16 16 ⋆ region data_ptr (16 * 0) ⋆ R)) m)
    refine ⟨s0, s1, ?_⟩
    simpa [ghashBlocksLeak, trLd, List.append_assoc] using hQ _ (fperm% hm2)
  · have hdec0 : decide (nBlk = 0) = false := decide_eq_false (Nat.ne_of_gt hpos)
    rw [hdec0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    let trPre := trLd ++ [.branch false]
    have hne_bne : ∀ x y : BitVec 64, CmpOp.ne.evalBits x y = decide (x ≠ y) := fun x y => by
      simp [CmpOp.evalBits]
    refine wpGen_ct_loop_break_group
      (fun (_, _, ()) m' tr' =>
        (region out16 16 ⋆ region h16 16 ⋆ region data_ptr (16 * nBlk) ⋆ R) m' ∧
        tr' = trPre ++ ghashOuterLeak nBlk data_ptr)
      (fun n (_, _, dp, rem, ()) m' tr' =>
        1 ≤ n ∧ n ≤ nBlk ∧ rem = BitVec.ofNat 64 n ∧
        dp = data_ptr + BitVec.ofNat 64 (16 * (nBlk - n)) ∧
        (region out16 16 ⋆ region h16 16 ⋆ region data_ptr (16 * nBlk) ⋆ R) m' ∧
        tr' ++ ghashOuterLeak n dp = trPre ++ ghashOuterLeak nBlk data_ptr)
      (by rintro _ ⟨fh, fl, ⟨⟩⟩ m' tr' ⟨hm', rfl⟩; dsimp only [Blocks.get_here]; t_ct_unfold
          have hmOut : (region out16 16 ⋆ (region h16 16 ⋆ region data_ptr (16 * nBlk) ⋆ R)) m' :=
            fperm% hm'
          obtain ⟨s0, s1, hm2⟩ := store2x64_reg (bswapBits fh) (bswapBits fl)
            (by decide) (by decide) hmOut
          refine ⟨s0, s1, ?_⟩
          simpa [trPre, trLd, ghashBlocksLeak, Nat.ne_of_gt hpos, List.append_assoc] using
            hQ _ (fperm% hm2))
      ?_ (fun _ L _ hL => by
        dsimp only [wpGen]; exact hL nBlk _ m trPre ⟨hpos, Nat.le_refl _, rfl, by simp, hm, rfl⟩)
    · rintro B L n ⟨yh, yl, dp, rem, ⟨⟩⟩ m' tr' hB hL ⟨hn1, hnLe, rfl, rfl, hm', htrInv⟩
      dsimp only [Blocks.get_here]; let done := nBlk - n
      have hmD : (region data_ptr (16 * nBlk) ⋆ (region out16 16 ⋆ region h16 16 ⋆ R)) m' :=
        fperm% hm'
      have hdone16 : 16 * done + 16 ≤ 16 * nBlk :=
        Nat.mul_succ 16 done ▸ Nat.mul_le_mul_left 16
          (Nat.sub_lt (Nat.lt_of_lt_of_le hn1 hnLe) hn1)
      obtain ⟨d0, hd0⟩ := load_region_bits (b := 8) (by decide) (off := 16 * done)
        (Nat.le_trans (Nat.add_le_add_left (by decide) _) hdone16) h16n hmD
      obtain ⟨d1, hd1⟩ := load_region_bits (b := 8) (by decide) (off := 16 * done + 8)
        (Nat.add_assoc (16 * done) 8 8 ▸ hdone16) h16n hmD
      rw [← bv64_add_assoc_ofNat data_ptr (16 * done) 8] at hd1
      t_ct_unfold; refine ⟨d0, hd0, d1, hd1, ?_⟩
      let trIn := (tr' ++ [.load i64 (data_ptr + BitVec.ofNat 64 (16 * done))]) ++
        [.load i64 (data_ptr + BitVec.ofNat 64 (16 * done) + 8)]
      refine wpGen_ct_loop_break_group
        (fun (_, _, ()) m2 tr2 => m2 = m' ∧ tr2 = trIn ++ gf128InnerLeak 16)
        (fun i (_, _, _, _, _, _, icnt, ()) m2 tr2 => m2 = m' ∧ 1 ≤ i ∧ i ≤ 16 ∧
          icnt = BitVec.ofNat 64 i ∧ tr2 ++ gf128InnerLeak i = trIn ++ gf128InnerLeak 16)
        (by
          rintro _ ⟨_, _, ⟨⟩⟩ m2 tr2 ⟨hm2Eq, htr2⟩
          subst m2; dsimp only [Blocks.get_here]; t_ct_unfold
          rw [hne_bne, bv64_decide_ne_eq_bne,
            show (1#64 : BitVec 64) = 1 from rfl, show (0#64 : BitVec 64) = 0 from rfl]
          have hptr : data_ptr + BitVec.ofNat 64 (16 * done) + 16#64 =
              data_ptr + BitVec.ofNat 64 (16 * (done + 1)) := by
            rw [bv64_add_assoc_ofNat, ← Nat.mul_succ]
          refine ct_countdown_branch hn1 (Nat.lt_of_le_of_lt hnLe hnBlkLt)
            (fun k hk hc hsub => by
              subst hk; rw [hc, hsub, hptr]
              refine hL (k + 1) _ m' _ (Nat.lt_succ_self _)
                ⟨Nat.succ_pos k, Nat.le_of_succ_le hnLe, rfl, ?_, hm', ?_⟩
              · rw [sub_add2_add1 hnLe]
              · rw [htr2]
                rw [show ghashOuterLeak (k + 2) (data_ptr + BitVec.ofNat 64 (16 * done)) =
                    [.load i64 (data_ptr + BitVec.ofNat 64 (16 * done)),
                      .load i64 (data_ptr + BitVec.ofNat 64 (16 * done) + 8)] ++
                      gf128InnerLeak 16 ++ [.branch true] ++
                      ghashOuterLeak (k + 1) (data_ptr + BitVec.ofNat 64 (16 * done) + 16)
                    from rfl] at htrInv
                rw [← hptr]
                simpa [trIn, done, List.append_assoc] using htrInv)
            (fun hk hc => by
              subst hk; rw [hc]; refine hB _ m' _ ⟨hm', ?_⟩
              rw [htr2]; dsimp only [ghashOuterLeak] at htrInv
              simpa [trIn, done, List.append_assoc] using htrInv))
        ?_ (fun _ L2 _ hL2 => by
          dsimp only [wpGen]; exact hL2 16 _ m' trIn ⟨rfl, by decide, by decide, rfl, rfl⟩)
      · rintro _ L2 _ ⟨xh, xl, vh, vl, zh, zl, icnt, ⟨⟩⟩ m3 tr2 hB2 hL2
          ⟨hm3Eq, hm1, hm16, rfl, htr2⟩
        subst m3; dsimp only [Blocks.get_here]
        refine gf128Step8K_ct xh xl vh vl zh zl fun _ _ _ _ _ _ => ?_
        t_ct_unfold; rw [hne_bne, bv64_decide_ne_eq_bne,
          show (1#64 : BitVec 64) = 1 from rfl, show (0#64 : BitVec 64) = 0 from rfl]
        refine ct_countdown_branch hm1 (Nat.lt_of_le_of_lt hm16 (by decide))
          (fun k hk hc hsub => by
            subst hk; rw [hc, hsub]
            refine hL2 (k + 1) _ m' _ (Nat.lt_succ_self _)
              ⟨rfl, Nat.succ_pos k, Nat.le_of_succ_le hm16, rfl, ?_⟩
            change tr2 ++ ([.branch true] ++ gf128InnerLeak (k + 1)) = trIn ++ gf128InnerLeak 16
              at htr2
            rwa [← List.append_assoc] at htr2)
          (fun hk hc => by subst hk; rw [hc]; exact hB2 _ m' _ ⟨rfl, htr2⟩)

/-! ## 4. CT Soundness, `Func.IsCT`, Noninterference, & Conjoined Proofs (`10..16`) -/

/-- 10a. CT soundness of `$gcm_ct_eq16`. -/
theorem gcmCtEq16_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, aesGcmCtEnv.call "gcm_ct_eq16" [i64, i64] [i64] args m tr Q X →
      Func.wpGen ObsSem.ct Γ gcmCtEq16Fn.body args m tr Q X := by
  rintro ⟨pa, pb, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  obtain ⟨a0, a1, ha0, ha1⟩ := load2x64_reg (by decide) (by decide)
    (fperm% hm : (region pa 16 ⋆ (region pb 16 ⋆ R)) m)
  obtain ⟨b0, b1, hb0, hb1⟩ := load2x64_reg (by decide) (by decide)
    (fperm% hm : (region pb 16 ⋆ (region pa 16 ⋆ R)) m)
  dsimp only [Func.wpGen, gcmCtEq16Fn, gcmCtEq16Body]; t_ct_unfold
  refine ⟨a0, ha0, a1, ha1, b0, hb0, b1, hb1, ?_⟩
  simpa [gcmCtEq16Leak, List.append_assoc] using hQ _ m hm

/-- 10b. SmoothCT `Func.IsCT` for `$gcm_ct_eq16` (`0` branches). -/
theorem gcmCtEq16_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64) (Sec := Mem 64)
      Γ gcmCtEq16Fn.body (fun (pa, pb) _ => (pa, pb, ())) (fun _ m => m)
      (fun (pa, pb) m => ∃ R, (region pa 16 ⋆ region pb 16 ⋆ R) m)
      (fun (pa, pb) => gcmCtEq16Leak pa pb) := by
  rintro ⟨pa, pb⟩ m tr₀ ⟨R, hm⟩
  exact gcmCtEq16_ct_sound Γ (pa, pb, ()) m tr₀ _ _ ⟨R, hm, fun _ _ _ => rfl⟩

/-- 10c. Two-run noninterference for `$gcm_ct_eq16`. -/
theorem gcmCtEq16_noninterference (Γ : WpEnvG LeakTrace) (pa pb : BitVec 64) {m₁ m₂ : Mem 64}
    (hv₁ : ∃ R, (region pa 16 ⋆ region pb 16 ⋆ R) m₁)
    (hv₂ : ∃ R, (region pa 16 ⋆ region pb 16 ⋆ R) m₂) :
    ∃ L : LeakTrace,
      gcmCtEq16Fn.body.wpGen ObsSem.ct Γ (pa, pb, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      gcmCtEq16Fn.body.wpGen ObsSem.ct Γ (pa, pb, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (pa, pb)) (gcmCtEq16_isCT Γ) hv₁ hv₂

/-- 10d. Conjoined functional + DOIT CT theorem for `$gcm_ct_eq16`. -/
theorem gcmCtEq16_wp_and_ct (Γ_fn : Env) (Γ_ct : WpEnvG LeakTrace)
    (pa pb : BitVec 64) (a16 b16 : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (haL : a16.length = 16) (hbL : b16.length = 16)
    (hm : (Eq (a16.At pa) ⋆ Eq (b16.At pb) ⋆ R) m) :
    gcmCtEq16Fn.body.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ_fn).Prod Γ_ct)
      (pa, pb, ()) m ((), [])
      (fun (rc, ()) m' wt =>
        rc = (if a16 == b16 then 1#64 else 0#64) ∧
        (Eq (a16.At pa) ⋆ Eq (b16.At pb) ⋆ R) m' ∧ wt.2 = gcmCtEq16Leak pa pb)
      (fun _ _ _ _ _ => False) := by
  have h1 := eq_At_to_region_sep haL
    (fperm% hm : (Eq (a16.At pa) ⋆ (Eq (b16.At pb) ⋆ R)) m)
  have h2 := eq_At_to_region_sep hbL
    (fperm% h1 : (Eq (b16.At pb) ⋆ (region pa 16 ⋆ R)) m)
  have hmReg : (region pa 16 ⋆ region pb 16 ⋆ R) m := fperm% h2
  refine Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) gcmCtEq16Fn_wf
    (fun ⟨_, ⟨⟩⟩ m' wt ⟨⟨hrc, hm'⟩, htr⟩ => ⟨hrc, hm', htr⟩) (fun _ _ _ _ _ h => h)
    (wp_and_ct_of gcmCtEq16Fn_wf
      (Q := fun v m' => v.1 = (if a16 == b16 then 1#64 else 0#64) ∧
        (Eq (a16.At pa) ⋆ Eq (b16.At pb) ⋆ R) m')
      (L := gcmCtEq16Leak pa pb)
      (gcmCtEq16Fn_wp Γ_fn (pa, pb, ()) m _ (fun _ _ _ _ => False)
        ⟨a16, b16, R, haL, hbL, hm, fun _ hm' => ⟨rfl, hm'⟩⟩)
      (gcmCtEq16_isCT Γ_ct (pa, pb) m [] ⟨R, hmReg⟩))

/-- 11a. CT soundness of `$gcm_memzero`. -/
theorem gcmMemzero_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, aesGcmCtEnv.call "gcm_memzero" [i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ gcmMemzeroFn.body args m tr Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m tr₀ Q X ⟨n, R, hnLt, rfl, hm, hQ⟩
  dsimp only [Func.wpGen, gcmMemzeroFn, gcmMemzeroBody]; t_ct_unfold
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    bv64_eq_const_iff n 0 hnLt (by decide)]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    simpa [gcmMemzeroLeak, List.append_assoc] using hQ m hm
  · have hne0 : BitVec.ofNat 64 n ≠ 0#64 := bv64_ne_zero_of_pos hpos hnLt
    have hrc : decide (n = 0) = false := decide_eq_false (Nat.ne_of_gt hpos)
    rw [hrc]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine wpGen_ct_doWhile_u64 (fun m' => (region buf n ⋆ R) m') (BitVec.ofNat 64 n)
      (fun _ => ()) (fun k => [.store i8 (buf + BitVec.ofNat 64 k)]) hne0 hm
      (fun B mE hmE => by
        dsimp only [Blocks.get_here]; t_ct_unfold
        simpa [gcmMemzeroLeak, Nat.ne_of_gt hpos, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt,
          List.append_assoc] using hQ mE hmE)
      (fun _ _ hL => by t_ct_unfold; exact hL)
      (fun _ _ i _ _ hi hmL hk => by
        have hi' : i < n := by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt] using hi
        obtain ⟨hok, hm'⟩ := store_region_bits (b := 1) 0#8 (by decide) (off := i)
          hi' (Nat.le_of_lt hnLt) hmL
        dsimp only [Blocks.get_here]; t_ct_unfold; exact ⟨hok, hk _ _ hm' rfl⟩)

/-- 11b. SmoothCT `Func.IsCT` for `$gcm_memzero`. -/
theorem gcmMemzero_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × Nat) (Sec := Mem 64)
      Γ gcmMemzeroFn.body (fun (buf, n) _ => (buf, BitVec.ofNat 64 n, ())) (fun _ m => m)
      (fun (buf, n) m => n < 2 ^ 64 ∧ ∃ R, (region buf n ⋆ R) m)
      (fun (buf, n) => gcmMemzeroLeak buf n) := by
  rintro ⟨buf, n⟩ m tr₀ ⟨hnLt, R, hm⟩
  exact gcmMemzero_ct_sound Γ (buf, BitVec.ofNat 64 n, ()) m tr₀ _ _
    ⟨n, R, hnLt, rfl, hm, fun _ _ => rfl⟩

/-- 11c. Conjoined functional + DOIT CT theorem for `$gcm_memzero`. -/
theorem gcmMemzero_wp_and_ct (Γ_fn : Env) (Γ_ct : WpEnvG LeakTrace)
    (buf : BitVec 64) (old : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hnLt : old.length < 2 ^ 64) (hm : (Eq (old.At buf) ⋆ R) m) :
    gcmMemzeroFn.body.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ_fn).Prod Γ_ct)
      (buf, BitVec.ofNat 64 old.length, ()) m ((), [])
      (fun _ m' wt =>
        (Eq ((List.replicate old.length 0).At buf) ⋆ R) m' ∧
        wt.2 = gcmMemzeroLeak buf old.length)
      (fun _ _ _ _ _ => False) :=
  wp_and_ct_of gcmMemzeroFn_wf
    (gcmMemzeroFn_wp Γ_fn (buf, BitVec.ofNat 64 old.length, ()) m _ (fun _ _ _ _ => False)
      ⟨old, R, hnLt, rfl, hm, fun _ hm' => hm'⟩)
    (gcmMemzero_isCT Γ_ct (buf, old.length) m [] ⟨hnLt, R, eq_At_to_region_sep rfl hm⟩)

/-- 12a. CT soundness of `$gcm_ct_mask_bytes` (trace independent of `keep`). -/
theorem gcmCtMaskBytes_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, aesGcmCtEnv.call "gcm_ct_mask_bytes" [i64, i64, .bool] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ gcmCtMaskBytesFn.body args m tr Q X := by
  rintro ⟨buf, len, keep, ⟨⟩⟩ m tr₀ Q X ⟨n, R, hnLt, rfl, hm, hQ⟩
  dsimp only [Func.wpGen, gcmCtMaskBytesFn, gcmCtMaskBytesBody]; t_ct_unfold
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    bv64_eq_const_iff n 0 hnLt (by decide)]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    simpa [gcmCtMaskBytesLeak, List.append_assoc] using hQ m hm
  · have hne0 : BitVec.ofNat 64 n ≠ 0#64 := bv64_ne_zero_of_pos hpos hnLt
    have hdec0 : decide (n = 0) = false := decide_eq_false (Nat.ne_of_gt hpos)
    rw [hdec0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine wpGen_ct_doWhile_u64 (fun m' => (region buf n ⋆ R) m') (BitVec.ofNat 64 n)
      (fun _ => ()) (fun k => [.load i8 (buf + BitVec.ofNat 64 k),
        .store i8 (buf + BitVec.ofNat 64 k)]) hne0 hm
      (fun _ mE hmE => by
        dsimp only [Blocks.get_here]; t_ct_unfold
        simpa [gcmCtMaskBytesLeak, Nat.ne_of_gt hpos, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt,
          List.append_assoc] using hQ mE hmE)
      (fun _ _ hL => by t_ct_unfold; exact hL)
      (fun _ _ i _ _ hi hmL hk => by
        have hi' : i < n := by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt] using hi
        obtain ⟨v, hv⟩ := load_region_bits (b := 1) (by decide) (off := i)
          hi' (Nat.le_of_lt hnLt) hmL
        obtain ⟨hok, hm'⟩ := store_region_bits (b := 1) (v &&& (if keep then 255#8 else 0#8))
          (by decide) (off := i) hi' (Nat.le_of_lt hnLt) hmL
        dsimp only [Blocks.get_here]; t_ct_unfold
        exact ⟨v, hv, hok, hk _ _ hm' (by simp [List.append_assoc])⟩)

/-- 12b. SmoothCT `Func.IsCT` for `$gcm_ct_mask_bytes` (`keep` is secret!). -/
theorem gcmCtMaskBytes_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × Nat) (Sec := Bool × Mem 64)
      Γ gcmCtMaskBytesFn.body (fun (buf, n) (keep, _) => (buf, BitVec.ofNat 64 n, keep, ()))
      (fun _ (_, m) => m) (fun (buf, n) (_, m) => n < 2 ^ 64 ∧ ∃ R, (region buf n ⋆ R) m)
      (fun (buf, n) => gcmCtMaskBytesLeak buf n) := by
  rintro ⟨buf, n⟩ ⟨keep, m⟩ tr₀ ⟨hnLt, R, hm⟩
  exact gcmCtMaskBytes_ct_sound Γ (buf, BitVec.ofNat 64 n, keep, ()) m tr₀ _ _
    ⟨n, R, hnLt, rfl, hm, fun _ _ => rfl⟩

/-- 12c. Two-run noninterference for `$gcm_ct_mask_bytes` (`keep₁ = true` vs `keep₂ = false`). -/
theorem gcmCtMaskBytes_noninterference (Γ : WpEnvG LeakTrace) (buf : BitVec 64) (n : Nat)
    (keep₁ keep₂ : Bool) {m₁ m₂ : Mem 64}
    (hv₁ : n < 2 ^ 64 ∧ ∃ R, (region buf n ⋆ R) m₁)
    (hv₂ : n < 2 ^ 64 ∧ ∃ R, (region buf n ⋆ R) m₂) :
    ∃ L : LeakTrace,
      gcmCtMaskBytesFn.body.wpGen ObsSem.ct Γ (buf, BitVec.ofNat 64 n, keep₁, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      gcmCtMaskBytesFn.body.wpGen ObsSem.ct Γ (buf, BitVec.ofNat 64 n, keep₂, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (buf, n)) (sec₁ := (keep₁, m₁)) (sec₂ := (keep₂, m₂))
    (gcmCtMaskBytes_isCT Γ) hv₁ hv₂

/-- 12d. Conjoined functional + DOIT CT theorem for `$gcm_ct_mask_bytes`. -/
theorem gcmCtMaskBytes_wp_and_ct (Γ_fn : Env) (Γ_ct : WpEnvG LeakTrace)
    (buf : BitVec 64) (bs : List UInt8) (keep : Bool) (R : Mem 64 → Prop) (m : Mem 64)
    (hnLt : bs.length < 2 ^ 64) (hm : (Eq (bs.At buf) ⋆ R) m) :
    gcmCtMaskBytesFn.body.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ_fn).Prod Γ_ct)
      (buf, BitVec.ofNat 64 bs.length, keep, ()) m ((), [])
      (fun _ m' wt =>
        (Eq ((if keep then bs else List.replicate bs.length 0).At buf) ⋆ R) m' ∧
        wt.2 = gcmCtMaskBytesLeak buf bs.length)
      (fun _ _ _ _ _ => False) :=
  wp_and_ct_of gcmCtMaskBytesFn_wf
    (gcmCtMaskBytesFn_wp Γ_fn (buf, BitVec.ofNat 64 bs.length, keep, ()) m _
      (fun _ _ _ _ => False) ⟨bs, R, hnLt, rfl, hm, fun _ hm' => hm'⟩)
    (gcmCtMaskBytes_isCT Γ_ct (buf, bs.length) (keep, m) [] ⟨hnLt, R, eq_At_to_region_sep rfl hm⟩)

/-- 13a. CT soundness of `$gcm_ghash_step`. -/
theorem gcmGhashStep_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "gcm_ghash_step" [i64, i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmCtEnv gcmGhashStepFn.body args m tr Q X := by
  rintro ⟨acc16, h16, blk16, tmp16, ⟨⟩⟩ m tr₀ Q X ⟨R, hm, hQ⟩
  obtain ⟨a0, a1, ha0, ha1⟩ := load2x64_reg (by decide) (by decide) (fperm% hm :
    (region acc16 16 ⋆ (region h16 16 ⋆ region blk16 16 ⋆ region tmp16 16 ⋆ R)) m)
  obtain ⟨b0, b1, hb0, hb1⟩ := load2x64_reg (by decide) (by decide) (fperm% hm :
    (region blk16 16 ⋆ (region acc16 16 ⋆ region h16 16 ⋆ region tmp16 16 ⋆ R)) m)
  obtain ⟨s0, s1, hm2⟩ := store2x64_reg (a0 ^^^ b0) (a1 ^^^ b1) (by decide) (by decide) (fperm% hm :
    (region tmp16 16 ⋆ (region acc16 16 ⋆ region h16 16 ⋆ region blk16 16 ⋆ R)) m)
  dsimp only [Func.wpGen, gcmGhashStepFn, gcmGhashStepBody]; t_ct_unfold
  refine ⟨a0, ha0, a1, ha1, b0, hb0, b1, hb1, s0, s1, ?_⟩
  refine ct_call_inv (fun m' =>
      (region acc16 16 ⋆ region h16 16 ⋆ region blk16 16 ⋆ region tmp16 16 ⋆ R) m')
    (ghashBlocksLeak acc16 h16 tmp16 1)
    (by dsimp only [vals, Arg.val]
        exact ⟨1, _, by unfold maxNativeArenaBytes; decide, rfl,
          fperm% hm2, fun m' hm' => ⟨fperm% hm', rfl⟩⟩)
    fun () m' hm' => by
      dsimp only [wpGen]; simpa [gcmGhashStepLeak, List.append_assoc] using hQ m' hm'

/-- 13b. SmoothCT `Func.IsCT` for `$gcm_ghash_step`. -/
theorem gcmGhashStep_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (Sec := Mem 64)
      aesGcmCtEnv gcmGhashStepFn.body (fun (a, h, b, t) _ => (a, h, b, t, ())) (fun _ m => m)
      (fun (a, h, b, t) m => ∃ R, (region a 16 ⋆ region h 16 ⋆ region b 16 ⋆ region t 16 ⋆ R) m)
      (fun (a, h, b, t) => gcmGhashStepLeak a h b t) := by
  rintro ⟨a, h, b, t⟩ m tr₀ ⟨R, hm⟩
  exact gcmGhashStep_ct_sound (a, h, b, t, ()) m tr₀ _ _ ⟨R, hm, fun _ _ => rfl⟩

/-- 13c. Two-run noninterference for `$gcm_ghash_step`. -/
theorem gcmGhashStep_noninterference (acc16 h16 blk16 tmp16 : BitVec 64) {m₁ m₂ : Mem 64}
    (hv₁ : ∃ R, (region acc16 16 ⋆ region h16 16 ⋆ region blk16 16 ⋆ region tmp16 16 ⋆ R) m₁)
    (hv₂ : ∃ R, (region acc16 16 ⋆ region h16 16 ⋆ region blk16 16 ⋆ region tmp16 16 ⋆ R) m₂) :
    ∃ L : LeakTrace,
      gcmGhashStepFn.body.wpGen ObsSem.ct aesGcmCtEnv (acc16, h16, blk16, tmp16, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      gcmGhashStepFn.body.wpGen ObsSem.ct aesGcmCtEnv (acc16, h16, blk16, tmp16, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (acc16, h16, blk16, tmp16)) gcmGhashStep_isCT hv₁ hv₂

/-- 13d. Conjoined functional + DOIT CT theorem for `$gcm_ghash_step`. -/
theorem gcmGhashStep_wp_and_ct (acc16 h16 blk16 tmp16 : BitVec 64)
    (acc h blk : GhashBlock) (oldTmp : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hold : oldTmp.length = 16)
    (hm : (Eq (acc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
      Eq (blk.toBytes.At blk16) ⋆ Eq (oldTmp.At tmp16) ⋆ R) m) :
    gcmGhashStepFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesGcmEnv).Prod aesGcmCtEnv) (acc16, h16, blk16, tmp16, ()) m ((), [])
      (fun _ m' wt =>
        (Eq ((gf128Mul (acc.xor blk) h).toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
          Eq (blk.toBytes.At blk16) ⋆ Eq ((acc.xor blk).toBytes.At tmp16) ⋆ R) m' ∧
        wt.2 = gcmGhashStepLeak acc16 h16 blk16 tmp16)
      (fun _ _ _ _ _ => False) :=
  wp_and_ct_of gcmGhashStepFn_wf
    (gcmGhashStepFn_wp aesGcmEnv (fun _ _ _ _ h => h) (acc16, h16, blk16, tmp16, ()) m _
      (fun _ _ _ _ => False) ⟨acc, h, blk, oldTmp, R, hold, hm, fun _ h => h⟩)
    (gcmGhashStep_isCT (acc16, h16, blk16, tmp16) m [] ⟨R,
      eq_At_to_region4 (ghashBlock_toBytes_length _) (ghashBlock_toBytes_length _)
        (ghashBlock_toBytes_length _) hold hm⟩)

/-- 14a. CT soundness of `$gcm_ghash_feed`. -/
theorem gcmGhashFeed_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "gcm_ghash_feed" [i64, i64, i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmCtEnv gcmGhashFeedFn.body args m tr Q X := by
  rintro ⟨acc16, h16, data, data_len, tmp32, ⟨⟩⟩ m tr₀ Q X ⟨n, R, hnLt, rfl, hm, hQ⟩
  let nblk := n / 16; let rem := n % 16
  have hnblkLt : nblk < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnLt
  have h16nLt : 16 * nblk < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_div_le _ 16) hnLt
  have hremLt16 : rem < 16 := Nat.mod_lt _ (by decide)
  have hremLt : rem < 2 ^ 64 := Nat.lt_trans hremLt16 (by decide)
  let Inv : Mem 64 → Prop :=
    region acc16 16 ⋆ region h16 16 ⋆ region data n ⋆ region tmp32 32 ⋆ R
  let blkBody : Nat → LeakTrace := fun k =>
    [.call "gcm_ghash_step"] ++ gcmGhashStepLeak acc16 h16 (data + BitVec.ofNat 64 (16 * k)) tmp32
  let blkTr : LeakTrace :=
    [.branch (decide (nblk ≠ 0))] ++ (if nblk = 0 then [] else doWhileLeak 0 nblk blkBody)
  dsimp only [Func.wpGen, gcmGhashFeedFn, gcmGhashFeedBody]; t_ct_unfold
  rw [show (4#64).toNat % 64 = 4 from rfl, bv64_lshr4 hnLt]
  refine wpGen_ct_join_group (fun () m1 tr1 => Inv m1 ∧ tr1 = tr₀ ++ blkTr) ?_ fun JTail hTail => ?_
  · rintro JTail ⟨⟩ m1 tr1 ⟨hm1, htr1⟩
    dsimp only [Blocks.get_here]; t_ct_unfold
    rw [show (15#64 : BitVec 64) = 15 from rfl, bv64_and15 hnLt]
    have hremNe : CmpOp.ne.evalBits (BitVec.ofNat 64 rem) 0#64 = decide (rem ≠ 0) :=
      bv64_ne_const_iff rem 0 hremLt (by decide)
    rw [hremNe]
    refine ⟨fun hhasRem => ?_, fun hnoRem => ?_⟩
    · have hremPos : 0 < rem := Nat.pos_of_ne_zero (of_decide_eq_true hhasRem)
      obtain ⟨ok0, ok1, hm3⟩ := store2x64_reg 0#64 0#64 (by decide) (by decide)
        (fperm% [Inv] hm1 : (region tmp32 32 ⋆
          (region acc16 16 ⋆ region h16 16 ⋆ region data n ⋆ R)) m1)
      refine ⟨ok0, ok1, ?_⟩
      rw [show (4#64).toNat % 64 = 4 from rfl,
        show BitVec.ofNat 64 (n / 16) = BitVec.ofNat 64 nblk from rfl, bv64_shl4 h16nLt]
      have hremNe0 : BitVec.ofNat 64 rem ≠ 0#64 := bv64_ne_zero_of_pos hremPos hremLt
      let tlpBody : Nat → LeakTrace := fun k =>
        [.load i8 (data + BitVec.ofNat 64 (16 * nblk) + BitVec.ofNat 64 k),
         .store i8 (tmp32 + BitVec.ofNat 64 k)]
      refine wpGen_ct_doWhile_u64 Inv (BitVec.ofNat 64 rem) (fun _ => ()) tlpBody hremNe0
        (fperm% [Inv] hm3) ?_ (fun B L hL => by t_ct_unfold; exact hL) ?_
      · intro B mEnd hmEnd; dsimp only [Blocks.get_here]; t_ct_unfold
        have hsp := region_split (a := tmp32) (n1 := 16) (n2 := 16) (by decide)
        rw [show (16 + 16 : Nat) = 32 from rfl, show (16#64 : BitVec 64) = 16 from rfl] at hsp
        have hmEnd' : (region acc16 16 ⋆ region h16 16 ⋆ region tmp32 16 ⋆
            region (tmp32 + 16) 16 ⋆ (region data n ⋆ R)) mEnd := by
          have hmT : (region tmp32 32 ⋆ (region acc16 16 ⋆ region h16 16 ⋆
              region data n ⋆ R)) mEnd := fperm% [Inv] hmEnd
          rw [hsp] at hmT; exact fperm% hmT
        refine ct_call_inv Inv (gcmGhashStepLeak acc16 h16 tmp32 (tmp32 + 16))
          (by dsimp only [vals, Arg.val]
              exact ⟨_, hmEnd', fun m' hm' => ⟨by
                have hmT : ((region tmp32 16 ⋆ region (tmp32 + 16) 16) ⋆
                    (region acc16 16 ⋆ region h16 16 ⋆ region data n ⋆ R)) m' := fperm% hm'
                rw [← hsp] at hmT; exact fperm% [Inv] hmT, rfl⟩⟩)
          fun () m' hm' => by
            have hremNz : n % 16 ≠ 0 := Nat.ne_of_gt hremPos
            have hdecRem : decide (n % 16 ≠ 0) = true := hhasRem
            simpa only [wpGen_ct_ret, vals, htr1, gcmGhashFeedLeak, blkTr, blkBody, tlpBody, nblk,
              rem, hremNz, hdecRem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt,
              BitVec.ofNat_eq_ofNat, ite_false, List.append_assoc, List.cons_append,
              List.nil_append] using hQ m' hm'
      · intro B L i mL trL hi hmL hk
        have hi' : i < rem := by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] using hi
        have hmD : (region data n ⋆ (region acc16 16 ⋆ region h16 16 ⋆
            region tmp32 32 ⋆ R)) mL := fperm% [Inv] hmL
        obtain ⟨v, hv⟩ := load_region_bits (b := 1) (by decide) (off := 16 * nblk + i)
          (Nat.add_assoc _ i 1 ▸ Nat.div_add_mod n 16 ▸ Nat.add_le_add_left hi' (16 * nblk))
          (Nat.le_of_lt hnLt) hmD
        rw [← bv64_add_assoc_ofNat data (16 * nblk) i] at hv
        dsimp only [Blocks.get_here]; t_ct_unfold
        have hmT : (region tmp32 32 ⋆ (region acc16 16 ⋆ region h16 16 ⋆
            region data n ⋆ R)) mL := fperm% [Inv] hmL
        obtain ⟨hok, hmL'⟩ := store_region_bits (b := 1) v (by decide) (off := i)
          (Nat.le_trans hi' (Nat.le_trans (Nat.le_of_lt hremLt16) (by decide))) (by decide) hmT
        exact ⟨v, hv, hok, hk _ _ (fperm% [Inv] hmL') (by simp [tlpBody, List.append_assoc])⟩
    · have hrem0 : rem = 0 := Classical.not_not.mp (of_decide_eq_false hnoRem)
      have hremMod : n % 16 = 0 := hrem0
      simpa only [htr1, gcmGhashFeedLeak, blkTr, blkBody, nblk, rem, hrem0, hremMod, ite_true,
        List.append_nil, List.append_assoc] using hQ m1 hm1
  · t_ct_unfold
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      bv64_ne_const_iff nblk 0 hnblkLt (by decide)]
    refine ⟨fun hhasBlk => ?_, fun hnoBlk => ?_⟩
    · have hnblkPos : 0 < nblk := Nat.pos_of_ne_zero (of_decide_eq_true hhasBlk)
      refine wpGen_ct_loop_break_group
        (fun () m' tr' => Inv m' ∧ tr' = tr₀ ++ blkTr)
        (fun remN (dp, remBlk, ()) m' tr' => ∃ k : Nat, k < nblk ∧ remN = nblk - 1 - k ∧
          dp = data + BitVec.ofNat 64 (16 * k) ∧ remBlk = BitVec.ofNat 64 (nblk - k) ∧
          Inv m' ∧ tr' = (tr₀ ++ [.branch true]) ++ iterLeak 0 k fun j =>
            blkBody j ++ [.branch (decide (j + 1 < nblk))])
        (fun _ () m' tr' h => hTail () m' tr' h) ?_ (fun _ L _ hL => by
          t_ct_unfold; exact hL (nblk - 1) (data, BitVec.ofNat 64 nblk, ()) m _
            ⟨0, hnblkPos, rfl, by simp, by simp, hm, by simp [hhasBlk, iterLeak]⟩)
      rintro B L remN ⟨dp, remBlk, ⟨⟩⟩ m' tr' hB hL ⟨k, hk, hremN, rfl, rfl, hm', htr'⟩
      dsimp only [Blocks.get_here]
      have hspD := region_slice data (off := 16 * k) (slice := 16) (len := n)
        (mul16_succ_le_of_lt_div hk) (Nat.le_of_lt hnLt)
      have hspT := region_split (a := tmp32) (n1 := 16) (n2 := 16) (by decide)
      have hmCall : (region acc16 16 ⋆ region h16 16 ⋆ region (data + BitVec.ofNat 64 (16 * k)) 16 ⋆
          region tmp32 16 ⋆ (region (tmp32 + 16) 16 ⋆ region data (16 * k) ⋆
            region (data + BitVec.ofNat 64 (16 * k + 16)) (n - 16 * k - 16) ⋆ R)) m' := by
        dsimp only [Inv] at hm'; rw [hspD, show (32 : Nat) = 16 + 16 from rfl, hspT] at hm'
        exact fperm% hm'
      refine ct_call_inv Inv (gcmGhashStepLeak acc16 h16 (data + BitVec.ofNat 64 (16 * k)) tmp32)
        (by dsimp only [vals, Arg.val]
            exact ⟨_, hmCall, fun m'' hm'' => ⟨by
              dsimp only [Inv]; rw [hspD, show (32 : Nat) = 16 + 16 from rfl, hspT]
              exact fperm% hm'', rfl⟩⟩)
        fun () m'' hm'' => ?_
      have htr'' : (tr' ++ [.call "gcm_ghash_step"]) ++
          gcmGhashStepLeak acc16 h16 (data + BitVec.ofNat 64 (16 * k)) tmp32 =
          tr' ++ blkBody k := by simp [blkBody, List.append_assoc]
      t_ct_unfold
      have hsub1 : BitVec.ofNat 64 (nblk - k) - 1#64 = BitVec.ofNat 64 (nblk - (k + 1)) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          bv64_sub_ofNat (Nat.sub_pos_of_lt hk) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnblkLt),
          Nat.sub_sub]
      have hne1 : CmpOp.ne.evalBits (BitVec.ofNat 64 (nblk - k) - 1#64) 0#64 =
          decide (k + 1 < nblk) := by
        rw [hsub1, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          bv64_ne_const_iff (nblk - (k + 1)) 0
            (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnblkLt) (by decide),
          decide_sub_ne_zero]
      rw [hne1]; refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hk1 : k + 1 < nblk := of_decide_eq_true hmore
        refine hL (nblk - 1 - (k + 1)) _ m'' _ (hremN ▸ dec_sub1_lt hk1) ⟨k + 1, hk1, rfl,
          by rw [bv64_add_assoc_ofNat, ← Nat.mul_succ], hsub1, hm'', ?_⟩
        have hs := doWhileLeak_step (tr₀ ++ [.branch true]) 0 k nblk blkBody hk1
        simp only [Nat.zero_add] at hs
        rw [htr'', htr', decide_eq_true hk1]
        simpa only [List.append_assoc] using hs
      · have hnotlt : ¬k + 1 < nblk := of_decide_eq_false hdone
        have heq : k + 1 = nblk := Nat.le_antisymm hk (Nat.le_of_not_lt hnotlt)
        refine hB () m'' _ ⟨hm'', ?_⟩
        have hl := doWhileLeak_last (tr₀ ++ [.branch true]) 0 k nblk blkBody heq
        simp only [Nat.zero_add] at hl
        rw [htr'', htr', decide_eq_false hnotlt]
        simpa only [hhasBlk, blkTr, Nat.ne_of_gt hnblkPos, ite_false, List.append_assoc] using hl
    · have hnblk0 : nblk = 0 := Classical.not_not.mp (of_decide_eq_false hnoBlk)
      exact hTail () m _ ⟨hm, by simp [blkTr, hnblk0]⟩

/-- 14b. SmoothCT `Func.IsCT` for `$gcm_ghash_feed`. -/
theorem gcmGhashFeed_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64 × Nat × BitVec 64) (Sec := Mem 64)
      aesGcmCtEnv gcmGhashFeedFn.body (fun (a, h, d, n, t) _ => (a, h, d, BitVec.ofNat 64 n, t, ()))
      (fun _ m => m)
      (fun (a, h, d, n, t) m => n < 2 ^ 64 ∧
        ∃ R, (region a 16 ⋆ region h 16 ⋆ region d n ⋆ region t 32 ⋆ R) m)
      (fun (a, h, d, n, t) => gcmGhashFeedLeak a h d n t) := by
  rintro ⟨a, h, d, n, t⟩ m tr₀ ⟨hnLt, R, hm⟩
  exact gcmGhashFeed_ct_sound (a, h, d, BitVec.ofNat 64 n, t, ()) m tr₀ _ _
    ⟨n, R, hnLt, rfl, hm, fun _ _ => rfl⟩

/-- 14c. Two-run noninterference for `$gcm_ghash_feed`. -/
theorem gcmGhashFeed_noninterference (acc16 h16 data : BitVec 64) (n : Nat)
    (tmp32 : BitVec 64) {m₁ m₂ : Mem 64}
    (hv₁ : n < 2 ^ 64 ∧ ∃ R, (region acc16 16 ⋆ region h16 16 ⋆ region data n ⋆
      region tmp32 32 ⋆ R) m₁)
    (hv₂ : n < 2 ^ 64 ∧ ∃ R, (region acc16 16 ⋆ region h16 16 ⋆ region data n ⋆
      region tmp32 32 ⋆ R) m₂) :
    ∃ L : LeakTrace,
      gcmGhashFeedFn.body.wpGen ObsSem.ct aesGcmCtEnv
        (acc16, h16, data, BitVec.ofNat 64 n, tmp32, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      gcmGhashFeedFn.body.wpGen ObsSem.ct aesGcmCtEnv
        (acc16, h16, data, BitVec.ofNat 64 n, tmp32, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (acc16, h16, data, n, tmp32)) gcmGhashFeed_isCT hv₁ hv₂

/-- 14d. Conjoined functional + DOIT CT theorem for `$gcm_ghash_feed`. -/
theorem gcmGhashFeed_wp_and_ct (acc16 h16 data tmp32 : BitVec 64)
    (acc h : GhashBlock) (dataBs oldTmp : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hnLt : dataBs.length < 2 ^ 64) (hold : oldTmp.length = 32)
    (hm : (Eq (acc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
      Eq (dataBs.At data) ⋆ Eq (oldTmp.At tmp32) ⋆ R) m) :
    gcmGhashFeedFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesGcmEnv).Prod aesGcmCtEnv)
      (acc16, h16, data, BitVec.ofNat 64 dataBs.length, tmp32, ()) m ((), [])
      (fun _ m' wt =>
        (∃ newTmp : List UInt8, newTmp.length = 32 ∧
          (Eq ((ghashPadded h acc dataBs).toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
            Eq (dataBs.At data) ⋆ Eq (newTmp.At tmp32) ⋆ R) m') ∧
        wt.2 = gcmGhashFeedLeak acc16 h16 data dataBs.length tmp32)
      (fun _ _ _ _ _ => False) :=
  wp_and_ct_of gcmGhashFeedFn_wf
    (gcmGhashFeedFn_wp aesGcmEnv (fun _ _ _ _ h => h)
      (acc16, h16, data, BitVec.ofNat 64 dataBs.length, tmp32, ()) m _
      (fun _ _ _ _ => False)
      ⟨acc, h, dataBs, oldTmp, R, hnLt, hold, rfl, hm, fun newTmp _ hl hm' => ⟨newTmp, hl, hm'⟩⟩)
    (gcmGhashFeed_isCT (acc16, h16, data, dataBs.length, tmp32) m [] ⟨hnLt, R,
      eq_At_to_region4 (ghashBlock_toBytes_length _) (ghashBlock_toBytes_length _) rfl hold hm⟩)

theorem region144_split (j0_ws : BitVec 64) :
    region j0_ws 144 = (region j0_ws 16 ⋆ region (j0_ws + 16) 64 ⋆ region (j0_ws + 80) 64) := by
  have s1 := region_split (a := j0_ws) (n1 := 16) (n2 := 128) (by decide)
  have s2 := region_split (a := j0_ws + 16) (n1 := 64) (n2 := 64) (by decide)
  rw [show (16 + 128 : Nat) = 144 from rfl] at s1
  rw [show (64 + 64 : Nat) = 128 from rfl, BitVec.add_assoc,
    show (16 : BitVec 64) + 64#64 = 80 from rfl] at s2
  rw [s1, show (16#64 : BitVec 64) = 16 from rfl, s2, ← sep_assoc]

private theorem gcmGctrCore_init_ct {j0_ws144 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region j0_ws144 144 ⋆ R) m) :
    ∃ (v0 : BitVec 64) (v8 v12 : BitVec 32),
      loadVal m i64 j0_ws144 = some v0 ∧ loadVal m i32 (j0_ws144 + 8) = some v8 ∧
      loadVal m i32 (j0_ws144 + 12) = some v12 ∧
      let in64 := j0_ws144 + 16; let m1 := storeMem m i64 in64 v0
      let m2 := storeMem m1 i32 (in64 + 8) v8; let m3 := storeMem m2 i64 (in64 + 16) 0#64
      let m4 := storeMem m3 i64 (in64 + 24) 0#64; let m5 := storeMem m4 i64 (in64 + 32) 0#64
      let m6 := storeMem m5 i64 (in64 + 40) 0#64; let m7 := storeMem m6 i64 (in64 + 48) 0#64
      storeOk m i64 in64 ∧ storeOk m1 i32 (in64 + 8) ∧ storeOk m2 i64 (in64 + 16) ∧
      storeOk m3 i64 (in64 + 24) ∧ storeOk m4 i64 (in64 + 32) ∧ storeOk m5 i64 (in64 + 40) ∧
      storeOk m6 i64 (in64 + 48) ∧ storeOk m7 i64 (in64 + 56) ∧
      (region j0_ws144 144 ⋆ R) (storeMem m7 i64 (in64 + 56) 0#64) := by
  obtain ⟨v0, hv0⟩ := load_region_bits (b := 8) (by decide) (off := 0) (by decide) (by decide) hm
  obtain ⟨v8, hv8⟩ := load_region_bits (b := 4) (by decide) (off := 8) (by decide) (by decide) hm
  obtain ⟨v12, hv12⟩ := load_region_bits (b := 4) (by decide) (off := 12) (by decide) (by decide) hm
  simp only [BitVec.add_zero] at hv0
  have stI := fun (b : Nat) {v : BitVec (8 * b)} {off : Nat} {m' : Mem 64}
      (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64) (hoff : 16 + off + b ≤ 144)
      (h' : (region j0_ws144 144 ⋆ R) m') =>
    store_region_bits (b := b) v hb (off := 16 + off) hoff (by decide) h'
  obtain ⟨ok16, hm1⟩ := stI 8 (v := v0) (off := 0) (by decide) (by decide) hm
  obtain ⟨ok24, hm2⟩ := stI 4 (v := v8) (off := 8) (by decide) (by decide) hm1
  obtain ⟨ok32, hm3⟩ := stI 8 (v := 0#64) (off := 16) (by decide) (by decide) hm2
  obtain ⟨ok40, hm4⟩ := stI 8 (v := 0#64) (off := 24) (by decide) (by decide) hm3
  obtain ⟨ok48, hm5⟩ := stI 8 (v := 0#64) (off := 32) (by decide) (by decide) hm4
  obtain ⟨ok56, hm6⟩ := stI 8 (v := 0#64) (off := 40) (by decide) (by decide) hm5
  obtain ⟨ok64, hm7⟩ := stI 8 (v := 0#64) (off := 48) (by decide) (by decide) hm6
  obtain ⟨ok72, hm8⟩ := stI 8 (v := 0#64) (off := 56) (by decide) (by decide) hm7
  simp only [Nat.add_zero, ← bv64_add_assoc_ofNat] at ok16 ok24 ok32 ok40 ok48 ok56 ok64 ok72
  simp only [Nat.add_zero, ← bv64_add_assoc_ofNat] at hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8
  exact ⟨v0, v8, v12, hv0, hv8, hv12, ok16, ok24, ok32, ok40, ok48, ok56, ok64, ok72, hm8⟩

/-- Shared `ObsSem.ct` proof for `$gcm_gctr_core` covering both disjoint and exact in-place. -/
theorem gcmGctrCore_ct_gen {Γ : WpEnvG LeakTrace} (href : aesGcmCtEnv.Refines Γ)
    (out inp rk_buf j0_ws144 : BitVec 64) (n midN : Nat) (Rest : Mem 64 → Prop)
    {m : Mem 64} {tr₀ : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    (hnLt : n < 2 ^ 64) (hge1 : 1 ≤ midN) (hle32 : midN ≤ 32)
    (hInp : ∀ {mL : Mem 64},
      (region out n ⋆ Rest ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws144 144) mL →
      ∀ off, off + 1 ≤ n → ∃ bi : BitVec 8, loadVal mL i8 (inp + BitVec.ofNat 64 off) = some bi)
    (hm : (region out n ⋆ Rest ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws144 144) m)
    (hQ : ∀ m', (region out n ⋆ Rest ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws144 144) m' →
      Q () m' (tr₀ ++ gcmGctrCoreLeak out inp n rk_buf j0_ws144 midN)) :
    Func.wpGen ObsSem.ct Γ gcmGctrCoreFn.body
      (out, inp, BitVec.ofNat 64 n, rk_buf, j0_ws144, BitVec.ofNat 64 midN, ()) m tr₀ Q X := by
  let Inv : Mem 64 → Prop :=
    region out n ⋆ Rest ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws144 144
  dsimp only [Func.wpGen, gcmGctrCoreFn, gcmGctrCoreBody]; t_ct_unfold
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    bv64_eq_const_iff n 0 hnLt (by decide)]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    simpa [gcmGctrCoreLeak, List.append_assoc] using hQ m hm
  · have hdec0 : decide (n = 0) = false := decide_eq_false (Nat.ne_of_gt hpos)
    rw [hdec0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    obtain ⟨v0, v8, v12, hv0, hv8, hv12, ok16, ok24, ok32, ok40, ok48, ok56, ok64, ok72, hm8⟩ :=
      gcmGctrCore_init_ct (fperm% hm : (region j0_ws144 144 ⋆
        (region out n ⋆ Rest ⋆ region rk_buf (64 * (midN + 2)))) m)
    refine ⟨v0, hv0, v8, hv8, v12, hv12, ok16, ok24, ok32, ok40, ok48, ok56, ok64, ok72, ?_⟩
    let in64 := j0_ws144 + 16; let out64 := j0_ws144 + 80
    let trPre : LeakTrace := tr₀ ++
      [.branch false, .load i64 j0_ws144, .load i32 (j0_ws144 + 8), .load i32 (j0_ws144 + 12),
       .store i64 in64, .store i32 (in64 + 8), .store i64 (in64 + 16), .store i64 (in64 + 24),
       .store i64 (in64 + 32), .store i64 (in64 + 40), .store i64 (in64 + 48),
       .store i64 (in64 + 56)]
    let nChunks := (n + 15) / 16
    have hnChunksPos : 0 < nChunks :=
      Nat.div_pos (Nat.le_trans (by decide) (Nat.add_le_add_right hpos 15)) (by decide)
    let chunkBody : Nat → LeakTrace := fun k =>
      let off := 16 * k; let chunk := min (n - off) 16
      [.store i32 (in64 + 12), .call "aes_encrypt_4blocks_rounds"] ++
        aesEncrypt4RoundsLeak out64 rk_buf in64 midN ++
        doWhileLeak 0 chunk fun i =>
          [.load i8 ((inp + BitVec.ofNat 64 off) + BitVec.ofNat 64 i),
           .load i8 (out64 + BitVec.ofNat 64 i),
           .store i8 ((out + BitVec.ofNat 64 off) + BitVec.ofNat 64 i)]
    refine wpGen_ct_loop_break_group
      (fun () m' tr' => Inv m' ∧ tr' = trPre ++ doWhileLeak 0 nChunks chunkBody)
      (fun remN (op, ip, rem, cctr, ()) m' tr' => ∃ k : Nat, k < nChunks ∧
        remN = nChunks - 1 - k ∧ op = out + BitVec.ofNat 64 (16 * k) ∧
        ip = inp + BitVec.ofNat 64 (16 * k) ∧ rem = BitVec.ofNat 64 (n - 16 * k) ∧
        Inv m' ∧ tr' = trPre ++ iterLeak 0 k fun j =>
          chunkBody j ++ [.branch (decide (j + 1 < nChunks))])
      (fun _ () m' tr' ⟨hm', htr'⟩ => by
        dsimp only [Blocks.get_here]; t_ct_unfold
        have hr0 : (n == 0) = false := decide_eq_false (Nat.ne_of_gt hpos)
        simpa [htr', gcmGctrCoreLeak, trPre, in64, out64, nChunks, chunkBody, hr0,
          Nat.ne_of_gt hpos, List.append_assoc] using hQ m' hm')
      ?_ (fun B L _ hL => by
        t_ct_unfold
        refine hL (nChunks - 1) (out, inp, BitVec.ofNat 64 n, bswapBits v12, ()) _ _
          ⟨0, hnChunksPos, rfl, by simp, by simp, by simp, fperm% [Inv] hm8, ?_⟩
        simp [trPre, in64, iterLeak, List.append_assoc])
    rintro B L remN ⟨op, ip, rem, cctr, ⟨⟩⟩ m' tr' hB hL ⟨k, hk, hremN, rfl, rfl, rfl, hm', htr'⟩
    dsimp only [Blocks.get_here]; t_ct_unfold
    have hoffLt : 16 * k < n := mul16_lt_of_lt_ceil hk
    have hremPos : 0 < n - 16 * k := Nat.sub_pos_of_lt hoffLt
    have hremLt : n - 16 * k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnLt
    obtain ⟨okC, hmC⟩ := store_region_bits (b := 4) (bswapBits cctr) (by decide) (off := 28)
      (by decide) (by decide) (fperm% [Inv] hm' :
        (region j0_ws144 144 ⋆ (region out n ⋆ Rest ⋆ region rk_buf (64 * (midN + 2)))) m')
    rw [show (28#64 : BitVec 64) = 16#64 + 12#64 from rfl, ← BitVec.add_assoc] at okC hmC
    refine ⟨okC, ?_⟩
    have hmCall : (region out64 64 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region in64 64 ⋆
        (region j0_ws144 16 ⋆ region out n ⋆ Rest))
        (storeMem m' i32 (in64 + 12#64) (bswapBits cctr)) := by
      rw [region144_split j0_ws144] at hmC; exact fperm% hmC
    refine ct_call_inv Inv (aesEncrypt4RoundsLeak out64 rk_buf in64 midN)
      (href _ _ _ _ _ _ _ _ (by
        dsimp only [vals, Arg.val]
        exact ⟨midN, _, hge1, hle32, rfl, hmCall, fun m2 hm2 => ⟨by
          dsimp only [Inv]; rw [region144_split j0_ws144]; exact fperm% hm2, rfl⟩⟩))
      fun () m2 hm2 => ?_
    t_ct_unfold; let ch := min (n - 16 * k) 16
    have hchPos : 0 < ch := Nat.lt_min.mpr ⟨hremPos, by decide⟩
    have hchLt : ch < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hremLt
    have hlt := bv64_ult_const_iff (n - 16 * k) 16 hremLt (by decide)
    simp only [hlt]
    have hchEq : (if decide (n - 16 * k < 16) = true
        then BitVec.ofNat 64 (n - 16 * k) else 16#64) = BitVec.ofNat 64 ch := by
      by_cases h : n - 16 * k < 16 <;>
        simp [ch, h, Nat.min_eq_left, Nat.min_eq_right, Nat.le_of_lt, Nat.le_of_not_lt]
    simp only [hchEq]
    have hchNe0 : BitVec.ofNat 64 ch ≠ 0#64 := bv64_ne_zero_of_pos hchPos hchLt
    let xlpBody : Nat → LeakTrace := fun i =>
      [.load i8 ((inp + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 i),
       .load i8 (out64 + BitVec.ofNat 64 i),
       .store i8 ((out + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 i)]
    refine wpGen_ct_doWhile_u64 Inv (BitVec.ofNat 64 ch) (fun _ => ()) xlpBody hchNe0 hm2 ?_
      (fun _ _ hL2 => by t_ct_unfold; exact hL2) ?_
    · intro _ m3 hm3; dsimp only [Blocks.get_here]; t_ct_unfold
      have hremSub : BitVec.ofNat 64 (n - 16 * k) - BitVec.ofNat 64 ch =
          BitVec.ofNat 64 (n - 16 * k - ch) := bv64_sub_ofNat (Nat.min_le_left _ _) hremLt
      have hmore : CmpOp.ne.evalBits (BitVec.ofNat 64 (n - 16 * k) - BitVec.ofNat 64 ch) 0#64 =
          decide (k + 1 < nChunks) := by
        rw [hremSub, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          bv64_ne_const_iff (n - 16 * k - ch) 0
            (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hremLt) (by decide),
          decide_sub_min16_ne_zero]
      rw [hmore]; refine ⟨fun hlt => ?_, fun hdone => ?_⟩
      · have hk1 : k + 1 < nChunks := of_decide_eq_true hlt
        have hch16' : ch = 16 := Nat.min_eq_right (Nat.le_of_lt (sub16_gt_of_lt_ceil hk1))
        have hrem16 : n - 16 * k - ch = n - 16 * (k + 1) := by
          rw [hch16', Nat.sub_sub, ← Nat.mul_succ]
        refine hL (nChunks - 1 - (k + 1)) _ m3 _ (hremN ▸ dec_sub1_lt hk1)
          ⟨k + 1, hk1, rfl,
           by rw [hch16', bv64_add_assoc_ofNat, ← Nat.mul_succ],
           by rw [hch16', bv64_add_assoc_ofNat, ← Nat.mul_succ],
           by rw [hremSub, hrem16], hm3, ?_⟩
        have hs := doWhileLeak_step trPre 0 k nChunks chunkBody hk1
        simp only [Nat.zero_add] at hs
        rw [htr']
        simpa only [chunkBody, xlpBody, in64, ch, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hchLt, BitVec.ofNat_eq_ofNat, decide_eq_true hk1,
          List.append_assoc, List.cons_append, List.nil_append] using hs
      · have hnotlt : ¬k + 1 < nChunks := of_decide_eq_false hdone
        have heq : k + 1 = nChunks := Nat.le_antisymm hk (Nat.le_of_not_lt hnotlt)
        refine hB () m3 _ ⟨hm3, ?_⟩
        have hl := doWhileLeak_last trPre 0 k nChunks chunkBody heq
        simp only [Nat.zero_add] at hl
        rw [htr']
        simpa only [chunkBody, xlpBody, in64, ch, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hchLt, BitVec.ofNat_eq_ofNat, decide_eq_false hnotlt,
          List.append_assoc, List.cons_append, List.nil_append] using hl
    · intro _ _ i mL trL hi hmL hkX
      have hi' : i < ch := by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hchLt] using hi
      have hmJ : (region j0_ws144 144 ⋆ (region out n ⋆ Rest ⋆
          region rk_buf (64 * (midN + 2)))) mL := fperm% [Inv] hmL
      have hmOut : (region out n ⋆ (Rest ⋆ region rk_buf (64 * (midN + 2)) ⋆
          region j0_ws144 144)) mL := fperm% [Inv] hmL
      have hoffI : 16 * k + i + 1 ≤ n :=
        Nat.add_assoc (16 * k) i 1 ▸ Nat.add_comm (i + 1) (16 * k) ▸
          Nat.add_le_of_le_sub (Nat.le_of_lt hoffLt) (Nat.le_trans hi' (Nat.min_le_left _ _))
      obtain ⟨bi, hbi⟩ := hInp hmL (16 * k + i) hoffI
      obtain ⟨ki, hki⟩ := load_region_bits (b := 1) (by decide) (off := 80 + i)
        (Nat.add_assoc 80 i 1 ▸
          Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hi' (Nat.min_le_right _ _)) 80)
            (by decide))
        (by decide) hmJ
      rw [← bv64_add_assoc_ofNat inp (16 * k) i] at hbi
      rw [← bv64_add_assoc_ofNat j0_ws144 80 i] at hki
      dsimp only [Blocks.get_here]; t_ct_unfold
      obtain ⟨hok, hmL'⟩ := store_region_bits (b := 1) (bi ^^^ ki) (by decide) (off := 16 * k + i)
        hoffI (Nat.le_of_lt hnLt) hmOut
      rw [← bv64_add_assoc_ofNat out (16 * k) i] at hok hmL'
      exact ⟨bi, hbi, ki, hki, hok, hkX _ _ (fperm% [Inv] hmL')
        (by simp [xlpBody, out64, List.append_assoc])⟩

/-- 15a. CT soundness of `$gcm_gctr_core`. -/
theorem gcmGctrCore_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] []
      args m tr Q X → Func.wpGen ObsSem.ct aesGcmCtEnv gcmGctrCoreFn.body args m tr Q X := by
  rintro ⟨out, inp, len, rk_buf, j0_ws144, mid_rounds, ⟨⟩⟩ m tr₀ Q X
    ⟨n, midN, R, hnLt, hge1, hle32, rfl, rfl, hm, hQ⟩
  exact gcmGctrCore_ct_gen (fun _ _ _ _ _ _ _ _ h => h) out inp rk_buf j0_ws144 n midN
    (region inp n ⋆ R) hnLt hge1 hle32
    (fun hmL _ hoff => load_region_bits (b := 1) (by decide) hoff (Nat.le_of_lt hnLt)
      (fperm% hmL : (region inp n ⋆ (region out n ⋆ R ⋆
        region rk_buf (64 * (midN + 2)) ⋆ region j0_ws144 144)) _))
    (fperm% hm) (fun m' hm' => hQ m' (fperm% hm'))

/-- 15b. SmoothCT `Func.IsCT` for `$gcm_gctr_core`. -/
theorem gcmGctrCore_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × Nat × BitVec 64 × BitVec 64 × Nat)
      (Sec := Mem 64) aesGcmCtEnv gcmGctrCoreFn.body
      (fun (o, i, n, r, j, mN) _ => (o, i, BitVec.ofNat 64 n, r, j, BitVec.ofNat 64 mN, ()))
      (fun _ m => m)
      (fun (o, i, n, r, j, mN) m => n < 2 ^ 64 ∧ 1 ≤ mN ∧ mN ≤ 32 ∧
        ∃ R, (region o n ⋆ region i n ⋆ region r (64 * (mN + 2)) ⋆ region j 144 ⋆ R) m)
      (fun (o, i, n, r, j, mN) => gcmGctrCoreLeak o i n r j mN) := by
  rintro ⟨o, i, n, r, j, mN⟩ m tr₀ ⟨hn, h1, h32, R, hm⟩
  exact gcmGctrCore_ct_sound (o, i, BitVec.ofNat 64 n, r, j, BitVec.ofNat 64 mN, ()) m tr₀ _ _
    ⟨n, mN, R, hn, h1, h32, rfl, rfl, hm, fun _ _ => rfl⟩

/-- 15c. Two-run noninterference for `$gcm_gctr_core`. -/
theorem gcmGctrCore_noninterference (out inp : BitVec 64) (n : Nat)
    (rk_buf j0_ws144 : BitVec 64) (midN : Nat) {m₁ m₂ : Mem 64}
    (hv₁ : n < 2 ^ 64 ∧ 1 ≤ midN ∧ midN ≤ 32 ∧ ∃ R, (region out n ⋆ region inp n ⋆
      region rk_buf (64 * (midN + 2)) ⋆ region j0_ws144 144 ⋆ R) m₁)
    (hv₂ : n < 2 ^ 64 ∧ 1 ≤ midN ∧ midN ≤ 32 ∧ ∃ R, (region out n ⋆ region inp n ⋆
      region rk_buf (64 * (midN + 2)) ⋆ region j0_ws144 144 ⋆ R) m₂) :
    ∃ L : LeakTrace,
      gcmGctrCoreFn.body.wpGen ObsSem.ct aesGcmCtEnv
        (out, inp, BitVec.ofNat 64 n, rk_buf, j0_ws144, BitVec.ofNat 64 midN, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      gcmGctrCoreFn.body.wpGen ObsSem.ct aesGcmCtEnv
        (out, inp, BitVec.ofNat 64 n, rk_buf, j0_ws144, BitVec.ofNat 64 midN, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (out, inp, n, rk_buf, j0_ws144, midN)) gcmGctrCore_isCT hv₁ hv₂

/-- 15d. Conjoined functional + DOIT CT theorem for `$gcm_gctr_core`. -/
theorem gcmGctrCore_wp_and_ct (out inp rk_buf j0_ws144 : BitVec 64)
    (rk0 rkFin : AesBlock) (mid : List AesBlock) (iv12 oldOut inBs ws128 : List UInt8)
    (ctr0 : BitVec 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hmid1 : 1 ≤ mid.length) (hmid32 : mid.length ≤ 32) (hivL : iv12.length = 12)
    (hold : oldOut.length = inBs.length) (hinLt : inBs.length < 2 ^ 64)
    (hwsL : ws128.length = 128)
    (hm : (Eq (oldOut.At out) ⋆ Eq (inBs.At inp) ⋆
      word8Array rk_buf (encodeRks (rk0 :: (mid ++ [rkFin]))) ⋆
      Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ Eq (ws128.At (j0_ws144 + 16)) ⋆ R) m) :
    gcmGctrCoreFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesGcmEnv).Prod aesGcmCtEnv)
      (out, inp, BitVec.ofNat 64 inBs.length, rk_buf, j0_ws144, BitVec.ofNat 64 mid.length, ())
      m ((), [])
      (fun _ m' wt =>
        (∃ ws128' : List UInt8, ws128'.length = 128 ∧
          (Eq ((gctrWithRks (rk0 :: (mid ++ [rkFin])) iv12 ctr0 inBs).At out) ⋆
            Eq (inBs.At inp) ⋆ word8Array rk_buf (encodeRks (rk0 :: (mid ++ [rkFin]))) ⋆
            Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆
            Eq (ws128'.At (j0_ws144 + 16)) ⋆ R) m') ∧
        wt.2 = gcmGctrCoreLeak out inp inBs.length rk_buf j0_ws144 mid.length)
      (fun _ _ _ _ _ => False) := by
  have hrkLen : (encodeRks (rk0 :: (mid ++ [rkFin]))).length = 8 * (mid.length + 2) := by
    rw [encodeRks_length]; simp
  have hrkFit : 8 * (encodeRks (rk0 :: (mid ++ [rkFin]))).length ≤ 2 ^ 64 := by
    rw [hrkLen, ← Nat.mul_assoc]; exact mid64_le_u64 hmid32
  have h16L : (iv12 ++ u32ToBEBytes ctr0.toNat).length = 16 := by
    simp [hivL, u32ToBEBytes_length]
  have hmReg : (region out inBs.length ⋆ region inp inBs.length ⋆
      region rk_buf (64 * (mid.length + 2)) ⋆ region j0_ws144 144 ⋆ R) m := by
    have h1 := eq_At_to_region_sep hold (fperm% hm :
      (Eq (oldOut.At out) ⋆ (Eq (inBs.At inp) ⋆
        word8Array rk_buf (encodeRks (rk0 :: (mid ++ [rkFin]))) ⋆
        Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆
        Eq (ws128.At (j0_ws144 + 16)) ⋆ R)) m)
    have h2 := eq_At_to_region_sep rfl (fperm% h1 :
      (Eq (inBs.At inp) ⋆ (region out inBs.length ⋆
        word8Array rk_buf (encodeRks (rk0 :: (mid ++ [rkFin]))) ⋆
        Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆
        Eq (ws128.At (j0_ws144 + 16)) ⋆ R)) m)
    have h3 := word8Array_to_region_sep hrkFit (fperm% h2 :
      (word8Array rk_buf (encodeRks (rk0 :: (mid ++ [rkFin]))) ⋆
        (region out inBs.length ⋆ region inp inBs.length ⋆
        Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆
        Eq (ws128.At (j0_ws144 + 16)) ⋆ R)) m)
    rw [hrkLen, ← Nat.mul_assoc] at h3
    have h4 := eq_At_to_region_sep h16L (fperm% h3 :
      (Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆
        (region out inBs.length ⋆ region inp inBs.length ⋆
        region rk_buf (64 * (mid.length + 2)) ⋆
        Eq (ws128.At (j0_ws144 + 16)) ⋆ R)) m)
    have h5 := eq_At_to_region_sep hwsL (fperm% h4 :
      (Eq (ws128.At (j0_ws144 + 16)) ⋆
        (region out inBs.length ⋆ region inp inBs.length ⋆
        region rk_buf (64 * (mid.length + 2)) ⋆ region j0_ws144 16 ⋆ R)) m)
    rw [region_split (a := j0_ws144) (n1 := 16) (n2 := 128) (by decide)]; exact fperm% h5
  exact wp_and_ct_of gcmGctrCoreFn_wf
    (gcmGctrCoreFn_wp aesGcmEnv (fun _ _ _ _ h => h) _ m _ (fun _ _ _ _ => False)
      ⟨rk0, rkFin, mid, iv12, oldOut, inBs, ws128, ctr0, R, hmid1, hmid32, rfl, hivL, hold,
        hinLt, rfl, hwsL, hm, fun ws128' _ hl hm' => ⟨ws128', hl, hm'⟩⟩)
    (gcmGctrCore_isCT (out, inp, inBs.length, rk_buf, j0_ws144, mid.length) m []
      ⟨hinLt, hmid1, hmid32, R, hmReg⟩)


end LeanQbe.T.Examples.Crypto.AesGcm

end
