/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.CtxProofs
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import Kraken.Mem

/-!
# Full Non-Vacuous `ObsSem.ct` `ModuleOkG`, `Func.IsCT`, & Witnesses (`Sha512.CtxProofsCt`)

Closes every `SHA512_CTX` / `SHA384_Final` / `sha512_ctx_store_be_n` / `HKDF_extract_sha512`
`ObsSem.ct` obligation with zero `False` preconditions (`<= std3`, `0` sorry):
1. `Sha512Ctx208CtMem`: abstracts secret `h[8]` (`64`B) and `p[128]` (`128`B) as `region` while
   tracking public metadata `(num, md_len, bytes_so_far_high, bytes_so_far_low)`.
2. Genuine `ObsSem.ct` proofs for `OPENSSL_cleanse`, `SHA512_Init`, `SHA384_Init`,
   `sha512_ctx_store_be_n`, `SHA512_Update`, `SHA512_Final`, `SHA384_Final`, and
   `HKDF_extract_sha512` (with optional `out_len == NULL`), plus closed
   `sha512CtxMod_ct_ok : ModuleOkG ObsSem.ct sha512CtxCtEnv sha512CtxMod`.
3. `Func.IsCT`, 2-run `ct_noninterference`, and concrete non-vacuity witnesses for
   `sha512_ctx_store_be_n`, `SHA512_Update`, `SHA512_Final`, and `SHA384_Final`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512.Ctx

open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open Std.ExtHashMap

/-! ## 1. Scalar Load/Store Helpers & `Sha512Ctx208CtMem` -/

private theorem loadVal_scalar_ct {t : Ty} {w : Nat} (ht : t = Ty.bits w) {b : Nat}
    (hb : t.bytes = b) (hb8 : 8 * b = w) (hfit : b ≤ 2 ^ 64) {a : BitVec 64} (v : BitVec w)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bytes a (Int.toBytes b v.toInt) ⋆ R) m) :
    loadVal m t a = some (ht ▸ v) := by
  subst ht; subst hb
  have hlen : (Int.toBytes (Ty.bits w).bytes v.toInt).length = (Ty.bits w).bytes :=
    Int.toBytes_length _ _
  have hld := Mem.loadInt_sep (Int.toBytes (Ty.bits w).bytes v.toInt) a (Ty.bits w).bytes R m
    hm hlen hfit
  simp only [loadVal, hld, Option.bind_some, ofBits]; congr 1
  exact BitVec.ofInt_ofBytes_toBytes w (Ty.bits w).bytes hb8.symm v

private theorem store_scalar_ct {t : Ty} {w : Nat} (ht : t = Ty.bits w) {b : Nat}
    (hb : t.bytes = b) (hb8 : 8 * b = w) {a : BitVec 64} {bs : List UInt8} (v : BitVec w)
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length = b) (hfit : b ≤ 2 ^ 64)
    (hm : (bytes a bs ⋆ R) m) :
    storeOk m t a ∧ (bytes a (Int.toBytes b v.toInt) ⋆ R) (storeMem m t a (ht ▸ v)) := by
  subst ht
  have hlen' : bs.length = (Ty.bits w).bytes := hlen.trans hb.symm
  have hfit' : (Ty.bits w).bytes ≤ 2 ^ 64 := hb.symm ▸ hfit
  have hld := Mem.loadInt_sep bs a (Ty.bits w).bytes R m hm hlen' hfit'
  refine ⟨⟨_, hld⟩, ?_⟩
  have hst := Mem.storeInt_sep a (Ty.bits w).bytes bs R m ⟨hm, hlen'⟩ v.toInt
  dsimp only [storeMem, toBits, bytes]
  rw [hb, show ((v.setWidth (8 * b)).toInt) = v.toInt by rw [hb8, BitVec.setWidth_eq]]
  simpa [hb] using hst

private theorem bv64_shl3_eq (i : Nat) (hi : i < 2 ^ 61) :
    BitVec.ofNat 64 i <<< (BitVec.toNat (3 : BitVec 64) % 64) = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [show BitVec.toNat (3 : BitVec 64) % 64 = 3 from rfl, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]

private theorem bv64_sub_nat_ct (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem sep_ct_split1 {A B C D E F G H I1 I2 J : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ (I1 ⋆ I2) ⋆ F ⋆ G ⋆ H ⋆ J)) m) :
    (I2 ⋆ F ⋆ (I1 ⋆ B ⋆ C ⋆ D ⋆ A ⋆ E ⋆ G ⋆ H ⋆ J)) m := sep_ac h

private theorem sep_ct_unsplit1 {A B C D E F G H I1 I2 J : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (I2 ⋆ B ⋆ I1 ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ J)) m) :
    (C ⋆ (I1 ⋆ I2) ⋆ G ⋆ H ⋆ (A ⋆ D ⋆ E ⋆ F ⋆ B ⋆ J)) m := sep_ac h

private theorem sep_ct_split2 {A B C D E F G H I1 I2 I3 J : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ (I1 ⋆ (I2 ⋆ I3)) ⋆ F ⋆ G ⋆ H ⋆ J)) m) :
    (I2 ⋆ F ⋆ (I1 ⋆ I3 ⋆ B ⋆ C ⋆ D ⋆ A ⋆ E ⋆ G ⋆ H ⋆ J)) m := sep_ac h

private theorem sep_ct_unsplit2 {A B C D E F G H I1 I2 I3 J : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (I2 ⋆ B ⋆ I1 ⋆ I3 ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ J)) m) :
    ((C ⋆ A ⋆ D ⋆ E ⋆ F ⋆ (I1 ⋆ (I2 ⋆ I3))) ⋆ B ⋆ G ⋆ H ⋆ J) m := sep_ac h

private theorem sep_ct_splitD {A B C D E F G H I1 I2 J : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ F ⋆ G ⋆ H ⋆ (I1 ⋆ I2) ⋆ J)) m) :
    ((A ⋆ E ⋆ F ⋆ G ⋆ H ⋆ B) ⋆ I2 ⋆ C ⋆ D ⋆ (I1 ⋆ J)) m := sep_ac h

private theorem sep_ct_unsplitD {A B C D E F G H I1 I2 J : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ E ⋆ F ⋆ G ⋆ H ⋆ B) ⋆ I2 ⋆ C ⋆ D ⋆ (I1 ⋆ J)) m) :
    ((A ⋆ E ⋆ F ⋆ G ⋆ H ⋆ B) ⋆ (I1 ⋆ I2) ⋆ C ⋆ D ⋆ J) m := sep_ac h

private theorem sep_ct_fin1 {I1 I2 I3 O S N M Hi Lo K W R : Mem 64 → Prop} {m : Mem 64}
    (h : ((I1 ⋆ (I2 ⋆ I3)) ⋆ (O ⋆ S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ K ⋆ W ⋆ R)) m) :
    (I2 ⋆ (I1 ⋆ I3 ⋆ O ⋆ S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ K ⋆ W ⋆ R)) m := sep_ac h

private theorem sep_ct_fin1_back {I1 I2 I3 O S N M Hi Lo K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (I2 ⋆ (I1 ⋆ I3 ⋆ O ⋆ S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ K ⋆ W ⋆ R)) m) :
    (O ⋆ (S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ (I1 ⋆ (I2 ⋆ I3))) ⋆ K ⋆ W ⋆ R) m := sep_ac h

private theorem sep_ct_fin2 {I1 I2 O S N M Hi Lo K W R : Mem 64 → Prop} {m : Mem 64}
    (h : ((I1 ⋆ I2) ⋆ (O ⋆ S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ K ⋆ W ⋆ R)) m) :
    (I2 ⋆ (I1 ⋆ O ⋆ S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ K ⋆ W ⋆ R)) m := sep_ac h

private theorem sep_ct_fin2_back {I1 I2 O S N M Hi Lo K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (I2 ⋆ (I1 ⋆ O ⋆ S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ K ⋆ W ⋆ R)) m) :
    (O ⋆ (S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ (I1 ⋆ I2)) ⋆ K ⋆ W ⋆ R) m := sep_ac h

private theorem sep_ct_fin_z112 {I1 I2 O S N M Hi Lo K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ (S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ (I1 ⋆ I2)) ⋆ K ⋆ W ⋆ R) m) :
    (I1 ⋆ (I2 ⋆ O ⋆ S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ K ⋆ W ⋆ R)) m := sep_ac h

private theorem sep_ct_fin_z112_back {I1 I2 O S N M Hi Lo K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (I1 ⋆ (I2 ⋆ O ⋆ S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ K ⋆ W ⋆ R)) m) :
    (O ⋆ (S ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ (I1 ⋆ I2)) ⋆ K ⋆ W ⋆ R) m := sep_ac h

/-- Constant-time spatial predicate for 208B `SHA512_CTX`: secret `h[8]` (`64`B) and `p[128]`
(`128`B) are abstracted as opaque `region`s while public metadata `(num, md, hi, lo)` is exact. -/
@[expose] public def Sha512Ctx208CtMem (sha : BitVec 64) (num md : BitVec 16)
    (hi : BitVec 32) (lo : BitVec 64) : Mem 64 → Prop :=
  region sha 64 ⋆
  bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
  bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆
  bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆
  bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆
  region (sha + 80) 128

public theorem sha512Ctx208CtMem_to_region {sha : BitVec 64} {num md : BitVec 16}
    {hi : BitVec 32} {lo : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Sha512Ctx208CtMem sha num md hi lo ⋆ R) m) : (region sha 208 ⋆ R) m := by
  dsimp only [Sha512Ctx208CtMem] at hm
  have r1 := sep_bytes_to_region (a := sha + 64) (n := 2) (Int.toBytes_length 2 _)
    (R := region sha 64 ⋆ bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆
      bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆ bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆
      region (sha + 80) 128 ⋆ R) (sep_ac hm)
  have r2 := sep_bytes_to_region (a := sha + 66) (n := 2) (Int.toBytes_length 2 _)
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆
      bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆ region (sha + 80) 128 ⋆ R) (sep_ac r1)
  have r3 := sep_bytes_to_region (a := sha + 68) (n := 4) (Int.toBytes_length 4 _)
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆
      bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆ region (sha + 80) 128 ⋆ R) (sep_ac r2)
  have r4 := sep_bytes_to_region (a := sha + 72) (n := 8) (Int.toBytes_length 8 _)
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
      region (sha + 80) 128 ⋆ R) (sep_ac r3)
  rw [split_region208 sha]; exact sep_ac r4

/-- Public 96-bit byte counter overflow predicate for `SHA512_Update`. -/
@[expose] public def sha512CtxUpdateOvf (hi : BitVec 32) (lo len : BitVec 64) : Bool :=
  decide (2 ^ 96 ≤ hi.toNat * 2 ^ 64 + lo.toNat + len.toNat)

private theorem sha512Ctx_ovf_ct_iff (hi : BitVec 32) (lo len : BitVec 64) :
    (0x100000000#64).ule (BitVec.setWidth 64 hi +
      if (lo + len).ult len = true then (1 : BitVec 64) else (0 : BitVec 64)) =
      sha512CtxUpdateOvf hi lo len := by
  dsimp only [sha512CtxUpdateOvf]
  have hhi : (BitVec.setWidth 64 hi).toNat = hi.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hi.isLt (by decide))]
  have hlo : (lo + len).toNat = (lo.toNat + len.toNat) % 2 ^ 64 := BitVec.toNat_add lo len
  have hhiLt : hi.toNat < 2 ^ 32 := hi.isLt
  have hloLt : lo.toNat < 2 ^ 64 := lo.isLt
  have hlenLt : len.toNat < 2 ^ 64 := len.isLt
  by_cases hc : lo.toNat + len.toNat < 2 ^ 64
  · have hult : (lo + len).ult len = false := by
      simp [BitVec.ult, hlo, Nat.mod_eq_of_lt hc]
    have hzero : (BitVec.setWidth 64 hi + (0 : BitVec 64)).toNat = hi.toNat := by
      change (BitVec.setWidth 64 hi + 0#64).toNat = hi.toNat
      rw [BitVec.add_zero, hhi]
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.ule, hzero]
    rw [show (0x100000000#64).toNat = 2 ^ 32 from rfl,
      decide_eq_false (by omega), decide_eq_false (by omega)]
  · have hult : (lo + len).ult len = true := by
      simp [BitVec.ult, hlo]; omega
    have hsum : (BitVec.setWidth 64 hi + (1 : BitVec 64)).toNat = hi.toNat + 1 := by
      change (BitVec.setWidth 64 hi + 1#64).toNat = hi.toNat + 1
      rw [BitVec.toNat_add, hhi, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    simp only [hult, ↓reduceIte, BitVec.ule, hsum]
    rw [show (0x100000000#64).toNat = 2 ^ 32 from rfl]
    by_cases hhi1 : 2 ^ 32 ≤ hi.toNat + 1
    · rw [decide_eq_true hhi1, decide_eq_true (by omega)]
    · rw [decide_eq_false hhi1, decide_eq_false (by omega)]

private theorem sha512Ctx_trunc_nhi_ct (hi : BitVec 32) (c : Bool) :
    BitVec.setWidth 32 (BitVec.setWidth 64 hi +
      if c = true then (1 : BitVec 64) else (0 : BitVec 64)) =
      if c = true then hi + 1#32 else hi := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change BitVec.setWidth 32 (BitVec.setWidth 64 hi + 0#64) = hi
    rw [BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans hi.isLt (by decide)), Nat.mod_eq_of_lt hi.isLt]
  · simp only [↓reduceIte]
    change BitVec.setWidth 32 (BitVec.setWidth 64 hi + 1#64) = hi + 1#32
    apply BitVec.eq_of_toNat_eq
    have hhi : (BitVec.setWidth 64 hi).toNat = hi.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hi.isLt (by decide))]
    have hhiLt : hi.toNat < 2 ^ 32 := hi.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, hhi, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : hi.toNat + 1 < 2 ^ 64), BitVec.toNat_add,
      show (1#32 : BitVec 32).toNat = 1 from rfl]

/-! ## 2. Exact Public-Only `LeakTrace`s & `SpecG LeakTrace` Contracts -/

@[expose] public def opensslCleanseLeak (buf len : BitVec 64) : LeakTrace :=
  [.call "sha512_memzero"] ++ sha512MemzeroLeak buf len

@[expose] public def sha512CtxInitLeak (sha : BitVec 64) : LeakTrace :=
  [.call "sha512_init_iv"] ++ sha512InitIvLeak sha ++
    [.store i16 (sha + 64), .store i16 (sha + 66), .store i32 (sha + 68), .store i64 (sha + 72)]

@[expose] public def sha384CtxInitLeak (sha : BitVec 64) : LeakTrace :=
  stores8 sha ++
    [.store i16 (sha + 64), .store i16 (sha + 66), .store i32 (sha + 68), .store i64 (sha + 72)]

@[expose] public def sha512CtxStoreBeNLeak (out st nwords : BitVec 64) : LeakTrace :=
  forLeak nwords.toNat fun i =>
    [.load i64 (st + BitVec.ofNat 64 (8 * i)), .store i64 (out + BitVec.ofNat 64 (8 * i))]

@[expose] public def sha512CtxUpdateAlignedLeak
    (c datA lenA kptr wptr : BitVec 64) : LeakTrace :=
  [.call "sha512_compress_blocks"] ++
    sha512CompressBlocksLeak c datA (lenA >>> (7 : Nat)) kptr wptr ++
  [.call "sha512_copy_bytes"] ++
    sha512CopyBytesLeak (c + 80) (datA + ((lenA >>> (7 : Nat)) <<< (7 : Nat))) (lenA &&& 127) ++
  [.store i16 (c + 64)]

@[expose] public def sha512CtxUpdate208Leak
    (c data len kptr wptr : BitVec 64) (num : BitVec 16) (hi : BitVec 32) (lo : BitVec 64) :
    LeakTrace :=
  [.load i16 (c + 64)] ++
  if 128 ≤ num.toNat then [.branch true]
  else
    [.branch false] ++
    if len = 0#64 then [.branch true]
    else
      [.branch false, .load i64 (c + 72), .load i32 (c + 68)] ++
      if sha512CtxUpdateOvf hi lo len = true then [.branch true]
      else
        [.branch false, .store i64 (c + 72), .store i32 (c + 68)] ++
        if num.toNat = 0 then
          [.branch true] ++ sha512CtxUpdateAlignedLeak c data len kptr wptr
        else
          let need := BitVec.ofNat 64 (128 - num.toNat)
          if need.toNat ≤ len.toNat then
            [.branch false, .branch true, .call "sha512_copy_bytes"] ++
              sha512CopyBytesLeak (c + 80 + BitVec.ofNat 64 num.toNat) data need ++
              [.store i16 (c + 64), .call "sha512_compress_w"] ++
              sha512CompressWLeak c (c + 80) kptr wptr ++
              sha512CtxUpdateAlignedLeak c (data + need) (len - need) kptr wptr
          else
            [.branch false, .branch false, .call "sha512_copy_bytes"] ++
              sha512CopyBytesLeak (c + 80 + BitVec.ofNat 64 num.toNat) data len ++
              [.store i16 (c + 64)]

@[expose] public def sha512CtxFinalFinishLeak
    (out sha kptr wptr : BitVec 64) (md : BitVec 16) : LeakTrace :=
  [.store i64 (sha + 80 + 112), .store i64 (sha + 80 + 120), .call "sha512_compress_w"] ++
    sha512CompressWLeak sha (sha + 80) kptr wptr ++
  [.call "sha512_ctx_store_be_n"] ++
    sha512CtxStoreBeNLeak out sha (BitVec.ofNat 64 (md.toNat / 8)) ++
  [.call "OPENSSL_cleanse"] ++ opensslCleanseLeak sha 208#64

@[expose] public def sha512CtxFinal208Leak
    (out sha kptr wptr : BitVec 64) (num md : BitVec 16) : LeakTrace :=
  [.load i16 (sha + 64)] ++
  if 128 ≤ num.toNat then [.branch true]
  else
    [.branch false, .load i16 (sha + 66)] ++
    if md.toNat ≠ 48 ∧ md.toNat ≠ 64 then [.branch false]
    else
      [.branch true, .load i32 (sha + 68), .load i64 (sha + 72),
        .store i8 (sha + 80 + BitVec.ofNat 64 num.toNat)] ++
      if num.toNat < 112 then
        [.branch true, .call "sha512_memzero"] ++
          sha512MemzeroLeak (sha + 80 + BitVec.ofNat 64 num.toNat + 1)
            (BitVec.ofNat 64 (111 - num.toNat)) ++
          sha512CtxFinalFinishLeak out sha kptr wptr md
      else
        [.branch false, .call "sha512_memzero"] ++
          sha512MemzeroLeak (sha + 80 + BitVec.ofNat 64 num.toNat + 1)
            (BitVec.ofNat 64 (127 - num.toNat)) ++
        [.call "sha512_compress_w"] ++ sha512CompressWLeak sha (sha + 80) kptr wptr ++
        [.call "sha512_memzero"] ++ sha512MemzeroLeak (sha + 80) 112#64 ++
        sha512CtxFinalFinishLeak out sha kptr wptr md

@[expose] public def sha384CtxFinal208Leak
    (out sha kptr wptr : BitVec 64) (num md : BitVec 16) : LeakTrace :=
  [.load i16 (sha + 64)] ++
  if 128 ≤ num.toNat then [.branch true]
  else
    [.branch false, .load i16 (sha + 66)] ++
    if md.toNat = 48 then
      [.branch true, .call "SHA512_Final"] ++ sha512CtxFinal208Leak out sha kptr wptr num md
    else [.branch false]

@[expose] public def hkdfExtractSha512CtxLeak
    (outKey outLen secret seclen salt slen : BitVec 64) : LeakTrace :=
  [.call "hmac_sha512"] ++ hmacSha512Leak outKey salt slen secret seclen (outKey + 64) ++
    (if slen.toNat < maxMsgBytes ∧ seclen.toNat < maxMsgBytes then
      if outLen = 0#64 then [.branch false, .branch false]
      else [.branch false, .branch true, .store i64 outLen]
    else [.branch true])

@[expose] public def opensslCleanseCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (buf, len, ()) m tr Q _ =>
    ctSpec (region buf len.toNat) (opensslCleanseLeak buf len) Q m tr

@[expose] public def sha512CtxInitCtSpec : SpecG LeakTrace [i64] [i32] :=
  fun (sha, ()) m tr Q _ =>
    ∃ R, (region sha 208 ⋆ R) m ∧
      ∀ m', (region sha 208 ⋆ R) m' → Q (1#32, ()) m' (tr ++ sha512CtxInitLeak sha)

@[expose] public def sha384CtxInitCtSpec : SpecG LeakTrace [i64] [i32] :=
  fun (sha, ()) m tr Q _ =>
    ∃ R, (region sha 208 ⋆ R) m ∧
      ∀ m', (region sha 208 ⋆ R) m' → Q (1#32, ()) m' (tr ++ sha384CtxInitLeak sha)

@[expose] public def sha512CtxStoreBeNCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (out, st, nwords, ()) m tr Q _ =>
    nwords.toNat ≤ 8 ∧
    ctSpec (region out (8 * nwords.toNat) ⋆ region st 64)
      (sha512CtxStoreBeNLeak out st nwords) Q m tr

@[expose] public def sha512CtxUpdate208CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64] [i32] :=
  fun (c, data, len, kptr, wptr, ()) m tr Q _ =>
    ∃ (num md : BitVec 16) (hi : BitVec 32) (lo : BitVec 64) (R : Mem 64 → Prop),
      if 128 ≤ num.toNat then
        (bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆ R) m ∧
        Q (0#32, ()) m (tr ++ sha512CtxUpdate208Leak c data len kptr wptr num hi lo)
      else if len = 0#64 then
        (Sha512Ctx208CtMem c num md hi lo ⋆ R) m ∧
        Q (1#32, ()) m (tr ++ sha512CtxUpdate208Leak c data len kptr wptr num hi lo)
      else if sha512CtxUpdateOvf hi lo len = true then
        (Sha512Ctx208CtMem c num md hi lo ⋆ R) m ∧
        Q (0#32, ()) m (tr ++ sha512CtxUpdate208Leak c data len kptr wptr num hi lo)
      else
        let lo1 := lo + len
        let hi1 := if lo1.ult len = true then hi + 1#32 else hi
        let num1 := BitVec.ofNat 16 ((num.toNat + len.toNat) % 128)
        (Sha512Ctx208CtMem c num md hi lo ⋆ region data len.toNat ⋆
          region kptr 640 ⋆ region wptr 128 ⋆ R) m ∧
        ∀ m', (Sha512Ctx208CtMem c num1 md hi1 lo1 ⋆ region data len.toNat ⋆
          region kptr 640 ⋆ region wptr 128 ⋆ R) m' →
          Q (1#32, ()) m' (tr ++ sha512CtxUpdate208Leak c data len kptr wptr num hi lo)

@[expose] public def sha512CtxFinal208CtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i32] :=
  fun (out, sha, kptr, wptr, ()) m tr Q _ =>
    ∃ (num md : BitVec 16) (hi : BitVec 32) (lo : BitVec 64) (R : Mem 64 → Prop),
      if 128 ≤ num.toNat then
        (bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆ R) m ∧
        Q (0#32, ()) m (tr ++ sha512CtxFinal208Leak out sha kptr wptr num md)
      else if md.toNat ≠ 48 ∧ md.toNat ≠ 64 then
        (bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆ R) m ∧
        Q (0#32, ()) m (tr ++ sha512CtxFinal208Leak out sha kptr wptr num md)
      else
        (region out md.toNat ⋆ Sha512Ctx208CtMem sha num md hi lo ⋆
          region kptr 640 ⋆ region wptr 128 ⋆ R) m ∧
        ∀ m', (region out md.toNat ⋆ region sha 208 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R) m' →
          Q (1#32, ()) m' (tr ++ sha512CtxFinal208Leak out sha kptr wptr num md)

@[expose] public def sha384CtxFinal208CtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i32] :=
  fun (out, sha, kptr, wptr, ()) m tr Q _ =>
    ∃ (num md : BitVec 16) (hi : BitVec 32) (lo : BitVec 64) (R : Mem 64 → Prop),
      if 128 ≤ num.toNat then
        (bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆ R) m ∧
        Q (0#32, ()) m (tr ++ sha384CtxFinal208Leak out sha kptr wptr num md)
      else if md.toNat ≠ 48 then
        (bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆ R) m ∧
        Q (0#32, ()) m (tr ++ sha384CtxFinal208Leak out sha kptr wptr num md)
      else
        (region out 48 ⋆ Sha512Ctx208CtMem sha num md hi lo ⋆
          region kptr 640 ⋆ region wptr 128 ⋆ R) m ∧
        ∀ m', (region out 48 ⋆ region sha 208 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R) m' →
          Q (1#32, ()) m' (tr ++ sha384CtxFinal208Leak out sha kptr wptr num md)

@[expose] public def hkdfExtractSha512CtxCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (outKey, outLen, secret, seclen, salt, slen, ()) m tr Q _ =>
    if slen.toNat < maxMsgBytes ∧ seclen.toNat < maxMsgBytes then
      ∃ R, (region outKey 1216 ⋆ (if outLen = 0#64 then emp else region outLen 8) ⋆
          region secret seclen.toNat ⋆ region salt slen.toNat ⋆ R) m ∧
        ∀ m', (region outKey 1216 ⋆ (if outLen = 0#64 then emp else region outLen 8) ⋆
          region secret seclen.toNat ⋆ region salt slen.toNat ⋆ R) m' →
          Q (1#32, ()) m' (tr ++ hkdfExtractSha512CtxLeak outKey outLen secret seclen salt slen)
    else Q (0#32, ()) m (tr ++ hkdfExtractSha512CtxLeak outKey outLen secret seclen salt slen)

/-- Closed 18-function `ObsSem.ct` environment for `sha512CtxMod` with zero `False` stubs. -/
@[expose] public def sha512CtxCtEnv : WpEnvG LeakTrace where
  call f as bs := match f, as, bs with
    | "OPENSSL_cleanse", [Ty.bits 64, Ty.bits 64], [] => opensslCleanseCtSpec
    | "SHA512_Init", [Ty.bits 64], [Ty.bits 32] => sha512CtxInitCtSpec
    | "SHA384_Init", [Ty.bits 64], [Ty.bits 32] => sha384CtxInitCtSpec
    | "SHA512_Update",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32] =>
        sha512CtxUpdate208CtSpec
    | "sha512_ctx_store_be_n", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CtxStoreBeNCtSpec
    | "SHA512_Final", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32] =>
        sha512CtxFinal208CtSpec
    | "SHA384_Final", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32] =>
        sha384CtxFinal208CtSpec
    | "HKDF_extract_sha512",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32] =>
        hkdfExtractSha512CtxCtSpec
    | f', as', bs' => sha512CtEnvFull.call f' as' bs'

public theorem sha512CtEnv_refines_ctx : sha512CtEnv.Refines sha512CtxCtEnv := by
  intro f as bs xs m tr Q X h
  dsimp only [sha512CtxCtEnv]
  split <;> try exact sha512CtEnv_refines_full f as bs xs m tr Q X h
  all_goals simp [sha512CtEnv] at h

private theorem sha512CtxCtEnv_call_memzero :
    sha512CtxCtEnv.call "sha512_memzero" [i64, i64] [] = sha512MemzeroCtSpec := rfl
private theorem sha512CtxCtEnv_call_initIv :
    sha512CtxCtEnv.call "sha512_init_iv" [i64] [] = sha512InitIvCtSpec := rfl
private theorem sha512CtxCtEnv_call_hmac :
    sha512CtxCtEnv.call "hmac_sha512" [i64, i64, i64, i64, i64, i64] [i64] =
      hmacSha512CtSpec := rfl
private theorem sha512CtxCtEnv_call_copy :
    sha512CtxCtEnv.call "sha512_copy_bytes" [i64, i64, i64] [] = sha512CopyBytesCtSpec := rfl
private theorem sha512CtxCtEnv_call_compW :
    sha512CtxCtEnv.call "sha512_compress_w" [i64, i64, i64, i64] [] = sha512CompressWCtSpec := rfl
private theorem sha512CtxCtEnv_call_compB :
    sha512CtxCtEnv.call "sha512_compress_blocks" [i64, i64, i64, i64, i64] [] =
      sha512CompressBlocksCtSpec := rfl
private theorem sha512CtxCtEnv_call_storeN :
    sha512CtxCtEnv.call "sha512_ctx_store_be_n" [i64, i64, i64] [] =
      sha512CtxStoreBeNCtSpec := rfl
private theorem sha512CtxCtEnv_call_cleanse :
    sha512CtxCtEnv.call "OPENSSL_cleanse" [i64, i64] [] = opensslCleanseCtSpec := rfl
private theorem sha512CtxCtEnv_call_final :
    sha512CtxCtEnv.call "SHA512_Final" [i64, i64, i64, i64] [i32] =
      sha512CtxFinal208CtSpec := rfl

/-! ## 3. `ObsSem.ct` Proofs for All 8 `SHA512_CTX` / `HKDF` Functions -/

public theorem opensslCleanse_ct :
    ∀ xs m tr Q X, opensslCleanseCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtxCtEnv opensslCleanseFn.body xs m tr Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, opensslCleanseFn]
  refine wpGen_ct_call_has (fun () m' tr' => (region buf len.toNat ⋆ R) m' ∧
      tr' = tr ++ opensslCleanseLeak buf len) ?_ (fun () m' tr' ⟨hm', htr'⟩ => by
        t_ct_unfold_raw; exact htr' ▸ hQ m' hm')
  rw [sha512CtxCtEnv_call_memzero]; dsimp only [vals, Arg.val]
  exact ⟨R, hm, fun _ h => ⟨h, by simp [opensslCleanseLeak, List.append_assoc]⟩⟩

public theorem sha512CtxInit_ct :
    ∀ xs m tr Q X, sha512CtxInitCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtxCtEnv sha512CtxInitFn.body xs m tr Q X := by
  rintro ⟨sha, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha512CtxInitFn]; rw [split_region208 sha] at hm
  refine wpGen_ct_call_has (fun () m1 tr1 => (region sha 64 ⋆ (region (sha + 64) 2 ⋆
      region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆ region (sha + 72) 8 ⋆ region (sha + 80) 128 ⋆
      R)) m1 ∧ tr1 = tr ++ [.call "sha512_init_iv"] ++ sha512InitIvLeak sha) ?_ ?_
  · rw [sha512CtxCtEnv_call_initIv]; dsimp only [vals, Arg.val]
    exact ⟨_, sep_ac hm, fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩
  · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; t_ct_unfold_raw
    have s1 := store_region_bits (b := 2) (base := sha + 64) (len := 2) (off := 0) 0#16
      (R := region sha 64 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆ region (sha + 72) 8 ⋆
        region (sha + 80) 128 ⋆ R) (by decide) (by decide) (by decide) (sep_ac hm1)
    have s2 := store_region_bits (b := 2) (base := sha + 66) (len := 2) (off := 0) 64#16
      (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 68) 4 ⋆ region (sha + 72) 8 ⋆
        region (sha + 80) 128 ⋆ R) (by decide) (by decide) (by decide) (sep_ac s1.2)
    have s3 := store_region_bits (b := 4) (base := sha + 68) (len := 4) (off := 0) 0#32
      (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 72) 8 ⋆
        region (sha + 80) 128 ⋆ R) (by decide) (by decide) (by decide) (sep_ac s2.2)
    have s4 := store_region_bits (b := 8) (base := sha + 72) (len := 8) (off := 0) 0#64
      (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
        region (sha + 80) 128 ⋆ R) (by decide) (by decide) (by decide) (sep_ac s3.2)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s1 s2 s3 s4
    refine ⟨s1.1, s2.1, s3.1, s4.1, ?_⟩
    simpa [sha512CtxInitLeak, List.append_assoc] using
      hQ _ (by rw [split_region208 sha]; exact sep_ac s4.2)

public theorem sha384CtxInit_ct :
    ∀ xs m tr Q X, sha384CtxInitCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtxCtEnv sha384CtxInitFn.body xs m tr Q X := by
  rintro ⟨sha, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha384CtxInitFn]; t_ct_unfold_raw; rw [split_region208 sha] at hm
  have s0 := store8_region_bits (b := 8) (by decide) (by decide) sha initState384Ctx.h0
    initState384Ctx.h1 initState384Ctx.h2 initState384Ctx.h3 initState384Ctx.h4 initState384Ctx.h5
    initState384Ctx.h6 initState384Ctx.h7
    (R := region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆ region (sha + 72) 8 ⋆
      region (sha + 80) 128 ⋆ R) (sep_ac hm)
  have s1 := store_region_bits (b := 2) (base := sha + 64) (len := 2) (off := 0) 0#16
    (R := region sha 64 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆ region (sha + 72) 8 ⋆
      region (sha + 80) 128 ⋆ R) (by decide) (by decide) (by decide) (sep_ac s0.2.2.2.2.2.2.2.2)
  have s2 := store_region_bits (b := 2) (base := sha + 66) (len := 2) (off := 0) 48#16
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 68) 4 ⋆ region (sha + 72) 8 ⋆
      region (sha + 80) 128 ⋆ R) (by decide) (by decide) (by decide) (sep_ac s1.2)
  have s3 := store_region_bits (b := 4) (base := sha + 68) (len := 4) (off := 0) 0#32
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 72) 8 ⋆
      region (sha + 80) 128 ⋆ R) (by decide) (by decide) (by decide) (sep_ac s2.2)
  have s4 := store_region_bits (b := 8) (base := sha + 72) (len := 8) (off := 0) 0#64
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
      region (sha + 80) 128 ⋆ R) (by decide) (by decide) (by decide) (sep_ac s3.2)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s1 s2 s3 s4
  refine ⟨s0.1, s0.2.1, s0.2.2.1, s0.2.2.2.1, s0.2.2.2.2.1, s0.2.2.2.2.2.1, s0.2.2.2.2.2.2.1,
    s0.2.2.2.2.2.2.2.1, s1.1, s2.1, s3.1, s4.1, ?_⟩
  simpa [sha384CtxInitLeak, stores8, List.append_assoc, BitVec.ofNat_eq_ofNat] using
    hQ _ (by rw [split_region208 sha]; exact sep_ac s4.2)

public theorem sha512CtxStoreBeN_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha512CtxStoreBeNCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha512CtxStoreBeNFn.body xs m tr Q X := by
  rintro ⟨out, st, nw, ⟨⟩⟩ m tr Q X ⟨hnw, R, hm, hQ⟩
  dsimp only [Func.wpGen, sha512CtxStoreBeNFn]
  let body (i : Nat) : LeakTrace :=
    [.load i64 (st + BitVec.ofNat 64 (8 * i)), .store i64 (out + BitVec.ofNat 64 (8 * i))]
  refine wpGen_ct_loop_break_group
    (Pexit := fun _ m' tr' => (region out (8 * nw.toNat) ⋆ region st 64 ⋆ R) m' ∧
      tr' = tr ++ sha512CtxStoreBeNLeak out st nw)
    (Inv := fun rem (iBv, ()) m' tr' => ∃ i, i ≤ nw.toNat ∧ rem = nw.toNat - i ∧
      iBv = BitVec.ofNat 64 i ∧ (region out (8 * nw.toNat) ⋆ region st 64 ⋆ R) m' ∧
      tr' = tr ++ iterLeak 0 i fun j => [.branch true] ++ body j)
    (fun _ _ m' tr' ⟨hm', htr'⟩ => by t_ct_unfold_raw; exact htr' ▸ hQ m' hm')
    (fun _ _ rem ⟨iBv, ⟨⟩⟩ m' tr' hB hL ⟨i, hi, hrem, hiBv, hm', htr'⟩ => by
      subst hiBv
      t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
      have hult : (BitVec.ofNat 64 i).ult nw = decide (i < nw.toNat) := by
        simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      rw [hult]
      by_cases hlt : i < nw.toNat
      · rw [decide_eq_true hlt]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        rw [bv64_shl3_eq i (by omega)]
        obtain ⟨v, hld⟩ := load_region_bits (b := 8) (base := st) (len := 64) (off := 8 * i)
          (R := region out (8 * nw.toNat) ⋆ R) (by decide) (by omega) (by decide) (sep_ac hm')
        have hst := store_region_bits (b := 8) (base := out) (len := 8 * nw.toNat) (off := 8 * i)
          (bswapBits v) (R := region st 64 ⋆ R) (by decide) (by omega) (by omega) (sep_ac hm')
        refine ⟨v, hld, hst.1, ?_⟩
        have hni : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        refine hL (nw.toNat - (i + 1)) _ _ _ (by omega)
          ⟨i + 1, by omega, rfl, hni, sep_ac hst.2, ?_⟩
        rw [htr', ← forLeak_step tr i body]
        simp [body, List.append_assoc]
      · rw [decide_eq_false hlt]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        have heq : i = nw.toNat := by omega
        subst heq; refine hB () m' _ ⟨hm', ?_⟩
        rw [htr']; simp [sha512CtxStoreBeNLeak, forLeak, body, List.append_assoc])
    (fun _ _ _ hL => by
      t_ct_unfold_raw
      exact hL nw.toNat (0#64, ()) m tr ⟨0, Nat.zero_le _, by omega, rfl, hm, by simp [iterLeak]⟩)

private theorem sha512CtxUpdate208_aligned_ct
    {c datA lenA kptr wptr : BitVec 64} {num0 md : BitVec 16} {hi1 : BitVec 32} {lo1 : BitVec 64}
    {slenA : Nat} {R : Mem 64 → Prop} {mA : Mem 64} {trA : LeakTrace} {Q : PostG LeakTrace [i32]}
    {X : XPostG LeakTrace} (hle : lenA.toNat ≤ slenA) (hfit : slenA ≤ 2 ^ 64)
    (hmA : (Sha512Ctx208CtMem c num0 md hi1 lo1 ⋆ region datA slenA ⋆
      region kptr 640 ⋆ region wptr 128 ⋆ R) mA)
    (hQ : ∀ m', (Sha512Ctx208CtMem c (BitVec.ofNat 16 (lenA.toNat % 128)) md hi1 lo1 ⋆
      region datA slenA ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R) m' →
      Q (1#32, ()) m' (trA ++ sha512CtxUpdateAlignedLeak c datA lenA kptr wptr)) :
    let nblk := lenA >>> (BitVec.toNat (7 : BitVec 64) % 64)
    let rem := lenA &&& 127
    let off := nblk <<< (BitVec.toNat (7 : BitVec 64) % 64)
    wpGen ObsSem.ct sha512CtxCtEnv Q X
      (.call (as := [i64, i64, i64, i64, i64]) (bs := []) "sha512_compress_blocks"
        (.var c, .var datA, .var nblk, .var kptr, .var wptr, ()) fun _ =>
        .let_ (op2 (.add i64) (.var datA) (.var off)) fun (tail, _) =>
        .call (as := [i64, i64, i64]) (bs := []) "sha512_copy_bytes"
          (.var (c + 80), .var tail, .var rem, ()) fun _ =>
        .let_ (op1 (.trunc 64 16) (.var rem)) fun (rem16, _) =>
        .store (.var rem16) (.var (c + 64)) (.ret (.imm 1#32, ()))) mA trA := by
  have ⟨hq, hrem, _⟩ := bv64_stream_split lenA
  have hsh7 : BitVec.toNat (7 : BitVec 64) % 64 = 7 := rfl
  let q := lenA.toNat / 128; let rA := lenA.toNat % 128
  have hqbv : (lenA >>> (7 : Nat)).toNat = q := hq
  have hrbv : (lenA &&& 127).toNat = rA := hrem
  have hmeta := hmA; dsimp only [Sha512Ctx208CtMem] at hmeta
  let Rmeta := bytes (c + 64) (Int.toBytes 2 num0.toInt) ⋆
    bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆
    bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆ region (c + 80) 128
  refine wpGen_ct_call_has (fun () m1 tr1 => (region c 64 ⋆ region datA slenA ⋆ region kptr 640 ⋆
      region wptr 128 ⋆ (Rmeta ⋆ R)) m1 ∧
      tr1 = trA ++ [.call "sha512_compress_blocks"] ++
        sha512CompressBlocksLeak c datA (lenA >>> (7 : Nat)) kptr wptr) ?_ ?_
  · rw [sha512CtxCtEnv_call_compB]; dsimp only [vals, Arg.val, sha512CompressBlocksCtSpec]
    rw [hsh7]
    exact ⟨slenA, Rmeta ⋆ R, by rw [hqbv]; omega, hfit, by dsimp only [Rmeta]; exact sep_ac hmeta,
      fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩
  · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; t_ct_unfold_raw
    rw [hsh7]
    have hoff : ((lenA >>> (7 : Nat)) <<< (7 : Nat)) = BitVec.ofNat 64 (128 * q) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, hqbv, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
        show (2 ^ 7 : Nat) = 128 from rfl, Nat.mul_comm]
    have hspD := region_split (a := datA) (n1 := 128 * q) (n2 := slenA - 128 * q) (by omega)
    rw [show 128 * q + (slenA - 128 * q) = slenA by omega] at hspD
    have hspB := region_split (a := c + 80) (n1 := rA) (n2 := 128 - rA) (by omega)
    rw [show rA + (128 - rA) = 128 by omega] at hspB
    have hm1s : (region (c + 80) rA ⋆ region (datA + BitVec.ofNat 64 (128 * q)) (slenA - 128 * q) ⋆
        (region (c + 80 + BitVec.ofNat 64 rA) (128 - rA) ⋆ region datA (128 * q) ⋆
          region c 64 ⋆ bytes (c + 64) (Int.toBytes 2 num0.toInt) ⋆
          bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆
          bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆
          region kptr 640 ⋆ region wptr 128 ⋆ R)) m1 := by
      dsimp only [Rmeta] at hm1; rw [hspD, hspB] at hm1; exact sep_ac hm1
    refine wpGen_ct_call_has (fun () m2 tr2 => (region (c + 80) rA ⋆
        region (datA + BitVec.ofNat 64 (128 * q)) (slenA - 128 * q) ⋆
        (region (c + 80 + BitVec.ofNat 64 rA) (128 - rA) ⋆ region datA (128 * q) ⋆
          region c 64 ⋆ bytes (c + 64) (Int.toBytes 2 num0.toInt) ⋆
          bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆
          bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)) m2 ∧
        tr2 = (trA ++ [.call "sha512_compress_blocks"] ++
            sha512CompressBlocksLeak c datA (lenA >>> (7 : Nat)) kptr wptr) ++
          [.call "sha512_copy_bytes"] ++
          sha512CopyBytesLeak (c + 80) (datA + ((lenA >>> (7 : Nat)) <<< (7 : Nat)))
            (lenA &&& 127)) ?_ ?_
    · rw [sha512CtxCtEnv_call_copy]; dsimp only [vals, Arg.val, sha512CopyBytesCtSpec]
      refine ⟨slenA - 128 * q, _, by rw [hrbv]; omega, by omega,
        by rw [hoff, hrbv]; exact hm1s, fun _ h => ⟨by rw [hoff, hrbv] at h; exact h,
          by simp [List.append_assoc]⟩⟩
    · rintro ⟨⟩ m2 tr2 ⟨hm2, rfl⟩; t_ct_unfold_raw
      have htrunc : BitVec.setWidth 16 (lenA &&& 127) = BitVec.ofNat 16 rA := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hrbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hstN := store_scalar_ct (t := i16) rfl rfl (by decide) (a := c + 64)
        (BitVec.ofNat 16 rA) (R := region (c + 80) rA ⋆
          region (datA + BitVec.ofNat 64 (128 * q)) (slenA - 128 * q) ⋆
          region (c + 80 + BitVec.ofNat 64 rA) (128 - rA) ⋆ region datA (128 * q) ⋆
          region c 64 ⋆ bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
          bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆ bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆
          region kptr 640 ⋆ region wptr 128 ⋆ R)
        (Int.toBytes_length 2 _) (by decide) (sep_ac hm2)
      refine ⟨hstN.1, ?_⟩
      rw [htrunc]
      have hmFin : (Sha512Ctx208CtMem c (BitVec.ofNat 16 rA) md hi1 lo1 ⋆ region datA slenA ⋆
          region kptr 640 ⋆ region wptr 128 ⋆ R)
          (storeMem m2 i16 (c + 64) (BitVec.ofNat 16 rA)) := by
        dsimp only [Sha512Ctx208CtMem]; rw [hspD, hspB]; exact sep_ac hstN.2
      simpa [sha512CtxUpdateAlignedLeak, List.append_assoc] using hQ _ hmFin

public theorem sha512CtxUpdate208_ct :
    ∀ xs m tr Q X, sha512CtxUpdate208CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtxCtEnv sha512CtxUpdate208Fn.body xs m tr Q X := by
  rintro ⟨c, data, len, kptr, wptr, ⟨⟩⟩ m tr Q X ⟨num, md, hi, lo, R, hpre⟩
  dsimp only [Func.wpGen, sha512CtxUpdate208Fn]; t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
  have hnumSet : (BitVec.setWidth 64 num).toNat = num.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans num.isLt (by decide))]
  have hbadEq : (128 : BitVec 64).ule (BitVec.setWidth 64 num) = decide (128 ≤ num.toNat) := by
    simp [BitVec.ule, hnumSet, BitVec.toNat_ofNat]
  by_cases hbad : 128 ≤ num.toNat
  · rw [ite_eq_left hbad] at hpre; rcases hpre with ⟨hm, hQ⟩
    have hldNum := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := c + 64)
      num (R := R) hm
    refine ⟨num, hldNum, ?_⟩
    rw [hbadEq, decide_eq_true hbad]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    dsimp only [sha512CtxUpdate208Leak] at hQ; rw [ite_eq_left hbad] at hQ
    simpa [List.append_assoc] using hQ
  · rw [ite_eq_right hbad] at hpre
    have hnumLt : num.toNat < 128 := by omega
    have hnumBv : BitVec.setWidth 64 num = BitVec.ofNat 64 num.toNat :=
      BitVec.eq_of_toNat_eq (by rw [hnumSet, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    by_cases hlen0 : len = 0#64
    · rw [ite_eq_left hlen0] at hpre; rcases hpre with ⟨hm, hQ⟩
      dsimp only [Sha512Ctx208CtMem] at hm
      have hldNum := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := c + 64)
        num (R := region c 64 ⋆ bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
          bytes (c + 68) (Int.toBytes 4 hi.toInt) ⋆ bytes (c + 72) (Int.toBytes 8 lo.toInt) ⋆
          region (c + 80) 128 ⋆ R) (sep_ac hm)
      refine ⟨num, hldNum, ?_⟩
      rw [hbadEq, decide_eq_false hbad]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
      rw [show decide (len = 0) = true from decide_eq_true hlen0]
      refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
      dsimp only [sha512CtxUpdate208Leak] at hQ; rw [ite_eq_right hbad, ite_eq_left hlen0] at hQ
      simpa [List.append_assoc] using hQ
    · rw [ite_eq_right hlen0] at hpre
      by_cases hovf : sha512CtxUpdateOvf hi lo len = true
      · rw [ite_eq_left hovf] at hpre; rcases hpre with ⟨hm, hQ⟩
        dsimp only [Sha512Ctx208CtMem] at hm
        have hldNum := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := c + 64)
          num (R := region c 64 ⋆ bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
            bytes (c + 68) (Int.toBytes 4 hi.toInt) ⋆ bytes (c + 72) (Int.toBytes 8 lo.toInt) ⋆
            region (c + 80) 128 ⋆ R) (sep_ac hm)
        have hldLo := loadVal_scalar_ct (t := i64) rfl rfl (by decide) (by decide) (a := c + 72)
          lo (R := region c 64 ⋆ bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆
            bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (c + 68) (Int.toBytes 4 hi.toInt) ⋆
            region (c + 80) 128 ⋆ R) (sep_ac hm)
        have hldHi := loadVal_scalar_ct (t := i32) rfl rfl (by decide) (by decide) (a := c + 68)
          hi (R := region c 64 ⋆ bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆
            bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (c + 72) (Int.toBytes 8 lo.toInt) ⋆
            region (c + 80) 128 ⋆ R) (sep_ac hm)
        have hovfT := (sha512Ctx_ovf_ct_iff hi lo len).trans hovf
        refine ⟨num, hldNum, ?_⟩
        rw [hbadEq, decide_eq_false hbad]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        rw [show decide (len = 0) = false from decide_eq_false hlen0]
        refine ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨lo, hldLo, hi, hldHi, ?_⟩⟩
        refine ⟨fun ht => ?_, fun hf => Bool.noConfusion (hf.symm.trans hovfT)⟩
        rw [ht]; dsimp only [sha512CtxUpdate208Leak] at hQ
        rw [ite_eq_right hbad, ite_eq_right hlen0, ite_eq_left hovf] at hQ
        simpa [List.append_assoc] using hQ
      · rw [ite_eq_right hovf] at hpre; rcases hpre with ⟨hm, hQ⟩
        have hovfF : sha512CtxUpdateOvf hi lo len = false := Bool.eq_false_iff.mpr hovf
        have hovfBvF := (sha512Ctx_ovf_ct_iff hi lo len).trans hovfF
        dsimp only [Sha512Ctx208CtMem] at hm
        have hldNum := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := c + 64)
          num (R := region c 64 ⋆ bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
            bytes (c + 68) (Int.toBytes 4 hi.toInt) ⋆ bytes (c + 72) (Int.toBytes 8 lo.toInt) ⋆
            region (c + 80) 128 ⋆ region data len.toNat ⋆ region kptr 640 ⋆
            region wptr 128 ⋆ R) (sep_ac hm)
        have hldLo := loadVal_scalar_ct (t := i64) rfl rfl (by decide) (by decide) (a := c + 72)
          lo (R := region c 64 ⋆ bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆
            bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (c + 68) (Int.toBytes 4 hi.toInt) ⋆
            region (c + 80) 128 ⋆ region data len.toNat ⋆ region kptr 640 ⋆
            region wptr 128 ⋆ R) (sep_ac hm)
        have hldHi := loadVal_scalar_ct (t := i32) rfl rfl (by decide) (by decide) (a := c + 68)
          hi (R := region c 64 ⋆ bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆
            bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (c + 72) (Int.toBytes 8 lo.toInt) ⋆
            region (c + 80) 128 ⋆ region data len.toNat ⋆ region kptr 640 ⋆
            region wptr 128 ⋆ R) (sep_ac hm)
        let lo1 := lo + len
        let carry := lo1.ult len
        let hi1 := if carry = true then hi + 1#32 else hi
        have hstLo := store_scalar_ct (t := i64) (b := 8) rfl rfl (by decide) (a := c + 72) lo1
          (R := region c 64 ⋆ bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆
            bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (c + 68) (Int.toBytes 4 hi.toInt) ⋆
            region (c + 80) 128 ⋆ region data len.toNat ⋆ region kptr 640 ⋆
            region wptr 128 ⋆ R) (Int.toBytes_length 8 _) (by decide) (sep_ac hm)
        have hstHi := store_scalar_ct (t := i32) (b := 4) rfl rfl (by decide) (a := c + 68) hi1
          (R := region c 64 ⋆ bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆
            bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆
            region (c + 80) 128 ⋆ region data len.toNat ⋆ region kptr 640 ⋆
            region wptr 128 ⋆ R) (Int.toBytes_length 4 _) (by decide) (sep_ac hstLo.2)
        have htruncHi : BitVec.setWidth 32 (BitVec.setWidth 64 hi +
            if (lo + len).ult len = true then (1 : BitVec 64) else (0 : BitVec 64)) = hi1 :=
          sha512Ctx_trunc_nhi_ct hi carry
        refine ⟨num, hldNum, ?_⟩
        rw [hbadEq, decide_eq_false hbad]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        rw [show decide (len = 0) = false from decide_eq_false hlen0]
        refine ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨lo, hldLo, hi, hldHi, ?_⟩⟩
        refine ⟨fun ht => Bool.noConfusion (ht.symm.trans hovfBvF), fun hf => ?_⟩
        rw [hf]; refine ⟨hstLo.1, hstHi.1, ?_⟩
        refine (congrArg (fun m' => wpGen ObsSem.ct sha512CtxCtEnv Q X _ m' _)
          (congrArg (storeMem (storeMem m i64 (c + 72) lo1) i32 (c + 68)) htruncHi)).mpr ?_
        let trPref := tr ++ [.load i16 (c + 64), .branch false, .branch false,
          .load i64 (c + 72), .load i32 (c + 68), .branch false,
          .store i64 (c + 72), .store i32 (c + 68)]
        refine wpGen_ct_join_group (ts := [i64, i64])
          (fun (datA, lenA, ()) mA trA => ∃ (numA : BitVec 16) (slenA : Nat) (RA : Mem 64 → Prop),
            lenA.toNat ≤ slenA ∧ slenA ≤ 2 ^ 64 ∧
            lenA.toNat % 128 = (num.toNat + len.toNat) % 128 ∧
            (Sha512Ctx208CtMem c numA md hi1 lo1 ⋆ region datA slenA ⋆
              region kptr 640 ⋆ region wptr 128 ⋆ RA) mA ∧
            (∀ m', (Sha512Ctx208CtMem c (BitVec.ofNat 16 ((num.toNat + len.toNat) % 128)) md hi1
                lo1 ⋆ region datA slenA ⋆ region kptr 640 ⋆ region wptr 128 ⋆ RA) m' →
              Q (1#32, ()) m' (trA ++ sha512CtxUpdateAlignedLeak c datA lenA kptr wptr)))
          (fun _ ⟨datA, lenA, ⟨⟩⟩ mA trA ⟨numA, slenA, RA, hleA, hfitA, hmodA, hmA, hQA⟩ => by
            dsimp only [Blocks.get_here]; t_ct_unfold_raw
            exact sha512CtxUpdate208_aligned_ct hleA hfitA hmA fun m' hm' => by
              rw [hmodA] at hm'; exact hQA m' hm')
          (fun J hJ => ?_)
        t_ct_unfold_raw; dsimp only [CmpOp.evalBits]; rw [hnumBv]
        by_cases hnum0 : num.toNat = 0
        · rw [show decide (BitVec.ofNat 64 num.toNat = 0) = true from
            decide_eq_true (by rw [hnum0]; rfl)]
          refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
          refine hJ (data, len, ()) _ _ ⟨num, len.toNat, R, Nat.le_refl _,
            Nat.le_of_lt len.isLt, by rw [hnum0, Nat.zero_add],
            by dsimp only [Sha512Ctx208CtMem]; exact sep_ac hstHi.2, fun m' hm' => ?_⟩
          dsimp only [sha512CtxUpdate208Leak] at hQ
          rw [ite_eq_right hbad, ite_eq_right hlen0, ite_eq_right hovf, ite_eq_left hnum0] at hQ
          simpa [List.append_assoc] using hQ m' hm'
        · have hne0 : BitVec.ofNat 64 num.toNat ≠ (0 : BitVec 64) := fun h => hnum0 (by
            have := congrArg BitVec.toNat h
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this)
          rw [show decide (BitVec.ofNat 64 num.toNat = 0) = false from decide_eq_false hne0]
          refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
          let needNat := 128 - num.toNat
          let need := BitVec.ofNat 64 needNat
          have hsub : (128 : BitVec 64) - BitVec.ofNat 64 num.toNat = need :=
            bv64_sub_nat_ct 128 num.toNat (by omega) (by decide)
          have hneedNat : need.toNat = needNat := by
            dsimp [need]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hsub, show need.ule len = decide (needNat ≤ len.toNat) by
            simp [BitVec.ule, hneedNat]]
          by_cases hcan : needNat ≤ len.toNat
          · rw [decide_eq_true hcan]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
            have hspB := region_split (a := c + 80) (n1 := num.toNat) (n2 := needNat) (by omega)
            rw [show num.toNat + needNat = 128 by omega] at hspB
            let mHi := storeMem (storeMem m i64 (c + 72) lo1) i32 (c + 68) hi1
            have hmFill : (region (c + 80 + BitVec.ofNat 64 num.toNat) needNat ⋆
                region data len.toNat ⋆ (region (c + 80) num.toNat ⋆ region c 64 ⋆
                  bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆
                  bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
                  bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆
                  bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆
                  region kptr 640 ⋆ region wptr 128 ⋆ R)) mHi := by
              have h := hstHi.2; rw [hspB] at h; exact sep_ct_split1 h
            refine wpGen_ct_call_has (fun () m1 tr1 =>
                (region (c + 80 + BitVec.ofNat 64 num.toNat) needNat ⋆ region data len.toNat ⋆
                  (region (c + 80) num.toNat ⋆ region c 64 ⋆
                    bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆
                    bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
                    bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆
                    bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆
                    region kptr 640 ⋆ region wptr 128 ⋆ R)) m1 ∧
                tr1 = trPref ++ [.branch false, .branch true, .call "sha512_copy_bytes"] ++
                  sha512CopyBytesLeak (c + 80 + BitVec.ofNat 64 num.toNat) data need) ?_ ?_
            · rw [sha512CtxCtEnv_call_copy]; dsimp only [vals, Arg.val, sha512CopyBytesCtSpec]
              refine ⟨len.toNat, _, by rw [hneedNat]; exact hcan, Nat.le_of_lt len.isLt,
                by rw [hneedNat]; exact hmFill, fun _ h => ⟨by rw [hneedNat] at h; exact h,
                  by simp [trPref, List.append_assoc]⟩⟩
            · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; t_ct_unfold_raw
              have hst0 := store_scalar_ct (t := i16) (b := 2) rfl rfl (by decide) (a := c + 64)
                0#16
                (R := region (c + 80 + BitVec.ofNat 64 num.toNat) needNat ⋆ region data len.toNat ⋆
                  region (c + 80) num.toNat ⋆ region c 64 ⋆
                  bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
                  bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆
                  bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆
                  region kptr 640 ⋆ region wptr 128 ⋆ R)
                (Int.toBytes_length 2 _) (by decide) (sep_ac hm1)
              refine ⟨hst0.1, ?_⟩
              have hmComp : (region c 64 ⋆ region (c + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆
                  (bytes (c + 64) (Int.toBytes 2 (0#16).toInt) ⋆
                    bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
                    bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆
                    bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆
                    region data len.toNat ⋆ R)) (storeMem m1 i16 (c + 64) 0#16) := by
                rw [hspB]; exact sep_ct_unsplit1 hst0.2
              refine wpGen_ct_call_has (fun () m2 tr2 =>
                  (region c 64 ⋆ region (c + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆
                    (bytes (c + 64) (Int.toBytes 2 (0#16).toInt) ⋆
                      bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
                      bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆
                      bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆
                      region data len.toNat ⋆ R)) m2 ∧
                  tr2 = trPref ++ [.branch false, .branch true, .call "sha512_copy_bytes"] ++
                    sha512CopyBytesLeak (c + 80 + BitVec.ofNat 64 num.toNat) data need ++
                    [.store i16 (c + 64), .call "sha512_compress_w"] ++
                    sha512CompressWLeak c (c + 80) kptr wptr) ?_ ?_
              · rw [sha512CtxCtEnv_call_compW]; dsimp only [vals, Arg.val, sha512CompressWCtSpec]
                exact ⟨_, hmComp, fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩
              · rintro ⟨⟩ m2 tr2 ⟨hm2, rfl⟩; t_ct_unfold_raw
                have hlen1 : (len - need).toNat = len.toNat - needNat := by
                  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hneedNat]; exact hcan),
                    hneedNat]
                have hspD := region_split (a := data) (n1 := needNat) (n2 := len.toNat - needNat)
                  (by have := len.isLt; omega)
                rw [show needNat + (len.toNat - needNat) = len.toNat by omega] at hspD
                have hm2s : (Sha512Ctx208CtMem c 0#16 md hi1 lo1 ⋆
                    region (data + need) (len.toNat - needNat) ⋆ region kptr 640 ⋆
                    region wptr 128 ⋆ (region data needNat ⋆ R)) m2 := by
                  dsimp only [Sha512Ctx208CtMem, need]; rw [hspD] at hm2; exact sep_ct_splitD hm2
                refine hJ (data + need, len - need, ()) m2 _ ⟨0#16, len.toNat - needNat,
                  region data needNat ⋆ R, by rw [hlen1]; exact Nat.le_refl _,
                  by have := len.isLt; omega, by rw [hlen1]; omega, hm2s, fun m' hm' => ?_⟩
                have hmOut : (Sha512Ctx208CtMem c (BitVec.ofNat 16 ((num.toNat + len.toNat) % 128))
                    md hi1 lo1 ⋆ region data len.toNat ⋆ region kptr 640 ⋆ region wptr 128 ⋆
                    R) m' := by
                  dsimp only [Sha512Ctx208CtMem, need] at hm' ⊢
                  rw [hspD]; exact sep_ct_unsplitD hm'
                have hleak : sha512CtxUpdate208Leak c data len kptr wptr num hi lo =
                    [.load i16 (c + 64), .branch false, .branch false, .load i64 (c + 72),
                      .load i32 (c + 68), .branch false, .store i64 (c + 72), .store i32 (c + 68),
                      .branch false, .branch true, .call "sha512_copy_bytes"] ++
                    sha512CopyBytesLeak (c + 80 + BitVec.ofNat 64 num.toNat) data need ++
                    [.store i16 (c + 64), .call "sha512_compress_w"] ++
                    sha512CompressWLeak c (c + 80) kptr wptr ++
                    sha512CtxUpdateAlignedLeak c (data + need) (len - need) kptr wptr := by
                  dsimp only [sha512CtxUpdate208Leak]
                  have hcan' : (BitVec.ofNat 64 (128 - num.toNat)).toNat ≤ len.toNat := by
                    simpa only [need, needNat] using hneedNat ▸ hcan
                  rw [ite_eq_right hbad, ite_eq_right hlen0, ite_eq_right hovf, ite_eq_right hnum0,
                    ite_eq_left hcan']
                  simp [need, needNat, List.append_assoc]
                rw [hleak] at hQ
                simpa [trPref, List.append_assoc] using hQ m' hmOut
          · rw [decide_eq_false hcan]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
            have hspB1 := region_split (a := c + 80) (n1 := num.toNat) (n2 := needNat) (by omega)
            rw [show num.toNat + needNat = 128 by omega] at hspB1
            have hspB2 := region_split (a := c + 80 + BitVec.ofNat 64 num.toNat) (n1 := len.toNat)
              (n2 := needNat - len.toNat) (by omega)
            rw [show len.toNat + (needNat - len.toNat) = needNat by omega] at hspB2
            let mHi := storeMem (storeMem m i64 (c + 72) lo1) i32 (c + 68) hi1
            have hmPart : (region (c + 80 + BitVec.ofNat 64 num.toNat) len.toNat ⋆
                region data len.toNat ⋆ (region (c + 80) num.toNat ⋆
                  region (c + 80 + BitVec.ofNat 64 num.toNat + BitVec.ofNat 64 len.toNat)
                    (needNat - len.toNat) ⋆ region c 64 ⋆
                  bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆
                  bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
                  bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆
                  bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆
                  region kptr 640 ⋆ region wptr 128 ⋆ R)) mHi := by
              have h := hstHi.2; rw [hspB1, hspB2] at h; exact sep_ct_split2 h
            refine wpGen_ct_call_has (fun () m1 tr1 =>
                (region (c + 80 + BitVec.ofNat 64 num.toNat) len.toNat ⋆ region data len.toNat ⋆
                  (region (c + 80) num.toNat ⋆
                    region (c + 80 + BitVec.ofNat 64 num.toNat + BitVec.ofNat 64 len.toNat)
                      (needNat - len.toNat) ⋆ region c 64 ⋆
                    bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆
                    bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
                    bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆
                    bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆
                    region kptr 640 ⋆ region wptr 128 ⋆ R)) m1 ∧
                tr1 = trPref ++ [.branch false, .branch false, .call "sha512_copy_bytes"] ++
                  sha512CopyBytesLeak (c + 80 + BitVec.ofNat 64 num.toNat) data len) ?_ ?_
            · rw [sha512CtxCtEnv_call_copy]; dsimp only [vals, Arg.val, sha512CopyBytesCtSpec]
              exact ⟨len.toNat, _, Nat.le_refl _, Nat.le_of_lt len.isLt, hmPart,
                fun _ h => ⟨h, by simp [trPref, List.append_assoc]⟩⟩
            · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; t_ct_unfold_raw
              have hsumMod : (num.toNat + len.toNat) % 128 = num.toNat + len.toNat :=
                Nat.mod_eq_of_lt (by omega)
              have htrunc : BitVec.setWidth 16 (BitVec.ofNat 64 num.toNat + len) =
                  BitVec.ofNat 16 ((num.toNat + len.toNat) % 128) := by
                rw [hsumMod]; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : num.toNat < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : num.toNat + len.toNat < 2 ^ 64),
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hstN := store_scalar_ct (t := i16) (b := 2) rfl rfl (by decide) (a := c + 64)
                (BitVec.ofNat 16 ((num.toNat + len.toNat) % 128))
                (R := region (c + 80 + BitVec.ofNat 64 num.toNat) len.toNat ⋆
                  region data len.toNat ⋆ region (c + 80) num.toNat ⋆
                  region (c + 80 + BitVec.ofNat 64 num.toNat + BitVec.ofNat 64 len.toNat)
                    (needNat - len.toNat) ⋆ region c 64 ⋆
                  bytes (c + 66) (Int.toBytes 2 md.toInt) ⋆
                  bytes (c + 68) (Int.toBytes 4 hi1.toInt) ⋆
                  bytes (c + 72) (Int.toBytes 8 lo1.toInt) ⋆
                  region kptr 640 ⋆ region wptr 128 ⋆ R)
                (Int.toBytes_length 2 _) (by decide) (sep_ac hm1)
              refine ⟨hstN.1, ?_⟩
              rw [htrunc]
              have hmFin : (Sha512Ctx208CtMem c (BitVec.ofNat 16 ((num.toNat + len.toNat) % 128))
                  md hi1 lo1 ⋆ region data len.toNat ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)
                  (storeMem m1 i16 (c + 64) (BitVec.ofNat 16 ((num.toNat + len.toNat) % 128))) := by
                dsimp only [Sha512Ctx208CtMem]; rw [hspB1, hspB2]; exact sep_ct_unsplit2 hstN.2
              have hleak : sha512CtxUpdate208Leak c data len kptr wptr num hi lo =
                  [.load i16 (c + 64), .branch false, .branch false, .load i64 (c + 72),
                    .load i32 (c + 68), .branch false, .store i64 (c + 72), .store i32 (c + 68),
                    .branch false, .branch false, .call "sha512_copy_bytes"] ++
                  sha512CopyBytesLeak (c + 80 + BitVec.ofNat 64 num.toNat) data len ++
                  [.store i16 (c + 64)] := by
                dsimp only [sha512CtxUpdate208Leak]
                have hcan' : ¬ ((BitVec.ofNat 64 (128 - num.toNat)).toNat ≤ len.toNat) := by
                  simpa only [need, needNat] using hneedNat ▸ hcan
                rw [ite_eq_right hbad, ite_eq_right hlen0, ite_eq_right hovf, ite_eq_right hnum0,
                  ite_eq_right hcan']
                simp
              rw [hleak] at hQ
              simpa [trPref, List.append_assoc] using hQ _ hmFin

private theorem sha512CtxFinal208_finish_ct
    {out sha kptr wptr nhBe nlBe : BitVec 64} {num md : BitVec 16} {hi : BitVec 32}
    {lo : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace [i32]}
    {X : XPostG LeakTrace} (hmd : md.toNat = 48 ∨ md.toNat = 64)
    (hm : (region out md.toNat ⋆ Sha512Ctx208CtMem sha num md hi lo ⋆
      region kptr 640 ⋆ region wptr 128 ⋆ R) m)
    (hQ : ∀ m', (region out md.toNat ⋆ region sha 208 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R) m' →
      Q (1#32, ()) m' (tr ++ sha512CtxFinalFinishLeak out sha kptr wptr md)) :
    let nw := BitVec.ofNat 64 (md.toNat / 8)
    storeOk m i64 (sha + 80 + 112) ∧
      storeOk (storeMem m i64 (sha + 80 + 112) nhBe) i64 (sha + 80 + 120) ∧
      wpGen ObsSem.ct sha512CtxCtEnv Q X
        (.call (as := [i64, i64, i64, i64]) (bs := []) "sha512_compress_w"
          (.var sha, .var (sha + 80), .var kptr, .var wptr, ()) fun _ =>
          .call (as := [i64, i64, i64]) (bs := []) "sha512_ctx_store_be_n"
            (.var out, .var sha, .var nw, ()) fun _ =>
          .call (as := [i64, i64]) (bs := []) "OPENSSL_cleanse"
            (.var sha, .imm 208#64, ()) fun _ => .ret (.imm 1#32, ()))
        (storeMem (storeMem m i64 (sha + 80 + 112) nhBe) i64 (sha + 80 + 120) nlBe)
        (tr ++ [.store i64 (sha + 80 + 112)] ++ [.store i64 (sha + 80 + 120)]) := by
  dsimp only [Sha512Ctx208CtMem] at hm
  let Rmeta := bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
    bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆
    bytes (sha + 72) (Int.toBytes 8 lo.toInt)
  have s1 := store_region_bits (b := 8) (base := sha + 80) (len := 128) (off := 112) nhBe
    (R := region out md.toNat ⋆ region sha 64 ⋆ Rmeta ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)
    (by decide) (by decide) (by decide) (by dsimp only [Rmeta]; exact sep_ac hm)
  have s2 := store_region_bits (b := 8) (base := sha + 80) (len := 128) (off := 120) nlBe
    (R := region out md.toNat ⋆ region sha 64 ⋆ Rmeta ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)
    (by decide) (by decide) (by decide) s1.2
  have h112 : sha + 80 + BitVec.ofNat 64 112 = sha + 80 + 112 := rfl
  have h120 : sha + 80 + BitVec.ofNat 64 120 = sha + 80 + 120 := rfl
  rw [h112] at s1 s2; rw [h120] at s2
  refine ⟨s1.1, s2.1, ?_⟩
  let nw := BitVec.ofNat 64 (md.toNat / 8)
  have hnwNat : nw.toNat = md.toNat / 8 := by
    dsimp [nw]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases hmd with h | h <;> omega)]
  have hnwLe : nw.toNat ≤ 8 := by rw [hnwNat]; rcases hmd with h | h <;> omega
  have h8nw : 8 * nw.toNat = md.toNat := by rw [hnwNat]; rcases hmd with h | h <;> omega
  refine wpGen_ct_call_has (fun () m1 tr1 => (region sha 64 ⋆ region (sha + 80) 128 ⋆
      region kptr 640 ⋆ region wptr 128 ⋆ (region out md.toNat ⋆ Rmeta ⋆ R)) m1 ∧
      tr1 = tr ++ [.store i64 (sha + 80 + 112), .store i64 (sha + 80 + 120),
        .call "sha512_compress_w"] ++ sha512CompressWLeak sha (sha + 80) kptr wptr) ?_ ?_
  · rw [sha512CtxCtEnv_call_compW]; dsimp only [vals, Arg.val, sha512CompressWCtSpec]
    exact ⟨_, sep_ac s2.2, fun _ h => ⟨h, by simp [List.append_assoc]⟩⟩
  · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩
    refine wpGen_ct_call_has (fun () m2 tr2 => (region out md.toNat ⋆ region sha 64 ⋆
        (region (sha + 80) 128 ⋆ Rmeta ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)) m2 ∧
        tr2 = tr ++ [.store i64 (sha + 80 + 112), .store i64 (sha + 80 + 120),
          .call "sha512_compress_w"] ++ sha512CompressWLeak sha (sha + 80) kptr wptr ++
          [.call "sha512_ctx_store_be_n"] ++ sha512CtxStoreBeNLeak out sha nw) ?_ ?_
    · rw [sha512CtxCtEnv_call_storeN]; dsimp only [vals, Arg.val, sha512CtxStoreBeNCtSpec]
      refine ⟨hnwLe, region (sha + 80) 128 ⋆ Rmeta ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R,
        by rw [h8nw]; exact sep_ac hm1,
        fun _ h => ⟨by rw [h8nw] at h; exact sep_ac h, by simp [nw, List.append_assoc]⟩⟩
    · rintro ⟨⟩ m2 tr2 ⟨hm2, rfl⟩
      have hm2r : (region sha 208 ⋆ (region out md.toNat ⋆ region kptr 640 ⋆ region wptr 128 ⋆
          R)) m2 :=
        sha512Ctx208CtMem_to_region (sha := sha) (num := num) (md := md) (hi := hi) (lo := lo)
          (by dsimp only [Sha512Ctx208CtMem, Rmeta] at hm2 ⊢; exact sep_ac hm2)
      refine wpGen_ct_call_has (fun () m3 tr3 => (region sha 208 ⋆ (region out md.toNat ⋆
          region kptr 640 ⋆ region wptr 128 ⋆ R)) m3 ∧
          tr3 = tr ++ sha512CtxFinalFinishLeak out sha kptr wptr md) ?_ ?_
      · rw [sha512CtxCtEnv_call_cleanse]; dsimp only [vals, Arg.val, opensslCleanseCtSpec]
        exact ⟨_, hm2r, fun _ h => ⟨h, by
          simp [sha512CtxFinalFinishLeak, nw, List.append_assoc]⟩⟩
      · rintro ⟨⟩ m3 tr3 ⟨hm3, rfl⟩; t_ct_unfold_raw; exact hQ m3 (sep_ac hm3)

public theorem sha512CtxFinal208_ct :
    ∀ xs m tr Q X, sha512CtxFinal208CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtxCtEnv sha512CtxFinal208Fn.body xs m tr Q X := by
  rintro ⟨out, sha, kptr, wptr, ⟨⟩⟩ m tr Q X ⟨num, md, hi, lo, R, hpre⟩
  dsimp only [Func.wpGen, sha512CtxFinal208Fn]; t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
  have hnumSet : (BitVec.setWidth 64 num).toNat = num.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans num.isLt (by decide))]
  have hbadNumEq : (128 : BitVec 64).ule (BitVec.setWidth 64 num) = decide (128 ≤ num.toNat) := by
    simp [BitVec.ule, hnumSet, BitVec.toNat_ofNat]
  by_cases hbadNum : 128 ≤ num.toNat
  · rw [ite_eq_left hbadNum] at hpre; rcases hpre with ⟨hm, hQ⟩
    have hldNum := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
      num (R := R) hm
    refine ⟨num, hldNum, ?_⟩
    rw [hbadNumEq, decide_eq_true hbadNum]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    dsimp only [sha512CtxFinal208Leak] at hQ; rw [ite_eq_left hbadNum] at hQ
    simpa [List.append_assoc] using hQ
  · rw [ite_eq_right hbadNum] at hpre
    have hmdSet : (BitVec.setWidth 64 md).toNat = md.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans md.isLt (by decide))]
    by_cases hbadMd : md.toNat ≠ 48 ∧ md.toNat ≠ 64
    · rw [ite_eq_left hbadMd] at hpre; rcases hpre with ⟨hm, hQ⟩
      have hldNum := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
        num (R := bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆ R) (sep_ac hm)
      have hldMd := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := sha + 66)
        md (R := bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆ R) (sep_ac hm)
      have hne64 : BitVec.setWidth 64 md ≠ (64 : BitVec 64) := fun h => hbadMd.2 (by
        have := congrArg BitVec.toNat h; rwa [hmdSet] at this)
      have hne48 : BitVec.setWidth 64 md ≠ (48 : BitVec 64) := fun h => hbadMd.1 (by
        have := congrArg BitVec.toNat h; rwa [hmdSet] at this)
      have hokF : decide ((if decide (BitVec.setWidth 64 md = (64 : BitVec 64)) = true then
          (48 : BitVec 64) else BitVec.setWidth 64 md) = (48 : BitVec 64)) = false := by
        rw [decide_eq_false hne64]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact decide_eq_false hne48
      refine ⟨num, hldNum, ?_⟩
      rw [hbadNumEq, decide_eq_false hbadNum]
      refine ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨md, hldMd, ?_⟩⟩
      refine ⟨fun ht => Bool.noConfusion (ht.symm.trans hokF), fun hf => ?_⟩
      rw [hf]; dsimp only [sha512CtxFinal208Leak] at hQ
      rw [ite_eq_right hbadNum, ite_eq_left hbadMd] at hQ
      simpa [List.append_assoc] using hQ
    · rw [ite_eq_right hbadMd] at hpre; rcases hpre with ⟨hm, hQ⟩
      have hmd : md.toNat = 48 ∨ md.toNat = 64 := by
        by_cases h48 : md.toNat = 48
        · exact Or.inl h48
        · exact Or.inr (Classical.byContradiction fun h64 => hbadMd ⟨h48, h64⟩)
      have hokT : decide ((if decide (BitVec.setWidth 64 md = (64 : BitVec 64)) = true then
          (48 : BitVec 64) else BitVec.setWidth 64 md) = (48 : BitVec 64)) = true := by
        rcases hmd with h48 | h64
        · have heq48 : BitVec.setWidth 64 md = (48 : BitVec 64) :=
            BitVec.eq_of_toNat_eq (by rw [hmdSet, h48]; rfl)
          rw [heq48]; decide
        · have heq64 : BitVec.setWidth 64 md = (64 : BitVec 64) :=
            BitVec.eq_of_toNat_eq (by rw [hmdSet, h64]; rfl)
          rw [heq64]; decide
      dsimp only [Sha512Ctx208CtMem] at hm
      have hldNum := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
        num (R := region out md.toNat ⋆ region sha 64 ⋆ bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆ bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆
          region (sha + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R) (sep_ac hm)
      have hldMd := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := sha + 66)
        md (R := region out md.toNat ⋆ region sha 64 ⋆ bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆ bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆
          region (sha + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R) (sep_ac hm)
      have hldHi := loadVal_scalar_ct (t := i32) rfl rfl (by decide) (by decide) (a := sha + 68)
        hi (R := region out md.toNat ⋆ region sha 64 ⋆ bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆
          region (sha + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R) (sep_ac hm)
      have hldLo := loadVal_scalar_ct (t := i64) rfl rfl (by decide) (by decide) (a := sha + 72)
        lo (R := region out md.toNat ⋆ region sha 64 ⋆ bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆
          region (sha + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R) (sep_ac hm)
      refine ⟨num, hldNum, ?_⟩
      rw [hbadNumEq, decide_eq_false hbadNum]
      refine ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨md, hldMd, ?_⟩⟩
      refine ⟨fun ht => ?_, fun hf => Bool.noConfusion (hf.symm.trans hokT)⟩
      rw [ht]; refine ⟨hi, hldHi, lo, hldLo, ?_⟩
      have hnumLt : num.toNat < 128 := by omega
      have hnumBv : BitVec.setWidth 64 num = BitVec.ofNat 64 num.toNat :=
        BitVec.eq_of_toNat_eq (by rw [hnumSet, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      have hnwEq : BitVec.setWidth 64 md >>> (BitVec.toNat (3 : BitVec 64) % 64) =
          BitVec.ofNat 64 (md.toNat / 8) := by
        apply BitVec.eq_of_toNat_eq
        rw [show BitVec.toNat (3 : BitVec 64) % 64 = 3 from rfl, BitVec.toNat_ushiftRight,
          hmdSet, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by rcases hmd with h | h <;> omega)]
      rw [hnumBv, hnwEq]
      have s80 := store_region_bits (b := 1) 128#8 (by decide) (base := sha + 80) (len := 128)
        (off := num.toNat)
        (R := region out md.toNat ⋆ region sha 64 ⋆ bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆ bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆
          bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)
        (by omega) (by decide) (sep_ac hm)
      refine ⟨s80.1, ?_⟩
      rw [show (BitVec.ofNat 64 num.toNat).ult 112 = decide (num.toNat < 112) by
        simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : num.toNat < 2 ^ 64)]]
      let trMid := tr ++ [.load i16 (sha + 64), .branch false, .load i16 (sha + 66), .branch true,
        .load i32 (sha + 68), .load i64 (sha + 72),
        .store i8 (sha + 80 + BitVec.ofNat 64 num.toNat)]
      have haddr1 : sha + 80 + BitVec.ofNat 64 (num.toNat + 1) =
          sha + 80 + BitVec.ofNat 64 num.toNat + 1 := by
        rw [BitVec.add_assoc (sha + 80)]; congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases hr112 : num.toNat < 112
      · rw [decide_eq_true hr112]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        rw [show (111 : BitVec 64) - BitVec.ofNat 64 num.toNat =
          BitVec.ofNat 64 (111 - num.toNat) from bv64_sub_nat_ct 111 num.toNat (by omega)
            (by decide)]
        have hsp1 := region_split (a := sha + 80) (n1 := num.toNat + 1) (n2 := 127 - num.toNat)
          (by omega)
        rw [show num.toNat + 1 + (127 - num.toNat) = 128 by omega, haddr1] at hsp1
        have hsp2 := region_split (a := sha + 80 + BitVec.ofNat 64 num.toNat + 1)
          (n1 := 111 - num.toNat) (n2 := 16) (by omega)
        rw [show (111 - num.toNat) + 16 = 127 - num.toNat by omega] at hsp2
        have hzLen : (BitVec.ofNat 64 (111 - num.toNat)).toNat = 111 - num.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        let m80 := storeMem m i8 (sha + 80 + BitVec.ofNat 64 num.toNat) 128#8
        have hmZ : (region (sha + 80 + BitVec.ofNat 64 num.toNat + 1) (111 - num.toNat) ⋆
            (region (sha + 80) (num.toNat + 1) ⋆
              region (sha + 80 + BitVec.ofNat 64 num.toNat + 1 + BitVec.ofNat 64 (111 - num.toNat))
                16 ⋆ region out md.toNat ⋆ region sha 64 ⋆
              bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
              bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆
              bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆
              bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆
              region kptr 640 ⋆ region wptr 128 ⋆ R)) m80 := by
          have h := s80.2; rw [hsp1, hsp2] at h; exact sep_ct_fin1 h
        refine wpGen_ct_call_has (fun () m2 tr2 =>
            (region out md.toNat ⋆ Sha512Ctx208CtMem sha num md hi lo ⋆
              region kptr 640 ⋆ region wptr 128 ⋆ R) m2 ∧
            tr2 = trMid ++ [.branch true, .call "sha512_memzero"] ++
              sha512MemzeroLeak (sha + 80 + BitVec.ofNat 64 num.toNat + 1)
                (BitVec.ofNat 64 (111 - num.toNat))) ?_ ?_
        · rw [sha512CtxCtEnv_call_memzero]; dsimp only [vals, Arg.val, sha512MemzeroCtSpec]
          refine ⟨_, by rw [hzLen]; exact hmZ, fun m2 hm2 =>
            ⟨?_, by simp [trMid, List.append_assoc]⟩⟩
          dsimp only [Sha512Ctx208CtMem]; rw [hsp1, hsp2]; rw [hzLen] at hm2
          exact sep_ct_fin1_back hm2
        · rintro ⟨⟩ m2 tr2 ⟨hm2, rfl⟩; t_ct_unfold_raw
          exact sha512CtxFinal208_finish_ct hmd hm2 fun m' hm' => by
            dsimp only [sha512CtxFinal208Leak] at hQ
            rw [ite_eq_right hbadNum, ite_eq_right hbadMd, ite_eq_left hr112] at hQ
            simpa [trMid, List.append_assoc] using hQ m' hm'
      · rw [decide_eq_false hr112]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        rw [show (127 : BitVec 64) - BitVec.ofNat 64 num.toNat =
          BitVec.ofNat 64 (127 - num.toNat) from bv64_sub_nat_ct 127 num.toNat (by omega)
            (by decide)]
        have hsp1 := region_split (a := sha + 80) (n1 := num.toNat + 1) (n2 := 127 - num.toNat)
          (by omega)
        rw [show num.toNat + 1 + (127 - num.toNat) = 128 by omega, haddr1] at hsp1
        have hzLen : (BitVec.ofNat 64 (127 - num.toNat)).toNat = 127 - num.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        let m80 := storeMem m i8 (sha + 80 + BitVec.ofNat 64 num.toNat) 128#8
        have hmZ1 : (region (sha + 80 + BitVec.ofNat 64 num.toNat + 1) (127 - num.toNat) ⋆
            (region (sha + 80) (num.toNat + 1) ⋆ region out md.toNat ⋆ region sha 64 ⋆
              bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
              bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆
              bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆
              bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆
              region kptr 640 ⋆ region wptr 128 ⋆ R)) m80 := by
          have h := s80.2; rw [hsp1] at h; exact sep_ct_fin2 h
        refine wpGen_ct_call_has (fun () m2 tr2 =>
            (region out md.toNat ⋆ Sha512Ctx208CtMem sha num md hi lo ⋆
              region kptr 640 ⋆ region wptr 128 ⋆ R) m2 ∧
            tr2 = trMid ++ [.branch false, .call "sha512_memzero"] ++
              sha512MemzeroLeak (sha + 80 + BitVec.ofNat 64 num.toNat + 1)
                (BitVec.ofNat 64 (127 - num.toNat))) ?_ ?_
        · rw [sha512CtxCtEnv_call_memzero]; dsimp only [vals, Arg.val, sha512MemzeroCtSpec]
          refine ⟨_, by rw [hzLen]; exact hmZ1,
            fun m2 hm2 => ⟨?_, by simp [trMid, List.append_assoc]⟩⟩
          dsimp only [Sha512Ctx208CtMem]; rw [hsp1]; rw [hzLen] at hm2
          exact sep_ct_fin2_back hm2
        · rintro ⟨⟩ m2 tr2 ⟨hm2, rfl⟩
          refine wpGen_ct_call_has (fun () m3 tr3 =>
              (region out md.toNat ⋆ Sha512Ctx208CtMem sha num md hi lo ⋆
                region kptr 640 ⋆ region wptr 128 ⋆ R) m3 ∧
              tr3 = trMid ++ [.branch false, .call "sha512_memzero"] ++
                sha512MemzeroLeak (sha + 80 + BitVec.ofNat 64 num.toNat + 1)
                  (BitVec.ofNat 64 (127 - num.toNat)) ++
                [.call "sha512_compress_w"] ++ sha512CompressWLeak sha (sha + 80) kptr wptr) ?_ ?_
          · rw [sha512CtxCtEnv_call_compW]; dsimp only [vals, Arg.val, sha512CompressWCtSpec]
            refine ⟨region out md.toNat ⋆ bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
                bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆
                bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆
                bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆ R,
              by dsimp only [Sha512Ctx208CtMem] at hm2; exact sep_ac hm2,
              fun m3 hm3 => ⟨by dsimp only [Sha512Ctx208CtMem]; exact sep_ac hm3,
                by simp [List.append_assoc]⟩⟩
          · rintro ⟨⟩ m3 tr3 ⟨hm3, rfl⟩
            have hsp112 := region_split (a := sha + 80) (n1 := 112) (n2 := 16) (by decide)
            rw [show (112 + 16 : Nat) = 128 from rfl] at hsp112
            refine wpGen_ct_call_has (fun () m4 tr4 =>
                (region out md.toNat ⋆ Sha512Ctx208CtMem sha num md hi lo ⋆
                  region kptr 640 ⋆ region wptr 128 ⋆ R) m4 ∧
                tr4 = trMid ++ [.branch false, .call "sha512_memzero"] ++
                  sha512MemzeroLeak (sha + 80 + BitVec.ofNat 64 num.toNat + 1)
                    (BitVec.ofNat 64 (127 - num.toNat)) ++
                  [.call "sha512_compress_w"] ++ sha512CompressWLeak sha (sha + 80) kptr wptr ++
                  [.call "sha512_memzero"] ++ sha512MemzeroLeak (sha + 80) 112#64) ?_ ?_
            · rw [sha512CtxCtEnv_call_memzero]; dsimp only [vals, Arg.val, sha512MemzeroCtSpec]
              refine ⟨region (sha + 80 + 112#64) 16 ⋆ region out md.toNat ⋆ region sha 64 ⋆
                  bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
                  bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆
                  bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆
                  bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆
                  region kptr 640 ⋆ region wptr 128 ⋆ R,
                by dsimp only [Sha512Ctx208CtMem] at hm3; rw [hsp112] at hm3
                   exact sep_ct_fin_z112 hm3,
                fun m4 hm4 => ⟨by dsimp only [Sha512Ctx208CtMem]; rw [hsp112]
                                  exact sep_ct_fin_z112_back hm4,
                  by simp [List.append_assoc]⟩⟩
            · rintro ⟨⟩ m4 tr4 ⟨hm4, rfl⟩; t_ct_unfold_raw
              exact sha512CtxFinal208_finish_ct hmd hm4 fun m' hm' => by
                dsimp only [sha512CtxFinal208Leak] at hQ
                rw [ite_eq_right hbadNum, ite_eq_right hbadMd, ite_eq_right hr112] at hQ
                simpa [trMid, List.append_assoc] using hQ m' hm'

public theorem sha384CtxFinal208_ct :
    ∀ xs m tr Q X, sha384CtxFinal208CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtxCtEnv sha384CtxFinal208Fn.body xs m tr Q X := by
  rintro ⟨out, sha, kptr, wptr, ⟨⟩⟩ m tr Q X ⟨num, md, hi, lo, R, hpre⟩
  dsimp only [Func.wpGen, sha384CtxFinal208Fn]; t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
  have hnumSet : (BitVec.setWidth 64 num).toNat = num.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans num.isLt (by decide))]
  have hbadNumEq : (128 : BitVec 64).ule (BitVec.setWidth 64 num) = decide (128 ≤ num.toNat) := by
    simp [BitVec.ule, hnumSet, BitVec.toNat_ofNat]
  by_cases hbadNum : 128 ≤ num.toNat
  · rw [ite_eq_left hbadNum] at hpre; rcases hpre with ⟨hm, hQ⟩
    have hldNum := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
      num (R := R) hm
    refine ⟨num, hldNum, ?_⟩
    rw [hbadNumEq, decide_eq_true hbadNum]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    dsimp only [sha384CtxFinal208Leak] at hQ; rw [ite_eq_left hbadNum] at hQ
    simpa [List.append_assoc] using hQ
  · rw [ite_eq_right hbadNum] at hpre
    have hmdSet : (BitVec.setWidth 64 md).toNat = md.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans md.isLt (by decide))]
    by_cases hbadMd : md.toNat ≠ 48
    · rw [ite_eq_left hbadMd] at hpre; rcases hpre with ⟨hm, hQ⟩
      have hldNum := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
        num (R := bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆ R) (sep_ac hm)
      have hldMd := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := sha + 66)
        md (R := bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆ R) (sep_ac hm)
      have hne48 : BitVec.setWidth 64 md ≠ (48 : BitVec 64) := fun h => hbadMd (by
        have := congrArg BitVec.toNat h; rwa [hmdSet] at this)
      refine ⟨num, hldNum, ?_⟩
      rw [hbadNumEq, decide_eq_false hbadNum]
      refine ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨md, hldMd, ?_⟩⟩
      rw [decide_eq_false hne48]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
      dsimp only [sha384CtxFinal208Leak] at hQ
      rw [ite_eq_right hbadNum, ite_eq_right hbadMd] at hQ
      simpa [List.append_assoc] using hQ
    · rw [ite_eq_right hbadMd] at hpre; rcases hpre with ⟨hm, hQ⟩
      have hmd48 : md.toNat = 48 := Classical.not_not.mp hbadMd
      have h48 : BitVec.setWidth 64 md = (48 : BitVec 64) :=
        BitVec.eq_of_toNat_eq (by rw [hmdSet, hmd48]; rfl)
      have hldNum := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
        num (R := region out 48 ⋆ region sha 64 ⋆ bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆ bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆
          region (sha + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)
        (by dsimp only [Sha512Ctx208CtMem] at hm; exact sep_ac hm)
      have hldMd := loadVal_scalar_ct (t := i16) rfl rfl (by decide) (by decide) (a := sha + 66)
        md (R := region out 48 ⋆ region sha 64 ⋆ bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 hi.toInt) ⋆ bytes (sha + 72) (Int.toBytes 8 lo.toInt) ⋆
          region (sha + 80) 128 ⋆ region kptr 640 ⋆ region wptr 128 ⋆ R)
        (by dsimp only [Sha512Ctx208CtMem] at hm; exact sep_ac hm)
      refine ⟨num, hldNum, ?_⟩
      rw [hbadNumEq, decide_eq_false hbadNum]
      refine ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨md, hldMd, ?_⟩⟩
      rw [decide_eq_true h48]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
      refine wpGen_ct_call_has Q ?_ (fun ⟨r, ⟨⟩⟩ m' tr' hr => by t_ct_unfold_raw; exact hr)
      rw [sha512CtxCtEnv_call_final]; dsimp only [vals, Arg.val, sha512CtxFinal208CtSpec]
      refine ⟨num, md, hi, lo, R, ?_⟩
      rw [ite_eq_right hbadNum, ite_eq_right (fun h => h.1 hmd48), hmd48]
      refine ⟨hm, fun m' hm' => ?_⟩
      dsimp only [sha384CtxFinal208Leak] at hQ
      rw [ite_eq_right hbadNum, ite_eq_left hmd48] at hQ
      simpa [List.append_assoc] using hQ m' hm'

public theorem hkdfExtractSha512Ctx_ct :
    ∀ xs m tr Q X, hkdfExtractSha512CtxCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtxCtEnv hkdfExtractSha512CtxFn.body xs m tr Q X := by
  rintro ⟨outKey, outLen, secret, seclen, salt, slen, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExtractSha512CtxFn]; t_ct_unfold_raw
  dsimp only [hkdfExtractSha512CtxCtSpec] at hpre
  by_cases hok : slen.toNat < maxMsgBytes ∧ seclen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    let Rlen := (if outLen = 0#64 then emp else region outLen 8) ⋆ R
    have hsp := region_split (a := outKey) (n1 := 64) (n2 := hmacWorkBytes) (by decide)
    rw [show (64 + hmacWorkBytes : Nat) = 1216 from rfl] at hsp; rw [hsp] at hm
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (1#64, ()) ∧ (region outKey 64 ⋆
        region salt slen.toNat ⋆ region secret seclen.toNat ⋆ region (outKey + 64) hmacWorkBytes ⋆
        Rlen) m1 ∧ tr1 = tr ++ [.call "hmac_sha512"] ++
        hmacSha512Leak outKey salt slen secret seclen (outKey + 64)) ?_ ?_
    · rw [sha512CtxCtEnv_call_hmac]; dsimp only [vals, Arg.val]
      simp only [hmacSha512CtSpec, ctSpecCond, hok]
      exact ⟨Rlen, by dsimp only [Rlen]; exact sep_ac hm, fun _ h => ⟨trivial, h, by simp⟩⟩
    · rintro _ m1 tr1 ⟨rfl, hm1, rfl⟩; dsimp only [Rlen] at hm1; t_ct_unfold_raw
      dsimp only [CmpOp.evalBits]; rw [show (0 : BitVec 64) = 0#64 from rfl]
      refine ⟨fun h10 => Bool.noConfusion h10, fun _ => ?_⟩
      by_cases hnull : outLen = 0#64
      · subst hnull; simp only [↓reduceIte, decide_eq_false (by decide : ¬ (0#64 ≠ 0#64))]
          at hm1 hQ ⊢
        refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        simpa [hkdfExtractSha512CtxLeak, hok, List.append_assoc] using
          hQ m1 (by rw [hsp]; exact sep_ac hm1)
      · simp only [hnull, ↓reduceIte, decide_eq_true hnull] at hm1 hQ ⊢
        refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        have s1 := store_region_bits (b := 8) (base := outLen) (len := 8) (off := 0) 64#64
          (R := region outKey 64 ⋆ region salt slen.toNat ⋆ region secret seclen.toNat ⋆
            region (outKey + 64) hmacWorkBytes ⋆ R) (by decide) (by decide) (by decide)
          (sep_ac hm1)
        simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s1
        refine ⟨s1.1, ?_⟩
        simpa [hkdfExtractSha512CtxLeak, hok, hnull, List.append_assoc] using
          hQ _ (by rw [hsp]; exact sep_ac s1.2)
  · rw [ite_eq_right hok] at hpre
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (0#64, ()) ∧ m1 = m ∧
        tr1 = tr ++ [.call "hmac_sha512"] ++
          hmacSha512Leak outKey salt slen secret seclen (outKey + 64)) ?_ ?_
    · rw [sha512CtxCtEnv_call_hmac]; dsimp only [vals, Arg.val]
      simp only [hmacSha512CtSpec, ctSpecCond, hok, ite_false]
      exact ⟨trivial, trivial, by simp⟩
    · rintro _ m1 tr1 ⟨rfl, rfl, rfl⟩; t_ct_unfold_raw
      dsimp only [CmpOp.evalBits]; rw [show (0 : BitVec 64) = 0#64 from rfl, decide_eq_true rfl]
      refine ⟨fun _ => by simpa [hkdfExtractSha512CtxLeak, hok, List.append_assoc] using hpre,
        fun hne => Bool.noConfusion hne⟩

/-- Closed 18-function `ModuleOkG ObsSem.ct sha512CtxCtEnv sha512CtxMod` with zero `False` stubs. -/
public theorem sha512CtxMod_ct_ok : ModuleOkG ObsSem.ct sha512CtxCtEnv sha512CtxMod :=
  moduleOkG_of_checkAcyclic sha512CtxMod_acyclic sha512CtxMod_allWf fun fn h xs m tr Q X hc => by
    have lift {as rs : List Ty} {f : Func as rs} {xs' : Tup Val as} {Q' : PostG LeakTrace rs}
        (hwf : f.Wf) (hct : f.wpGen ObsSem.ct sha512CtEnv xs' m tr Q' X) :
        f.wpGen ObsSem.ct sha512CtxCtEnv xs' m tr Q' X :=
      Func.wpGen_env_mono ObsSem.ct_mono sha512CtEnv_refines_ctx hwf hct
    simp only [sha512CtxMod, sha512CtxFns, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hc with ⟨R, hm, hQ⟩; exact sha512InitK_ct sha512CtxCtEnv hm hQ
    · rcases hc with ⟨R, hm, hQ⟩; exact sha512InitIv_ct sha512CtxCtEnv hm hQ
    · rcases hc with ⟨R, hm, hQ⟩; exact sha512StoreBe_ct sha512CtxCtEnv hm hQ
    · exact sha512Memzero_ct sha512CtxCtEnv xs m tr Q X hc
    · exact sha512CopyBytes_ct sha512CtxCtEnv xs m tr Q X hc
    · rcases hc with ⟨R, hm, hQ⟩; exact sha512CompressW_ct sha512CtxCtEnv hm hQ
    · exact lift (by t_wf_reify) (sha512CompressBlocks_ct xs m tr Q X hc)
    · exact lift (by t_wf_reify) (sha512FinalizeTail_ct xs m tr Q X hc)
    · exact lift (by t_wf_reify) (sha512HashK_ct xs m tr Q X hc)
    · exact lift (by t_wf_reify) (hmacSha512_ct xs m tr Q X hc)
    · exact opensslCleanse_ct xs m tr Q X hc
    · exact sha512CtxInit_ct xs m tr Q X hc
    · exact sha384CtxInit_ct xs m tr Q X hc
    · exact sha512CtxUpdate208_ct xs m tr Q X hc
    · exact sha512CtxStoreBeN_ct sha512CtxCtEnv xs m tr Q X hc
    · exact sha512CtxFinal208_ct xs m tr Q X hc
    · exact sha384CtxFinal208_ct xs m tr Q X hc
    · exact hkdfExtractSha512Ctx_ct xs m tr Q X hc

/-! ## 4. `Func.IsCT`, 2-Run Noninterference, & Concrete Non-Vacuity Witnesses -/

public theorem sha512CtxStoreBeN_isCT :
    Func.IsCT sha512CtxCtEnv sha512CtxStoreBeNFn.body
      (fun (p : BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2, ()))
      (fun _ m => m)
      (fun p m => p.2.2.toNat ≤ 8 ∧ ∃ R, (region p.1 (8 * p.2.2.toNat) ⋆ region p.2.1 64 ⋆ R) m)
      (fun p => sha512CtxStoreBeNLeak p.1 p.2.1 p.2.2) := by
  rintro ⟨out, st, nw⟩ m tr₀ ⟨hnw, R, hm⟩
  exact sha512CtxStoreBeN_ct sha512CtxCtEnv _ m tr₀ _ _ ⟨hnw, R, hm, fun _ _ => rfl⟩

@[expose] public def sha512CtxUpdate208CtValid
    (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 16 × BitVec 16 ×
      BitVec 32 × BitVec 64) (m : Mem 64) : Prop :=
  let (c, data, len, kptr, wptr, num, md, hi, lo) := p
  if 128 ≤ num.toNat then
    ∃ R, (bytes (c + 64) (Int.toBytes 2 num.toInt) ⋆ R) m
  else if len = 0#64 ∨ sha512CtxUpdateOvf hi lo len = true then
    ∃ R, (Sha512Ctx208CtMem c num md hi lo ⋆ R) m
  else
    ∃ R, (Sha512Ctx208CtMem c num md hi lo ⋆ region data len.toNat ⋆
      region kptr 640 ⋆ region wptr 128 ⋆ R) m

public theorem sha512CtxUpdate208_isCT :
    Func.IsCT sha512CtxCtEnv sha512CtxUpdate208Fn.body
      (fun p _ => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, ()))
      (fun _ m => m)
      sha512CtxUpdate208CtValid
      (fun p => sha512CtxUpdate208Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2) := by
  rintro ⟨c, data, len, kptr, wptr, num, md, hi, lo⟩ m tr₀ hval
  apply sha512CtxUpdate208_ct _ m tr₀
  dsimp only [sha512CtxUpdate208CtValid] at hval
  refine ⟨num, md, hi, lo, ?_⟩
  by_cases hbad : 128 ≤ num.toNat
  · rw [ite_eq_left hbad] at hval; rcases hval with ⟨R, hm⟩
    exact ⟨R, by rw [ite_eq_left hbad]; exact ⟨hm, rfl⟩⟩
  · rw [ite_eq_right hbad] at hval
    by_cases hlen0 : len = 0#64
    · rw [ite_eq_left (Or.inl hlen0)] at hval; rcases hval with ⟨R, hm⟩
      exact ⟨R, by rw [ite_eq_right hbad, ite_eq_left hlen0]; exact ⟨hm, rfl⟩⟩
    · by_cases hovf : sha512CtxUpdateOvf hi lo len = true
      · rw [ite_eq_left (Or.inr hovf)] at hval; rcases hval with ⟨R, hm⟩
        exact ⟨R, by rw [ite_eq_right hbad, ite_eq_right hlen0, ite_eq_left hovf]; exact ⟨hm, rfl⟩⟩
      · rw [ite_eq_right (by rintro (h | h) <;> contradiction)] at hval
        rcases hval with ⟨R, hm⟩
        refine ⟨R, ?_⟩
        rw [ite_eq_right hbad, ite_eq_right hlen0, ite_eq_right hovf]
        exact ⟨hm, fun _ _ => rfl⟩

@[expose] public def sha512CtxFinal208CtValid
    (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 16 × BitVec 16 ×
      BitVec 32 × BitVec 64) (m : Mem 64) : Prop :=
  let (out, sha, kptr, wptr, num, md, hi, lo) := p
  if 128 ≤ num.toNat then
    ∃ R, (bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆ R) m
  else if md.toNat ≠ 48 ∧ md.toNat ≠ 64 then
    ∃ R, (bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
      bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆ R) m
  else
    ∃ R, (region out md.toNat ⋆ Sha512Ctx208CtMem sha num md hi lo ⋆
      region kptr 640 ⋆ region wptr 128 ⋆ R) m

public theorem sha512CtxFinal208_isCT :
    Func.IsCT sha512CtxCtEnv sha512CtxFinal208Fn.body
      (fun p _ => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, ()))
      (fun _ m => m)
      sha512CtxFinal208CtValid
      (fun p => sha512CtxFinal208Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1) := by
  rintro ⟨out, sha, kptr, wptr, num, md, hi, lo⟩ m tr₀ hval
  apply sha512CtxFinal208_ct _ m tr₀
  dsimp only [sha512CtxFinal208CtValid] at hval
  refine ⟨num, md, hi, lo, ?_⟩
  by_cases hbad : 128 ≤ num.toNat
  · rw [ite_eq_left hbad] at hval; rcases hval with ⟨R, hm⟩
    exact ⟨R, by rw [ite_eq_left hbad]; exact ⟨hm, rfl⟩⟩
  · rw [ite_eq_right hbad] at hval
    by_cases hmd : md.toNat ≠ 48 ∧ md.toNat ≠ 64
    · rw [ite_eq_left hmd] at hval; rcases hval with ⟨R, hm⟩
      exact ⟨R, by rw [ite_eq_right hbad, ite_eq_left hmd]; exact ⟨hm, rfl⟩⟩
    · rw [ite_eq_right hmd] at hval; rcases hval with ⟨R, hm⟩
      exact ⟨R, by rw [ite_eq_right hbad, ite_eq_right hmd]; exact ⟨hm, fun _ _ => rfl⟩⟩

@[expose] public def sha384CtxFinal208CtValid
    (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 16 × BitVec 16 ×
      BitVec 32 × BitVec 64) (m : Mem 64) : Prop :=
  let (out, sha, kptr, wptr, num, md, hi, lo) := p
  if 128 ≤ num.toNat then
    ∃ R, (bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆ R) m
  else if md.toNat ≠ 48 then
    ∃ R, (bytes (sha + 64) (Int.toBytes 2 num.toInt) ⋆
      bytes (sha + 66) (Int.toBytes 2 md.toInt) ⋆ R) m
  else
    ∃ R, (region out 48 ⋆ Sha512Ctx208CtMem sha num md hi lo ⋆
      region kptr 640 ⋆ region wptr 128 ⋆ R) m

public theorem sha384CtxFinal208_isCT :
    Func.IsCT sha512CtxCtEnv sha384CtxFinal208Fn.body
      (fun p _ => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, ()))
      (fun _ m => m)
      sha384CtxFinal208CtValid
      (fun p => sha384CtxFinal208Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1) := by
  rintro ⟨out, sha, kptr, wptr, num, md, hi, lo⟩ m tr₀ hval
  apply sha384CtxFinal208_ct _ m tr₀
  dsimp only [sha384CtxFinal208CtValid] at hval
  refine ⟨num, md, hi, lo, ?_⟩
  by_cases hbad : 128 ≤ num.toNat
  · rw [ite_eq_left hbad] at hval; rcases hval with ⟨R, hm⟩
    exact ⟨R, by rw [ite_eq_left hbad]; exact ⟨hm, rfl⟩⟩
  · rw [ite_eq_right hbad] at hval
    by_cases hmd : md.toNat ≠ 48
    · rw [ite_eq_left hmd] at hval; rcases hval with ⟨R, hm⟩
      exact ⟨R, by rw [ite_eq_right hbad, ite_eq_left hmd]; exact ⟨hm, rfl⟩⟩
    · rw [ite_eq_right hmd] at hval; rcases hval with ⟨R, hm⟩
      exact ⟨R, by rw [ite_eq_right hbad, ite_eq_right hmd]; exact ⟨hm, fun _ _ => rfl⟩⟩

private theorem mk_ctx208_ct_bytes (sha : BitVec 64) (num md : BitVec 16)
    (hi : BitVec 32) (lo : BitVec 64) :
    ∃ bs : List UInt8, bs.length = 208 ∧ Sha512Ctx208CtMem sha num md hi lo (bs.At sha) := by
  let z64 := List.replicate 64 (0 : UInt8)
  let z128 := List.replicate 128 (0 : UInt8)
  have hz64 : z64.length = 64 := List.length_replicate
  have hz128 : z128.length = 128 := List.length_replicate
  let bNum := Int.toBytes 2 num.toInt
  let bMd := Int.toBytes 2 md.toInt
  let bHi := Int.toBytes 4 hi.toInt
  let bLo := Int.toBytes 8 lo.toInt
  have hNum : bNum.length = 2 := Int.toBytes_length 2 _
  have hMd : bMd.length = 2 := Int.toBytes_length 2 _
  have hHi : bHi.length = 4 := Int.toBytes_length 4 _
  have hLo : bLo.length = 8 := Int.toBytes_length 8 _
  let bs := z64 ++ (bNum ++ (bMd ++ (bHi ++ (bLo ++ z128))))
  have hLen : bs.length = 208 := by
    simp only [bs, List.length_append, hz64, hNum, hMd, hHi, hLo, hz128]
  refine ⟨bs, hLen, ?_⟩
  have h0 : (bytes sha z64 ⋆ bytes (sha + 64) (bNum ++ (bMd ++ (bHi ++ (bLo ++ z128)))))
      (bs.At sha) := by
    have hsp := bytes_append_sep sha z64 (bNum ++ (bMd ++ (bHi ++ (bLo ++ z128))))
      (by simp only [List.length_append, hz64, hNum, hMd, hHi, hLo, hz128]; decide)
    rw [hz64] at hsp; exact (congrFun hsp (bs.At sha)).mp rfl
  have h1 : bytes (sha + 64) (bNum ++ (bMd ++ (bHi ++ (bLo ++ z128)))) =
      (bytes (sha + 64) bNum ⋆ bytes (sha + 66) (bMd ++ (bHi ++ (bLo ++ z128)))) := by
    have hsp := bytes_append_sep (sha + 64) bNum (bMd ++ (bHi ++ (bLo ++ z128)))
      (by simp only [List.length_append, hNum, hMd, hHi, hLo, hz128]; decide)
    rw [hNum, show sha + 64 + BitVec.ofNat 64 2 = sha + 66 from by rw [BitVec.add_assoc]; rfl]
      at hsp
    exact hsp
  have h2 : bytes (sha + 66) (bMd ++ (bHi ++ (bLo ++ z128))) =
      (bytes (sha + 66) bMd ⋆ bytes (sha + 68) (bHi ++ (bLo ++ z128))) := by
    have hsp := bytes_append_sep (sha + 66) bMd (bHi ++ (bLo ++ z128))
      (by simp only [List.length_append, hMd, hHi, hLo, hz128]; decide)
    rw [hMd, show sha + 66 + BitVec.ofNat 64 2 = sha + 68 from by rw [BitVec.add_assoc]; rfl]
      at hsp
    exact hsp
  have h3 : bytes (sha + 68) (bHi ++ (bLo ++ z128)) =
      (bytes (sha + 68) bHi ⋆ bytes (sha + 72) (bLo ++ z128)) := by
    have hsp := bytes_append_sep (sha + 68) bHi (bLo ++ z128)
      (by simp only [List.length_append, hHi, hLo, hz128]; decide)
    rw [hHi, show sha + 68 + BitVec.ofNat 64 4 = sha + 72 from by rw [BitVec.add_assoc]; rfl]
      at hsp
    exact hsp
  have h4 : bytes (sha + 72) (bLo ++ z128) =
      (bytes (sha + 72) bLo ⋆ bytes (sha + 80) z128) := by
    have hsp := bytes_append_sep (sha + 72) bLo z128 (by simp only [hLo, hz128]; decide)
    rw [hLo, show sha + 72 + BitVec.ofNat 64 8 = sha + 80 from by rw [BitVec.add_assoc]; rfl]
      at hsp
    exact hsp
  rw [h1, h2, h3, h4] at h0
  have r0 := sep_bytes_to_region (a := sha) (n := 64) hz64
    (R := bytes (sha + 64) bNum ⋆ bytes (sha + 66) bMd ⋆ bytes (sha + 68) bHi ⋆
      bytes (sha + 72) bLo ⋆ bytes (sha + 80) z128) (sep_ac h0)
  have r1 := sep_bytes_to_region (a := sha + 80) (n := 128) hz128
    (R := region sha 64 ⋆ bytes (sha + 64) bNum ⋆ bytes (sha + 66) bMd ⋆
      bytes (sha + 68) bHi ⋆ bytes (sha + 72) bLo) (sep_ac r0)
  dsimp only [Sha512Ctx208CtMem]; exact sep_ac r1

/-- Concrete non-vacuity witness for `sha512CtxStoreBeNCtSpec`. -/
public theorem sha512CtxStoreBeNCtSpec_nonvacuous :
    ∃ xs m tr Q X, sha512CtxStoreBeNCtSpec xs m tr Q X := by
  let z128 := List.replicate 128 (0 : UInt8)
  have hz128 : z128.length = 128 := List.length_replicate
  have hm : (region 0x10000#64 64 ⋆ region 0x10040#64 64 ⋆ emp) (z128.At 0x10000#64) := by
    have hr : region 0x10000#64 128 (z128.At 0x10000#64) := ⟨z128, hz128, rfl⟩
    rw [show (128 : Nat) = 64 + 64 from rfl, region_split (by decide)] at hr
    rw [sep_emp]; exact hr
  exact ⟨(0x10000#64, 0x10040#64, 8#64, ()), z128.At 0x10000#64, [], fun _ _ _ => True,
    fun _ _ _ _ _ => False, by decide, emp, hm, fun _ _ => trivial⟩

/-- Concrete non-vacuity witness for `sha512CtxUpdate208CtSpec` (active streaming path). -/
public theorem sha512CtxUpdate208CtSpec_nonvacuous :
    ∃ xs m tr Q X, sha512CtxUpdate208CtSpec xs m tr Q X := by
  obtain ⟨ctxBs, hctxLen, hctxMem⟩ := mk_ctx208_ct_bytes 0x10000#64 0#16 64#16 0#32 0#64
  let zRest := List.replicate (16 + 640 + 128) (0 : UInt8)
  have hzRest : zRest.length = 784 := List.length_replicate
  let m := (ctxBs ++ zRest).At 0x10000#64
  have hsp : (bytes 0x10000#64 ctxBs ⋆ bytes (0x10000#64 + 208#64) zRest) m := by
    have h := bytes_append_sep 0x10000#64 ctxBs zRest (by rw [hctxLen, hzRest]; decide)
    rw [hctxLen] at h; exact (congrFun h m).mp rfl
  have hmCtx : (Sha512Ctx208CtMem 0x10000#64 0#16 64#16 0#32 0#64 ⋆
      region (0x10000#64 + 208#64) 784) m :=
    sep_mono2 (P1 := bytes 0x10000#64 ctxBs) (P2 := bytes (0x10000#64 + 208#64) zRest)
      (fun _ hm1 => hm1 ▸ hctxMem) (fun _ hm2 => ⟨zRest, hzRest, hm2.symm⟩) m hsp
  have hspR : region (0x10000#64 + 208#64) 784 =
      (region 0x100D0#64 16 ⋆ (region 0x100E0#64 640 ⋆ region 0x10360#64 128)) := by
    rw [show (784 : Nat) = 16 + (640 + 128) from rfl, region_split (by decide),
      region_split (by decide)]
    rw [show (0x10000#64 : BitVec 64) + 208#64 = 0x100D0#64 from rfl,
      show (0x100D0#64 : BitVec 64) + 16#64 = 0x100E0#64 from rfl,
      show (0x100E0#64 : BitVec 64) + 640#64 = 0x10360#64 from rfl]
  rw [hspR] at hmCtx
  refine ⟨(0x10000#64, 0x100D0#64, 16#64, 0x100E0#64, 0x10360#64, ()), m, [],
    fun _ _ _ => True, fun _ _ _ _ _ => False, 0#16, 64#16, 0#32, 0#64, emp, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  exact ⟨by rw [sep_emp]; exact sep_ac hmCtx, fun _ _ => trivial⟩

/-- Concrete non-vacuity witness for `sha512CtxFinal208CtSpec` (valid SHA-512 finalization). -/
public theorem sha512CtxFinal208CtSpec_nonvacuous :
    ∃ xs m tr Q X, sha512CtxFinal208CtSpec xs m tr Q X := by
  obtain ⟨ctxBs, hctxLen, hctxMem⟩ := mk_ctx208_ct_bytes 0x10000#64 0#16 64#16 0#32 0#64
  let zRest := List.replicate (64 + 640 + 128) (0 : UInt8)
  have hzRest : zRest.length = 832 := List.length_replicate
  let m := (ctxBs ++ zRest).At 0x10000#64
  have hsp : (bytes 0x10000#64 ctxBs ⋆ bytes (0x10000#64 + 208#64) zRest) m := by
    have h := bytes_append_sep 0x10000#64 ctxBs zRest (by rw [hctxLen, hzRest]; decide)
    rw [hctxLen] at h; exact (congrFun h m).mp rfl
  have hmCtx : (Sha512Ctx208CtMem 0x10000#64 0#16 64#16 0#32 0#64 ⋆
      region (0x10000#64 + 208#64) 832) m :=
    sep_mono2 (P1 := bytes 0x10000#64 ctxBs) (P2 := bytes (0x10000#64 + 208#64) zRest)
      (fun _ hm1 => hm1 ▸ hctxMem) (fun _ hm2 => ⟨zRest, hzRest, hm2.symm⟩) m hsp
  have hspR : region (0x10000#64 + 208#64) 832 =
      (region 0x100D0#64 64 ⋆ (region 0x10110#64 640 ⋆ region 0x10390#64 128)) := by
    rw [show (832 : Nat) = 64 + (640 + 128) from rfl, region_split (by decide),
      region_split (by decide)]
    rw [show (0x10000#64 : BitVec 64) + 208#64 = 0x100D0#64 from rfl,
      show (0x100D0#64 : BitVec 64) + 64#64 = 0x10110#64 from rfl,
      show (0x10110#64 : BitVec 64) + 640#64 = 0x10390#64 from rfl]
  rw [hspR] at hmCtx
  refine ⟨(0x100D0#64, 0x10000#64, 0x10110#64, 0x10390#64, ()), m, [],
    fun _ _ _ => True, fun _ _ _ _ _ => False, 0#16, 64#16, 0#32, 0#64, emp, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  exact ⟨by rw [sep_emp]; exact sep_ac hmCtx, fun _ _ => trivial⟩

/-- Concrete non-vacuity witness for `sha384CtxFinal208CtSpec` (valid SHA-384 finalization). -/
public theorem sha384CtxFinal208CtSpec_nonvacuous :
    ∃ xs m tr Q X, sha384CtxFinal208CtSpec xs m tr Q X := by
  obtain ⟨ctxBs, hctxLen, hctxMem⟩ := mk_ctx208_ct_bytes 0x10000#64 0#16 48#16 0#32 0#64
  let zRest := List.replicate (48 + 640 + 128) (0 : UInt8)
  have hzRest : zRest.length = 816 := List.length_replicate
  let m := (ctxBs ++ zRest).At 0x10000#64
  have hsp : (bytes 0x10000#64 ctxBs ⋆ bytes (0x10000#64 + 208#64) zRest) m := by
    have h := bytes_append_sep 0x10000#64 ctxBs zRest (by rw [hctxLen, hzRest]; decide)
    rw [hctxLen] at h; exact (congrFun h m).mp rfl
  have hmCtx : (Sha512Ctx208CtMem 0x10000#64 0#16 48#16 0#32 0#64 ⋆
      region (0x10000#64 + 208#64) 816) m :=
    sep_mono2 (P1 := bytes 0x10000#64 ctxBs) (P2 := bytes (0x10000#64 + 208#64) zRest)
      (fun _ hm1 => hm1 ▸ hctxMem) (fun _ hm2 => ⟨zRest, hzRest, hm2.symm⟩) m hsp
  have hspR : region (0x10000#64 + 208#64) 816 =
      (region 0x100D0#64 48 ⋆ (region 0x10100#64 640 ⋆ region 0x10380#64 128)) := by
    rw [show (816 : Nat) = 48 + (640 + 128) from rfl, region_split (by decide),
      region_split (by decide)]
    rw [show (0x10000#64 : BitVec 64) + 208#64 = 0x100D0#64 from rfl,
      show (0x100D0#64 : BitVec 64) + 48#64 = 0x10100#64 from rfl,
      show (0x10100#64 : BitVec 64) + 640#64 = 0x10380#64 from rfl]
  rw [hspR] at hmCtx
  refine ⟨(0x100D0#64, 0x10000#64, 0x10100#64, 0x10380#64, ()), m, [],
    fun _ _ _ => True, fun _ _ _ _ _ => False, 0#16, 48#16, 0#32, 0#64, emp, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  exact ⟨by rw [sep_emp]; exact sep_ac hmCtx, fun _ _ => trivial⟩

end LeanQbe.T.Examples.Crypto.Sha512.Ctx
