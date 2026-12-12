/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha256.Ctx
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Proofs
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Functional `ModuleOk` & Closed `ObsSem.ct` Proofs for 112-Byte `SHA256_CTX` (`Sha256.CtxProofs`)

Proves end-to-end functional correctness (`sha256CtxMod_ok`) and constant-time noninterference
(`sha256CtxMod_ct_ok`, `sha256Bssl_isCT`, `sha256Bssl_noninterference`, `sha256Bssl_wp_and_ct`)
for all `11` procedures of `sha256CtxMod`, including:
- Exact 64-bit `(Nl, Nh)` carry arithmetic (`bssl_nl_nh_carry`) and multi-call `>= 2^61` B
  overflow rejection (`prev_bits_ovf_iff`).
- Exact 112-byte `OPENSSL_cleanse` postcondition in `SHA256_Final`.
- Exact agreement of `SHA256_bssl` with `Sha256.sha256Digest`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha256

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.HmacHkdf

/-! ## 1. 64-Bit `(Nl, Nh)` Bit-Counter & Big-Endian Length Arithmetic -/

private theorem bv64_zext32_toNat (x : BitVec 32) : (BitVec.zeroExtend 64 x).toNat = x.toNat := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))

private theorem testBit_hi32_add_lo32 (hi lo i : Nat) (hlo : lo < 2 ^ 32) :
    (hi * 2 ^ 32 + lo).testBit i = if i < 32 then lo.testBit i else hi.testBit (i - 32) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h32 : i < 32
  · rw [ite_eq_left h32, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have heven : 2 ^ (32 - i) = 2 ^ (32 - i - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    have hdiv : (hi * 2 ^ 32 + lo) / 2 ^ i = hi * 2 ^ (32 - i) + lo / 2 ^ i := by
      rw [hpow, show hi * (2 ^ i * 2 ^ (32 - i)) = 2 ^ i * (hi * 2 ^ (32 - i)) by ac_rfl,
          Nat.mul_add_div (Nat.two_pow_pos i)]
    rw [hdiv, heven, ← Nat.mul_assoc]
    congr 1; rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  · rw [ite_eq_right h32, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (hi * 2 ^ 32 + lo) / 2 ^ i = hi / 2 ^ (i - 32) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
          show (hi * 2 ^ 32 + lo) / 2 ^ 32 = hi by
            rw [Nat.mul_comm hi (2 ^ 32), Nat.mul_add_div (by decide : 0 < 2 ^ 32),
                Nat.div_eq_of_lt hlo, Nat.add_zero]]
    rw [hdiv]

private theorem prev_bits_toNat (nl nh : BitVec 32) :
    ((BitVec.zeroExtend 64 nh <<< (32 : Nat)) ||| BitVec.zeroExtend 64 nl).toNat =
      nh.toNat * 2 ^ 32 + nl.toNat := by
  have hnl : nl.toNat < 2 ^ 32 := nl.isLt
  have hnh : nh.toNat < 2 ^ 32 := nh.isLt
  have heq : ((BitVec.zeroExtend 64 nh <<< (32 : Nat)) ||| BitVec.zeroExtend 64 nl) =
      BitVec.ofNat 64 (nh.toNat * 2 ^ 32 + nl.toNat) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true,
      Bool.true_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, testBit_hi32_add_lo32 _ _ _ hnl]
    by_cases h32 : i < 32
    · simp [h32, BitVec.getLsbD]
    · have hge : 32 ≤ i := by omega
      have hnlF : nl.toNat.testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hnl (Nat.pow_le_pow_right (by decide) hge))]
        rfl
      simp [h32, hnlF, BitVec.getLsbD]
      intro _; omega
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem prev_bits_ovf_iff (nl nh : BitVec 32) (len : BitVec 64)
    (hlen : len.toNat < maxSha256Bytes) :
    (BitVec.allOnes 64 - (len <<< (3 : Nat))).ult
      ((BitVec.zeroExtend 64 nh <<< (32 : Nat)) ||| BitVec.zeroExtend 64 nl) = true ↔
    2 ^ 64 ≤ nh.toNat * 2 ^ 32 + nl.toNat + 8 * len.toNat := by
  have hadd : (len <<< (3 : Nat)).toNat = 8 * len.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by dsimp [maxSha256Bytes] at hlen; omega)]
    omega
  have hmax : (BitVec.allOnes 64 - (len <<< (3 : Nat))).toNat = 2 ^ 64 - 1 - 8 * len.toNat := by
    rw [BitVec.toNat_sub, hadd, BitVec.toNat_allOnes]
    dsimp [maxSha256Bytes] at hlen; omega
  simp only [BitVec.ult, hmax, prev_bits_toNat, decide_eq_true_eq]
  dsimp [maxSha256Bytes] at hlen; omega

private theorem bssl_nl_nh_carry (nl nh : BitVec 32) (len : BitVec 64)
    (_hlen : len.toNat < maxSha256Bytes)
    (hovf : nh.toNat * 2 ^ 32 + nl.toNat + 8 * len.toNat < 2 ^ 64) :
    let l := nl + (BitVec.setWidth 32 len <<< (3 : Nat))
    let nh2 := nh + (if l.ult nl then 1#32 else 0#32) + BitVec.setWidth 32 (len >>> (29 : Nat))
    l = BitVec.ofNat 32 ((nh.toNat * 2 ^ 32 + nl.toNat + 8 * len.toNat) % 2 ^ 32) ∧
    nh2 = BitVec.ofNat 32 ((nh.toNat * 2 ^ 32 + nl.toNat + 8 * len.toNat) / 2 ^ 32) := by
  intro l nh2
  have hnl : nl.toNat < 2 ^ 32 := nl.isLt
  have hnh : nh.toNat < 2 ^ 32 := nh.isLt
  have hlo : (BitVec.setWidth 32 len <<< (3 : Nat)).toNat = (8 * len.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    have : len.toNat % 2 ^ 32 * 8 % 2 ^ 32 = (8 * len.toNat) % 2 ^ 32 := by omega
    exact this
  have hhi : (BitVec.setWidth 32 (len >>> (29 : Nat))).toNat = (8 * len.toNat) / 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hlNat : l.toNat = (nl.toNat + (8 * len.toNat) % 2 ^ 32) % 2 ^ 32 := by
    dsimp only [l]; rw [BitVec.toNat_add, hlo]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [hlNat, BitVec.toNat_ofNat, Nat.mod_mod]
    omega
  · apply BitVec.eq_of_toNat_eq
    dsimp only [nh2]
    rw [BitVec.toNat_add, BitVec.toNat_add, hhi, BitVec.toNat_ofNat]
    by_cases hc : nl.toNat + (8 * len.toNat) % 2 ^ 32 < 2 ^ 32
    · have hult : l.ult nl = false := by
        simp only [BitVec.ult, hlNat, decide_eq_false_iff_not]; omega
      rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
      have hnh0 : nh.toNat + 0 < 2 ^ 32 := by omega
      have htot : nh.toNat + 8 * len.toNat / 2 ^ 32 < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt (by decide : 0 < 2 ^ 32), Nat.mod_eq_of_lt hnh0,
          Nat.add_zero, Nat.mod_eq_of_lt htot, Nat.mod_eq_of_lt (by omega)]; omega
    · have hult : l.ult nl = true := by
        simp only [BitVec.ult, hlNat, decide_eq_true_eq]; omega
      rw [hult]; simp only [↓reduceIte, BitVec.toNat_ofNat]
      have hnh1 : nh.toNat + 1 < 2 ^ 32 := by omega
      have htot : nh.toNat + 1 + 8 * len.toNat / 2 ^ 32 < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.mod_eq_of_lt hnh1,
          Nat.mod_eq_of_lt htot, Nat.mod_eq_of_lt (by omega)]; omega

private theorem u64ToBEBytes_eq_nh_nl (n : Nat) (hn : n < 2 ^ 64) :
    wordToBEBytes (BitVec.ofNat 32 (n / 2 ^ 32)) ++
      wordToBEBytes (BitVec.ofNat 32 (n % 2 ^ 32)) = u64ToBEBytes n := by
  dsimp only [wordToBEBytes, u64ToBEBytes]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨congrArg UInt8.ofNat (by omega), congrArg UInt8.ofNat (by omega),
    congrArg UInt8.ofNat (by omega), congrArg UInt8.ofNat (by omega),
    congrArg UInt8.ofNat (by omega), congrArg UInt8.ofNat (by omega),
    congrArg UInt8.ofNat (by omega), congrArg UInt8.ofNat (by omega)⟩

private theorem store_region4_u32_word {base : BitVec 64} (w : Word)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region base 4 ⋆ R) m) :
    storeOk m i32 base ∧ (Eq ((wordToLEBytes w).At base) ⋆ R) (storeMem m i32 base w) := by
  have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := 4) hf) hm
  rw [sep_ex_l] at hmC; obtain ⟨v0, hv0⟩ := hmC
  obtain ⟨hok, hm'⟩ := store_cell (t := i32) w (by decide) hv0
  refine ⟨hok, ?_⟩
  have hcellEq : cell (t := i32) base w = Eq ((wordToLEBytes w).At base) := by
    have h1 := array32_eq_flatMap_At base [w] (by simp)
    simpa [array, sep_emp] using h1
  rwa [hcellEq] at hm'

/-! ## 2. Exact 112-Byte `BsslSha256CtxMem` Separation Predicate & Splitting Lemmas -/

/-- Exact 112-byte BoringSSL `SHA256_CTX` memory invariant for accumulated bytes `acc`:
- `+0..31`: `h[0..7]` = `sha256Chain acc`
- `+32..35`: `Nl` = `(8 * acc.length) % 2^32`
- `+36..39`: `Nh` = `(8 * acc.length) / 2^32`
- `+40..103`: `data[0..63]` holding `sha256Tail acc` in prefix `[0..r-1]`
- `+104..107`: `num` = `acc.length % 64`
- `+108..111`: `md_len` = `32`. -/
@[expose] public def BsslSha256CtxMem (acc : List UInt8) (sha : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 64
  array (t := i32) sha (sha256Chain acc).toWords ⋆
  cell (t := i32) (sha + 32#64) (BitVec.ofNat 32 ((8 * acc.length) % 2 ^ 32)) ⋆
  cell (t := i32) (sha + 36#64) (BitVec.ofNat 32 ((8 * acc.length) / 2 ^ 32)) ⋆
  Eq ((sha256Tail acc).At (sha + 40#64)) ⋆
  region (sha + 40#64 + BitVec.ofNat 64 r) (64 - r) ⋆
  cell (t := i32) (sha + 104#64) (BitVec.ofNat 32 r) ⋆
  cell (t := i32) (sha + 108#64) 32#32

private theorem split_ctx112 (sha : BitVec 64) :
    region sha 112 =
      (region sha 32 ⋆ region (sha + 32#64) 4 ⋆ region (sha + 36#64) 4 ⋆
       region (sha + 40#64) 64 ⋆ region (sha + 104#64) 4 ⋆ region (sha + 108#64) 4) := by
  rw [show (112 : Nat) = 32 + (4 + (4 + (64 + (4 + 4)))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide),
      bv_add_ofNat_add, bv_add_ofNat_add, bv_add_ofNat_add, bv_add_ofNat_add]
  simp only [Nat.reduceAdd]
  funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩

private theorem store_region4_cell {base : BitVec 64} (w : Word)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region base 4 ⋆ R) m) :
    storeOk m i32 base ∧ (cell (t := i32) base w ⋆ R) (storeMem m i32 base w) := by
  have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := 4) hf) hm
  rw [sep_ex_l] at hmC; obtain ⟨v0, hv0⟩ := hmC
  exact store_cell (t := i32) w (by decide) hv0

private theorem sha256CtxCtMem_to_region {sha : BitVec 64} {nl nh num md : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Sha256CtxCtMem sha nl nh num md ⋆ R) m) :
    (region sha 112 ⋆ R) m := by
  refine sep_mono (fun f hf => ?_) hm
  rw [split_ctx112 sha]
  dsimp only [Sha256CtxCtMem] at hf
  have h1 := sep_mono (P' := region (sha + 32#64) 4) (fun _ hc => cell_to_region (b := 4) hc)
    (sep_ac hf : (cell (t := i32) (sha + 32#64) nl ⋆ (region sha 32 ⋆
      cell (t := i32) (sha + 36#64) nh ⋆ region (sha + 40#64) 64 ⋆
      cell (t := i32) (sha + 104#64) num ⋆ cell (t := i32) (sha + 108#64) md)) f)
  have h2 := sep_mono (P' := region (sha + 36#64) 4) (fun _ hc => cell_to_region (b := 4) hc)
    (sep_ac h1 : (cell (t := i32) (sha + 36#64) nh ⋆ (region sha 32 ⋆ region (sha + 32#64) 4 ⋆
      region (sha + 40#64) 64 ⋆ cell (t := i32) (sha + 104#64) num ⋆
      cell (t := i32) (sha + 108#64) md)) f)
  have h3 := sep_mono (P' := region (sha + 104#64) 4) (fun _ hc => cell_to_region (b := 4) hc)
    (sep_ac h2 : (cell (t := i32) (sha + 104#64) num ⋆ (region sha 32 ⋆ region (sha + 32#64) 4 ⋆
      region (sha + 36#64) 4 ⋆ region (sha + 40#64) 64 ⋆ cell (t := i32) (sha + 108#64) md)) f)
  have h4 := sep_mono (P' := region (sha + 108#64) 4) (fun _ hc => cell_to_region (b := 4) hc)
    (sep_ac h3 : (cell (t := i32) (sha + 108#64) md ⋆ (region sha 32 ⋆ region (sha + 32#64) 4 ⋆
      region (sha + 36#64) 4 ⋆ region (sha + 40#64) 64 ⋆ region (sha + 104#64) 4)) f)
  exact sep_ac h4

private theorem bsslSha256CtxMem_to_ctMem {acc : List UInt8} {sha : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BsslSha256CtxMem acc sha ⋆ R) m) :
    (Sha256CtxCtMem sha (BitVec.ofNat 32 ((8 * acc.length) % 2 ^ 32))
      (BitVec.ofNat 32 ((8 * acc.length) / 2 ^ 32)) (BitVec.ofNat 32 (acc.length % 64)) 32#32 ⋆
      R) m := by
  dsimp only [BsslSha256CtxMem, Sha256CtxCtMem] at hm ⊢
  have h1 := sep_array_to_region (t := i32) (n := 32) (by rw [State.toWords_length]; rfl)
    (by decide) (sep_ac hm : (array (t := i32) sha (sha256Chain acc).toWords ⋆
      (cell (t := i32) (sha + 32#64) (BitVec.ofNat 32 ((8 * acc.length) % 2 ^ 32)) ⋆
        cell (t := i32) (sha + 36#64) (BitVec.ofNat 32 ((8 * acc.length) / 2 ^ 32)) ⋆
        Eq ((sha256Tail acc).At (sha + 40#64)) ⋆
        region (sha + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64) ⋆
        cell (t := i32) (sha + 104#64) (BitVec.ofNat 32 (acc.length % 64)) ⋆
        cell (t := i32) (sha + 108#64) 32#32 ⋆ R)) m)
  have h2 := sep_bytes_to_region (n := acc.length % 64) (sha256Tail_length acc) (sep_ac h1 :
    (Eq ((sha256Tail acc).At (sha + 40#64)) ⋆ (region sha 32 ⋆
      cell (t := i32) (sha + 32#64) (BitVec.ofNat 32 ((8 * acc.length) % 2 ^ 32)) ⋆
      cell (t := i32) (sha + 36#64) (BitVec.ofNat 32 ((8 * acc.length) / 2 ^ 32)) ⋆
      region (sha + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64) ⋆
      cell (t := i32) (sha + 104#64) (BitVec.ofNat 32 (acc.length % 64)) ⋆
      cell (t := i32) (sha + 108#64) 32#32 ⋆ R)) m)
  have h3 : ((region (sha + 40#64) (acc.length % 64) ⋆
        region ((sha + 40#64) + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64)) ⋆
      (region sha 32 ⋆
        cell (t := i32) (sha + 32#64) (BitVec.ofNat 32 ((8 * acc.length) % 2 ^ 32)) ⋆
        cell (t := i32) (sha + 36#64) (BitVec.ofNat 32 ((8 * acc.length) / 2 ^ 32)) ⋆
        cell (t := i32) (sha + 104#64) (BitVec.ofNat 32 (acc.length % 64)) ⋆
        cell (t := i32) (sha + 108#64) 32#32 ⋆ R)) m :=
    sep_ac h2
  rw [region_merge_eq (n := 64) (by omega) (by decide)] at h3
  exact sep_ac h3

private theorem load_ctCtx_fields {sha : BitVec 64} {nl nh num md : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Sha256CtxCtMem sha nl nh num md ⋆ R) m) :
    loadVal m i32 (sha + 32#64) = some nl ∧ loadVal m i32 (sha + 36#64) = some nh ∧
    loadVal m i32 (sha + 104#64) = some num ∧ loadVal m i32 (sha + 108#64) = some md := by
  dsimp only [Sha256CtxCtMem] at hm
  refine ⟨loadVal_cell (t := i32) (by decide) (sep_ac hm : (cell (t := i32) (sha + 32#64) nl ⋆
      (region sha 32 ⋆ cell (t := i32) (sha + 36#64) nh ⋆ region (sha + 40#64) 64 ⋆
        cell (t := i32) (sha + 104#64) num ⋆ cell (t := i32) (sha + 108#64) md ⋆ R)) m),
    loadVal_cell (t := i32) (by decide) (sep_ac hm : (cell (t := i32) (sha + 36#64) nh ⋆
      (region sha 32 ⋆ cell (t := i32) (sha + 32#64) nl ⋆ region (sha + 40#64) 64 ⋆
        cell (t := i32) (sha + 104#64) num ⋆ cell (t := i32) (sha + 108#64) md ⋆ R)) m),
    loadVal_cell (t := i32) (by decide) (sep_ac hm : (cell (t := i32) (sha + 104#64) num ⋆
      (region sha 32 ⋆ cell (t := i32) (sha + 32#64) nl ⋆ cell (t := i32) (sha + 36#64) nh ⋆
        region (sha + 40#64) 64 ⋆ cell (t := i32) (sha + 108#64) md ⋆ R)) m),
    loadVal_cell (t := i32) (by decide) (sep_ac hm : (cell (t := i32) (sha + 108#64) md ⋆
      (region sha 32 ⋆ cell (t := i32) (sha + 32#64) nl ⋆ cell (t := i32) (sha + 36#64) nh ⋆
        region (sha + 40#64) 64 ⋆ cell (t := i32) (sha + 104#64) num ⋆ R)) m)⟩

private theorem load_bsslCtx_fields {acc : List UInt8} {sha : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BsslSha256CtxMem acc sha ⋆ R) m) :
    loadVal m i32 (sha + 32#64) = some (BitVec.ofNat 32 ((8 * acc.length) % 2 ^ 32)) ∧
    loadVal m i32 (sha + 36#64) = some (BitVec.ofNat 32 ((8 * acc.length) / 2 ^ 32)) ∧
    loadVal m i32 (sha + 104#64) = some (BitVec.ofNat 32 (acc.length % 64)) ∧
    loadVal m i32 (sha + 108#64) = some 32#32 :=
  load_ctCtx_fields (bsslSha256CtxMem_to_ctMem hm)

/-! ## 3. Functional WP Specifications & Proofs (`SHA256_Init/Update/Final/bssl`) -/

@[expose] public def sha256CtxInitSpec : Spec [i64] [i64] :=
  fun (sha, ()) m Q _ =>
    ∃ R, (region sha 112 ⋆ R) m ∧
      ∀ m', (BsslSha256CtxMem [] sha ⋆ R) m' → Q (1#64, ()) m'

private theorem sha256CtxInit_wp (Γ : Env)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X)
    (hInitIv : ∀ xs m Q X, sha256InitIvSpec xs m Q X → Γ "sha256_init_iv" [i64] [] xs m Q X) :
    ∀ xs m Q X, sha256CtxInitSpec xs m Q X → Func.wp Γ sha256CtxInitBody xs m Q X := by
  rintro ⟨(sha : BitVec 64), ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, sha256CtxInitBody]
  refine stepMemzero_wp hZero (n := 112) rfl (R := R) hm fun m1 hm1 => ?_
  have hm1Reg := sep_bytes_to_region (n := 112) List.length_replicate hm1
  rw [split_ctx112 sha] at hm1Reg
  let R1 := region (sha + 32#64) 4 ⋆ region (sha + 36#64) 4 ⋆ region (sha + 40#64) 64 ⋆
    region (sha + 104#64) 4 ⋆ region (sha + 108#64) 4 ⋆ R
  refine stepCall (fun () m2 => (array (t := i32) sha H0.toWords ⋆ R1) m2)
    (hInitIv _ m1 _ X ⟨R1, by dsimp only [R1, Arg.val]; exact sep_ac hm1Reg, fun _ h => h⟩)
    fun () m2 hm2 => ?_
  dsimp only [R1] at hm2; t_wp_unfold
  obtain ⟨hok1, hm3⟩ := store_region4_cell 0#32 (sep_ac hm2 : (region (sha + 32#64) 4 ⋆
    (array (t := i32) sha H0.toWords ⋆ region (sha + 36#64) 4 ⋆ region (sha + 40#64) 64 ⋆
      region (sha + 104#64) 4 ⋆ region (sha + 108#64) 4 ⋆ R)) m2)
  obtain ⟨hok2, hm4⟩ := store_region4_cell 0#32 (sep_ac hm3 : (region (sha + 36#64) 4 ⋆
    (cell (t := i32) (sha + 32#64) 0#32 ⋆ array (t := i32) sha H0.toWords ⋆
      region (sha + 40#64) 64 ⋆ region (sha + 104#64) 4 ⋆ region (sha + 108#64) 4 ⋆ R)) _)
  obtain ⟨hok3, hm5⟩ := store_region4_cell 0#32 (sep_ac hm4 : (region (sha + 104#64) 4 ⋆
    (cell (t := i32) (sha + 32#64) 0#32 ⋆ cell (t := i32) (sha + 36#64) 0#32 ⋆
      array (t := i32) sha H0.toWords ⋆ region (sha + 40#64) 64 ⋆ region (sha + 108#64) 4 ⋆ R)) _)
  obtain ⟨hok4, hm6⟩ := store_region4_cell 32#32 (sep_ac hm5 : (region (sha + 108#64) 4 ⋆
    (cell (t := i32) (sha + 32#64) 0#32 ⋆ cell (t := i32) (sha + 36#64) 0#32 ⋆
      cell (t := i32) (sha + 104#64) 0#32 ⋆ array (t := i32) sha H0.toWords ⋆
      region (sha + 40#64) 64 ⋆ R)) _)
  refine ⟨hok1, hok2, hok3, hok4, hQ _ ?_⟩
  dsimp only [BsslSha256CtxMem, sha256Chain, compressBlocks, sha256Tail]
  simp only [List.length_nil, Nat.zero_mod, Nat.mul_zero, Nat.zero_div, Nat.sub_zero,
    List.drop_nil, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  rw [← eq_nil_At (sha + 40#64)]
  exact sep_ac hm6

/-- Functional specification for `SHA256_Update(sha, data, len, kptr, wptr)`:
- When `acc.length + len.toNat < 2^61`: streams `dbs` into `BsslSha256CtxMem (acc ++ dbs) sha`
  and returns `1#64`.
- When `len.toNat ≥ 2^61` or cumulative `acc.length + len.toNat ≥ 2^61`: preserves
  `BsslSha256CtxMem acc sha` untouched and returns `0#64`. -/
private theorem sep_cell1_eq {a : BitVec 64} {v v' : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (h : v = v') (hm : (cell (t := i32) a v ⋆ R) m) : (cell (t := i32) a v' ⋆ R) m := h ▸ hm
private theorem sep_cell2_eq {a1 a2 : BitVec 64} {v1 v1' v2 v2' : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (h1 : v1 = v1') (h2 : v2 = v2')
    (hm : (cell (t := i32) a1 v1 ⋆ (cell (t := i32) a2 v2 ⋆ R)) m) :
    (cell (t := i32) a1 v1' ⋆ (cell (t := i32) a2 v2' ⋆ R)) m := by subst h1; subst h2; exact hm
private theorem sep_wp_upd0 {Nh Nl H B Num Md D K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Nh ⋆ (Nl ⋆ (H ⋆ B ⋆ Num ⋆ Md ⋆ D ⋆ K ⋆ W ⋆ R))) m) :
    (H ⋆ B ⋆ Num ⋆ (Nl ⋆ Nh ⋆ Md) ⋆ D ⋆ K ⋆ W ⋆ R) m := sep_ac h
private theorem sep_wp_upd1 {Nh Nl H T B Num Md D1 D2 K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Nh ⋆ (Nl ⋆ (H ⋆ T ⋆ B ⋆ Num ⋆ Md ⋆ (D1 ⋆ D2) ⋆ K ⋆ W ⋆ R))) m) :
    (B ⋆ D1 ⋆ (H ⋆ T ⋆ Num ⋆ (Nl ⋆ Nh ⋆ Md) ⋆ D2 ⋆ K ⋆ W ⋆ R)) m := sep_ac h
private theorem sep_wp_upd2 {Nh Nl H T B1 B2 Num Md D K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Nh ⋆ (Nl ⋆ (H ⋆ T ⋆ (B1 ⋆ B2) ⋆ Num ⋆ Md ⋆ D ⋆ K ⋆ W ⋆ R))) m) :
    (B1 ⋆ D ⋆ (H ⋆ T ⋆ B2 ⋆ Num ⋆ (Nl ⋆ Nh ⋆ Md) ⋆ K ⋆ W ⋆ R)) m := sep_ac h
private theorem sep_wp_upd2_done {Num B1 D H T B2 Nl Nh Md K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Num ⋆ (B1 ⋆ D ⋆ H ⋆ T ⋆ B2 ⋆ (Nl ⋆ Nh ⋆ Md) ⋆ K ⋆ W ⋆ R)) m) :
    ((H ⋆ Nl ⋆ Nh ⋆ (T ⋆ B1) ⋆ B2 ⋆ Num ⋆ Md) ⋆ D ⋆ K ⋆ W ⋆ R) m := sep_ac h
private theorem sep_wp_updA_done {Num T D2 H B Nl Nh Md D1 K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Num ⋆ (T ⋆ D2 ⋆ H ⋆ B ⋆ (Nl ⋆ Nh ⋆ Md) ⋆ D1 ⋆ K ⋆ W ⋆ R)) m) :
    ((H ⋆ Nl ⋆ Nh ⋆ T ⋆ B ⋆ Num ⋆ Md) ⋆ (D1 ⋆ D2) ⋆ K ⋆ W ⋆ R) m := sep_ac h
private theorem sep_ct_upd0 {Nh Nl H B Num Md D K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Nh ⋆ (Nl ⋆ (H ⋆ B ⋆ Num ⋆ Md ⋆ D ⋆ K ⋆ W ⋆ R))) m) :
    (H ⋆ B ⋆ Num ⋆ (Nl ⋆ Nh ⋆ Md) ⋆ D ⋆ K ⋆ W ⋆ R) m := sep_ac h
private theorem sep_ct_upd1 {Nh Nl H B1 B2 Num Md D1 D2 K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Nh ⋆ (Nl ⋆ (H ⋆ (B1 ⋆ B2) ⋆ Num ⋆ Md ⋆ (D1 ⋆ D2) ⋆ K ⋆ W ⋆ R))) m) :
    (B2 ⋆ D1 ⋆ (H ⋆ B1 ⋆ Num ⋆ (Nl ⋆ Nh ⋆ Md) ⋆ D2 ⋆ K ⋆ W ⋆ R)) m := sep_ac h
private theorem sep_ct_upd2 {Nh Nl H B1 B2 Num Md D K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Nh ⋆ (Nl ⋆ (H ⋆ (B1 ⋆ B2) ⋆ Num ⋆ Md ⋆ D ⋆ K ⋆ W ⋆ R))) m) :
    (B2 ⋆ D ⋆ (H ⋆ B1 ⋆ Num ⋆ (Nl ⋆ Nh ⋆ Md) ⋆ K ⋆ W ⋆ R)) m := sep_ac h
private theorem sep_ct_upd2_done {Num B2 D H B1 Nl Nh Md K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Num ⋆ (B2 ⋆ D ⋆ H ⋆ B1 ⋆ (Nl ⋆ Nh ⋆ Md) ⋆ K ⋆ W ⋆ R)) m) :
    ((H ⋆ Nl ⋆ Nh ⋆ (B1 ⋆ B2) ⋆ Num ⋆ Md) ⋆ (D ⋆ K ⋆ W) ⋆ R) m := sep_ac h
private theorem sep_ct_updA_done {Num B D2 H Nl Nh Md D1 K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Num ⋆ (B ⋆ D2 ⋆ H ⋆ (Nl ⋆ Nh ⋆ Md) ⋆ D1 ⋆ K ⋆ W ⋆ R)) m) :
    ((H ⋆ Nl ⋆ Nh ⋆ B ⋆ Num ⋆ Md) ⋆ (D1 ⋆ D2) ⋆ K ⋆ W ⋆ R) m := sep_ac h
private theorem sep_ct_upd_done {C D K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D ⋆ K ⋆ W ⋆ R) m) : (C ⋆ (D ⋆ K ⋆ W) ⋆ R) m := sep_ac h
private theorem sep_upd_nl_wp {H Nl Nh T B Num Md D K W R : Mem 64 → Prop} {m : Mem 64}
    (h : ((H ⋆ Nl ⋆ Nh ⋆ T ⋆ B ⋆ Num ⋆ Md) ⋆ D ⋆ K ⋆ W ⋆ R) m) :
    (Nl ⋆ (H ⋆ Nh ⋆ T ⋆ B ⋆ Num ⋆ Md ⋆ D ⋆ K ⋆ W ⋆ R)) m := sep_ac h
private theorem sep_upd_nh_wp {Nl H Nh T B Num Md D K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Nl ⋆ (H ⋆ Nh ⋆ T ⋆ B ⋆ Num ⋆ Md ⋆ D ⋆ K ⋆ W ⋆ R)) m) :
    (Nh ⋆ (Nl ⋆ (H ⋆ T ⋆ B ⋆ Num ⋆ Md ⋆ D ⋆ K ⋆ W ⋆ R))) m := sep_ac h
private theorem sep_upd_nl_ct {H Nl Nh B Num Md D K W R : Mem 64 → Prop} {m : Mem 64}
    (h : ((H ⋆ Nl ⋆ Nh ⋆ B ⋆ Num ⋆ Md) ⋆ (D ⋆ K ⋆ W) ⋆ R) m) :
    (Nl ⋆ (H ⋆ Nh ⋆ B ⋆ Num ⋆ Md ⋆ D ⋆ K ⋆ W ⋆ R)) m := sep_ac h
private theorem sep_upd_nh_ct {Nl H Nh B Num Md D K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Nl ⋆ (H ⋆ Nh ⋆ B ⋆ Num ⋆ Md ⋆ D ⋆ K ⋆ W ⋆ R)) m) :
    (Nh ⋆ (Nl ⋆ (H ⋆ B ⋆ Num ⋆ Md ⋆ D ⋆ K ⋆ W ⋆ R))) m := sep_ac h
private theorem sep_upd_compB {H B Num Meta D K W RA : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ B ⋆ Num ⋆ Meta ⋆ D ⋆ K ⋆ W ⋆ RA) m) :
    (H ⋆ D ⋆ K ⋆ W ⋆ (B ⋆ Num ⋆ Meta ⋆ RA)) m := sep_ac h
private theorem sep_wp_updA_cp {H D1 D2 K W B1 B2 Num Meta RA : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (D1 ⋆ D2) ⋆ K ⋆ W ⋆ ((B1 ⋆ B2) ⋆ Num ⋆ Meta ⋆ RA)) m) :
    (B1 ⋆ D2 ⋆ (H ⋆ B2 ⋆ Num ⋆ Meta ⋆ D1 ⋆ K ⋆ W ⋆ RA)) m := sep_ac h
private theorem sep_ct_updA_cp {H D1 D2 K W B Num Meta RA : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (D1 ⋆ D2) ⋆ K ⋆ W ⋆ (B ⋆ Num ⋆ Meta ⋆ RA)) m) :
    (B ⋆ D2 ⋆ (H ⋆ Num ⋆ Meta ⋆ D1 ⋆ K ⋆ W ⋆ RA)) m := sep_ac h
private theorem sep_wp_updA_num {B1 D2 H B2 Num Meta D1 K W RA : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ D2 ⋆ (H ⋆ B2 ⋆ Num ⋆ Meta ⋆ D1 ⋆ K ⋆ W ⋆ RA)) m) :
    (Num ⋆ (B1 ⋆ D2 ⋆ H ⋆ B2 ⋆ Meta ⋆ D1 ⋆ K ⋆ W ⋆ RA)) m := sep_ac h
private theorem sep_ct_updA_num {B D2 H Num Meta D1 K W RA : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ D2 ⋆ (H ⋆ Num ⋆ Meta ⋆ D1 ⋆ K ⋆ W ⋆ RA)) m) :
    (Num ⋆ (B ⋆ D2 ⋆ H ⋆ Meta ⋆ D1 ⋆ K ⋆ W ⋆ RA)) m := sep_ac h
private theorem sep_upd1_blk {B2 D1 H B1 Num Meta D2 K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (B2 ⋆ D1 ⋆ (H ⋆ B1 ⋆ Num ⋆ Meta ⋆ D2 ⋆ K ⋆ W ⋆ R)) m) :
    (H ⋆ (B1 ⋆ B2) ⋆ K ⋆ W ⋆ (Num ⋆ Meta ⋆ D1 ⋆ D2 ⋆ R)) m := sep_ac h
private theorem sep_wp_upd1_zero {H B K W Num Meta D1 D2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ B ⋆ K ⋆ W ⋆ (Num ⋆ Meta ⋆ D1 ⋆ D2 ⋆ R)) m) :
    (B ⋆ (H ⋆ K ⋆ W ⋆ Num ⋆ Meta ⋆ D1 ⋆ D2 ⋆ R)) m := sep_ac h
private theorem sep_ct_upd1_zero {H B K W Num Meta D1 D2 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((H ⋆ B ⋆ K ⋆ W) ⋆ (Num ⋆ Meta ⋆ D1 ⋆ D2 ⋆ R)) m) :
    (B ⋆ (H ⋆ Num ⋆ Meta ⋆ D1 ⋆ D2 ⋆ K ⋆ W ⋆ R)) m := sep_ac h
private theorem sep_wp_upd1_al {B H K W Num Meta D1 D2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (H ⋆ K ⋆ W ⋆ Num ⋆ Meta ⋆ D1 ⋆ D2 ⋆ R)) m) :
    (H ⋆ B ⋆ Num ⋆ Meta ⋆ D2 ⋆ K ⋆ W ⋆ (D1 ⋆ R)) m := sep_ac h
private theorem sep_ct_upd1_al {B H Num Meta D1 D2 K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (H ⋆ Num ⋆ Meta ⋆ D1 ⋆ D2 ⋆ K ⋆ W ⋆ R)) m) :
    (H ⋆ B ⋆ Num ⋆ Meta ⋆ D2 ⋆ K ⋆ W ⋆ (D1 ⋆ R)) m := sep_ac h
private theorem sep_upd1_post {C D2 K W D1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D2 ⋆ K ⋆ W ⋆ (D1 ⋆ R)) m) : (C ⋆ (D1 ⋆ D2) ⋆ K ⋆ W ⋆ R) m := sep_ac h
private theorem sep_wp_upd2_num {B1 D H T B2 Num Meta K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ D ⋆ (H ⋆ T ⋆ B2 ⋆ Num ⋆ Meta ⋆ K ⋆ W ⋆ R)) m) :
    (Num ⋆ (B1 ⋆ D ⋆ H ⋆ T ⋆ B2 ⋆ Meta ⋆ K ⋆ W ⋆ R)) m := sep_ac h
private theorem sep_ct_upd2_num {B2 D H B1 Num Meta K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (B2 ⋆ D ⋆ (H ⋆ B1 ⋆ Num ⋆ Meta ⋆ K ⋆ W ⋆ R)) m) :
    (Num ⋆ (B2 ⋆ D ⋆ H ⋆ B1 ⋆ Meta ⋆ K ⋆ W ⋆ R)) m := sep_ac h

@[expose] public def sha256CtxUpdateBsslSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (sha, data, len, kptr, wptr, ()) m Q _ =>
    ∃ (acc : List UInt8) (R : Mem 64 → Prop),
      acc.length < maxSha256Bytes ∧
      if len.toNat < maxSha256Bytes ∧ acc.length + len.toNat < maxSha256Bytes then
        if len = 0#64 then
          (BsslSha256CtxMem acc sha ⋆ R) m ∧
          ∀ m', (BsslSha256CtxMem acc sha ⋆ R) m' → Q (1#64, ()) m'
        else
          ∃ dbs : List UInt8, len.toNat = dbs.length ∧
            (BsslSha256CtxMem acc sha ⋆ Eq (dbs.At data) ⋆
              array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m ∧
            ∀ m', (BsslSha256CtxMem (acc ++ dbs) sha ⋆ Eq (dbs.At data) ⋆
              array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m' → Q (1#64, ()) m'
      else
        (BsslSha256CtxMem acc sha ⋆ R) m ∧ Q (0#64, ()) m

private theorem sha256CtxUpdateBssl_wp (Γ : Env)
    (hCopy : ∀ xs m Q X, hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X →
      Γ "hmac_memzero" [i64, i64] [] xs m Q X)
    (hCompW : ∀ xs m Q X, sha256CompressWSpec xs m Q X →
      Γ "sha256_compress_w" [i64, i64, i64, i64] [] xs m Q X)
    (hCompB : ∀ xs m Q X, sha256CompressBlocksSpec xs m Q X →
      Γ "sha256_compress_blocks" [i64, i64, i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, sha256CtxUpdateBsslSpec xs m Q X →
      Func.wp Γ sha256CtxUpdateBsslBody xs m Q X := by
  rintro ⟨(sha : BitVec 64), (data : BitVec 64), (len : BitVec 64),
    (kptr : BitVec 64), (wptr : BitVec 64), ⟨⟩⟩ m Q X ⟨acc, R, haccLt, hspec⟩
  dsimp only [Func.wp, sha256CtxUpdateBsslBody]; t_wp_unfold
  let r := acc.length % 64
  have hrLt : r < 64 := Nat.mod_lt _ (by decide)
  have hbitsLt : 8 * acc.length < 2 ^ 64 := by dsimp [maxSha256Bytes] at haccLt; omega
  let nl : BitVec 32 := BitVec.ofNat 32 ((8 * acc.length) % 2 ^ 32)
  let nh : BitVec 32 := BitVec.ofNat 32 ((8 * acc.length) / 2 ^ 32)
  let num : BitVec 32 := BitVec.ofNat 32 r
  have hnumNat : num.toNat = r := by
    dsimp [num]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnlNat : nl.toNat = (8 * acc.length) % 2 ^ 32 := by
    dsimp [nl]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hnhNat : nh.toNat = (8 * acc.length) / 2 ^ 32 := by
    dsimp [nh]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hprevEq : nh.toNat * 2 ^ 32 + nl.toNat = 8 * acc.length := by rw [hnhNat, hnlNat]; omega
  have hnumOk : (64#32).ule num = false := by simp [BitVec.ule, hnumNat]; omega
  have hctxMem : ∃ Rctx, (BsslSha256CtxMem acc sha ⋆ Rctx) m := by
    by_cases hok : len.toNat < maxSha256Bytes ∧ acc.length + len.toNat < maxSha256Bytes
    · rw [ite_eq_left hok] at hspec
      by_cases hz : len = 0#64
      · rw [ite_eq_left hz] at hspec; exact ⟨R, hspec.1⟩
      · rw [ite_eq_right hz] at hspec; rcases hspec with ⟨dbs, _, hm, _⟩
        exact ⟨Eq (dbs.At data) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R, sep_ac hm⟩
    · rw [ite_eq_right hok] at hspec; exact ⟨R, hspec.1⟩
  rcases hctxMem with ⟨Rctx, hmCtx⟩
  obtain ⟨hldNl, hldNh, hldNum, _⟩ := load_bsslCtx_fields hmCtx
  refine ⟨num, hldNum, ?_⟩
  rw [show BitVec.ule 64 num = false from hnumOk]
  refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
  by_cases hlenBig : len.toNat < maxSha256Bytes
  · rw [show (BitVec.ofNat 64 maxSha256Bytes).ule len = false by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : maxSha256Bytes < 2 ^ 64)]; omega]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨nl, hldNl, nh, hldNh, ?_⟩⟩
    by_cases hsumOk : acc.length + len.toNat < maxSha256Bytes
    · have hovfF : (BitVec.allOnes 64 - BitVec.ofNat 64 (8 * len.toNat)).ult
          ((BitVec.setWidth 64 nh <<< (32 : Nat)) ||| BitVec.setWidth 64 nl) = false := by
        have hshl : len <<< (3 : Nat) = BitVec.ofNat 64 (8 * len.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
          dsimp [maxSha256Bytes] at hlenBig; omega
        rw [← hshl]; change (BitVec.allOnes 64 - (len <<< (3 : Nat))).ult
          ((BitVec.zeroExtend 64 nh <<< (32 : Nat)) ||| BitVec.zeroExtend 64 nl) = false
        rw [Bool.eq_false_iff]; intro ht
        have := (prev_bits_ovf_iff nl nh len hlenBig).mp ht
        rw [hprevEq] at this; dsimp [maxSha256Bytes] at hsumOk; omega
      rw [hovfF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      rw [ite_eq_left ⟨hlenBig, hsumOk⟩] at hspec
      by_cases hz : len = 0#64
      · subst hz; rw [ite_eq_left rfl] at hspec
        exact ⟨fun _ => hspec.2 m hspec.1, fun hne => absurd rfl hne⟩
      · rw [ite_eq_right hz] at hspec
        rcases hspec with ⟨dbs, hlenD, hm, hQ⟩
        refine ⟨fun heq => absurd heq hz, fun _ => ?_⟩
        have ⟨hlEq, hnhEq⟩ := bssl_nl_nh_carry nl nh len hlenBig
          (by rw [hprevEq]; dsimp [maxSha256Bytes] at hsumOk; omega)
        rw [hprevEq, show 8 * acc.length + 8 * len.toNat = 8 * (acc ++ dbs).length by
          rw [List.length_append, hlenD]; omega] at hlEq hnhEq
        dsimp only [BsslSha256CtxMem] at hm
        change ((array (t := i32) sha (sha256Chain acc).toWords ⋆ cell (t := i32) (sha + 32#64) nl ⋆
          cell (t := i32) (sha + 36#64) nh ⋆ Eq ((sha256Tail acc).At (sha + 40#64)) ⋆
          region (sha + 40#64 + BitVec.ofNat 64 r) (64 - r) ⋆ cell (t := i32) (sha + 104#64) num ⋆
          cell (t := i32) (sha + 108#64) 32#32) ⋆ _ ⋆ _ ⋆ _ ⋆ _) m at hm
        obtain ⟨hokNl, hm1⟩ := store_cell (t := i32)
          (nl + (BitVec.setWidth 32 len <<< (3 : Nat))) (by decide) (sep_upd_nl_wp hm)
        obtain ⟨hokNh, hm2⟩ := store_cell (t := i32)
          (nh + (if (nl + (BitVec.setWidth 32 len <<< (3 : Nat))).ult nl then 1#32 else 0#32) +
            BitVec.setWidth 32 (len >>> (29 : Nat))) (by decide) (sep_upd_nh_wp hm1)
        let newNl : BitVec 32 := BitVec.ofNat 32 ((8 * (acc ++ dbs).length) % 2 ^ 32)
        let newNh : BitVec 32 := BitVec.ofNat 32 ((8 * (acc ++ dbs).length) / 2 ^ 32)
        have hm2 := sep_cell2_eq hnhEq hlEq hm2
        refine ⟨hokNl, hokNh, ?_⟩
        let Rmeta := cell (t := i32) (sha + 32#64) newNl ⋆ cell (t := i32) (sha + 36#64) newNh ⋆
          cell (t := i32) (sha + 108#64) 32#32
        refine wp_join_group (fun (datA, lenA, ()) mA =>
          ∃ (accA bsA : List UInt8) (RA : Mem 64 → Prop),
            accA.length % 64 = 0 ∧ lenA.toNat = bsA.length ∧
            accA ++ bsA = acc ++ dbs ∧
            (array (t := i32) sha (sha256Chain accA).toWords ⋆ region (sha + 40#64) 64 ⋆
              cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆ Eq (bsA.At datA) ⋆
              array (t := i32) kptr KList ⋆ region wptr 64 ⋆ RA) mA ∧
            ∀ m', (BsslSha256CtxMem (acc ++ dbs) sha ⋆ Eq (bsA.At datA) ⋆
              array (t := i32) kptr KList ⋆ region wptr 64 ⋆ RA) m' → Q (1#64, ()) m') ?_ ?_
        · rintro _ ⟨datA, lenA, ⟨⟩⟩ mA ⟨accA, bsA, RA, haccAl, hlenA, hconcat, hmA, hQA⟩
          t_wp_unfold
          have hsp := bv64_mod64_split lenA
          let nblk := bsA.length / 64; let rem := bsA.length % 64
          have hremLt : rem < 64 := Nat.mod_lt _ (by decide)
          have hlenALt : bsA.length < 2 ^ 64 := hlenA ▸ lenA.isLt
          have hnblkEq : (lenA >>> (6 : Nat)).toNat = nblk := by rw [hsp.1, hlenA]
          have hremEq : (lenA &&& 63#64).toNat = rem := by rw [hsp.2.1, hlenA]
          have hoffEq : ((lenA >>> (6 : Nat)) <<< (6 : Nat)) = BitVec.ofNat 64 (64 * nblk) := by
            rw [hsp.2.2, hlenA]
          let Rcb := region (sha + 40#64) 64 ⋆ cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆ RA
          refine stepCall (fun () mB =>
              (array (t := i32) sha (compressBlocks nblk (sha256Chain accA) bsA).toWords ⋆
                Eq (bsA.At datA) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ Rcb) mB)
            (hCompB _ mA _ X ⟨sha256Chain accA, bsA, Rcb,
              by dsimp only [Arg.val]; rw [hnblkEq]; exact Nat.mul_div_le _ 64,
              Nat.le_of_lt hlenALt, by dsimp only [Rcb, Arg.val]; exact sep_upd_compB hmA,
              fun _ h => by dsimp only [Arg.val] at h; rwa [hnblkEq] at h⟩) fun () mB hmB => ?_
          dsimp only [Rcb] at hmB; t_wp_unfold
          rw [hoffEq]
          have hdatSplit : Eq (bsA.At datA) =
              (Eq ((bsA.take (64 * nblk)).At datA) ⋆
                Eq ((bsA.drop (64 * nblk)).At (datA + BitVec.ofNat 64 (64 * nblk)))) := by
            conv => lhs; rw [← List.take_append_drop (64 * nblk) bsA]
            rw [eq_append_At datA _ _ (by simp; omega),
                List.length_take_of_le (Nat.mul_div_le _ 64)]
          have hbufSplit : region (sha + 40#64) 64 =
              (region (sha + 40#64) rem ⋆
                region (sha + 40#64 + BitVec.ofNat 64 rem) (64 - rem)) := by
            have hs := region_split (a := sha + 40#64) (n1 := rem) (n2 := 64 - rem) (by omega)
            rwa [show rem + (64 - rem) = 64 by omega] at hs
          rw [hdatSplit, hbufSplit] at hmB
          let Rcp := array (t := i32) sha (compressBlocks nblk (sha256Chain accA) bsA).toWords ⋆
            region (sha + 40#64 + BitVec.ofNat 64 rem) (64 - rem) ⋆
            cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆
            Eq ((bsA.take (64 * nblk)).At datA) ⋆ array (t := i32) kptr KList ⋆
            region wptr 64 ⋆ RA
          refine stepCopy_wp hCopy (n := rem) (sbs := bsA.drop (64 * nblk)) (R := Rcp) hremEq
            (by rw [List.length_drop]; dsimp [nblk, rem]; omega)
            (by rw [List.length_drop]; dsimp [nblk]; omega)
            (by dsimp only [Rcp, Arg.val]; exact sep_wp_updA_cp hmB) fun mC hmC => ?_
          dsimp only [Rcp] at hmC; t_wp_unfold
          rw [List.take_of_length_le (by rw [List.length_drop]; dsimp [nblk, rem]; omega)] at hmC
          obtain ⟨hokNum, hmD⟩ := store_cell (t := i32) (BitVec.setWidth 32 (lenA &&& 63#64))
            (by decide) (sep_wp_updA_num hmC)
          refine ⟨hokNum, ?_⟩
          have hrem32 : BitVec.setWidth 32 (lenA &&& 63#64) =
              BitVec.ofNat 32 ((acc ++ dbs).length % 64) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, hremEq, BitVec.toNat_ofNat, ← hconcat, List.length_append]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            dsimp [rem]; omega
          have ⟨hch, htl⟩ := sha256Chain_append_aligned accA bsA haccAl
          rw [hconcat] at hch htl
          have hremAcc : rem = (acc ++ dbs).length % 64 := by
            rw [← hconcat, List.length_append]; dsimp [rem]; omega
          have hmD := sep_cell1_eq hrem32 hmD
          refine hQA _ ?_
          let mD := storeMem mC i32 (sha + 104#64) (BitVec.setWidth 32 (lenA &&& 63#64))
          have hmD' : (BsslSha256CtxMem (acc ++ dbs) sha ⋆
              (Eq ((bsA.take (64 * nblk)).At datA) ⋆
                Eq ((bsA.drop (64 * nblk)).At (datA + BitVec.ofNat 64 (64 * nblk)))) ⋆
              array (t := i32) kptr KList ⋆ region wptr 64 ⋆ RA) mD := by
            dsimp only [BsslSha256CtxMem]
            rw [hch, htl,
                show sha + 40#64 + BitVec.ofNat 64 ((acc ++ dbs).length % 64) =
                  sha + 40#64 + BitVec.ofNat 64 rem by rw [hremAcc],
                show 64 - (acc ++ dbs).length % 64 = 64 - rem by rw [hremAcc]]
            exact sep_wp_updA_done hmD
          rwa [← hdatSplit] at hmD'
        · intro _ hAl; t_wp_unfold
          have hnum64 : BitVec.setWidth 64 num = BitVec.ofNat 64 r := by
            apply BitVec.eq_of_toNat_eq
            rw [show (BitVec.setWidth 64 num).toNat = num.toNat from bv64_zext32_toNat num,
                hnumNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hnum64]
          by_cases hr0 : r = 0
          · have hbv0 : BitVec.ofNat 64 r = 0#64 := by rw [hr0]
            rw [hbv0]; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
            have htlNil : sha256Tail acc = [] :=
              List.eq_nil_of_length_eq_zero (by rw [sha256Tail_length]; exact hr0)
            rw [htlNil, ← eq_nil_At, hr0, show (64 - 0 : Nat) = 64 from rfl,
                show sha + 40#64 + BitVec.ofNat 64 0 = sha + 40#64 from BitVec.add_zero _] at hm2
            simp only [sep_emp] at hm2
            exact hAl (data, len, ()) _ ⟨acc, dbs, R, hr0, hlenD, rfl,
              sep_wp_upd0 hm2, hQ⟩
          · have hbvNe : BitVec.ofNat 64 r ≠ 0#64 := fun heq => by
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
              exact hr0 this
            refine ⟨fun heq => absurd heq hbvNe, fun _ => ?_⟩
            let need := 64 - r
            have hneedBv : (64 - BitVec.ofNat 64 r) = BitVec.ofNat 64 need :=
              bv64_sub_nat 64 r (by omega) (by decide)
            have hneedNat : (BitVec.ofNat 64 need).toNat = need := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [need]; omega)]
            rw [hneedBv]
            by_cases hfill : need ≤ dbs.length
            · rw [show (BitVec.ofNat 64 need).ule len = true by
                simp [BitVec.ule, hneedNat, hlenD]; exact hfill]
              refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
              have hdSplit : Eq (dbs.At data) =
                  (Eq ((dbs.take need).At data) ⋆
                    Eq ((dbs.drop need).At (data + BitVec.ofNat 64 need))) := by
                conv => lhs; rw [← List.take_append_drop need dbs]
                rw [eq_append_At data _ _ (by simp; omega), List.length_take_of_le hfill]
              rw [hdSplit] at hm2
              let Rcp1 := array (t := i32) sha (sha256Chain acc).toWords ⋆
                Eq ((sha256Tail acc).At (sha + 40#64)) ⋆
                cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆
                Eq ((dbs.drop need).At (data + BitVec.ofNat 64 need)) ⋆
                array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R
              refine stepCopy_wp hCopy (n := need) (sbs := dbs.take need) (R := Rcp1) hneedNat
                (by rw [List.length_take_of_le hfill]; exact Nat.le_refl _)
                (by rw [List.length_take_of_le hfill]; omega)
                (by dsimp only [Rcp1, Arg.val, need]; exact sep_wp_upd1 hm2)
                fun m3 hm3 => ?_
              dsimp only [Rcp1] at hm3
              rw [List.take_of_length_le
                (by rw [List.length_take_of_le hfill]; exact Nat.le_refl _)] at hm3
              let fullBlk := sha256Tail acc ++ dbs.take need
              have hblkLen : fullBlk.length = 64 := by
                rw [List.length_append, sha256Tail_length, List.length_take_of_le hfill]
                dsimp [r, need]; omega
              have hblkEq : Eq (fullBlk.At (sha + 40#64)) =
                  (Eq ((sha256Tail acc).At (sha + 40#64)) ⋆
                    Eq ((dbs.take need).At (sha + 40#64 + BitVec.ofNat 64 r))) := by
                dsimp only [fullBlk]
                rw [eq_append_At (sha + 40#64) _ _
                      (by rw [sha256Tail_length, List.length_take_of_le hfill]
                          dsimp [r, need]; omega),
                    sha256Tail_length]
              have hm3B : (array (t := i32) sha (sha256Chain acc).toWords ⋆
                  Eq (fullBlk.At (sha + 40#64)) ⋆ array (t := i32) kptr KList ⋆
                  region wptr 64 ⋆ (cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆
                    Eq ((dbs.take need).At data) ⋆
                    Eq ((dbs.drop need).At (data + BitVec.ofNat 64 need)) ⋆ R)) m3 := by
                rw [hblkEq]; exact sep_upd1_blk hm3
              let Rcomp := cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆
                Eq ((dbs.take need).At data) ⋆
                Eq ((dbs.drop need).At (data + BitVec.ofNat 64 need)) ⋆ R
              refine stepCall (fun () m4 =>
                  (array (t := i32) sha (compressBytes (sha256Chain acc) fullBlk).toWords ⋆
                    Eq (fullBlk.At (sha + 40#64)) ⋆ array (t := i32) kptr KList ⋆
                    region wptr 64 ⋆ Rcomp) m4)
                (hCompW _ m3 _ X ⟨sha256Chain acc, fullBlk, Rcomp, hblkLen,
                  by dsimp only [Rcomp, Arg.val]; exact hm3B, fun _ h => h⟩)
                fun () m4 hm4 => ?_
              dsimp only [Rcomp] at hm4
              have hm4Reg := sep_bytes_to_region hblkLen (sep_wp_upd1_zero hm4)
              refine stepMemzero_wp hZero (n := 64) rfl hm4Reg fun m5 hm5 => ?_
              t_wp_unfold
              have hm5Reg := sep_bytes_to_region (n := 64) List.length_replicate hm5
              have ⟨hal1, hch1, hcon1⟩ := sha256Chain_fill_partial acc dbs hfill
              have hlen1 : (len - BitVec.ofNat 64 need).toNat = (dbs.drop need).length := by
                rw [BitVec.toNat_sub, hlenD, hneedNat, List.length_drop]
                have := len.isLt; rw [hlenD] at this; omega
              refine hAl (data + BitVec.ofNat 64 need, len - BitVec.ofNat 64 need, ()) m5
                ⟨acc ++ dbs.take need, dbs.drop need, Eq ((dbs.take need).At data) ⋆ R,
                  hal1, hlen1, hcon1.symm, ?_, fun m' hm' => ?_⟩
              · rw [hch1]; exact sep_wp_upd1_al hm5Reg
              · have hm'M := sep_upd1_post hm'
                rw [← hdSplit] at hm'M; exact hQ m' hm'M
            · rw [show (BitVec.ofNat 64 need).ule len = false by
                simp [BitVec.ule, hneedNat, hlenD]; omega]
              refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
              have hshort : r + dbs.length < 64 := by dsimp [need] at hfill; omega
              have hremSplit : region (sha + 40#64 + BitVec.ofNat 64 r) (64 - r) =
                  (region (sha + 40#64 + BitVec.ofNat 64 r) dbs.length ⋆
                    region (sha + 40#64 + BitVec.ofNat 64 (r + dbs.length))
                      (64 - (r + dbs.length))) := by
                have hs := region_split (a := sha + 40#64 + BitVec.ofNat 64 r)
                  (n1 := dbs.length) (n2 := 64 - (r + dbs.length)) (by omega)
                rw [show dbs.length + (64 - (r + dbs.length)) = 64 - r by omega,
                    bv_add_ofNat_add (sha + 40#64) r dbs.length] at hs
                exact hs
              rw [hremSplit] at hm2
              let Rcp2 := array (t := i32) sha (sha256Chain acc).toWords ⋆
                Eq ((sha256Tail acc).At (sha + 40#64)) ⋆
                region (sha + 40#64 + BitVec.ofNat 64 (r + dbs.length)) (64 - (r + dbs.length)) ⋆
                cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆
                array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R
              refine stepCopy_wp hCopy (n := dbs.length) (sbs := dbs) (R := Rcp2) hlenD
                (Nat.le_refl _) (by omega)
                (by dsimp only [Rcp2, Arg.val]; exact sep_wp_upd2 hm2)
                fun m3 hm3 => ?_
              dsimp only [Rcp2] at hm3; t_wp_unfold
              rw [List.take_of_length_le (Nat.le_refl _)] at hm3
              obtain ⟨hokNum, hm4⟩ := store_cell (t := i32)
                (BitVec.setWidth 32 (BitVec.ofNat 64 r + len)) (by decide) (sep_wp_upd2_num hm3)
              refine ⟨hokNum, ?_⟩
              have ⟨hchS, htlS⟩ := sha256Chain_append_short acc dbs hshort
              have hmodS : (acc ++ dbs).length % 64 = r + dbs.length := by
                rw [List.length_append]; dsimp [r]; omega
              have hnnumEq : BitVec.setWidth 32 (BitVec.ofNat 64 r + len) =
                  BitVec.ofNat 32 ((acc ++ dbs).length % 64) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hlenD, hmodS,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)]
              have htlEq : Eq ((sha256Tail (acc ++ dbs)).At (sha + 40#64)) =
                  (Eq ((sha256Tail acc).At (sha + 40#64)) ⋆
                    Eq (dbs.At (sha + 40#64 + BitVec.ofNat 64 r))) := by
                rw [htlS, eq_append_At (sha + 40#64) _ _ (by rw [sha256Tail_length]; omega),
                    sha256Tail_length]
              have hm4 := sep_cell1_eq hnnumEq hm4
              refine hQ _ ?_
              dsimp only [BsslSha256CtxMem]
              rw [hchS, htlEq,
                  show sha + 40#64 + BitVec.ofNat 64 ((acc ++ dbs).length % 64) =
                    sha + 40#64 + BitVec.ofNat 64 (r + dbs.length) by rw [hmodS],
                  show 64 - (acc ++ dbs).length % 64 = 64 - (r + dbs.length) by rw [hmodS]]
              exact sep_wp_upd2_done hm4
    · have hovfT : (BitVec.allOnes 64 - BitVec.ofNat 64 (8 * len.toNat)).ult
          ((BitVec.setWidth 64 nh <<< (32 : Nat)) ||| BitVec.setWidth 64 nl) = true := by
        have hshl : len <<< (3 : Nat) = BitVec.ofNat 64 (8 * len.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
          dsimp [maxSha256Bytes] at hlenBig; omega
        rw [← hshl]; apply (prev_bits_ovf_iff nl nh len hlenBig).mpr
        rw [hprevEq]; dsimp [maxSha256Bytes] at hsumOk; omega
      rw [ite_eq_right (fun h => hsumOk h.2)] at hspec
      rw [hovfT]
      exact ⟨fun _ => hspec.2, fun h => Bool.noConfusion h⟩
  · rw [show (BitVec.ofNat 64 maxSha256Bytes).ule len = true by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : maxSha256Bytes < 2 ^ 64)]; omega]
    rw [ite_eq_right (fun h => hlenBig h.1)] at hspec
    exact ⟨fun _ => hspec.2, fun h => Bool.noConfusion h⟩

/-- Functional specification for `SHA256_Final(out, sha, kptr, wptr)`:
writes `sha256Digest acc` to `out` (32 bytes), **cleanses all 112 bytes of `SHA256_CTX` to zero**
(`OPENSSL_cleanse`), and returns `1#64`. -/
@[expose] public def sha256CtxFinalBsslSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, sha, kptr, wptr, ()) m Q _ =>
    ∃ (acc : List UInt8) (R : Mem 64 → Prop),
      acc.length < maxSha256Bytes ∧
      (region out 32 ⋆ BsslSha256CtxMem acc sha ⋆
        array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m ∧
      ∀ m', (Eq ((sha256Digest acc).At out) ⋆ Eq ((List.replicate 112 0).At sha) ⋆
        array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) m' → Q (1#64, ()) m'

private theorem sep_fin_store80 {Out H Nl Nh T B1 B2 Num Md K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Out ⋆ (H ⋆ Nl ⋆ Nh ⋆ T ⋆ (B1 ⋆ B2) ⋆ Num ⋆ Md) ⋆ K ⋆ W ⋆ R) m) :
    (B1 ⋆ (B2 ⋆ H ⋆ Nl ⋆ Nh ⋆ T ⋆ Num ⋆ Md ⋆ Out ⋆ K ⋆ W ⋆ R)) m := sep_ac h

private theorem sep_fin1_zero {E80 Bz B56 B60 H Nl Nh T Num Md Out K W R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (E80 ⋆ ((Bz ⋆ B56 ⋆ B60) ⋆ H ⋆ Nl ⋆ Nh ⋆ T ⋆ Num ⋆ Md ⋆ Out ⋆ K ⋆ W ⋆ R)) m) :
    (Bz ⋆ (B56 ⋆ B60 ⋆ (E80 ⋆ H ⋆ Nl ⋆ Nh ⋆ T ⋆ Num ⋆ Md ⋆ Out ⋆ K ⋆ W ⋆ R))) m := sep_ac h

private theorem sep_fin1_blk {E60 E56 Ez E80 H Nl Nh T Num Md Out K W R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (E60 ⋆ (E56 ⋆ Ez ⋆ (E80 ⋆ H ⋆ Nl ⋆ Nh ⋆ T ⋆ Num ⋆ Md ⋆ Out ⋆ K ⋆ W ⋆ R))) m) :
    (H ⋆ (T ⋆ E80 ⋆ Ez ⋆ E56 ⋆ E60) ⋆ K ⋆ W ⋆ (Out ⋆ (Nl ⋆ Nh ⋆ Num ⋆ Md) ⋆ R)) m := sep_ac h

private theorem sep_fin2_zero {E80 Bz H Nl Nh T Num Md Out K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (E80 ⋆ (Bz ⋆ H ⋆ Nl ⋆ Nh ⋆ T ⋆ Num ⋆ Md ⋆ Out ⋆ K ⋆ W ⋆ R)) m) :
    (Bz ⋆ (E80 ⋆ H ⋆ Nl ⋆ Nh ⋆ T ⋆ Num ⋆ Md ⋆ Out ⋆ K ⋆ W ⋆ R)) m := sep_ac h

private theorem sep_fin2_blk {Ez E80 H Nl Nh T Num Md Out K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Ez ⋆ (E80 ⋆ H ⋆ Nl ⋆ Nh ⋆ T ⋆ Num ⋆ Md ⋆ Out ⋆ K ⋆ W ⋆ R)) m) :
    (H ⋆ (T ⋆ E80 ⋆ Ez) ⋆ K ⋆ W ⋆ (Out ⋆ (Nl ⋆ Nh ⋆ Num ⋆ Md) ⋆ R)) m := sep_ac h

private theorem sha256CtxFinalBssl_wp (Γ : Env)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X)
    (hCompW : ∀ xs m Q X, sha256CompressWSpec xs m Q X →
      Γ "sha256_compress_w" [i64, i64, i64, i64] [] xs m Q X)
    (hStoreBe : ∀ xs m Q X, sha256StoreBeSpec xs m Q X →
      Γ "sha256_store_be" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, sha256CtxFinalBsslSpec xs m Q X →
      Func.wp Γ sha256CtxFinalBsslBody xs m Q X := by
  rintro ⟨(out : BitVec 64), (sha : BitVec 64), (kptr : BitVec 64), (wptr : BitVec 64), ⟨⟩⟩
    m Q X ⟨acc, R, haccLt, hm, hQ⟩
  dsimp only [Func.wp, sha256CtxFinalBsslBody]; t_wp_unfold
  let r := acc.length % 64
  have hrLt : r < 64 := Nat.mod_lt _ (by decide)
  have hbitsLt : 8 * acc.length < 2 ^ 64 := by dsimp [maxSha256Bytes] at haccLt; omega
  let nl : BitVec 32 := BitVec.ofNat 32 ((8 * acc.length) % 2 ^ 32)
  let nh : BitVec 32 := BitVec.ofNat 32 ((8 * acc.length) / 2 ^ 32)
  let num : BitVec 32 := BitVec.ofNat 32 r
  have hnumNat : num.toNat = r := by
    dsimp [num]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hldNl, hldNh, hldNum, hldMd⟩ := load_bsslCtx_fields (sep_ac hm :
    (BsslSha256CtxMem acc sha ⋆ (region out 32 ⋆ array (t := i32) kptr KList ⋆
      region wptr 64 ⋆ R)) m)
  dsimp only [BsslSha256CtxMem] at hm
  refine ⟨num, hldNum, ?_⟩
  rw [show BitVec.ule 64 num = false by simp [BitVec.ule, hnumNat]; omega]
  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨32#32, hldMd, ?_⟩⟩
  refine ⟨fun h => absurd rfl h, fun _ => ⟨nl, hldNl, nh, hldNh, ?_⟩⟩
  have hnum64 : BitVec.setWidth 64 num = BitVec.ofNat 64 r := by
    apply BitVec.eq_of_toNat_eq
    rw [show (BitVec.setWidth 64 num).toNat = num.toNat from bv64_zext32_toNat num,
        hnumNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hnum64]
  have hremSplit : region (sha + 40#64 + BitVec.ofNat 64 r) (64 - r) =
      (region (sha + 40#64 + BitVec.ofNat 64 r) 1 ⋆
        region (sha + 40#64 + BitVec.ofNat 64 r + 1#64) (63 - r)) := by
    have hs := region_split (a := sha + 40#64 + BitVec.ofNat 64 r) (n1 := 1) (n2 := 63 - r)
      (by omega)
    rwa [show 1 + (63 - r) = 64 - r by omega] at hs
  rw [hremSplit] at hm
  obtain ⟨hok80, hm1⟩ := store_region1_u8 0x80 (by
    dsimp only [r, nl, nh, num] at hm; exact sep_fin_store80 hm)
  refine ⟨hok80, ?_⟩
  have hlenBE : wordToLEBytes (bswapBits nh) ++ wordToLEBytes (bswapBits nl) =
      u64ToBEBytes (acc.length * 8) := by
    rw [bswapBits32_eq_bswap32, bswapBits32_eq_bswap32,
        wordToLEBytes_bswap32, wordToLEBytes_bswap32, Nat.mul_comm acc.length 8]
    exact u64ToBEBytes_eq_nh_nl (8 * acc.length) hbitsLt
  have hfinEq := sha256_eq_stream_final acc
  dsimp only at hfinEq; rw [sha256Tail_length] at hfinEq
  let Rmeta := cell (t := i32) (sha + 32#64) nl ⋆ cell (t := i32) (sha + 36#64) nh ⋆
    cell (t := i32) (sha + 104#64) num ⋆ cell (t := i32) (sha + 108#64) 32#32
  have finishAfterCompress {mC : Mem 64} {blk : List UInt8} (hblk : blk.length = 64)
      (hmC : (array (t := i32) sha (sha256 acc).toWords ⋆ Eq (blk.At (sha + 40#64)) ⋆
        region out 32 ⋆ Rmeta ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R) mC) :
      wp Γ Q X
        (.call (as := [i64, i64]) (bs := []) "sha256_store_be" (.var out, .var sha, ()) fun () =>
         .call (as := [i64, i64]) (bs := []) "hmac_memzero" (.var sha, .imm 112#64, ()) fun () =>
         .ret (.imm 1#64, ())) mC := by
    let Rst := Eq (blk.At (sha + 40#64)) ⋆ Rmeta ⋆ array (t := i32) kptr KList ⋆
      region wptr 64 ⋆ R
    refine stepCall (fun () mD =>
        (Eq ((sha256 acc).toBEBytes.At out) ⋆ array (t := i32) sha (sha256 acc).toWords ⋆ Rst) mD)
      (hStoreBe _ mC _ X ⟨sha256 acc, Rst, by dsimp only [Rst, Arg.val]; exact sep_ac hmC,
        fun _ h => h⟩) fun () mD hmD => ?_
    dsimp only [Rst] at hmD
    have h1 := sep_array_to_region (t := i32) (n := 32) (by rw [State.toWords_length]; rfl)
      (by decide) (sep_ac hmD : (array (t := i32) sha (sha256 acc).toWords ⋆
        (Eq ((sha256 acc).toBEBytes.At out) ⋆ Eq (blk.At (sha + 40#64)) ⋆ Rmeta ⋆
          array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R)) mD)
    have h2 := sep_bytes_to_region hblk (sep_ac h1 : (Eq (blk.At (sha + 40#64)) ⋆
      (region sha 32 ⋆ Eq ((sha256 acc).toBEBytes.At out) ⋆ Rmeta ⋆
        array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R)) mD)
    have hct : (Sha256CtxCtMem sha nl nh num 32#32 ⋆
        (Eq ((sha256Digest acc).At out) ⋆ array (t := i32) kptr KList ⋆
          region wptr 64 ⋆ R)) mD := by
      dsimp only [Sha256CtxCtMem, sha256Digest, Rmeta] at h2 ⊢; exact sep_ac h2
    have hreg112 := sha256CtxCtMem_to_region hct
    refine stepMemzero_wp hZero (n := 112) rfl hreg112 fun mE hmE => ?_
    t_wp_unfold; exact hQ mE (sep_ac hmE)
  by_cases h56 : r < 56
  · rw [show (BitVec.ofNat 64 r).ult 56 = true by
      simp [BitVec.ult, BitVec.toNat_ofNat]; omega]
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    have hzSplit : region (sha + 40#64 + BitVec.ofNat 64 r + 1#64) (63 - r) =
        (region (sha + 40#64 + BitVec.ofNat 64 r + 1#64) (55 - r) ⋆
          region (sha + 40#64 + 56#64) 4 ⋆ region (sha + 40#64 + 60#64) 4) := by
      have hs1 := region_split (a := sha + 40#64 + BitVec.ofNat 64 r + 1#64)
        (n1 := 55 - r) (n2 := 8) (by omega)
      have hs2 := region_split (a := sha + 40#64 + 56#64) (n1 := 4) (n2 := 4) (by decide)
      have haddr : (sha + 40#64 + BitVec.ofNat 64 r + 1#64) + BitVec.ofNat 64 (55 - r) =
          sha + 40#64 + 56#64 := by
        rw [BitVec.add_assoc (sha + 40#64), BitVec.add_assoc (sha + 40#64)]
        congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [show (55 - r) + 8 = 63 - r by omega, haddr] at hs1
      rw [BitVec.add_assoc (sha + 40#64) 56#64 4#64,
          show (56#64 : BitVec 64) + 4#64 = 60#64 from rfl] at hs2
      rw [hs1, hs2]; ac_rfl
    rw [hzSplit] at hm1
    have hzn1 : (55#64 - BitVec.ofNat 64 r).toNat = 55 - r := by
      rw [bv64_sub_nat 55 r (by omega) (by decide), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
    let Rfin1 := Eq ([0x80].At (sha + 40#64 + BitVec.ofNat 64 r)) ⋆
      array (t := i32) sha (sha256Chain acc).toWords ⋆
      cell (t := i32) (sha + 32#64) nl ⋆ cell (t := i32) (sha + 36#64) nh ⋆
      Eq ((sha256Tail acc).At (sha + 40#64)) ⋆
      cell (t := i32) (sha + 104#64) num ⋆ cell (t := i32) (sha + 108#64) 32#32 ⋆
      region out 32 ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R
    refine stepMemzero_wp hZero (n := 55 - r)
      (R := region (sha + 40#64 + 56#64) 4 ⋆ region (sha + 40#64 + 60#64) 4 ⋆ Rfin1) hzn1
      (by dsimp only [Arg.val, Rfin1]; exact sep_fin1_zero hm1) fun m2 hm2 => ?_
    t_wp_unfold
    obtain ⟨hok56, hm3⟩ := store_region4_u32_word (bswapBits nh) (sep_ac hm2 :
      (region (sha + 40#64 + 56#64) 4 ⋆
        (Eq ((List.replicate (55 - r) 0).At (sha + 40#64 + BitVec.ofNat 64 r + 1#64)) ⋆
          region (sha + 40#64 + 60#64) 4 ⋆ Rfin1)) m2)
    obtain ⟨hok60, hm4⟩ := store_region4_u32_word (bswapBits nl) (sep_ac hm3 :
      (region (sha + 40#64 + 60#64) 4 ⋆
        (Eq ((wordToLEBytes (bswapBits nh)).At (sha + 40#64 + 56#64)) ⋆
          Eq ((List.replicate (55 - r) 0).At (sha + 40#64 + BitVec.ofNat 64 r + 1#64)) ⋆
          Rfin1)) _)
    refine ⟨hok56, hok60, ?_⟩
    let finBlk := sha256Tail acc ++ [0x80] ++ List.replicate (55 - r) 0 ++
      u64ToBEBytes (acc.length * 8)
    have hfinLen : finBlk.length = 64 := by
      simp [finBlk, sha256Tail_length, u64ToBEBytes_length]; omega
    have hfinAt : Eq (finBlk.At (sha + 40#64)) =
        (Eq ((sha256Tail acc).At (sha + 40#64)) ⋆
          Eq ([0x80].At (sha + 40#64 + BitVec.ofNat 64 r)) ⋆
          Eq ((List.replicate (55 - r) 0).At (sha + 40#64 + BitVec.ofNat 64 r + 1#64)) ⋆
          Eq ((wordToLEBytes (bswapBits nh)).At (sha + 40#64 + 56#64)) ⋆
          Eq ((wordToLEBytes (bswapBits nl)).At (sha + 40#64 + 60#64))) := by
      have hlenAt : Eq ((u64ToBEBytes (acc.length * 8)).At (sha + 40#64 + 56#64)) =
          (Eq ((wordToLEBytes (bswapBits nh)).At (sha + 40#64 + 56#64)) ⋆
            Eq ((wordToLEBytes (bswapBits nl)).At (sha + 40#64 + 60#64))) := by
        rw [← hlenBE, eq_append_At (sha + 40#64 + 56#64) _ _ (by simp [wordToLEBytes])]
        simp [wordToLEBytes, BitVec.add_assoc]
      dsimp only [finBlk]
      rw [eq_append_At (sha + 40#64)
            (sha256Tail acc ++ ([0x80] : List UInt8) ++ List.replicate (55 - r) (0 : UInt8))
            (u64ToBEBytes (acc.length * 8))
            (by simp [sha256Tail_length, u64ToBEBytes_length]; omega)]
      rw [show (sha256Tail acc ++ ([0x80] : List UInt8) ++
            List.replicate (55 - r) (0 : UInt8)).length = 56 by
            simp [sha256Tail_length]; omega, hlenAt]
      rw [eq_append_At (sha + 40#64) (sha256Tail acc ++ ([0x80] : List UInt8))
            (List.replicate (55 - r) (0 : UInt8)) (by simp [sha256Tail_length]; omega)]
      rw [show (sha256Tail acc ++ ([0x80] : List UInt8)).length = r + 1 by
            simp [sha256Tail_length, r]]
      rw [eq_append_At (sha + 40#64) (sha256Tail acc) ([0x80] : List UInt8)
            (by simp [sha256Tail_length]; omega)]
      rw [show (sha256Tail acc).length = r from sha256Tail_length acc,
          show sha + 40#64 + BitVec.ofNat 64 (r + 1) = sha + 40#64 + BitVec.ofNat 64 r + 1#64 by
            symm; exact bv_add_ofNat_add (sha + 40#64) r 1]
      ac_rfl
    have hm4B : (array (t := i32) sha (sha256Chain acc).toWords ⋆ Eq (finBlk.At (sha + 40#64)) ⋆
        array (t := i32) kptr KList ⋆ region wptr 64 ⋆ (region out 32 ⋆ Rmeta ⋆ R))
        (storeMem (storeMem m2 i32 (sha + 40#64 + 56#64) (bswapBits nh)) i32 (sha + 40#64 + 60#64)
          (bswapBits nl)) := by
      rw [hfinAt]; dsimp only [Rmeta, Rfin1] at hm4 ⊢; exact sep_fin1_blk hm4
    refine stepCall (fun () m5 =>
        (array (t := i32) sha (compressBytes (sha256Chain acc) finBlk).toWords ⋆
          Eq (finBlk.At (sha + 40#64)) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆
          (region out 32 ⋆ Rmeta ⋆ R)) m5)
      (hCompW _ _ _ X ⟨sha256Chain acc, finBlk, region out 32 ⋆ Rmeta ⋆ R, hfinLen,
        by dsimp only [Arg.val]; exact sep_ac hm4B, fun _ h => h⟩) fun () m5 hm5 => ?_
    rw [ite_eq_left h56] at hfinEq; rw [← hfinEq] at hm5
    exact finishAfterCompress hfinLen (sep_ac hm5)
  · rw [show (BitVec.ofNat 64 r).ult 56 = false by
      simp [BitVec.ult, BitVec.toNat_ofNat]; omega]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hzn2 : (63#64 - BitVec.ofNat 64 r).toNat = 63 - r := by
      rw [bv64_sub_nat 63 r (by omega) (by decide), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
    let Rfin2 := Eq ([0x80].At (sha + 40#64 + BitVec.ofNat 64 r)) ⋆
      array (t := i32) sha (sha256Chain acc).toWords ⋆
      cell (t := i32) (sha + 32#64) nl ⋆ cell (t := i32) (sha + 36#64) nh ⋆
      Eq ((sha256Tail acc).At (sha + 40#64)) ⋆
      cell (t := i32) (sha + 104#64) num ⋆ cell (t := i32) (sha + 108#64) 32#32 ⋆
      region out 32 ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆ R
    refine stepMemzero_wp hZero (n := 63 - r) (R := Rfin2) hzn2
      (by dsimp only [Arg.val, Rfin2]; exact sep_fin2_zero hm1) fun m2 hm2 => ?_
    let blk1 := sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0
    have hblk1Len : blk1.length = 64 := by simp [blk1, sha256Tail_length]; omega
    have hblk1At : Eq (blk1.At (sha + 40#64)) =
        (Eq ((sha256Tail acc).At (sha + 40#64)) ⋆
          Eq ([0x80].At (sha + 40#64 + BitVec.ofNat 64 r)) ⋆
          Eq ((List.replicate (63 - r) 0).At (sha + 40#64 + BitVec.ofNat 64 r + 1#64))) := by
      dsimp only [blk1]
      rw [eq_append_At (sha + 40#64) (sha256Tail acc ++ ([0x80] : List UInt8))
            (List.replicate (63 - r) (0 : UInt8)) (by simp [sha256Tail_length]; omega)]
      rw [show (sha256Tail acc ++ ([0x80] : List UInt8)).length = r + 1 by
            simp [sha256Tail_length, r]]
      rw [eq_append_At (sha + 40#64) (sha256Tail acc) ([0x80] : List UInt8)
            (by simp [sha256Tail_length]; omega)]
      rw [show (sha256Tail acc).length = r from sha256Tail_length acc,
          show sha + 40#64 + BitVec.ofNat 64 (r + 1) = sha + 40#64 + BitVec.ofNat 64 r + 1#64 by
            symm; exact bv_add_ofNat_add (sha + 40#64) r 1]
    have hm2B : (array (t := i32) sha (sha256Chain acc).toWords ⋆ Eq (blk1.At (sha + 40#64)) ⋆
        array (t := i32) kptr KList ⋆ region wptr 64 ⋆ (region out 32 ⋆ Rmeta ⋆ R)) m2 := by
      rw [hblk1At]; dsimp only [Rmeta, Rfin2] at hm2 ⊢; exact sep_fin2_blk hm2
    let st1 := compressBytes (sha256Chain acc) blk1
    refine stepCall (fun () m3 =>
        (array (t := i32) sha st1.toWords ⋆ Eq (blk1.At (sha + 40#64)) ⋆
          array (t := i32) kptr KList ⋆ region wptr 64 ⋆ (region out 32 ⋆ Rmeta ⋆ R)) m3)
      (hCompW _ m2 _ X ⟨sha256Chain acc, blk1, region out 32 ⋆ Rmeta ⋆ R, hblk1Len,
        by dsimp only [Arg.val]; exact sep_ac hm2B, fun _ h => h⟩) fun () m3 hm3 => ?_
    let Rst1 := array (t := i32) sha st1.toWords ⋆ array (t := i32) kptr KList ⋆
      region wptr 64 ⋆ (region out 32 ⋆ Rmeta ⋆ R)
    have hm3' : (Eq (blk1.At (sha + 40#64)) ⋆ Rst1) m3 := by
      dsimp only [Rst1]; exact sep_ac hm3
    have hm3Reg := sep_bytes_to_region hblk1Len hm3'
    have hsp64 : region (sha + 40#64) 64 =
        (region (sha + 40#64) 56 ⋆ region (sha + 40#64 + 56#64) 4 ⋆
          region (sha + 40#64 + 60#64) 4) := by
      have hs1 := region_split (a := sha + 40#64) (n1 := 56) (n2 := 8) (by decide)
      have hs2 := region_split (a := sha + 40#64 + 56#64) (n1 := 4) (n2 := 4) (by decide)
      rw [BitVec.add_assoc (sha + 40#64) 56#64 4#64,
          show (56#64 : BitVec 64) + 4#64 = 60#64 from rfl] at hs2
      rw [hs1, hs2]; ac_rfl
    rw [hsp64] at hm3Reg
    refine stepMemzero_wp hZero (n := 56) rfl (sep_ac hm3Reg :
      (region (sha + 40#64) 56 ⋆ (region (sha + 40#64 + 56#64) 4 ⋆
        region (sha + 40#64 + 60#64) 4 ⋆ Rst1)) m3) fun m4 hm4 => ?_
    t_wp_unfold
    obtain ⟨hok56, hm5⟩ := store_region4_u32_word (bswapBits nh) (sep_ac hm4 :
      (region (sha + 40#64 + 56#64) 4 ⋆
        (Eq ((List.replicate 56 0).At (sha + 40#64)) ⋆
          region (sha + 40#64 + 60#64) 4 ⋆ Rst1)) m4)
    obtain ⟨hok60, hm6⟩ := store_region4_u32_word (bswapBits nl) (sep_ac hm5 :
      (region (sha + 40#64 + 60#64) 4 ⋆
        (Eq ((wordToLEBytes (bswapBits nh)).At (sha + 40#64 + 56#64)) ⋆
          Eq ((List.replicate 56 0).At (sha + 40#64)) ⋆ Rst1)) _)
    refine ⟨hok56, hok60, ?_⟩
    let blk2 := List.replicate 56 0 ++ u64ToBEBytes (acc.length * 8)
    have hblk2Len : blk2.length = 64 := by simp [blk2, u64ToBEBytes_length]
    have hblk2At : Eq (blk2.At (sha + 40#64)) =
        (Eq ((List.replicate 56 0).At (sha + 40#64)) ⋆
          Eq ((wordToLEBytes (bswapBits nh)).At (sha + 40#64 + 56#64)) ⋆
          Eq ((wordToLEBytes (bswapBits nl)).At (sha + 40#64 + 60#64))) := by
      dsimp only [blk2]
      rw [eq_append_At (sha + 40#64) _ _ (by simp [u64ToBEBytes_length]), List.length_replicate,
          ← hlenBE, eq_append_At (sha + 40#64 + 56#64) _ _ (by simp [wordToLEBytes])]
      simp [wordToLEBytes, BitVec.add_assoc]; ac_rfl
    refine stepCall (fun () m7 =>
        (array (t := i32) sha (compressBytes st1 blk2).toWords ⋆
          Eq (blk2.At (sha + 40#64)) ⋆ array (t := i32) kptr KList ⋆ region wptr 64 ⋆
          (region out 32 ⋆ Rmeta ⋆ R)) m7)
      (hCompW _ _ _ X ⟨st1, blk2, region out 32 ⋆ Rmeta ⋆ R, hblk2Len,
        by dsimp only [Arg.val]; rw [show sha + 40 = sha + 40#64 from rfl, hblk2At]
           dsimp only [Rst1] at hm6; exact sep_ac hm6,
        fun _ h => h⟩) fun () m7 hm7 => ?_
    rw [ite_eq_right h56] at hfinEq; rw [← hfinEq] at hm7
    exact finishAfterCompress hblk2Len (sep_ac hm7)

@[expose] public def sha256BsslSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (data, len, out, work, ()) m Q _ =>
    if len.toNat < maxSha256Bytes then
      ∃ (dbs : List UInt8) (R : Mem 64 → Prop),
        len.toNat = dbs.length ∧
        (Eq (dbs.At data) ⋆ region out 32 ⋆ region work sha256BsslWorkBytes ⋆ R) m ∧
        ∀ m', (Eq (dbs.At data) ⋆ Eq ((sha256Digest dbs).At out) ⋆
          Eq ((List.replicate sha256BsslWorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem split_work432 (work : BitVec 64) :
    region work sha256BsslWorkBytes =
      (region work 256 ⋆ region (work + 256#64) 64 ⋆ region (work + 320#64) 112) := by
  rw [show sha256BsslWorkBytes = 256 + (64 + 112) from rfl,
      region_split (by decide), region_split (by decide), bv_add_ofNat_add]
  simp only [Nat.reduceAdd]
  funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩

public theorem sha256Bssl_wp (Γ : Env)
    (hInitK : ∀ xs m Q X, sha256InitKSpec xs m Q X → Γ "sha256_init_k" [i64] [] xs m Q X)
    (hInit : ∀ xs m Q X, sha256CtxInitSpec xs m Q X → Γ "SHA256_Init" [i64] [i64] xs m Q X)
    (hUpd : ∀ xs m Q X, sha256CtxUpdateBsslSpec xs m Q X →
      Γ "SHA256_Update" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hFin : ∀ xs m Q X, sha256CtxFinalBsslSpec xs m Q X →
      Γ "SHA256_Final" [i64, i64, i64, i64] [i64] xs m Q X)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, sha256BsslSpec xs m Q X → Func.wp Γ sha256BsslBody xs m Q X := by
  rintro ⟨(data : BitVec 64), (len : BitVec 64), (out : BitVec 64), (work : BitVec 64), ⟨⟩⟩
    m Q X hspec
  dsimp only [Func.wp, sha256BsslBody]; t_wp_unfold; dsimp only [sha256BsslSpec] at hspec
  by_cases hok : len.toNat < maxSha256Bytes
  · rw [ite_eq_left hok] at hspec; rcases hspec with ⟨dbs, R, hlenD, hm, hQ⟩
    rw [show (BitVec.ofNat 64 maxSha256Bytes).ule len = false by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : maxSha256Bytes < 2 ^ 64)]; omega]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [split_work432 work] at hm
    let R1 := region (work + 256#64) 64 ⋆ region (work + 320#64) 112 ⋆
      Eq (dbs.At data) ⋆ region out 32 ⋆ R
    refine stepCall (fun () m1 => (array (t := i32) work KList ⋆ R1) m1)
      (hInitK _ m _ X ⟨R1, by dsimp only [R1, Arg.val]; exact sep_ac hm, fun _ h => h⟩)
      fun () m1 hm1 => ?_
    dsimp only [R1] at hm1; t_wp_unfold
    let R2 := array (t := i32) work KList ⋆ region (work + 256#64) 64 ⋆
      Eq (dbs.At data) ⋆ region out 32 ⋆ R
    refine stepCall (fun (r1, ()) m2 => r1 = 1#64 ∧ (BsslSha256CtxMem [] (work + 320#64) ⋆ R2) m2)
      (hInit _ m1 _ X ⟨R2, by dsimp only [R2, Arg.val]; exact sep_ac hm1,
        fun _ h => ⟨rfl, h⟩⟩) fun ⟨r1, ⟨⟩⟩ m2 ⟨hr1, hm2⟩ => ?_
    subst hr1; dsimp only [R2] at hm2
    have hupdRes : wp Γ Q X
        (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "SHA256_Update"
          (.var (work + 320#64), .var data, .var len, .var work, .var (work + 256#64), ())
          fun _ =>
          .call (as := [i64, i64, i64, i64]) (bs := [i64]) "SHA256_Final"
            (.var out, .var (work + 320#64), .var work, .var (work + 256#64), ()) fun _ =>
          .call (as := [i64, i64]) (bs := []) "hmac_memzero" (.var work, .imm 432#64, ()) fun () =>
          .ret (.imm 1#64, ())) m2 := by
      refine stepCall (fun (r2, ()) m3 => r2 = 1#64 ∧
          (BsslSha256CtxMem dbs (work + 320#64) ⋆ Eq (dbs.At data) ⋆
            array (t := i32) work KList ⋆ region (work + 256#64) 64 ⋆ region out 32 ⋆ R) m3)
        (hUpd _ m2 _ X (by
          dsimp only [sha256CtxUpdateBsslSpec, vals, Arg.val]
          refine ⟨[], if len = 0#64 then
              Eq (dbs.At data) ⋆ array (t := i32) work KList ⋆ region (work + 256#64) 64 ⋆
                region out 32 ⋆ R
            else region out 32 ⋆ R, by decide, ?_⟩
          rw [ite_eq_left ⟨hok, by simpa using hok⟩]
          by_cases hz : len = 0#64
          · subst hz; simp only [↓reduceIte]
            have hdNil : dbs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenD.symm)
            subst hdNil
            exact ⟨sep_ac hm2, fun _ h => ⟨trivial, sep_ac h⟩⟩
          · simp only [hz, ↓reduceIte]
            exact ⟨dbs, hlenD, sep_ac hm2, fun _ h => ⟨trivial, by simpa using sep_ac h⟩⟩))
        fun ⟨r2, ⟨⟩⟩ m3 ⟨hr2, hm3⟩ => ?_
      subst hr2
      refine stepCall (fun (r3, ()) m4 => r3 = 1#64 ∧
          (Eq ((sha256Digest dbs).At out) ⋆ Eq ((List.replicate 112 0).At (work + 320#64)) ⋆
            array (t := i32) work KList ⋆ region (work + 256#64) 64 ⋆ Eq (dbs.At data) ⋆ R) m4)
        (hFin _ m3 _ X ⟨dbs, Eq (dbs.At data) ⋆ R, hlenD ▸ hok,
          by dsimp only [Arg.val]; exact sep_ac hm3, fun _ h => ⟨rfl, sep_ac h⟩⟩)
        fun ⟨r3, ⟨⟩⟩ m4 ⟨hr3, hm4⟩ => ?_
      subst hr3
      have hkReg := sep_array_to_region (t := i32) (n := 256) (by rw [KList_length]; rfl)
        (by decide) (sep_ac hm4 : (array (t := i32) work KList ⋆
          (Eq ((sha256Digest dbs).At out) ⋆ Eq ((List.replicate 112 0).At (work + 320#64)) ⋆
            region (work + 256#64) 64 ⋆ Eq (dbs.At data) ⋆ R)) m4)
      have hctxReg := sep_bytes_to_region (n := 112) List.length_replicate
        (sep_ac hkReg : (Eq ((List.replicate 112 0).At (work + 320#64)) ⋆
          (region work 256 ⋆ Eq ((sha256Digest dbs).At out) ⋆
            region (work + 256#64) 64 ⋆ Eq (dbs.At data) ⋆ R)) m4)
      have hm4W : (region work sha256BsslWorkBytes ⋆
          (Eq (dbs.At data) ⋆ Eq ((sha256Digest dbs).At out) ⋆ R)) m4 := by
        rw [split_work432 work]; exact sep_ac hctxReg
      refine stepMemzero_wp hZero (n := sha256BsslWorkBytes) rfl hm4W fun m5 hm5 => ?_
      t_wp_unfold; exact hQ m5 (sep_ac hm5)
    exact hupdRes
  · rw [ite_eq_right hok] at hspec
    rw [show (BitVec.ofNat 64 maxSha256Bytes).ule len = true by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : maxSha256Bytes < 2 ^ 64)]; omega]
    exact ⟨fun _ => hspec, fun h => Bool.noConfusion h⟩

/-- Functional `Env` covering all `11` procedures of `sha256CtxMod`. -/
@[expose] public def sha256CtxEnv : Env :=
  fun f as bs => match f, as, bs with
    | "sha256_init_k", [.bits 64], [] => sha256InitKSpec
    | "sha256_init_iv", [.bits 64], [] => sha256InitIvSpec
    | "sha256_store_be", [.bits 64, .bits 64], [] => sha256StoreBeSpec
    | "hmac_memzero", [.bits 64, .bits 64], [] => hmacMemzeroSpec
    | "hmac_copy_bytes", [.bits 64, .bits 64, .bits 64], [] => hmacCopyBytesSpec
    | "sha256_compress_w", [.bits 64, .bits 64, .bits 64, .bits 64], [] => sha256CompressWSpec
    | "sha256_compress_blocks", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
        sha256CompressBlocksSpec
    | "SHA256_Init", [.bits 64], [.bits 64] => sha256CtxInitSpec
    | "SHA256_Update", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        sha256CtxUpdateBsslSpec
    | "SHA256_Final", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        sha256CtxFinalBsslSpec
    | "SHA256_bssl", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sha256BsslSpec
    | _, _, _ => fun _ _ _ _ => False

public theorem sha256CtxMod_ok : ModuleOk sha256CtxEnv sha256CtxMod :=
  Module.moduleOk_of_checkAcyclic sha256CtxMod_acyclic sha256CtxMod_fn_wf
    (fun _ h xs m Q X hc => by
      simp only [sha256CtxMod, sha256CtxFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sha256InitK_wp sha256CtxEnv xs m Q X hc
      · exact sha256InitIv_wp sha256CtxEnv xs m Q X hc
      · exact sha256StoreBe_wp sha256CtxEnv xs m Q X hc
      · exact hmacMemzero_wp sha256CtxEnv xs m Q X hc
      · exact hmacCopyBytes_wp sha256CtxEnv xs m Q X hc
      · exact sha256CompressW_wp sha256CtxEnv xs m Q X hc
      · exact sha256CompressBlocks_wp sha256CtxEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256CtxInit_wp sha256CtxEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256CtxUpdateBssl_wp sha256CtxEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256CtxFinalBssl_wp sha256CtxEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256Bssl_wp sha256CtxEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc)

/-! ## 4. Closed `ObsSem.ct` Constant-Time Verification (`sha256CtxMod_ct_ok`) -/

private theorem wpGen_env_agree_of_callsOk {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ Γ' : WpEnvG W} {allowed : List SigEntry} {exits : List Sym}
    (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
      ∀ xs m w P E, Γ.call f as bs xs m w P E → Γ'.call f as bs xs m w P E)
    {rs : List Ty} {G : Ctx Val (fun _ => Unit)} {D : Ctx (ContG W) (fun _ => Unit)}
    {e₁ : Expr Val (ContG W) rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    e₂.callsOk allowed exits →
      ∀ {Q : PostG W rs} {X : XPostG W} m w, wpGen S Γ Q X e₁ m w → wpGen S Γ' Q X e₁ m w := by
  induction hwf using Wf.induct with
  | let_ _ _ ih =>
    intro hcalls _ _ m w hw; simp only [wpGen, Op.wp] at hw ⊢
    exact OpCode.wp_mono _ _ (fun r hr => hS.let_mono _ _ w _ _
      (fun w' => ih r (Tup.units _) hcalls m w') hr) hw
  | roAddr _ _ _ | fnAddr _ _ _ | callInd _ _ _ _ => intro _ _ _ _ _ hw; exact hw
  | load t _ _ ih =>
    intro hcalls _ _ m w ⟨v, hv, hs⟩
    exact ⟨v, hv, hS.load_mono t _ w _ _ (fun w' => ih v () hcalls m w') hs⟩
  | store _ _ _ ih =>
    intro hcalls _ _ m w ⟨hok, hs⟩
    exact ⟨hok, hS.store_mono _ _ w _ _ (fun w' => ih hcalls _ w') hs⟩
  | call f _ _ ih =>
    intro hcalls _ _ m w hw
    exact hS.call_mono f w _ _ (fun w' ⟨P, E, hG, hP, hE⟩ =>
      ⟨P, E, hΓ f _ _ hcalls.1 _ m w' P E hG,
        fun r m' w'' hp => ih r (Tup.units _) hcalls.2 m' w'' (hP r m' w'' hp), hE⟩) hw
  | callTable tbl _ _ _ ih =>
    intro hcalls _ _ m w ⟨f, hget, hcall⟩
    exact ⟨f, hget, hS.callTable_mono tbl _ f w _ _ (fun w' ⟨P, E, hG, hP, hE⟩ =>
      ⟨P, E, hΓ f _ _ (hcalls.1 f (List.mem_of_getElem? hget)) _ m w' P E hG,
        fun r m' w'' hp => ih r (Tup.units _) hcalls.2 m' w'' (hP r m' w'' hp), hE⟩) hcall⟩
  | stackalloc size align _ _ ihb ihk =>
    intro hcalls _ _ m w ⟨hok, hw⟩
    refine ⟨hok, fun p bs hal hlen m_all hm => hS.stackalloc_mono size align p w _ _
      (fun w' hb done hdone => ?_) (hw p bs hal hlen m_all hm)⟩
    exact ihb p () done () hcalls.1 m_all w'
      (hb done fun res m_out w'' ⟨m', hm', hkr⟩ => hdone res m_out w''
        ⟨m', hm', ihk res (Tup.units _) hcalls.2 m' w'' hkr⟩)
  | jnz _ _ _ iht ihe =>
    intro hcalls _ _ m w hw
    exact hS.jnz_mono _ w _ _ (fun w' ⟨h1, h0⟩ =>
      ⟨fun hc => iht hcalls.1 m w' (h1 hc), fun hc => ihe hcalls.2 m w' (h0 hc)⟩) hw
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ _ _ hw; exact hw
  | group _ _ ihb ihk =>
    intro hcalls _ _ m w hw Js hc
    refine ihk Js (Tup.units _) hcalls.2 m w (hw Js ?_)
    rw [closedG_iff] at hc ⊢
    exact fun ts i xs m' w' hwp => hc ts i xs m' w'
      (ihb Js (Tup.units _) i xs (Tup.units _) (Blocks.callsOk_get hcalls.1 i) m' w' hwp)

private def sha256BaseSigs : List SigEntry :=
  [ ("sha256_init_k", [i64], []), ("sha256_init_iv", [i64], []),
    ("sha256_store_be", [i64, i64], []), ("hmac_memzero", [i64, i64], []),
    ("hmac_copy_bytes", [i64, i64, i64], []), ("sha256_compress_w", [i64, i64, i64, i64], []),
    ("sha256_compress_blocks", [i64, i64, i64, i64, i64], []) ]

private theorem wpGen_ct_sha256Ctx_of_hmacHkdf {as rs : List Ty} {body : Func as rs}
    (hwf : body.Wf)
    (hchk : (body (fun _ => Unit) (fun _ => Unit) (Tup.units as)).checkCallsOk
      sha256BaseSigs [] = true)
    {xs : Tup Val as} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (hwp : body.wpGen ObsSem.ct hmacHkdfCtEnv xs m tr Q X) :
    body.wpGen ObsSem.ct sha256CtxCtEnv xs m tr Q X :=
  wpGen_env_agree_of_callsOk ObsSem.ct_mono
    (fun f a b hmem => by
      simp only [sha256BaseSigs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact fun _ _ _ _ _ hg => hg)
    (hwf Val (fun _ => Unit) (ContG LeakTrace) (fun _ => Unit) xs (Tup.units as))
    (Expr.callsOk_of_checkCallsOk _ hchk) m tr hwp

private theorem sha256CtxInit_ct_base :
    ∀ xs m tr Q X, sha256CtxInitCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv sha256CtxInitBody xs m tr Q X := by
  rintro ⟨(sha : BitVec 64), ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha256CtxInitBody]
  refine ctCallMemzero (blen := 112) (R := R) (by decide) (by decide)
    (by dsimp only [Arg.val]; exact hm) fun m1 hm1 => ?_
  dsimp only [Arg.val] at hm1
  have hm1S := hm1; rw [split_ctx112 sha] at hm1S
  refine ctCall0 (P := region sha 32)
    (R := region (sha + 32#64) 4 ⋆ region (sha + 36#64) 4 ⋆ region (sha + 40#64) 64 ⋆
      region (sha + 104#64) 4 ⋆ region (sha + 108#64) 4 ⋆ R)
    (fun _ _ h => h) (sep_ac hm1S) fun m2 hm2 => ?_
  t_ct_unfold
  obtain ⟨hok1, hm3⟩ := store_region4_cell 0#32 (sep_ac hm2 : (region (sha + 32#64) 4 ⋆
    (region sha 32 ⋆ region (sha + 36#64) 4 ⋆ region (sha + 40#64) 64 ⋆
      region (sha + 104#64) 4 ⋆ region (sha + 108#64) 4 ⋆ R)) m2)
  let m3 := storeMem m2 i32 (sha + 32#64) 0#32
  obtain ⟨hok2, hm4⟩ := store_region4_cell 0#32 (sep_ac hm3 : (region (sha + 36#64) 4 ⋆
    (cell (t := i32) (sha + 32#64) 0#32 ⋆ region sha 32 ⋆ region (sha + 40#64) 64 ⋆
      region (sha + 104#64) 4 ⋆ region (sha + 108#64) 4 ⋆ R)) m3)
  let m4 := storeMem m3 i32 (sha + 36#64) 0#32
  obtain ⟨hok3, hm5⟩ := store_region4_cell 0#32 (sep_ac hm4 : (region (sha + 104#64) 4 ⋆
    (cell (t := i32) (sha + 32#64) 0#32 ⋆ cell (t := i32) (sha + 36#64) 0#32 ⋆ region sha 32 ⋆
      region (sha + 40#64) 64 ⋆ region (sha + 108#64) 4 ⋆ R)) m4)
  let m5 := storeMem m4 i32 (sha + 104#64) 0#32
  obtain ⟨hok4, hm6⟩ := store_region4_cell 32#32 (sep_ac hm5 : (region (sha + 108#64) 4 ⋆
    (cell (t := i32) (sha + 32#64) 0#32 ⋆ cell (t := i32) (sha + 36#64) 0#32 ⋆
      cell (t := i32) (sha + 104#64) 0#32 ⋆ region sha 32 ⋆ region (sha + 40#64) 64 ⋆ R)) m5)
  let m6 := storeMem m5 i32 (sha + 108#64) 32#32
  refine ⟨hok1, hok2, hok3, hok4, ?_⟩
  have hm6C : (Sha256CtxCtMem sha 0#32 0#32 0#32 32#32 ⋆ R) m6 := by
    dsimp only [Sha256CtxCtMem]; exact sep_ac hm6
  simpa [sha256CtxInitLeak, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m6 hm6C

private theorem sha256CtxInit_ct :
    ∀ xs m tr Q X, sha256CtxInitCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha256CtxCtEnv sha256CtxInitBody xs m tr Q X :=
  fun _ _ _ _ _ h => wpGen_ct_sha256Ctx_of_hmacHkdf sha256CtxInit_wf rfl
    (sha256CtxInit_ct_base _ _ _ _ _ h)

private theorem sha256CtxUpdateBssl_ct_base :
    ∀ xs m tr Q X, sha256CtxUpdateBsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv sha256CtxUpdateBsslBody xs m tr Q X := by
  rintro ⟨(sha : BitVec 64), (data : BitVec 64), (len : BitVec 64),
    (kptr : BitVec 64), (wptr : BitVec 64), ⟨⟩⟩ m tr Q X ⟨nl, nh, num, md, R, hm, hQ⟩
  dsimp only [Func.wpGen, sha256CtxUpdateBsslBody]; t_ct_unfold; dsimp only [CmpOp.evalBits]
  obtain ⟨hldNl, hldNh, hldNum, _⟩ := load_ctCtx_fields (by rw [sep_assoc] at hm; exact hm)
  refine ⟨num, hldNum, ?_⟩
  by_cases hnumBad : (64#32).ule num = true
  · rw [hnumBad]
    have hnok : ¬ (num.toNat < 64 ∧ len.toNat < maxSha256Bytes ∧
        ¬ (BitVec.allOnes 64 - (len <<< (3 : Nat))).ult
          ((BitVec.zeroExtend 64 nh <<< (32 : Nat)) ||| BitVec.zeroExtend 64 nl)) := fun h => by
      have : 64 ≤ num.toNat := by simpa [BitVec.ule] using hnumBad
      omega
    rw [ite_eq_right hnok] at hQ
    exact ⟨fun _ => by simpa [sha256CtxUpdateBsslLeak, hnumBad, List.append_assoc] using hQ,
      fun h => Bool.noConfusion h⟩
  · have hnumF : (64#32).ule num = false := Bool.eq_false_iff.mpr hnumBad
    have hnumLt : num.toNat < 64 := by
      have : ¬ 64 ≤ num.toNat := by simpa [BitVec.ule] using hnumBad
      omega
    rw [hnumF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    by_cases hlenBad : (BitVec.ofNat 64 maxSha256Bytes).ule len = true
    · rw [hlenBad]
      have hnok : ¬ (num.toNat < 64 ∧ len.toNat < maxSha256Bytes ∧
          ¬ (BitVec.allOnes 64 - (len <<< (3 : Nat))).ult
            ((BitVec.zeroExtend 64 nh <<< (32 : Nat)) ||| BitVec.zeroExtend 64 nl)) := fun h => by
        have : maxSha256Bytes ≤ len.toNat := by
          simpa [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : maxSha256Bytes < 2 ^ 64)] using hlenBad
        omega
      rw [ite_eq_right hnok] at hQ
      exact ⟨fun _ => by
        simpa [sha256CtxUpdateBsslLeak, hnumF, hlenBad, List.append_assoc] using hQ,
        fun h => Bool.noConfusion h⟩
    · have hlenF : (BitVec.ofNat 64 maxSha256Bytes).ule len = false :=
        Bool.eq_false_iff.mpr hlenBad
      have hlenLt : len.toNat < maxSha256Bytes := by
        have : ¬ maxSha256Bytes ≤ len.toNat := by
          simpa [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : maxSha256Bytes < 2 ^ 64)] using hlenBad
        omega
      rw [hlenF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨nl, hldNl, nh, hldNh, ?_⟩⟩
      let prev_bits := (BitVec.zeroExtend 64 nh <<< (32 : Nat)) ||| BitVec.zeroExtend 64 nl
      let max_prev := BitVec.allOnes 64 - (len <<< (3 : Nat))
      have hultEq : (BitVec.allOnes 64 - len <<< ((3#64).toNat % 64)).ult
          (BitVec.setWidth 64 nh <<< ((32#64).toNat % 64) ||| BitVec.setWidth 64 nl) =
          max_prev.ult prev_bits := rfl
      rw [hultEq]
      by_cases hovf : max_prev.ult prev_bits = true
      · rw [hovf]
        have hnok : ¬ (num.toNat < 64 ∧ len.toNat < maxSha256Bytes ∧ ¬ max_prev.ult prev_bits) :=
          fun h => h.2.2 hovf
        rw [ite_eq_right hnok] at hQ
        exact ⟨fun _ => by
          dsimp only [sha256CtxUpdateBsslLeak] at hQ
          rw [hnumF, hlenF, hovf] at hQ
          simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append,
            List.nil_append] using hQ, fun h => Bool.noConfusion h⟩
      · have hovfF : max_prev.ult prev_bits = false := Bool.eq_false_iff.mpr hovf
        have hok : num.toNat < 64 ∧ len.toNat < maxSha256Bytes ∧ ¬ max_prev.ult prev_bits :=
          ⟨hnumLt, hlenLt, hovf⟩
        rw [hovfF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
        by_cases hz : len = 0#64
        · rw [ite_eq_left hok] at hQ
          rw [ite_eq_right (fun h => h.2 hz)] at hm
          rw [ite_eq_right (fun h => h hz)] at hQ
          subst hz; rw [decide_eq_true rfl]
          refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
          have hnumEq : BitVec.ofNat 32 ((num.toNat + (0#64).toNat) % 64) = num := by
            apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hnumLt]
          have hnlEq : BitVec.ofNat 32 ((prev_bits.toNat + 8 * (0#64).toNat) % 2 ^ 32) = nl := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero,
                prev_bits_toNat, Nat.mod_mod]
            have := nl.isLt; omega
          have hnhEq : BitVec.ofNat 32 ((prev_bits.toNat + 8 * (0#64).toNat) / 2 ^ 32) = nh := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero,
                prev_bits_toNat]
            have := nl.isLt; have := nh.isLt; omega
          dsimp only at hQ; rw [hnumEq, hnlEq, hnhEq] at hQ
          have hq := hQ m hm
          dsimp only [sha256CtxUpdateBsslLeak] at hq
          rw [hnumF, hlenF, hovfF] at hq
          simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append,
            List.nil_append] using hq
        · rw [decide_eq_false hz]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
          rw [ite_eq_left ⟨hok, hz⟩] at hm
          rw [ite_eq_left hok, ite_eq_left hz] at hQ
          have hsumLt : nh.toNat * 2 ^ 32 + nl.toNat + 8 * len.toNat < 2 ^ 64 :=
            Nat.lt_of_not_ge fun hge => hovf ((prev_bits_ovf_iff nl nh len hlenLt).mpr hge)
          have ⟨hlEq, hnhEq⟩ := bssl_nl_nh_carry nl nh len hlenLt hsumLt
          rw [← prev_bits_toNat nl nh] at hlEq hnhEq
          dsimp only [Sha256CtxCtMem] at hm
          obtain ⟨hokNl, hm1⟩ := store_cell (t := i32)
            (nl + (BitVec.setWidth 32 len <<< (3 : Nat))) (by decide) (sep_upd_nl_ct hm)
          obtain ⟨hokNh, hm2⟩ := store_cell (t := i32)
            (nh + (if (nl + (BitVec.setWidth 32 len <<< (3 : Nat))).ult nl then 1#32 else 0#32) +
              BitVec.setWidth 32 (len >>> (29 : Nat))) (by decide) (sep_upd_nh_ct hm1)
          let newNl : BitVec 32 := BitVec.ofNat 32
            ((((BitVec.zeroExtend 64 nh <<< (32 : Nat)) ||| BitVec.zeroExtend 64 nl).toNat +
              8 * len.toNat) % 2 ^ 32)
          let newNh : BitVec 32 := BitVec.ofNat 32
            ((((BitVec.zeroExtend 64 nh <<< (32 : Nat)) ||| BitVec.zeroExtend 64 nl).toNat +
              8 * len.toNat) / 2 ^ 32)
          have hm2 := sep_cell2_eq hnhEq hlEq hm2
          refine ⟨hokNl, hokNh, ?_⟩
          let newNum : BitVec 32 := BitVec.ofNat 32 ((num.toNat + len.toNat) % 64)
          let Rmeta := cell (t := i32) (sha + 32#64) newNl ⋆ cell (t := i32) (sha + 36#64) newNh ⋆
            cell (t := i32) (sha + 108#64) md
          refine wpGen_ct_join_group (ts := [i64, i64]) (fun (datA, lenA, ()) mA trA =>
            ∃ (RA : Mem 64 → Prop),
              lenA.toNat % 64 = (num.toNat + len.toNat) % 64 ∧
              (region sha 32 ⋆ region (sha + 40#64) 64 ⋆ cell (t := i32) (sha + 104#64) num ⋆
                Rmeta ⋆ region datA lenA.toNat ⋆ region kptr 256 ⋆ region wptr 64 ⋆ RA) mA ∧
              (∀ m', (Sha256CtxCtMem sha newNl newNh newNum md ⋆
                region datA lenA.toNat ⋆ region kptr 256 ⋆ region wptr 64 ⋆ RA) m' →
                Q (1#64, ()) m' (trA ++ sha256CtxUpdateAlignedBsslLeak sha datA lenA kptr wptr)))
            ?_ ?_
          · rintro _ ⟨datA, lenA, ⟨⟩⟩ mA trA ⟨RA, hmodEq, hmA, hQA⟩
            t_ct_unfold
            have hsp := bv64_mod64_split lenA
            have hmulLe : 64 * (lenA >>> (6 : Nat)).toNat ≤ lenA.toNat := by
              rw [hsp.1]; exact Nat.mul_div_le _ 64
            refine wpGen_ct_call_has (fun () mB trB =>
                (region sha 32 ⋆ region datA lenA.toNat ⋆ region kptr 256 ⋆ region wptr 64 ⋆
                  (region (sha + 40#64) 64 ⋆ cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆ RA)) mB ∧
                trB = (trA ++ [.call "sha256_compress_blocks"]) ++
                  sha256CompressBlocksLeak sha datA (lenA >>> (6 : Nat)) kptr wptr)
              (by rw [show hmacHkdfCtEnv.call "sha256_compress_blocks"
                    [i64, i64, i64, i64, i64] [] = sha256CompressBlocksCtSpec from rfl]
                  dsimp only [sha256CompressBlocksCtSpec, vals, Arg.val]
                  exact ⟨lenA.toNat, region (sha + 40#64) 64 ⋆ cell (t := i32) (sha + 104#64) num ⋆
                    Rmeta ⋆ RA, hmulLe, Nat.le_of_lt lenA.isLt, sep_upd_compB hmA,
                    fun _ h => ⟨h, rfl⟩⟩) ?_
            rintro ⟨⟩ mB _ ⟨hmB, rfl⟩; t_ct_unfold
            have hoff : ((lenA >>> (6 : Nat)) <<< (6 : Nat)) =
                BitVec.ofNat 64 (64 * (lenA.toNat / 64)) := hsp.2.2
            have hspD : region datA lenA.toNat =
                (region datA (64 * (lenA.toNat / 64)) ⋆
                  region (datA + ((lenA >>> (6 : Nat)) <<< (6 : Nat))) (lenA.toNat % 64)) := by
              have hs := region_split (a := datA) (n1 := 64 * (lenA.toNat / 64))
                (n2 := lenA.toNat % 64) (by omega)
              rw [show 64 * (lenA.toNat / 64) + lenA.toNat % 64 = lenA.toNat by omega,
                  ← hoff] at hs
              exact hs
            have hmBS := hmB; rw [hspD] at hmBS
            refine ctCallCopy (dlen := 64) (slen := lenA.toNat % 64)
              (R := region sha 32 ⋆ cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆
                region datA (64 * (lenA.toNat / 64)) ⋆ region kptr 256 ⋆ region wptr 64 ⋆ RA)
              (by dsimp only [Arg.val]; rw [hsp.2.1]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide)))
              (by dsimp only [Arg.val]; rw [hsp.2.1]; exact Nat.le_refl _) (by decide) (by omega)
              (by dsimp only [Arg.val]; exact sep_ct_updA_cp hmBS) fun mC hmC => ?_
            t_ct_unfold; dsimp only [Arg.val] at hmC
            obtain ⟨hokN, hmD⟩ := store_cell (t := i32) (BitVec.setWidth 32 (lenA &&& 63#64))
              (by decide) (sep_ct_updA_num hmC)
            refine ⟨hokN, ?_⟩
            have hrem32 : BitVec.setWidth 32 (lenA &&& 63#64) = newNum := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, hsp.2.1, hmodEq, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
            have hmD := sep_cell1_eq hrem32 hmD
            let mD := storeMem mC i32 (sha + 104#64) (BitVec.setWidth 32 (lenA &&& 63#64))
            have hmDM : (Sha256CtxCtMem sha newNl newNh newNum md ⋆
                (region datA (64 * (lenA.toNat / 64)) ⋆
                  region (datA + ((lenA >>> (6 : Nat)) <<< (6 : Nat))) (lenA.toNat % 64)) ⋆
                region kptr 256 ⋆ region wptr 64 ⋆ RA) mD :=
              sep_ct_updA_done hmD
            rw [← hspD] at hmDM
            have hqa := hQA _ hmDM
            dsimp only [sha256CtxUpdateAlignedBsslLeak] at hqa
            rw [show (6#64 : BitVec 64).toNat % 64 = 6 from rfl]
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using hqa
          · intro _ hAl; t_ct_unfold; dsimp only [CmpOp.evalBits]
            let num64 := BitVec.zeroExtend 64 num
            have hnum64Nat : num64.toNat = num.toNat := bv64_zext32_toNat num
            by_cases h0 : num64 = 0#64
            · rw [decide_eq_true h0]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
              have hnum0 : num.toNat = 0 := by rw [← hnum64Nat, h0]; rfl
              refine hAl (data, len, ()) _ _ ⟨R, by rw [hnum0, Nat.zero_add],
                sep_ct_upd0 hm2, fun m' hm' => ?_⟩
              dsimp only [newNl, newNh, newNum] at hm'
              have hq := hQ m' (sep_ct_upd_done hm')
              dsimp only [sha256CtxUpdateBsslLeak] at hq
              rw [hnumF, hlenF, hovfF, ite_eq_right Bool.false_ne_true,
                  ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
                  ite_eq_right hz, ite_eq_left h0] at hq
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using hq
            · rw [decide_eq_false h0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
              let need := 64#64 - num64
              have hneedNat : need.toNat = 64 - num.toNat := by
                dsimp only [need]; rw [BitVec.toNat_sub, hnum64Nat,
                  show (64#64).toNat = 64 from rfl]; omega
              have hspBuf : region (sha + 40#64) 64 =
                  (region (sha + 40#64) num.toNat ⋆
                    region ((sha + 40#64) + num64) need.toNat) := by
                have hs := region_split (a := sha + 40#64) (n1 := num.toNat) (n2 := need.toNat)
                  (by omega)
                rw [show num.toNat + need.toNat = 64 by omega,
                    show BitVec.ofNat 64 num.toNat = num64 from
                      BitVec.eq_of_toNat_eq (by rw [hnum64Nat, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega)])] at hs
                exact hs
              by_cases hfill : need.ule len = true
              · rw [hfill]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
                have hneedLe : need.toNat ≤ len.toNat := by simpa [BitVec.ule] using hfill
                have hsubNat : (len - need).toNat = len.toNat - need.toNat := by
                  have := len.isLt; simp only [BitVec.toNat_sub]; omega
                have hspDat : region data len.toNat =
                    (region data need.toNat ⋆ region (data + need) (len - need).toNat) := by
                  have hs := region_split (a := data) (n1 := need.toNat)
                    (n2 := (len - need).toNat) (by have := len.isLt; omega)
                  rw [show need.toNat + (len - need).toNat = len.toNat by omega,
                      show BitVec.ofNat 64 need.toNat = need from
                        BitVec.eq_of_toNat_eq (by simp)] at hs
                  exact hs
                have hm2S := hm2; rw [hspBuf, hspDat] at hm2S
                refine ctCallCopy (dlen := need.toNat) (slen := need.toNat)
                  (R := region sha 32 ⋆ region (sha + 40#64) num.toNat ⋆
                    cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆
                    region (data + need) (len - need).toNat ⋆ region kptr 256 ⋆
                    region wptr 64 ⋆ R)
                  (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
                  (by dsimp only [Arg.val]; exact sep_ct_upd1 hm2S)
                  fun m3 hm3 => ?_
                dsimp only [Arg.val] at hm3
                have hm3B : (region sha 32 ⋆ region (sha + 40#64) 64 ⋆ region kptr 256 ⋆
                    region wptr 64 ⋆ (cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆
                      region data need.toNat ⋆ region (data + need) (len - need).toNat ⋆ R)) m3 :=
                  by rw [hspBuf]; dsimp only [num64] at hm3 ⊢; exact sep_upd1_blk hm3
                refine ctCall0 (P := region sha 32 ⋆ region (sha + 40#64) 64 ⋆ region kptr 256 ⋆
                    region wptr 64)
                  (R := cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆
                    region data need.toNat ⋆ region (data + need) (len - need).toNat ⋆ R)
                  (fun _ _ h => h) hm3B fun m4 hm4 => ?_
                refine ctCallMemzero (blen := 64)
                  (R := region sha 32 ⋆ cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆
                    region data need.toNat ⋆ region (data + need) (len - need).toNat ⋆
                    region kptr 256 ⋆ region wptr 64 ⋆ R)
                  (by decide) (by decide) (by dsimp only [Arg.val]; exact sep_ct_upd1_zero hm4)
                  fun m5 hm5 => ?_
                t_ct_unfold; dsimp only [Arg.val] at hm5
                refine hAl (data + need, len - need, ()) m5 _
                  ⟨region data need.toNat ⋆ R, by rw [hsubNat]; omega, sep_ct_upd1_al hm5,
                    fun m' hm' => ?_⟩
                have hm'M := sep_upd1_post hm'
                rw [← hspDat] at hm'M
                dsimp only [newNl, newNh, newNum] at hm'M
                have hq := hQ m' (sep_ct_upd_done hm'M)
                dsimp only [sha256CtxUpdateBsslLeak] at hq
                rw [hnumF, hlenF, hovfF, ite_eq_right Bool.false_ne_true,
                    ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
                    ite_eq_right hz, ite_eq_right h0, hfill, ite_eq_left rfl] at hq
                simpa only [need, num64, List.append_assoc, List.cons_append, List.nil_append]
                  using hq
              · have hfillF : need.ule len = false := Bool.eq_false_iff.mpr hfill
                rw [hfillF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
                have hlenLtNeed : len.toNat < need.toNat := by
                  have : ¬ need.toNat ≤ len.toNat := by simpa [BitVec.ule] using hfill
                  omega
                have hm2S := hm2; rw [hspBuf] at hm2S
                refine ctCallCopy (dlen := need.toNat) (slen := len.toNat)
                  (R := region sha 32 ⋆ region (sha + 40#64) num.toNat ⋆
                    cell (t := i32) (sha + 104#64) num ⋆ Rmeta ⋆ region kptr 256 ⋆
                    region wptr 64 ⋆ R)
                  (Nat.le_of_lt hlenLtNeed) (Nat.le_refl _) (by omega) (Nat.le_of_lt len.isLt)
                  (by dsimp only [Arg.val]; exact sep_ct_upd2 hm2S)
                  fun m3 hm3 => ?_
                t_ct_unfold; dsimp only [Arg.val] at hm3
                obtain ⟨hokN, hm4⟩ := store_cell (t := i32) (BitVec.setWidth 32 (num64 + len))
                  (by decide) (sep_ct_upd2_num hm3)
                refine ⟨hokN, ?_⟩
                have hnnumEq : BitVec.setWidth 32 (num64 + len) = newNum := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_setWidth, BitVec.toNat_add, hnum64Nat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                have hm4 := sep_cell1_eq hnnumEq hm4
                let m4 := storeMem m3 i32 (sha + 104#64) (BitVec.setWidth 32 (num64 + len))
                have hm4M : (Sha256CtxCtMem sha newNl newNh newNum md ⋆
                    (region data len.toNat ⋆ region kptr 256 ⋆ region wptr 64) ⋆ R) m4 := by
                  dsimp only [Sha256CtxCtMem]
                  rw [hspBuf]
                  exact sep_ct_upd2_done hm4
                dsimp only [newNl, newNh, newNum] at hm4M
                have hq := hQ _ hm4M
                dsimp only [sha256CtxUpdateBsslLeak] at hq
                rw [hnumF, hlenF, hovfF, ite_eq_right Bool.false_ne_true,
                    ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
                    ite_eq_right hz, ite_eq_right h0, hfillF,
                    ite_eq_right Bool.false_ne_true] at hq
                simpa only [num64, List.append_assoc, List.cons_append, List.nil_append] using hq

private theorem sha256CtxUpdateBssl_ct :
    ∀ xs m tr Q X, sha256CtxUpdateBsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha256CtxCtEnv sha256CtxUpdateBsslBody xs m tr Q X :=
  fun _ _ _ _ _ h => wpGen_ct_sha256Ctx_of_hmacHkdf sha256CtxUpdateBssl_wf rfl
    (sha256CtxUpdateBssl_ct_base _ _ _ _ _ h)

private theorem sha256CtxFinalBssl_ct_base :
    ∀ xs m tr Q X, sha256CtxFinalBsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv sha256CtxFinalBsslBody xs m tr Q X := by
  rintro ⟨(out : BitVec 64), (sha : BitVec 64), (kptr : BitVec 64), (wptr : BitVec 64), ⟨⟩⟩
    m tr Q X ⟨nl, nh, num, md, R, hm, hQ⟩
  dsimp only [Func.wpGen, sha256CtxFinalBsslBody]; t_ct_unfold; dsimp only [CmpOp.evalBits]
  obtain ⟨hldNl, hldNh, hldNum, hldMd⟩ := load_ctCtx_fields (by rw [sep_assoc] at hm; exact hm)
  refine ⟨num, hldNum, ?_⟩
  by_cases hnumBad : (64#32).ule num = true
  · rw [hnumBad]
    have hnok : ¬ (num.toNat < 64 ∧ md = 32#32) := fun h => by
      have : 64 ≤ num.toNat := by simpa [BitVec.ule] using hnumBad
      omega
    rw [ite_eq_right hnok] at hQ
    exact ⟨fun _ => by simpa [sha256CtxFinalBsslLeak, hnumBad, List.append_assoc] using hQ,
      fun h => Bool.noConfusion h⟩
  · have hnumF : (64#32).ule num = false := Bool.eq_false_iff.mpr hnumBad
    have hnumLt : num.toNat < 64 := by
      have : ¬ 64 ≤ num.toNat := by simpa [BitVec.ule] using hnumBad
      omega
    rw [hnumF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨md, hldMd, ?_⟩⟩
    by_cases hmdBad : md ≠ 32#32
    · rw [decide_eq_true hmdBad]
      have hnok : ¬ (num.toNat < 64 ∧ md = 32#32) := fun h => hmdBad h.2
      rw [ite_eq_right hnok] at hQ
      exact ⟨fun _ => by
        simpa [sha256CtxFinalBsslLeak, hnumF, hmdBad, List.append_assoc] using hQ,
        fun h => Bool.noConfusion h⟩
    · have hmdEq : md = 32#32 := Classical.not_not.mp hmdBad
      rw [decide_eq_false hmdBad]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      have hok : num.toNat < 64 ∧ md = 32#32 := ⟨hnumLt, hmdEq⟩
      rw [ite_eq_left hok] at hm hQ
      refine ⟨nl, hldNl, nh, hldNh, ?_⟩
      let n := BitVec.setWidth 64 num
      have hnNat : n.toNat = num.toNat := bv64_zext32_toNat num
      have hnBv : BitVec.ofNat 64 num.toNat = n :=
        BitVec.eq_of_toNat_eq (by rw [hnNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      dsimp only [Sha256CtxCtMem] at hm
      have hst80 := store_region_u8 128#8 (a := sha + 40#64) (len := 64) (off := num.toNat)
        (by omega) (by decide) (sep_ac hm : (region (sha + 40#64) 64 ⋆ (region sha 32 ⋆
          cell (t := i32) (sha + 32#64) nl ⋆ cell (t := i32) (sha + 36#64) nh ⋆
          cell (t := i32) (sha + 104#64) num ⋆ cell (t := i32) (sha + 108#64) md ⋆
          region out 32 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R)) m)
      rw [hnBv] at hst80
      refine ⟨hst80.1, ?_⟩
      have hspZp : region (sha + 40#64) 64 =
          (region (sha + 40#64) (num.toNat + 1) ⋆
            region (((sha + 40#64) + n) + 1#64) (63 - num.toNat)) := by
        have hs := region_split (a := sha + 40#64) (n1 := num.toNat + 1) (n2 := 63 - num.toNat)
          (by omega)
        rw [show (num.toNat + 1) + (63 - num.toNat) = 64 by omega,
            show BitVec.ofNat 64 (num.toNat + 1) = n + 1#64 by
              rw [← bv64_ofNat_add1 num.toNat (by omega), hnBv],
            ← BitVec.add_assoc (sha + 40#64) n 1#64] at hs
        exact hs
      let Rmeta := cell (t := i32) (sha + 32#64) nl ⋆ cell (t := i32) (sha + 36#64) nh ⋆
        cell (t := i32) (sha + 104#64) num ⋆ cell (t := i32) (sha + 108#64) md
      have emitTail {v1 v2 : Arg Val i32} {mB : Mem 64} {trB : LeakTrace}
          (hmB : (region (sha + 40#64) 64 ⋆ (region sha 32 ⋆ Rmeta ⋆ region out 32 ⋆
            region kptr 256 ⋆ region wptr 64 ⋆ R)) mB)
          (htrB : ∀ mF, (region sha 112 ⋆ region out 32 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R) mF →
            Q (1#64, ()) mF (trB ++
              [.store i32 ((sha + 40#64) + 56#64), .store i32 ((sha + 40#64) + 60#64),
               .call "sha256_compress_w"] ++ sha256CompressWLeak sha (sha + 40#64) kptr wptr ++
              [.call "sha256_store_be"] ++ sha256StoreBeLeak out sha ++
              [.call "hmac_memzero"] ++ hmacMemzeroLeak sha 112#64)) :
          wpGen ObsSem.ct hmacHkdfCtEnv Q X
            (.store v1 (.var ((sha + 40#64) + 56#64))
              (.store v2 (.var ((sha + 40#64) + 60#64))
                (.call (as := [i64, i64, i64, i64]) (bs := []) "sha256_compress_w"
                  (.var sha, .var (sha + 40#64), .var kptr, .var wptr, ()) fun () =>
                 .call (as := [i64, i64]) (bs := []) "sha256_store_be" (.var out, .var sha, ())
                   fun () =>
                 .call (as := [i64, i64]) (bs := []) "hmac_memzero" (.var sha, .imm 112#64, ())
                   fun () => .ret (.imm 1#64, ())))) mB trB := by
        refine wpGen_ct_store_at (b := 4) (base := sha + 40#64) (len := 64) (off := 56)
          (by decide) rfl (by decide) (by decide) hmB fun m1 hm1 =>
          wpGen_ct_store_at (b := 4) (base := sha + 40#64) (len := 64) (off := 60)
            (by decide) rfl (by decide) (by decide) hm1 fun m2 hm2 =>
          ctCall0 (P := region sha 32 ⋆ region (sha + 40#64) 64 ⋆ region kptr 256 ⋆ region wptr 64)
            (R := Rmeta ⋆ region out 32 ⋆ R) (fun _ _ h => h) (sep_ac hm2) fun m3 hm3 =>
          ctCall0 (P := region out 32 ⋆ region sha 32)
            (R := region (sha + 40#64) 64 ⋆ Rmeta ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R)
            (fun _ _ h => h) (sep_ac hm3) fun m4 hm4 => ?_
        have hct : (Sha256CtxCtMem sha nl nh num md ⋆
            (region out 32 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R)) m4 := by
          dsimp only [Sha256CtxCtMem, Rmeta] at hm4 ⊢; exact sep_ac hm4
        have hreg112 := sha256CtxCtMem_to_region hct
        refine ctCallMemzero (blen := 112)
          (R := region out 32 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R)
          (by decide) (by decide) hreg112 fun m5 hm5 => ?_
        t_ct_unfold; dsimp only [Arg.val] at hm5
        simpa [List.append_assoc, BitVec.ofNat_eq_ofNat] using htrB m5 (sep_ac hm5)
      have hm1 := hst80.2; rw [hspZp] at hm1
      by_cases h56 : n.ult 56#64 = true
      · rw [h56]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
        have hlt56 : num.toNat < 56 := by rw [← hnNat]; simpa [BitVec.ult] using h56
        refine ctCallMemzero (blen := 63 - num.toNat)
          (R := region (sha + 40#64) (num.toNat + 1) ⋆ region sha 32 ⋆ Rmeta ⋆
            region out 32 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R)
          (by dsimp [Arg.val]; rw [show (BitVec.setWidth 64 num).toNat = num.toNat from hnNat]
              omega)
          (by omega) (by dsimp only [Arg.val, Rmeta, n] at hm1 ⊢; exact sep_ac hm1) fun m2 hm2 =>
          emitTail (by rw [hspZp]; dsimp only [Arg.val, n] at hm2 ⊢; exact sep_ac hm2)
            fun m5 hm5 => by
            simpa [sha256CtxFinalBsslLeak, hnumF, hmdBad, h56, n, List.append_assoc,
              BitVec.ofNat_eq_ofNat] using hQ m5 hm5
      · have h56F : n.ult 56#64 = false := Bool.eq_false_iff.mpr h56
        rw [h56F]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
        have hge56 : 56 ≤ num.toNat := by
          have : ¬ num.toNat < 56 := by rw [← hnNat]; simpa [BitVec.ult] using h56
          omega
        refine ctCallMemzero (blen := 63 - num.toNat)
          (R := region (sha + 40#64) (num.toNat + 1) ⋆ region sha 32 ⋆ Rmeta ⋆
            region out 32 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R)
          (by dsimp [Arg.val]; rw [show (BitVec.setWidth 64 num).toNat = num.toNat from hnNat]
              omega)
          (by omega) (by dsimp only [Arg.val, Rmeta, n] at hm1 ⊢; exact sep_ac hm1) fun m2 hm2 => ?_
        have hm2B : (region sha 32 ⋆ region (sha + 40#64) 64 ⋆ region kptr 256 ⋆ region wptr 64 ⋆
            (Rmeta ⋆ region out 32 ⋆ R)) m2 := by
          rw [hspZp]; dsimp only [Arg.val, n] at hm2 ⊢; exact sep_ac hm2
        refine ctCall0 (P := region sha 32 ⋆ region (sha + 40#64) 64 ⋆
            region kptr 256 ⋆ region wptr 64)
          (R := Rmeta ⋆ region out 32 ⋆ R) (fun _ _ h => h) hm2B fun m3 hm3 =>
          ctCallMemzero (blen := 64)
            (R := region sha 32 ⋆ Rmeta ⋆ region out 32 ⋆ region kptr 256 ⋆ region wptr 64 ⋆ R)
            (by decide) (by decide) (by dsimp only [Arg.val]; exact sep_ac hm3) fun m4 hm4 =>
            emitTail (by dsimp only [Arg.val] at hm4; exact hm4) fun m7 hm7 => by
              simpa [sha256CtxFinalBsslLeak, hnumF, hmdBad, h56F, n, List.append_assoc,
                BitVec.ofNat_eq_ofNat] using hQ m7 hm7

private theorem sha256CtxFinalBssl_ct :
    ∀ xs m tr Q X, sha256CtxFinalBsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha256CtxCtEnv sha256CtxFinalBsslBody xs m tr Q X :=
  fun _ _ _ _ _ h => wpGen_ct_sha256Ctx_of_hmacHkdf sha256CtxFinalBssl_wf rfl
    (sha256CtxFinalBssl_ct_base _ _ _ _ _ h)

private theorem sep_bssl_initK_in {D O K W C R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ O ⋆ (K ⋆ W ⋆ C) ⋆ R) m) : (K ⋆ (W ⋆ C ⋆ D ⋆ O ⋆ R)) m := sep_ac h
private theorem sep_bssl_initCtx_in {K W C D O R : Mem 64 → Prop} {m : Mem 64}
    (h : (K ⋆ (W ⋆ C ⋆ D ⋆ O ⋆ R)) m) : (C ⋆ (K ⋆ W ⋆ D ⋆ O ⋆ R)) m := sep_ac h
private theorem sep_bssl_upd_nz_in {C K W D O R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (K ⋆ W ⋆ D ⋆ O ⋆ R)) m) : (C ⋆ (D ⋆ K ⋆ W) ⋆ (O ⋆ R)) m := sep_ac h
private theorem sep_bssl_upd_nz_out {C K W D O R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (D ⋆ K ⋆ W) ⋆ (O ⋆ R)) m) : (C ⋆ (K ⋆ W ⋆ D ⋆ O ⋆ R)) m := sep_ac h
private theorem sep_bssl_fin_in {C K W D O R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (K ⋆ W ⋆ D ⋆ O ⋆ R)) m) : (C ⋆ (O ⋆ K ⋆ W) ⋆ (D ⋆ R)) m := sep_ac h
private theorem sep_bssl_fin_out {C O K W D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ O ⋆ K ⋆ W ⋆ (D ⋆ R)) m) : ((K ⋆ W ⋆ C) ⋆ (D ⋆ O ⋆ R)) m := sep_ac h
private theorem sep_bssl_done {Wk D O R : Mem 64 → Prop} {m : Mem 64}
    (h : (Wk ⋆ (D ⋆ O ⋆ R)) m) : (D ⋆ O ⋆ Wk ⋆ R) m := sep_ac h

private theorem trace_bssl_assoc {α : Type} (tr : List α) (x y : α)
    (c d e f g h i j k : List α) :
    ((((((((((tr ++ [x]) ++ [y]) ++ c) ++ d) ++ e) ++ f) ++ g) ++ h) ++ i) ++ j) ++ k =
    tr ++ ([x, y] ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k) := by
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem sha256Bssl_ct_tail {data len out work : BitVec 64}
    {newNl newNh rem : BitVec 32} {R : Mem 64 → Prop} {m3 : Mem 64} {tr3 : LeakTrace}
    {Q : PostG LeakTrace [i64]} {X : XPostG LeakTrace}
    (hremLt : rem.toNat < 64)
    (hm3 : (Sha256CtxCtMem (work + 320#64) newNl newNh rem 32#32 ⋆
      (region work 256 ⋆ region (work + 256#64) 64 ⋆ region data len.toNat ⋆
        region out 32 ⋆ R)) m3)
    (hQ : ∀ m5, (region data len.toNat ⋆ region out 32 ⋆ region work sha256BsslWorkBytes ⋆ R) m5 →
      Q (1#64, ()) m5 ((((tr3 ++ [.call "SHA256_Final"]) ++
        sha256CtxFinalBsslLeak out (work + 320#64) work (work + 256#64) rem 32#32) ++
        [.call "hmac_memzero"]) ++ hmacMemzeroLeak work 432#64)) :
    wpGen ObsSem.ct sha256CtxCtEnv Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "SHA256_Final"
        (.var out, .var (work + 320#64), .var work, .var (work + 256#64), ()) fun _ =>
       .call (as := [i64, i64]) (bs := []) "hmac_memzero" (.var work, .imm 432#64, ()) fun () =>
       .ret (.imm 1#64, ())) m3 tr3 := by
  refine wpGen_ct_call_has (fun _ m4 t4 =>
      (region (work + 320#64) 112 ⋆ region out 32 ⋆ region work 256 ⋆
        region (work + 256#64) 64 ⋆ (region data len.toNat ⋆ R)) m4 ∧
      t4 = (tr3 ++ [.call "SHA256_Final"]) ++
        sha256CtxFinalBsslLeak out (work + 320#64) work (work + 256#64) rem 32#32)
    (by rw [show sha256CtxCtEnv.call "SHA256_Final" [i64, i64, i64, i64] [i64] =
          sha256CtxFinalBsslCtSpec from rfl]
        dsimp only [sha256CtxFinalBsslCtSpec, vals, Arg.val]
        refine ⟨newNl, newNh, rem, 32#32, region data len.toNat ⋆ R, ?_, ?_⟩
        · rw [ite_eq_left ⟨hremLt, rfl⟩]; exact sep_bssl_fin_in hm3
        · rw [ite_eq_left ⟨hremLt, rfl⟩]; exact fun _ h => ⟨h, rfl⟩) ?_
  rintro ⟨r3, ⟨⟩⟩ m4 _ ⟨hm4, rfl⟩
  have hm4W : (region work sha256BsslWorkBytes ⋆
      (region data len.toNat ⋆ region out 32 ⋆ R)) m4 := by
    rw [split_work432 work]; exact sep_bssl_fin_out hm4
  refine wpGen_ct_call_has (fun () m5 t5 =>
      (region work sha256BsslWorkBytes ⋆ (region data len.toNat ⋆ region out 32 ⋆ R)) m5 ∧
      t5 = (((tr3 ++ [.call "SHA256_Final"]) ++
        sha256CtxFinalBsslLeak out (work + 320#64) work (work + 256#64) rem 32#32) ++
        [.call "hmac_memzero"]) ++ hmacMemzeroLeak work 432#64)
    (by rw [show sha256CtxCtEnv.call "hmac_memzero" [i64, i64] [] = hmacMemzeroCtSpec from rfl]
        dsimp only [hmacMemzeroCtSpec, vals, Arg.val]
        exact ⟨sha256BsslWorkBytes, region data len.toNat ⋆ region out 32 ⋆ R,
          by decide, by decide, hm4W, fun _ h => ⟨h, rfl⟩⟩) ?_
  rintro ⟨⟩ m5 _ ⟨hm5, rfl⟩
  dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
  exact hQ m5 (sep_bssl_done hm5)

private theorem sha256CtxUpdateBsslCtSpec_from_zero {sha data len kptr wptr : BitVec 64}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace [i64]} {X : XPostG LeakTrace}
    {R1 R2 : Mem 64 → Prop} (hok : len.toNat < maxSha256Bytes)
    (hm : (Sha256CtxCtMem sha 0#32 0#32 0#32 32#32 ⋆
      (if len ≠ 0#64 then region data len.toNat ⋆ region kptr 256 ⋆ region wptr 64 else emp) ⋆
      if len ≠ 0#64 then R1 else R2) m)
    (hQ : ∀ m', (Sha256CtxCtMem sha (BitVec.ofNat 32 ((8 * len.toNat) % 2 ^ 32))
      (BitVec.ofNat 32 ((8 * len.toNat) / 2 ^ 32)) (BitVec.ofNat 32 (len.toNat % 64)) 32#32 ⋆
      (if len ≠ 0#64 then region data len.toNat ⋆ region kptr 256 ⋆ region wptr 64 else emp) ⋆
      if len ≠ 0#64 then R1 else R2) m' →
      Q (1#64, ()) m' (tr ++ sha256CtxUpdateBsslLeak sha data len kptr wptr 0#32 0#32 0#32)) :
    sha256CtxUpdateBsslCtSpec (sha, data, len, kptr, wptr, ()) m tr Q X := by
  have hpb0 : ((BitVec.zeroExtend 64 0#32 <<< 32) ||| BitVec.zeroExtend 64 0#32).toNat = 0 := rfl
  have hokU : (0#32).toNat < 64 ∧ len.toNat < maxSha256Bytes ∧
      ¬ (BitVec.allOnes 64 - (len <<< (3 : Nat))).ult
        ((BitVec.zeroExtend 64 0#32 <<< (32 : Nat)) ||| BitVec.zeroExtend 64 0#32) = true :=
    ⟨by decide, hok,
      by rw [BitVec.ult, hpb0]; exact fun h => Nat.not_lt_zero _ (of_decide_eq_true h)⟩
  refine ⟨0#32, 0#32, 0#32, 32#32, if len ≠ 0#64 then R1 else R2, ?_, ?_⟩
  · by_cases hz : len = 0#64
    · rw [ite_eq_right (fun h => h.2 hz)]; rw [ite_eq_right (fun h => h hz)] at hm; exact hm
    · rw [ite_eq_left ⟨hokU, hz⟩]; rw [ite_eq_left hz] at hm; exact hm
  · rw [ite_eq_left hokU, hpb0]; simpa only [show (0#32).toNat = 0 from rfl, Nat.zero_add] using hQ

private theorem sha256Bssl_ct_upd {data len out work : BitVec 64}
    {R : Mem 64 → Prop} {m2 : Mem 64} {tr2 : LeakTrace}
    {Q : PostG LeakTrace [i64]} {X : XPostG LeakTrace}
    {k : Tup Val [i64] → Expr Val (ContG LeakTrace) [i64]}
    (hok : len.toNat < maxSha256Bytes)
    (hm2 : (Sha256CtxCtMem (work + 320#64) 0#32 0#32 0#32 32#32 ⋆
      (region work 256 ⋆ region (work + 256#64) 64 ⋆ region data len.toNat ⋆
        region out 32 ⋆ R)) m2)
    (hk : ∀ r2 m3,
      (Sha256CtxCtMem (work + 320#64) (BitVec.ofNat 32 ((8 * len.toNat) % 2 ^ 32))
        (BitVec.ofNat 32 ((8 * len.toNat) / 2 ^ 32)) (BitVec.ofNat 32 (len.toNat % 64)) 32#32 ⋆
        (region work 256 ⋆ region (work + 256#64) 64 ⋆ region data len.toNat ⋆
          region out 32 ⋆ R)) m3 →
      wpGen ObsSem.ct sha256CtxCtEnv Q X (k (r2, ())) m3
        ((tr2 ++ [.call "SHA256_Update"]) ++
          sha256CtxUpdateBsslLeak (work + 320#64) data len work (work + 256#64) 0#32 0#32 0#32)) :
    wpGen ObsSem.ct sha256CtxCtEnv Q X
      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "SHA256_Update"
        (.var (work + 320#64), .var data, .var len, .var work, .var (work + 256#64), ()) k)
      m2 tr2 := by
  refine wpGen_ct_call_has (fun _ m3 t3 =>
      (Sha256CtxCtMem (work + 320#64) (BitVec.ofNat 32 ((8 * len.toNat) % 2 ^ 32))
        (BitVec.ofNat 32 ((8 * len.toNat) / 2 ^ 32)) (BitVec.ofNat 32 (len.toNat % 64)) 32#32 ⋆
        (region work 256 ⋆ region (work + 256#64) 64 ⋆ region data len.toNat ⋆
          region out 32 ⋆ R)) m3 ∧
      t3 = (tr2 ++ [.call "SHA256_Update"]) ++
        sha256CtxUpdateBsslLeak (work + 320#64) data len work (work + 256#64) 0#32 0#32 0#32)
    (by rw [show sha256CtxCtEnv.call "SHA256_Update" [i64, i64, i64, i64, i64] [i64] =
          sha256CtxUpdateBsslCtSpec from rfl]
        dsimp only [vals, Arg.val]
        refine sha256CtxUpdateBsslCtSpec_from_zero
          (R1 := region out 32 ⋆ R)
          (R2 := region work 256 ⋆ region (work + 256#64) 64 ⋆ region data len.toNat ⋆
            region out 32 ⋆ R) hok ?_ ?_
        · by_cases hz : len = 0#64
          · rw [ite_eq_right (fun h => h hz), ite_eq_right (fun h => h hz), sep_emp]; exact hm2
          · rw [ite_eq_left hz, ite_eq_left hz]; exact sep_bssl_upd_nz_in hm2
        · intro m3 hm3
          refine ⟨?_, rfl⟩
          by_cases hz : len = 0#64
          · rw [ite_eq_right (fun h => h hz), ite_eq_right (fun h => h hz), sep_emp] at hm3
            exact hm3
          · rw [ite_eq_left hz, ite_eq_left hz] at hm3; exact sep_bssl_upd_nz_out hm3) ?_
  rintro ⟨r2, ⟨⟩⟩ m3 _ ⟨hm3, rfl⟩
  exact hk r2 m3 hm3

private theorem sha256Bssl_ct :
    ∀ xs m tr Q X, sha256BsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha256CtxCtEnv sha256BsslBody xs m tr Q X := by
  rintro ⟨(data : BitVec 64), (len : BitVec 64), (out : BitVec 64), (work : BitVec 64), ⟨⟩⟩
    m tr Q X hpre
  dsimp only [Func.wpGen, sha256BsslBody]; dsimp only [sha256BsslCtSpec, ctSpecCond1] at hpre
  t_ct_unfold; dsimp only [CmpOp.evalBits]
  by_cases hbig : (BitVec.ofNat 64 maxSha256Bytes).ule len = true
  · rw [hbig]
    have hnok : ¬ len.toNat < maxSha256Bytes := by
      have : maxSha256Bytes ≤ len.toNat := by
        simpa [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : maxSha256Bytes < 2 ^ 64)] using hbig
      omega
    rw [ite_eq_right hnok] at hpre
    exact ⟨fun _ => by
      dsimp only [sha256BsslLeak] at hpre
      rw [hbig, ite_eq_left rfl] at hpre
      exact hpre, fun h => Bool.noConfusion h⟩
  · have hbigF : (BitVec.ofNat 64 maxSha256Bytes).ule len = false := Bool.eq_false_iff.mpr hbig
    have hok : len.toNat < maxSha256Bytes := by
      have : ¬ maxSha256Bytes ≤ len.toNat := by
        simpa [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : maxSha256Bytes < 2 ^ 64)] using hbig
      omega
    rw [hbigF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    have hm0 := hm; rw [split_work432 work] at hm0
    refine wpGen_ct_call_has (fun () m1 t1 =>
        (region work 256 ⋆ (region (work + 256#64) 64 ⋆ region (work + 320#64) 112 ⋆
          region data len.toNat ⋆ region out 32 ⋆ R)) m1 ∧
        t1 = ((tr ++ [.branch false]) ++ [.call "sha256_init_k"]) ++ sha256InitKLeak work)
      (by rw [show sha256CtxCtEnv.call "sha256_init_k" [i64] [] = sha256InitKCtSpec from rfl]
          dsimp only [sha256InitKCtSpec, ctSpec0, vals, Arg.val]
          exact ⟨region (work + 256#64) 64 ⋆ region (work + 320#64) 112 ⋆
            region data len.toNat ⋆ region out 32 ⋆ R,
            sep_bssl_initK_in hm0, fun _ h => ⟨h, rfl⟩⟩) ?_
    rintro ⟨⟩ m1 _ ⟨hm1, rfl⟩; t_ct_unfold
    refine wpGen_ct_call_has (fun _ m2 t2 =>
        (Sha256CtxCtMem (work + 320#64) 0#32 0#32 0#32 32#32 ⋆ (region work 256 ⋆
          region (work + 256#64) 64 ⋆ region data len.toNat ⋆ region out 32 ⋆ R)) m2 ∧
        t2 = ((((tr ++ [.branch false]) ++ [.call "sha256_init_k"]) ++ sha256InitKLeak work) ++
          [.call "SHA256_Init"]) ++ sha256CtxInitLeak (work + 320#64))
      (by rw [show sha256CtxCtEnv.call "SHA256_Init" [i64] [i64] = sha256CtxInitCtSpec from rfl]
          dsimp only [sha256CtxInitCtSpec, vals, Arg.val]
          exact ⟨region work 256 ⋆ region (work + 256#64) 64 ⋆ region data len.toNat ⋆
            region out 32 ⋆ R, sep_bssl_initCtx_in hm1, fun _ h => ⟨h, rfl⟩⟩) ?_
    rintro ⟨r1, ⟨⟩⟩ m2 _ ⟨hm2, rfl⟩
    refine sha256Bssl_ct_upd hok hm2 fun _ m3 hm3 => ?_
    have hremLt : (BitVec.ofNat 32 (len.toNat % 64)).toNat < 64 := by
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
      exact Nat.mod_lt _ (by decide)
    refine sha256Bssl_ct_tail hremLt hm3 fun m5 hm5 => ?_
    have hq := hQ m5 hm5
    dsimp only [sha256BsslLeak] at hq
    rw [hbigF, ite_eq_right Bool.false_ne_true] at hq
    rw [trace_bssl_assoc]; exact hq

public theorem sha256CtxMod_ct_ok : ModuleOkG ObsSem.ct sha256CtxCtEnv sha256CtxMod :=
  moduleOkG_of_checkAcyclic sha256CtxMod_acyclic sha256CtxMod_fn_wf
    (fun _ h xs m tr Q X hc => by
      simp only [sha256CtxMod, sha256CtxFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sha256InitK_ct sha256CtxCtEnv xs m tr Q X hc
      · exact sha256InitIv_ct sha256CtxCtEnv xs m tr Q X hc
      · exact sha256StoreBe_ct sha256CtxCtEnv xs m tr Q X hc
      · exact hmacMemzero_ct sha256CtxCtEnv xs m tr Q X hc
      · exact hmacCopyBytes_ct sha256CtxCtEnv xs m tr Q X hc
      · exact sha256CompressW_ct sha256CtxCtEnv xs m tr Q X hc
      · exact wpGen_ct_sha256Ctx_of_hmacHkdf sha256CompressBlocks_wf rfl
          (sha256CompressBlocks_ct xs m tr Q X hc)
      · exact sha256CtxInit_ct xs m tr Q X hc
      · exact sha256CtxUpdateBssl_ct xs m tr Q X hc
      · exact sha256CtxFinalBssl_ct xs m tr Q X hc
      · exact sha256Bssl_ct xs m tr Q X hc)

/-! ## 5. SmoothCT `Func.IsCT`, 2-Run Noninterference, & Product `wp_and_ct` (`SHA256_bssl`) -/

public theorem sha256Bssl_isCT : Func.IsCT sha256CtxCtEnv sha256BsslBody
    (fun (data, len, out, work) (_ : Mem 64 × (Mem 64 → Prop)) => (data, len, out, work, ()))
    (fun _ (m, _) => m)
    (fun (data, len, out, work) (m, R) =>
      len.toNat < maxSha256Bytes ∧
      (region data len.toNat ⋆ region out 32 ⋆ region work sha256BsslWorkBytes ⋆ R) m)
    (fun (data, len, out, work) => sha256BsslLeak data len out work) :=
  fun (data, len, out, work) (m, R) tr₀ ⟨hok, hm⟩ =>
    sha256Bssl_ct (data, len, out, work, ()) m tr₀ _ _
      (by dsimp [sha256BsslCtSpec, ctSpecCond1]; rw [ite_eq_left hok]
          exact ⟨R, hm, fun _ _ => rfl⟩)

public theorem sha256Bssl_noninterference {data len out work : BitVec 64}
    {m₁ m₂ : Mem 64} {R₁ R₂ : Mem 64 → Prop}
    (hok : len.toNat < maxSha256Bytes)
    (h₁ : (region data len.toNat ⋆ region out 32 ⋆ region work sha256BsslWorkBytes ⋆ R₁) m₁)
    (h₂ : (region data len.toNat ⋆ region out 32 ⋆ region work sha256BsslWorkBytes ⋆ R₂) m₂) :
    ∃ tr, sha256BsslBody.wpGen ObsSem.ct sha256CtxCtEnv (data, len, out, work, ()) m₁ []
        (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) ∧
      sha256BsslBody.wpGen ObsSem.ct sha256CtxCtEnv (data, len, out, work, ()) m₂ []
        (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference sha256Bssl_isCT (pub := (data, len, out, work))
    (sec₁ := (m₁, R₁)) (sec₂ := (m₂, R₂)) ⟨hok, h₁⟩ ⟨hok, h₂⟩

public theorem sha256Bssl_wp_and_ct {data len out work : BitVec 64}
    {dbs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (hlen : len.toNat = dbs.length) (hok : len.toNat < maxSha256Bytes)
    (hm : (Eq (dbs.At data) ⋆ region out 32 ⋆ region work sha256BsslWorkBytes ⋆ R) m) :
    sha256BsslBody.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha256CtxEnv).Prod sha256CtxCtEnv)
      (data, len, out, work, ()) m ((), tr₀)
      (fun r m' w =>
        (r = (1#64, ()) ∧ (Eq (dbs.At data) ⋆ Eq ((sha256Digest dbs).At out) ⋆
          Eq ((List.replicate sha256BsslWorkBytes 0).At work) ⋆ R) m') ∧
        w.2 = tr₀ ++ sha256BsslLeak data len out work)
      (fun _ _ _ _ _ => False) := by
  have hr := sep_bytes_to_region hlen.symm (sep_ac hm :
    (Eq (dbs.At data) ⋆ (region out 32 ⋆ region work sha256BsslWorkBytes ⋆ R)) m)
  exact wp_and_ct_conj_false sha256Bssl_wf
    (sha256Bssl_wp sha256CtxEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _
      (by dsimp only [sha256BsslSpec]; rw [ite_eq_left hok]
          exact ⟨dbs, R, hlen, hm, fun _ h => ⟨rfl, h⟩⟩))
    (sha256Bssl_isCT (data, len, out, work) (m, R) tr₀ ⟨hok, sep_ac hr⟩)

end LeanQbe.T.Examples.Crypto.Sha256
