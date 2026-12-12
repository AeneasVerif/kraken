/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.AesGcm.Proofs
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# BoringSSL-Fidelity In-Place-Safe AES-GCM Functional Proofs (`AesGcm.BoringSslProofs`)

Complete functional WP (`ModuleOk`) proofs (`<= std3`, `0` ISA imports) for all `29` functions in
`aesGcmBsslMod` (constant-time `ObsSem.ct` / `Func.IsCT` proofs live in
`AesGcm.BoringSslCtProofs`):
1. In-place (`out = inp`) `gcmGctrCore_inplace_wp` and disjunctive `gcmGctrCoreBsslSpec`.
2. Functional WP for `gcm_check_alias`, `gcm_ct_eq_n`, `gcm_copy_bytes`,
   `aes{128,256}_gcm_bssl_seal` (4 cases: overlap, early-error zeroize, disjoint, in-place),
   `aes{128,256}_gcm_bssl_open` (4 cases: overlap, early-error zeroize, disjoint, in-place —
   proving the P0 tag-clobber bug is eliminated), and `aes{128,256}_gcm_bssl_open_inplace_entry`.
3. Closed `aesGcmBsslMod_ok : ModuleOk aesGcmBsslEnv aesGcmBsslMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.AesGcm

open Std.ExtHashMap LeanQbe.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC

/-! ## 1. Marshaling, Config Buffer, & Stack Workspace Helpers -/

private theorem bytes_eq_eq_At (p : BitVec 64) (bs : List UInt8) :
    bytes p bs = Eq (bs.At p) := by
  funext m; apply propext; simp [bytes, eq_comm]

public theorem sep_eq_m_elim {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m m_all : Mem 64} (hm : P m) (hall : (Eq m ⋆ bytes p bs) m_all) :
    (P ⋆ Eq (bs.At p)) m_all := by
  rw [bytes_eq_eq_At] at hall
  rw [sep_iff] at hall ⊢
  obtain ⟨m1, m2, hu, hd, rfl, h2⟩ := hall
  exact ⟨m, m2, hu, hd, hm, h2⟩

public theorem sep_region_reclaim {P : Mem 64 → Prop} {p : BitVec 64} {sz : Nat}
    {m_out : Mem 64} (h : (P ⋆ region p sz) m_out) :
    ∃ m', (Eq m' ⋆ region p sz) m_out ∧ P m' := by
  rw [sep_iff] at h
  obtain ⟨m1, m2, hu, hd, hP, hR⟩ := h
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩

private theorem u64ToLEBytes_eq_toBytes (n : Nat) (hn : n < 2 ^ 64) :
    u64ToLEBytes n = Int.toBytes 8 (BitVec.ofNat 64 n).toNat := by
  have hmod : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [hmod]
  have hstep : ∀ k : Nat, UInt8.ofNat (((n : Int) / ((2 ^ (8 * k) : Nat) : Int) % 256).toNat) =
      UInt8.ofNat ((n >>> (8 * k)) % 256) := fun k => by
    rw [← Int.natCast_ediv, show (256 : Int) = ((256 : Nat) : Int) from rfl,
      ← Int.natCast_emod, Int.toNat_natCast, Nat.shiftRight_eq_div_pow]
  dsimp only [u64ToLEBytes, Int.toBytes, Int.take, Nat.toUInt8]
  have h28 : (2 : Int) ^ 8 = 256 := rfl
  have hd (a : Int) (k : Nat) (h : a / 256 = (n : Int) / ((2 ^ (8 * k) : Nat) : Int)) :
      a / 256 / 256 = (n : Int) / ((2 ^ (8 * (k + 1)) : Nat) : Int) := by
    rw [h, Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _),
      show ((2 ^ (8 * k) : Nat) : Int) * 256 = ((2 ^ (8 * (k + 1)) : Nat) : Int) by
        rw [show (256 : Int) = ((256 : Nat) : Int) from rfl, ← Int.natCast_mul,
          show 2 ^ (8 * k) * 256 = 2 ^ (8 * (k + 1)) by
            rw [show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]]]
  have d1 : (n : Int) / 256 = (n : Int) / ((2 ^ (8 * 1) : Nat) : Int) := rfl
  have d2 := hd _ 1 d1; have d3 := hd _ 2 d2; have d4 := hd _ 3 d3
  have d5 := hd _ 4 d4; have d6 := hd _ 5 d5; have d7 := hd _ 6 d6
  simp only [h28, List.cons.injEq, and_true]
  exact ⟨by simpa using (hstep 0).symm, by simpa using (hstep 1).symm,
    by rw [d2]; exact (hstep 2).symm, by rw [d3]; exact (hstep 3).symm,
    by rw [d4]; exact (hstep 4).symm, by rw [d5]; exact (hstep 5).symm,
    by rw [d6]; exact (hstep 6).symm, by rw [d7]; exact (hstep 7).symm⟩

private theorem u64ToLEBytes_word8Array (p : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    Eq ((u64ToLEBytes n).At p) = word8Array p [BitVec.ofNat 64 n] := by
  rw [word8Array_eq p [BitVec.ofNat 64 n] (by simp), bytesN, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, u64ToLEBytes_eq_toBytes n hn]

public theorem aesGcmBsslCfg_split (is256 : Bool) (cfg : BitVec 64)
    {key iv12 : List UInt8} {nonceLen tagLen maxOutLen : Nat}
    (hk : key.length = if is256 then 32 else 16) (hiv : iv12.length = 12)
    (hnl : nonceLen < 2 ^ 64) (htl : tagLen < 2 ^ 64) (hmo : maxOutLen < 2 ^ 64) :
    let cfgBs := if is256 then aes256GcmBsslCfg key iv12 nonceLen tagLen maxOutLen
      else aes128GcmBsslCfg key iv12 nonceLen tagLen maxOutLen
    let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
    let nlOff : BitVec 64 := if is256 then 44#64 else 28#64
    let tlOff : BitVec 64 := if is256 then 52#64 else 36#64
    let moOff : BitVec 64 := if is256 then 60#64 else 44#64
    Eq (cfgBs.At cfg) =
      (Eq (key.At cfg) ⋆ Eq (iv12.At (cfg + ivOff)) ⋆
        word8Array (cfg + nlOff) [BitVec.ofNat 64 nonceLen] ⋆
        word8Array (cfg + tlOff) [BitVec.ofNat 64 tagLen] ⋆
        word8Array (cfg + moOff) [BitVec.ofNat 64 maxOutLen]) := by
  cases is256 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
  · dsimp only [aes128GcmBsslCfg]
    rw [eq_append_At cfg _ _ (by simp [hk, hiv, u64ToLEBytes_length]),
      eq_append_At cfg _ _ (by simp [hk, hiv, u64ToLEBytes_length]),
      eq_append_At cfg _ _ (by simp [hk, hiv, u64ToLEBytes_length]),
      eq_append_At cfg _ _ (by simp [hk, hiv])]
    simp only [List.length_append, hk, hiv, u64ToLEBytes_length, Nat.reduceAdd,
      u64ToLEBytes_word8Array _ hnl, u64ToLEBytes_word8Array _ htl,
      u64ToLEBytes_word8Array _ hmo]
  · dsimp only [aes256GcmBsslCfg]
    rw [eq_append_At cfg _ _ (by simp [hk, hiv, u64ToLEBytes_length]),
      eq_append_At cfg _ _ (by simp [hk, hiv, u64ToLEBytes_length]),
      eq_append_At cfg _ _ (by simp [hk, hiv, u64ToLEBytes_length]),
      eq_append_At cfg _ _ (by simp [hk, hiv])]
    simp only [List.length_append, hk, hiv, u64ToLEBytes_length, Nat.reduceAdd,
      u64ToLEBytes_word8Array _ hnl, u64ToLEBytes_word8Array _ htl,
      u64ToLEBytes_word8Array _ hmo]

public theorem stackalloc_ws_split (is256 : Bool) (p : BitVec 64) {bs : List UInt8}
    (hlen : bs.length = if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes) :
    let rkN := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let rkBv := BitVec.ofNat 64 rkN
    ∃ (calc0 rk0 j0_0 tag0 : List UInt8),
      calc0.length = 16 ∧ rk0.length = rkN ∧ j0_0.length = 144 ∧ tag0.length = 80 ∧
      Eq (bs.At p) =
        (Eq (calc0.At p) ⋆ Eq (rk0.At (p + 16#64)) ⋆
          Eq (j0_0.At (p + 16#64 + rkBv)) ⋆ Eq (tag0.At (p + 16#64 + rkBv + 144#64))) := by
  let rkN := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
  have htot : bs.length = 16 + rkN + 144 + 80 := by
    cases is256 <;>
      simp [rkN, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes,
        aes128GcmRkBytes, aes256GcmRkBytes] at hlen ⊢ <;> omega
  refine ⟨bs.take 16, (bs.drop 16).take rkN, (bs.drop (16 + rkN)).take 144,
    bs.drop (16 + rkN + 144),
    List.length_take_of_le (by omega),
    List.length_take_of_le (by rw [List.length_drop]; omega),
    List.length_take_of_le (by rw [List.length_drop]; omega),
    by rw [List.length_drop]; omega, ?_⟩
  have h1 : (bs.take 16).length = 16 := List.length_take_of_le (by omega)
  have h2 : ((bs.drop 16).take rkN).length = rkN :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h3 : ((bs.drop (16 + rkN)).take 144).length = 144 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h4 : (bs.drop (16 + rkN + 144)).length = 80 := by rw [List.length_drop]; omega
  have hfit : 16 + rkN + 144 + 80 ≤ 2 ^ 64 := by
    cases is256 <;> simp [rkN, aes128GcmRkBytes, aes256GcmRkBytes]
  conv => lhs; rw [← List.take_append_drop 16 bs,
    ← List.take_append_drop rkN (bs.drop 16), List.drop_drop,
    ← List.take_append_drop 144 (bs.drop (16 + rkN)), List.drop_drop]
  rw [eq_append_At p _ _ (by simp [h1, h2, h3, h4]; omega), h1,
    eq_append_At (p + 16#64) _ _ (by simp [h2, h3, h4]; omega), h2,
    eq_append_At (p + 16#64 + BitVec.ofNat 64 rkN) _ _ (by simp [h3, h4]), h3]
  funext m; apply propext; constructor <;> (intro h; framecalc using h)

private theorem stackalloc_ws_merge (is256 : Bool) (p : BitVec 64)
    {calcBs rkBs j0Bs tagBs : List UInt8}
    (hc : calcBs.length = 16)
    (hrk : rkBs.length = if is256 then aes256GcmRkBytes else aes128GcmRkBytes)
    (hj : j0Bs.length = 144) (ht : tagBs.length = 80) :
    let rkN := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let rkBv := BitVec.ofNat 64 rkN
    let full := calcBs ++ rkBs ++ j0Bs ++ tagBs
    full.length = (if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes) ∧
    (Eq (calcBs.At p) ⋆ Eq (rkBs.At (p + 16#64)) ⋆
      Eq (j0Bs.At (p + 16#64 + rkBv)) ⋆ Eq (tagBs.At (p + 16#64 + rkBv + 144#64))) =
    Eq (full.At p) := by
  let rkN := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
  have hlen : (calcBs ++ rkBs ++ j0Bs ++ tagBs).length =
      (if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes) := by
    cases is256 <;> simp [hc, hrk, hj, ht, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes,
      aes128GcmRkBytes, aes256GcmRkBytes]
  have hfit : 16 + rkN + 144 + 80 ≤ 2 ^ 64 := by
    cases is256 <;> simp [rkN, aes128GcmRkBytes, aes256GcmRkBytes]
  refine ⟨hlen, ?_⟩
  rw [eq_append_At p (calcBs ++ rkBs ++ j0Bs) tagBs (by simp [hc, hrk, hj, ht]; omega),
    eq_append_At p (calcBs ++ rkBs) j0Bs (by simp [hc, hrk, hj]; omega),
    eq_append_At p calcBs rkBs (by simp [hc, hrk]; omega),
    List.length_append, List.length_append, hc, hrk, hj,
    ← bv64_add_ofNat_nat, ← bv64_add_ofNat_nat, BitVec.add_assoc, BitVec.add_assoc]
  have h16 : BitVec.ofNat 64 16 = 16#64 := rfl
  have h144 : BitVec.ofNat 64 144 = 144#64 := rfl
  rw [h16, h144]
  funext m; apply propext; constructor <;> (intro h; framecalc using h)

private theorem gcm_checkAlias_eq_ite (in_p in_len out_p out_len : BitVec 64) :
    (if (in_p == out_p) = true then (1#64 : BitVec 64)
     else if (in_len == 0#64) = true then 1#64
     else if (out_len == 0#64) = true then 1#64
     else if in_p.ult out_p = true then
       (if in_len.ule (out_p - in_p) = true then 1#64 else 0#64)
     else (if out_len.ule (in_p - out_p) = true then 1#64 else 0#64)) =
    if gcmCheckAliasB in_p in_len out_p out_len then 1#64 else 0#64 := by
  unfold gcmCheckAliasB
  cases h1 : (in_p == out_p) <;> cases h2 : (in_len == 0#64) <;>
    cases h3 : (out_len == 0#64) <;> cases h4 : in_p.ult out_p <;>
    cases h5 : in_len.ule (out_p - in_p) <;> cases h6 : out_len.ule (in_p - out_p) <;> rfl

/-! ## 2. Specifications for BoringSSL-Fidelity Functions & `aesGcmBsslEnv` -/

/-- Exact in-place (`out = inp`) contract for `$gcm_gctr_core`. -/
@[expose] public def gcmGctrCoreInplaceSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (out, inp, len, rk_buf, j0_ws144, mid_rounds, ()) m Q _ =>
    out = inp ∧
    ∃ (rk0 rkFin : AesBlock) (mid : List AesBlock) (iv12 inBs ws128 : List UInt8)
      (ctr0 : BitVec 32) (R : Mem 64 → Prop),
      let rks := rk0 :: (mid ++ [rkFin])
      1 ≤ mid.length ∧ mid.length ≤ 32 ∧ mid_rounds = BitVec.ofNat 64 mid.length ∧
      iv12.length = 12 ∧ inBs.length < 2 ^ 64 ∧
      len = BitVec.ofNat 64 inBs.length ∧ ws128.length = 128 ∧
      (Eq (inBs.At out) ⋆ word8Array rk_buf (encodeRks rks) ⋆
        Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ Eq (ws128.At (j0_ws144 + 16)) ⋆ R) m ∧
      ∀ (ws128' : List UInt8) m', ws128'.length = 128 →
        (Eq ((gctrWithRks rks iv12 ctr0 inBs).At out) ⋆
          word8Array rk_buf (encodeRks rks) ⋆
          Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆
          Eq (ws128'.At (j0_ws144 + 16)) ⋆ R) m' → Q () m'

/-- Disjunctive contract for `$gcm_gctr_core`: supports BOTH disjoint AND exact in-place. -/
@[expose] public def gcmGctrCoreBsslSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  Spec.or gcmGctrCoreSpec gcmGctrCoreInplaceSpec

/-- Contract for `$gcm_check_alias(in_p, in_len, out_p, out_len) -> l`: pure, touches 0 mem. -/
@[expose] public def gcmCheckAliasSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (in_p, in_len, out_p, out_len, ()) m Q _ =>
    Q (if gcmCheckAliasB in_p in_len out_p out_len then 1#64 else 0#64, ()) m

/-- Contract for `$gcm_ct_eq_n(pa, pb, n) -> l`: branchless-on-bytes `n`-byte equality. -/
@[expose] public def gcmCtEqNSpec : Spec [i64, i64, i64] [i64] :=
  fun (pa, pb, n, ()) m Q _ =>
    ∃ (aBs bBs : List UInt8) (R : Mem 64 → Prop),
      aBs.length = bBs.length ∧ aBs.length < 2 ^ 64 ∧ n = BitVec.ofNat 64 aBs.length ∧
      (Eq (aBs.At pa) ⋆ Eq (bBs.At pb) ⋆ R) m ∧
      ∀ m', (Eq (aBs.At pa) ⋆ Eq (bBs.At pb) ⋆ R) m' →
        Q (if aBs == bBs then 1#64 else 0#64, ()) m'

/-- Contract for `$gcm_copy_bytes(dst, src, len)`: copies `srcBs` into `dst`. -/
@[expose] public def gcmCopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m Q _ =>
    ∃ (oldDst srcBs : List UInt8) (R : Mem 64 → Prop),
      oldDst.length = srcBs.length ∧ srcBs.length < 2 ^ 64 ∧
      len = BitVec.ofNat 64 srcBs.length ∧
      (Eq (oldDst.At dst) ⋆ Eq (srcBs.At src) ⋆ R) m ∧
      ∀ m', (Eq (srcBs.At dst) ⋆ Eq (srcBs.At src) ⋆ R) m' → Q () m'

/-- Early-error predicate for BoringSSL AES-GCM seal. -/
@[expose] public def gcmBsslSealBadArgs (nonceLen tagLen aadLen ptLen maxOutLen : Nat) : Prop :=
  nonceLen ≠ 12 ∨ tagLen < 1 ∨ 16 < tagLen ∨ gcmMaxAadBytes < aadLen ∨
    gcmMaxPtBytes < ptLen ∨ maxOutLen < ptLen + tagLen

/-- Early-error predicate for BoringSSL AES-GCM open. -/
@[expose] public def gcmBsslOpenBadArgs (nonceLen tagLen aadLen ctTagLen maxOutLen : Nat) : Prop :=
  nonceLen ≠ 12 ∨ tagLen < 1 ∨ 16 < tagLen ∨ ctTagLen < tagLen ∨
    gcmMaxAadBytes < aadLen ∨ gcmMaxPtBytes < ctTagLen - tagLen ∨
    maxOutLen < ctTagLen - tagLen

/-- 4-case BoringSSL-fidelity contract for `$aes{128,256}_gcm_bssl_seal`:
1. Partial overlap (`gcmCheckAliasB = false`) → returns `0`, memory unchanged.
2. Valid alias + early error → zeroizes `out[0..maxOutLen)`, returns `0`.
3. Disjoint valid seal → writes `aesGcmSealVarTag` + preserves tail, returns `1`.
4. Exact in-place (`out = pt`) valid seal → encrypts in-place + appends `tagLen` tag, returns `1`.
-/
@[expose] public def aesGcmBsslSealSpec (is256 : Bool) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  let keyBytes := if is256 then 32 else 16
  fun (out, cfg, aad, aad_len, pt, pt_len, ()) m Q _ =>
    ∃ (key iv12 : List UInt8) (nonceLen tagLen maxOutLen : Nat) (Rcfg : Mem 64 → Prop),
      let cfgBs := if is256 then aes256GcmBsslCfg key iv12 nonceLen tagLen maxOutLen
        else aes128GcmBsslCfg key iv12 nonceLen tagLen maxOutLen
      key.length = keyBytes ∧ iv12.length = 12 ∧
      nonceLen < 2 ^ 64 ∧ tagLen < 2 ^ 64 ∧ maxOutLen < 2 ^ 64 ∧
      (Eq (cfgBs.At cfg) ⋆ Rcfg) m ∧
      ( -- Case 1: partial overlap -> fail-closed without touching memory
        (gcmCheckAliasB pt pt_len out (BitVec.ofNat 64 maxOutLen) = false ∧ Q (0#64, ()) m) ∨
        -- Case 2: valid alias + early error -> zeroize out[0..maxOutLen), return 0
        (gcmCheckAliasB pt pt_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          gcmBsslSealBadArgs nonceLen tagLen aad_len.toNat pt_len.toNat maxOutLen ∧
          ∃ (oldOut : List UInt8) (R : Mem 64 → Prop),
            oldOut.length = maxOutLen ∧
            (Eq (oldOut.At out) ⋆ Eq (cfgBs.At cfg) ⋆ R) m ∧
            ∀ m', (Eq ((List.replicate maxOutLen 0).At out) ⋆ Eq (cfgBs.At cfg) ⋆ R) m' →
              Q (0#64, ()) m') ∨
        -- Case 3: disjoint valid seal
        (gcmCheckAliasB pt pt_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          nonceLen = 12 ∧ 1 ≤ tagLen ∧ tagLen ≤ 16 ∧
          ∃ (oldOut aadBs ptBs : List UInt8) (R : Mem 64 → Prop),
            oldOut.length = maxOutLen ∧ ptBs.length + tagLen ≤ maxOutLen ∧
            aadBs.length ≤ gcmMaxAadBytes ∧ ptBs.length ≤ gcmMaxPtBytes ∧
            aad_len = BitVec.ofNat 64 aadBs.length ∧ pt_len = BitVec.ofNat 64 ptBs.length ∧
            (Eq (oldOut.At out) ⋆ Eq (cfgBs.At cfg) ⋆ Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R) m ∧
            ∀ m',
              let sealed := aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen
              let outBs := sealed ++ oldOut.drop (ptBs.length + tagLen)
              (Eq (outBs.At out) ⋆ Eq (cfgBs.At cfg) ⋆ Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R) m' →
              Q (1#64, ()) m') ∨
        -- Case 4: exact in-place (out = pt) valid seal
        (out = pt ∧ nonceLen = 12 ∧ 1 ≤ tagLen ∧ tagLen ≤ 16 ∧
          ∃ (ptBs tailOut aadBs : List UInt8) (R : Mem 64 → Prop),
            ptBs.length + tailOut.length = maxOutLen ∧ tagLen ≤ tailOut.length ∧
            aadBs.length ≤ gcmMaxAadBytes ∧ ptBs.length ≤ gcmMaxPtBytes ∧
            aad_len = BitVec.ofNat 64 aadBs.length ∧ pt_len = BitVec.ofNat 64 ptBs.length ∧
            (Eq ((ptBs ++ tailOut).At out) ⋆ Eq (cfgBs.At cfg) ⋆ Eq (aadBs.At aad) ⋆ R) m ∧
            ∀ m',
              let sealed := aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen
              let outBs := sealed ++ tailOut.drop tagLen
              (Eq (outBs.At out) ⋆ Eq (cfgBs.At cfg) ⋆ Eq (aadBs.At aad) ⋆ R) m' →
              Q (1#64, ()) m') )

/-- 4-case BoringSSL-fidelity contract for `$aes{128,256}_gcm_bssl_open`:
1. Partial overlap (`gcmCheckAliasB = false`) → returns `0`, memory unchanged.
2. Valid alias + early error → zeroizes `out[0..maxOutLen)`, returns `0`.
3. Disjoint valid open → returns `1` with plaintext in `out[0..ctLen)` iff tag matches,
   else `0` with `out[0..maxOutLen)` zeroized.
4. Exact in-place (`out = ct_tag`) valid open → verifies unclobbered tag against stack `calc_tag`,
   returns `1` with plaintext in `out[0..ctLen)` iff tag matches, else `0` with `out[0..maxOutLen)`
   zeroized. -/
@[expose] public def aesGcmBsslOpenSpec (is256 : Bool) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  let keyBytes := if is256 then 32 else 16
  fun (out, cfg, aad, aad_len, ct_tag, ct_tag_len, ()) m Q _ =>
    ∃ (key iv12 : List UInt8) (nonceLen tagLen maxOutLen : Nat) (Rcfg : Mem 64 → Prop),
      let cfgBs := if is256 then aes256GcmBsslCfg key iv12 nonceLen tagLen maxOutLen
        else aes128GcmBsslCfg key iv12 nonceLen tagLen maxOutLen
      key.length = keyBytes ∧ iv12.length = 12 ∧
      nonceLen < 2 ^ 64 ∧ tagLen < 2 ^ 64 ∧ maxOutLen < 2 ^ 64 ∧
      (Eq (cfgBs.At cfg) ⋆ Rcfg) m ∧
      ( -- Case 1: partial overlap -> fail-closed without touching memory
        (gcmCheckAliasB ct_tag ct_tag_len out (BitVec.ofNat 64 maxOutLen) = false ∧
          Q (0#64, ()) m) ∨
        -- Case 2: valid alias + early error -> zeroize out[0..maxOutLen), return 0
        (gcmCheckAliasB ct_tag ct_tag_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          gcmBsslOpenBadArgs nonceLen tagLen aad_len.toNat ct_tag_len.toNat maxOutLen ∧
          ∃ (oldOut : List UInt8) (R : Mem 64 → Prop),
            oldOut.length = maxOutLen ∧
            (Eq (oldOut.At out) ⋆ Eq (cfgBs.At cfg) ⋆ R) m ∧
            ∀ m', (Eq ((List.replicate maxOutLen 0).At out) ⋆ Eq (cfgBs.At cfg) ⋆ R) m' →
              Q (0#64, ()) m') ∨
        -- Case 3: disjoint valid open
        (gcmCheckAliasB ct_tag ct_tag_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          nonceLen = 12 ∧ 1 ≤ tagLen ∧ tagLen ≤ 16 ∧
          ∃ (oldOut aadBs ctTagBs : List UInt8) (ctLen : Nat) (R : Mem 64 → Prop),
            ctTagBs.length = ctLen + tagLen ∧ oldOut.length = maxOutLen ∧
            ctLen ≤ maxOutLen ∧ aadBs.length ≤ gcmMaxAadBytes ∧ ctLen ≤ gcmMaxPtBytes ∧
            aad_len = BitVec.ofNat 64 aadBs.length ∧
            ct_tag_len = BitVec.ofNat 64 (ctLen + tagLen) ∧
            (Eq (oldOut.At out) ⋆ Eq (cfgBs.At cfg) ⋆ Eq (aadBs.At aad) ⋆
              Eq (ctTagBs.At ct_tag) ⋆ R) m ∧
            ∀ m',
              let opened := aesGcmOpenVarTag is256 key iv12 aadBs
                (ctTagBs.take ctLen) (ctTagBs.drop ctLen) tagLen
              let rc : BitVec 64 := if opened.isSome then 1#64 else 0#64
              let outBs := match opened with
                | some pt => pt ++ oldOut.drop ctLen
                | none => List.replicate maxOutLen 0
              (Eq (outBs.At out) ⋆ Eq (cfgBs.At cfg) ⋆ Eq (aadBs.At aad) ⋆
                Eq (ctTagBs.At ct_tag) ⋆ R) m' → Q (rc, ()) m') ∨
        -- Case 4: exact in-place (out = ct_tag) valid open (P0 tag-clobber eliminated!)
        (out = ct_tag ∧ nonceLen = 12 ∧ 1 ≤ tagLen ∧ tagLen ≤ 16 ∧
          ∃ (ctTagBs extraOut aadBs : List UInt8) (ctLen : Nat) (R : Mem 64 → Prop),
            ctTagBs.length = ctLen + tagLen ∧
            ctLen ≤ maxOutLen ∧ maxOutLen ≤ ctLen + tagLen + extraOut.length ∧
            ctLen + tagLen + extraOut.length ≤ 2 ^ 64 ∧
            aadBs.length ≤ gcmMaxAadBytes ∧ ctLen ≤ gcmMaxPtBytes ∧
            aad_len = BitVec.ofNat 64 aadBs.length ∧
            ct_tag_len = BitVec.ofNat 64 (ctLen + tagLen) ∧
            (Eq ((ctTagBs ++ extraOut).At out) ⋆ Eq (cfgBs.At cfg) ⋆ Eq (aadBs.At aad) ⋆ R) m ∧
            ∀ m',
              let opened := aesGcmOpenVarTag is256 key iv12 aadBs
                (ctTagBs.take ctLen) (ctTagBs.drop ctLen) tagLen
              let rc : BitVec 64 := if opened.isSome then 1#64 else 0#64
              let fullAfter := match opened with
                | some pt => pt ++ ctTagBs.drop ctLen ++ extraOut
                | none => List.replicate maxOutLen 0 ++ (ctTagBs ++ extraOut).drop maxOutLen
              (Eq (fullAfter.At out) ⋆ Eq (cfgBs.At cfg) ⋆ Eq (aadBs.At aad) ⋆ R) m' →
              Q (rc, ()) m') )

/-- Contract for `$aes{128,256}_gcm_bssl_open_inplace_entry`: copies `src_ct_tag` into `buf`
and runs in-place `$aes{128,256}_gcm_bssl_open(buf, cfg, aad, aad_len, buf, ct_tag_len)`. -/
@[expose] public def aesGcmInplaceOpenEntrySpec (is256 : Bool) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  let keyBytes := if is256 then 32 else 16
  fun (buf, cfg, aad, aad_len, src_ct_tag, ct_tag_len, ()) m Q _ =>
    ∃ (oldBuf key iv12 aadBs ctTagBs : List UInt8) (tagLen ctLen maxOutLen : Nat)
      (R : Mem 64 → Prop),
      let cfgBs := if is256 then aes256GcmBsslCfg key iv12 12 tagLen maxOutLen
        else aes128GcmBsslCfg key iv12 12 tagLen maxOutLen
      key.length = keyBytes ∧ iv12.length = 12 ∧ 1 ≤ tagLen ∧ tagLen ≤ 16 ∧
      ctTagBs.length = ctLen + tagLen ∧ oldBuf.length = ctLen + tagLen ∧
      ctLen ≤ maxOutLen ∧ maxOutLen ≤ ctLen + tagLen ∧
      aadBs.length ≤ gcmMaxAadBytes ∧ ctLen ≤ gcmMaxPtBytes ∧
      aad_len = BitVec.ofNat 64 aadBs.length ∧
      ct_tag_len = BitVec.ofNat 64 (ctLen + tagLen) ∧
      (Eq (oldBuf.At buf) ⋆ Eq (cfgBs.At cfg) ⋆ Eq (aadBs.At aad) ⋆
        Eq (ctTagBs.At src_ct_tag) ⋆ R) m ∧
      ∀ m',
        let opened := aesGcmOpenVarTag is256 key iv12 aadBs
          (ctTagBs.take ctLen) (ctTagBs.drop ctLen) tagLen
        let rc : BitVec 64 := if opened.isSome then 1#64 else 0#64
        let bufAfter := match opened with
          | some pt => pt ++ ctTagBs.drop ctLen
          | none => List.replicate maxOutLen 0 ++ ctTagBs.drop maxOutLen
        (Eq (bufAfter.At buf) ⋆ Eq (cfgBs.At cfg) ⋆ Eq (aadBs.At aad) ⋆
          Eq (ctTagBs.At src_ct_tag) ⋆ R) m' → Q (rc, ()) m'

/-- Complete 29-function specification environment for `aesGcmBsslMod`. -/
@[expose] public noncomputable def aesGcmBsslEnv : Env := fun f as rs =>
  if f == "gcm_gctr_core" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => gcmGctrCoreBsslSpec
    | a, r => aesGcmEnv f a r
  else if f == "gcm_check_alias" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => gcmCheckAliasSpec
    | a, r => aesGcmEnv f a r
  else if f == "gcm_ct_eq_n" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64], [.bits 64] => gcmCtEqNSpec
    | a, r => aesGcmEnv f a r
  else if f == "gcm_copy_bytes" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64], [] => gcmCopyBytesSpec
    | a, r => aesGcmEnv f a r
  else if f == "aes128_gcm_bssl_seal" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        aesGcmBsslSealSpec false
    | a, r => aesGcmEnv f a r
  else if f == "aes128_gcm_bssl_open" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        aesGcmBsslOpenSpec false
    | a, r => aesGcmEnv f a r
  else if f == "aes256_gcm_bssl_seal" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        aesGcmBsslSealSpec true
    | a, r => aesGcmEnv f a r
  else if f == "aes256_gcm_bssl_open" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        aesGcmBsslOpenSpec true
    | a, r => aesGcmEnv f a r
  else if f == "aes128_gcm_bssl_open_inplace_entry" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        aesGcmInplaceOpenEntrySpec false
    | a, r => aesGcmEnv f a r
  else if f == "aes256_gcm_bssl_open_inplace_entry" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        aesGcmInplaceOpenEntrySpec true
    | a, r => aesGcmEnv f a r
  else aesGcmEnv f as rs

/-! ## 3. Helper Function WP Proofs (`gcm_check_alias`, `gcm_ct_eq_n`, `gcm_copy_bytes`) -/

public theorem gcmCheckAlias_wp (Γ : Env) :
    ∀ args m Q X, gcmCheckAliasSpec args m Q X → Func.wp Γ gcmCheckAliasFn.body args m Q X := by
  rintro ⟨in_p, in_len, out_p, out_len, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, gcmCheckAliasFn, gcmCheckAliasBody]
  t_wp_unfold
  have h : (if in_p = out_p then (1#64 : BitVec 64)
      else if in_len = 0#64 then 1#64
      else if out_len = 0#64 then 1#64
      else if in_p.ult out_p = true then
        (if in_len.ule (out_p - in_p) = true then 1#64 else 0#64)
      else (if out_len.ule (in_p - out_p) = true then 1#64 else 0#64)) =
      if gcmCheckAliasB in_p in_len out_p out_len then 1#64 else 0#64 := by
    simpa [beq_iff_eq] using gcm_checkAlias_eq_ite in_p in_len out_p out_len
  dsimp only [gcmCheckAliasSpec] at hQ
  exact h ▸ hQ

private theorem bv64_or_zext8_eq_zero_iff (acc : BitVec 64) (a b : UInt8) :
    (acc ||| (BitVec.ofNat 8 a.toNat ^^^ BitVec.ofNat 8 b.toNat).setWidth 64) = 0#64 ↔
      acc = 0#64 ∧ a = b := by
  constructor
  · intro h
    have hacc : acc = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hj0 := congrArg (fun v => v.getLsbD j) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hj0
      rw [BitVec.getLsbD_zero]
      exact hj0.1
    have hxor : (BitVec.ofNat 8 a.toNat ^^^ BitVec.ofNat 8 b.toNat) = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hj0 := congrArg (fun v => v.getLsbD j) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        Bool.or_eq_false_iff] at hj0
      have hj64 : decide (j < 64) = true := decide_eq_true (by omega)
      rw [BitVec.getLsbD_zero]
      simpa [hj64] using hj0.2
    have hab : a = b := by
      apply UInt8.eq_of_toBitVec_eq
      have h1 : a.toBitVec = BitVec.ofNat 8 a.toNat := by
        apply BitVec.eq_of_toNat_eq; simp [UInt8.toNat_toBitVec]
      have h2 : b.toBitVec = BitVec.ofNat 8 b.toNat := by
        apply BitVec.eq_of_toNat_eq; simp [UInt8.toNat_toBitVec]
      rw [h1, h2]
      have hx := congrArg (· ^^^ BitVec.ofNat 8 b.toNat) hxor
      simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using hx
    exact ⟨hacc, hab⟩
  · rintro ⟨rfl, rfl⟩
    simp [BitVec.xor_self]

public theorem gcmCtEqN_wp (Γ : Env) :
    ∀ args m Q X, gcmCtEqNSpec args m Q X → Func.wp Γ gcmCtEqNFn.body args m Q X := by
  rintro ⟨pa, pb, n, ⟨⟩⟩ m Q X ⟨aBs, bBs, R, hlenEq, hlenLt, rfl, hm, hQ⟩
  dsimp only [Func.wp, gcmCtEqNFn, gcmCtEqNBody]; t_wp_unfold
  rcases Nat.eq_zero_or_pos aBs.length with h0 | hpos
  · have ha : aBs = [] := List.eq_nil_of_length_eq_zero h0
    have hb : bBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha hb
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    simpa using hQ m hm
  · have hne0 : BitVec.ofNat 64 aBs.length ≠ 0#64 := fun heq => by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt] at this
      have h0t : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [h0t] at this; omega
    refine ⟨fun h => absurd h hne0, fun _ => ?_⟩
    refine wp_loop_break_group
      (fun (fdiff, ()) m' => m' = m ∧ (fdiff = 0#64 ↔ aBs = bBs))
      (fun rem (i, diff, ()) m' =>
        ∃ k : Nat, k < aBs.length ∧ rem = aBs.length - 1 - k ∧
          i = BitVec.ofNat 64 k ∧ m' = m ∧
          (diff = 0#64 ↔ aBs.take k = bBs.take k))
      (fun _ (fdiff, ()) m' ⟨hm', hiff⟩ => by
        subst m'; dsimp only [Blocks.get_here]; t_wp_unfold
        by_cases heq : aBs = bBs
        · have hf : fdiff = 0#64 := hiff.mpr heq
          subst hf heq; simpa [CmpOp.evalBits] using hQ m hm
        · have hf : fdiff ≠ 0#64 := fun h => heq (hiff.mp h)
          have hbeq : (aBs == bBs) = false := beq_false_of_ne heq
          simpa [CmpOp.evalBits, hf, hbeq] using hQ m hm)
      ?_ (fun B L _ hL => by
        t_wp_unfold
        exact hL (aBs.length - 1) (0#64, 0#64, ()) m
          ⟨0, hpos, by omega, rfl, rfl, by simp⟩)
    rintro B L rem ⟨i, diff, ⟨⟩⟩ m' hB hL ⟨k, hk, _, rfl, hm', hdiff⟩
    subst m'
    dsimp only [Blocks.get_here]; t_wp_unfold
    have hlA := loadu8_At (i := k) hk (by omega)
      (by framecalc using hm : (Eq (aBs.At pa) ⋆ (Eq (bBs.At pb) ⋆ R)) m)
    have hlB := loadu8_At (i := k) (by omega) (by omega)
      (by framecalc using hm : (Eq (bBs.At pb) ⋆ (Eq (aBs.At pa) ⋆ R)) m)
    refine ⟨BitVec.ofNat 8 (aBs[k]'hk).toNat, hlA,
      BitVec.ofNat 8 (bBs[k]'(by omega)).toNat, hlB, ?_⟩
    have hnextIff :
        (diff ||| (BitVec.ofNat 8 (aBs[k]'hk).toNat ^^^
          BitVec.ofNat 8 (bBs[k]'(by omega)).toNat).setWidth 64) = 0#64 ↔
        aBs.take (k + 1) = bBs.take (k + 1) := by
      rw [bv64_or_zext8_eq_zero_iff, hdiff, List.take_succ_eq_append_getElem hk,
        List.take_succ_eq_append_getElem (by omega)]
      constructor
      · rintro ⟨h1, h2⟩; rw [h1, h2]
      · intro h
        have hlen1 : (aBs.take k).length = (bBs.take k).length := by
          rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
        have hpair := List.append_inj h hlen1
        exact ⟨hpair.1, List.singleton_inj.mp hpair.2⟩
    obtain ⟨hi1, hlt1, heq1⟩ := bv64_cultl_step1 hlenLt hk
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < aBs.length := hlt1 hmore
      exact hi1 ▸ hL (aBs.length - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), _, ()) m (by omega)
        ⟨k + 1, hk1, by omega, rfl, rfl, hnextIff⟩
    · have hkEnd : k + 1 = aBs.length := heq1 hdone
      rw [hkEnd, List.take_of_length_le (Nat.le_refl _),
        List.take_of_length_le (by omega)] at hnextIff
      exact hB (_, ()) m ⟨rfl, hnextIff⟩

public theorem gcmCopyBytes_wp (Γ : Env) :
    ∀ args m Q X, gcmCopyBytesSpec args m Q X → Func.wp Γ gcmCopyBytesFn.body args m Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m Q X ⟨oldDst, srcBs, R, hlenEq, hlenLt, rfl, hm, hQ⟩
  dsimp only [Func.wp, gcmCopyBytesFn, gcmCopyBytesBody]; t_wp_unfold
  rcases Nat.eq_zero_or_pos srcBs.length with h0 | hpos
  · have hd : oldDst = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hs : srcBs = [] := List.eq_nil_of_length_eq_zero h0
    subst hd hs
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    exact hQ m hm
  · have hne0 : BitVec.ofNat 64 srcBs.length ≠ 0#64 := fun heq => by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt] at this
      have h0t : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [h0t] at this; omega
    refine ⟨fun h => absurd h hne0, fun _ => ?_⟩
    refine wp_loop_break_group
      (fun () m' => (Eq (srcBs.At dst) ⋆ Eq (srcBs.At src) ⋆ R) m')
      (fun rem (i, ()) m' =>
        ∃ k : Nat, k < srcBs.length ∧ rem = srcBs.length - 1 - k ∧
          i = BitVec.ofNat 64 k ∧
          (Eq ((srcBs.take k ++ oldDst.drop k).At dst) ⋆ Eq (srcBs.At src) ⋆ R) m')
      (fun _ () m' hm' => by dsimp only [Blocks.get_here]; t_wp_unfold; exact hQ m' hm')
      ?_ (fun B L _ hL => by
        t_wp_unfold
        exact hL (srcBs.length - 1) (0#64, ()) m ⟨0, hpos, by omega, rfl, by simpa using hm⟩)
    rintro B L rem ⟨i, ⟨⟩⟩ m' hB hL ⟨k, hk, _, rfl, hm'⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    have hl := loadu8_At (i := k) hk (by omega)
      (by framecalc using hm' : (Eq (srcBs.At src) ⋆ _) m')
    have hcurL : (srcBs.take k ++ oldDst.drop k).length = srcBs.length := by
      rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega
    obtain ⟨okSt, hm1⟩ := storeu8_At (bs := srcBs.take k ++ oldDst.drop k) (i := k)
      (BitVec.ofNat 8 (srcBs[k]'hk).toNat) (by omega) (by omega)
      (by framecalc using hm' :
        (Eq ((srcBs.take k ++ oldDst.drop k).At dst) ⋆ (Eq (srcBs.At src) ⋆ R)) m')
    have hu8 : UInt8.ofNat (BitVec.ofNat 8 (srcBs[k]'hk).toNat).toNat = srcBs[k]'hk := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (srcBs[k]'hk).toNat_lt, UInt8.ofNat_toNat]
    rw [hu8, take_append_drop_set srcBs oldDst k hk hlenEq.symm] at hm1
    refine ⟨BitVec.ofNat 8 (srcBs[k]'hk).toNat, hl, okSt, ?_⟩
    obtain ⟨hi1, hlt1, heq1⟩ := bv64_cultl_step1 hlenLt hk
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < srcBs.length := hlt1 hmore
      exact hi1 ▸ hL (srcBs.length - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
        ⟨k + 1, hk1, by omega, rfl, by framecalc using hm1⟩
    · rw [heq1 hdone, List.take_of_length_le (Nat.le_refl _),
        List.drop_eq_nil_of_le (by omega), List.append_nil] at hm1
      exact hB () _ (by framecalc using hm1)


/-! ## 4. In-Place `$gcm_gctr_core` WP Proof & Disjunctive `gcmGctrCoreBssl_wp` -/

private theorem bssl_array_i32_singleton_eq_At (a : BitVec 64) (w : BitVec 32) :
    array (t := i32) a [w] = Eq ((Int.toBytes 4 w.toInt).At a) := by
  have hfit : i32.bytes * ([w] : List (BitVec 32)).length ≤ 2 ^ 64 := by
    rw [show i32.bytes = 4 from rfl, List.length_singleton]; decide
  funext m; apply propext
  refine ⟨fun hm => ?_, fun heq => ?_⟩
  · have hm' := (array_eq_bytesOf (t := i32) a [w] hfit hm).symm
    rwa [bytesOf_i32_singleton] at hm'
  · rw [← heq, ← bytesOf_i32_singleton]
    exact array_bytes (t := i32) a [w] hfit

private theorem bssl_uint8_bv8_xor (a b : UInt8) :
    UInt8.ofNat ((BitVec.ofNat 8 a.toNat ^^^ BitVec.ofNat 8 b.toNat).toNat) = a ^^^ b := by
  have hb : ∀ x : UInt8, BitVec.ofNat 8 x.toNat = x.toBitVec := fun x =>
    BitVec.eq_of_toNat_eq (by
      change (BitVec.ofNat 8 x.toNat).toNat = x.toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.toNat_lt])
  rw [hb a, hb b]
  exact UInt8.eq_of_toBitVec_eq (by
    change BitVec.ofNat 8 (a.toBitVec ^^^ b.toBitVec).toNat = a.toBitVec ^^^ b.toBitVec
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])

private theorem bssl_xorBytes_getElem :
    ∀ (xs ys : List UInt8) (k : Nat) (hx : k < xs.length) (hy : k < ys.length),
      (xorBytes xs ys)[k]'(by
        have h : (xorBytes xs ys).length = min xs.length ys.length := by
          clear hx hy
          induction xs generalizing ys with
          | nil => simp [xorBytes]
          | cons x xs ih =>
            cases ys with
            | nil => simp [xorBytes]
            | cons y ys => simp [xorBytes, ih ys, Nat.succ_min_succ]
        omega) = xs[k] ^^^ ys[k]
  | [], _, k, hx, _ => by simp at hx
  | _, [], k, _, hy => by simp at hy
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, k + 1, hx, hy =>
      bssl_xorBytes_getElem xs ys k (by simpa using hx) (by simpa using hy)

private theorem bssl_gcmGctrCore_init_mem
    {j0_ws144 : BitVec 64} {iv12 ws128 : List UInt8} {ctr0 : BitVec 32}
    {F : Mem 64 → Prop} {m : Mem 64} (hivL : iv12.length = 12) (hwsL : ws128.length = 128)
    (hm : (Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆
      Eq (ws128.At (j0_ws144 + 16)) ⋆ F) m) :
    ∃ (iv0_7 : BitVec 64) (iv8_11 old12 : BitVec 32) (oldOut64 : List (BitVec 64)) (m1 : Mem 64),
      loadVal m i64 j0_ws144 = some iv0_7 ∧ loadVal m i32 (j0_ws144 + 8) = some iv8_11 ∧
      loadVal m i32 (j0_ws144 + 12) = some (bswap32 ctr0) ∧
      Int.toBytes 8 iv0_7.toNat = iv12.take 8 ∧ Int.toBytes 4 iv8_11.toInt = iv12.drop 8 ∧
      oldOut64.length = 8 ∧
      (let in64 := j0_ws144 + 16; let out64 := j0_ws144 + 80
       let m2 := storeMem (storeMem m i64 in64 iv0_7) i32 (in64 + 8) iv8_11
       let m3 := storeMem (storeMem m2 i64 (in64 + 16) 0#64) i64 (in64 + 24) 0#64
       let m4 := storeMem (storeMem m3 i64 (in64 + 32) 0#64) i64 (in64 + 40) 0#64
       storeOk m i64 in64 ∧ storeOk (storeMem m i64 in64 iv0_7) i32 (in64 + 8) ∧
       storeOk m2 i64 (in64 + 16) ∧ storeOk (storeMem m2 i64 (in64 + 16) 0#64) i64 (in64 + 24) ∧
       storeOk m3 i64 (in64 + 32) ∧ storeOk (storeMem m3 i64 (in64 + 32) 0#64) i64 (in64 + 40) ∧
       storeOk m4 i64 (in64 + 48) ∧ storeOk (storeMem m4 i64 (in64 + 48) 0#64) i64 (in64 + 56) ∧
       m1 = storeMem (storeMem m4 i64 (in64 + 48) 0#64) i64 (in64 + 56) 0#64 ∧
       (Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ Eq ((iv12.take 8).At in64) ⋆
        Eq ((iv12.drop 8).At (in64 + 8)) ⋆ array (t := i32) (in64 + 12) [old12] ⋆
        Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆
        Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
        Eq (AesBlock.zero.toBytes.At (in64 + 48)) ⋆ word8Array out64 oldOut64 ⋆ F) m1) := by
  have hj0Split := (eq_At_12_u32be_merge j0_ws144 hivL ctr0).symm
  obtain ⟨iv0_7, hiv0_7Bytes, hmJ0⟩ := eq_At_bytes8_elim (List.length_take_of_le (by omega))
    (show (Eq ((iv12.take 8).At j0_ws144) ⋆ (Eq ((iv12.drop 8).At (j0_ws144 + 8)) ⋆
        Eq ((u32ToBEBytes ctr0.toNat).At (j0_ws144 + 12)) ⋆
        Eq (ws128.At (j0_ws144 + 16)) ⋆ F)) m by rw [hj0Split] at hm; framecalc using hm)
  obtain ⟨iv8_11, hiv8_11Bytes, hmJ8⟩ := eq_At_bytes4_elim (by rw [List.length_drop, hivL])
    (show (Eq ((iv12.drop 8).At (j0_ws144 + 8)) ⋆ (word8Array j0_ws144 [iv0_7] ⋆
        Eq ((u32ToBEBytes ctr0.toNat).At (j0_ws144 + 12)) ⋆
        Eq (ws128.At (j0_ws144 + 16)) ⋆ F)) m by framecalc using hmJ0)
  have hctrAt : Eq ((u32ToBEBytes ctr0.toNat).At (j0_ws144 + 12)) =
      array (t := i32) (j0_ws144 + 12) [bswap32 ctr0] := by
    rw [bssl_array_i32_singleton_eq_At, int_toBytes_bswap32_toInt]
  have hmJ12 : (array (t := i32) (j0_ws144 + 12) [bswap32 ctr0] ⋆
      (array (t := i32) (j0_ws144 + 8) [iv8_11] ⋆ word8Array j0_ws144 [iv0_7] ⋆
       Eq (ws128.At (j0_ws144 + 16)) ⋆ F)) m := by rw [← hctrAt]; framecalc using hmJ8
  have lj0 := load_word8Array (i := 0) (by simp) hmJ0
  have lj8 := loadVal_array (t := i32) (i := 0) (by decide) (by simp) hmJ8
  have lj12 := loadVal_array (t := i32) (i := 0) (by decide) (by simp) hmJ12
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at lj0 lj8 lj12
  let in64 := j0_ws144 + 16; let out64 := j0_ws144 + 80
  have hwsSplit := eq_At_split2 in64 (bs := ws128) (k := 64) (by omega) (by omega)
  rw [show in64 + BitVec.ofNat 64 64 = out64 by dsimp [in64, out64]; rw [BitVec.add_assoc]; rfl]
    at hwsSplit
  have hmInReg : (region in64 64 ⋆ (region out64 64 ⋆
      Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F)) m := by
    have hm1 : (Eq ((ws128.take 64).At in64) ⋆ (Eq ((ws128.drop 64).At out64) ⋆
        Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F)) m := by
      rw [hwsSplit] at hm; framecalc using hm
    have hm2 := eq_At_to_region_sep (List.length_take_of_le (by omega)) hm1
    have hm2' : (Eq ((ws128.drop 64).At out64) ⋆ (region in64 64 ⋆
        Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F)) m := by framecalc using hm2
    have hm3 := eq_At_to_region_sep (by rw [List.length_drop, hwsL]) hm2'
    framecalc using hm3
  obtain ⟨old0, old8, old12, old16, old32, hold16L, hold32L, hmInS⟩ :=
    region64_to_in64_split in64 hmInReg
  obtain ⟨oldOut64, holdOut64L, hmS0⟩ := region_to_word8Array_sep out64 8 (by decide)
    (by framecalc using hmInS : (region out64 (8 * 8) ⋆ _) m)
  obtain ⟨okIn0, hmS1⟩ := store_word8Array (i := 0) iv0_7 (by simp)
    (show (word8Array in64 [old0] ⋆ (array (t := i32) (in64 + 8) [old8] ⋆
      array (t := i32) (in64 + 12) [old12] ⋆ word8Array (in64 + 16) old16 ⋆
      word8Array (in64 + 32) old32 ⋆ word8Array out64 oldOut64 ⋆
      Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F)) m by framecalc using hmS0)
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okIn0 hmS1
  have hmS1' : (array (t := i32) (in64 + 8) [old8] ⋆ (word8Array in64 [iv0_7] ⋆
      array (t := i32) (in64 + 12) [old12] ⋆ word8Array (in64 + 16) old16 ⋆
      word8Array (in64 + 32) old32 ⋆ word8Array out64 oldOut64 ⋆
      Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F))
      (storeMem m i64 in64 iv0_7) := by framecalc using hmS1
  obtain ⟨okIn8, hmS2⟩ := store_array (t := i32) (i := 0) iv8_11 (by decide) (by simp) hmS1'
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okIn8 hmS2
  have hmS2' : (word8Array (in64 + 16) old16 ⋆ (word8Array in64 [iv0_7] ⋆
      array (t := i32) (in64 + 8) [iv8_11] ⋆ array (t := i32) (in64 + 12) [old12] ⋆
      word8Array (in64 + 32) old32 ⋆ word8Array out64 oldOut64 ⋆
      Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F))
      (storeMem (storeMem m i64 in64 iv0_7) i32 (in64 + 8) iv8_11) := by framecalc using hmS2
  obtain ⟨okZ0, okZ1, hmZ1⟩ := gcm_store_zero_aes16 (in64 + 16) hold16L hmS2'
  have hmZ1' : (word8Array (in64 + 32) old32 ⋆ (word8Array in64 [iv0_7] ⋆
      array (t := i32) (in64 + 8) [iv8_11] ⋆ array (t := i32) (in64 + 12) [old12] ⋆
      Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆ word8Array out64 oldOut64 ⋆
      Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F))
      (storeMem (storeMem (storeMem (storeMem m i64 in64 iv0_7) i32 (in64 + 8) iv8_11)
        i64 (in64 + 16) 0#64) i64 (in64 + 24) 0#64) := by framecalc using hmZ1
  obtain ⟨okZ2, okZ3, okZ4, okZ5, hmZ5⟩ := gcm_store_zero_aes32 (in64 + 32) hold32L hmZ1'
  have hIn0Eq : word8Array in64 [iv0_7] = Eq ((iv12.take 8).At in64) := by
    rw [word8Array_eq in64 [iv0_7] (by simp), bytesN, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hiv0_7Bytes]
  have hIn8Eq : array (t := i32) (in64 + 8) [iv8_11] = Eq ((iv12.drop 8).At (in64 + 8)) := by
    rw [bssl_array_i32_singleton_eq_At, hiv8_11Bytes]
  rw [hIn0Eq, hIn8Eq] at hmZ5
  simp only [BitVec.add_assoc, show (16 : BitVec 64) + 8 = 24 from rfl,
    show (32 : BitVec 64) + 8 = 40 from rfl,
    show (32 : BitVec 64) + 16 = 48 from rfl,
    show (32 : BitVec 64) + 24 = 56 from rfl] at okZ1 okZ3 okZ4 okZ5 hmZ5
  exact ⟨iv0_7, iv8_11, old12, oldOut64, _, lj0, lj8, lj12, hiv0_7Bytes, hiv8_11Bytes,
    holdOut64L, okIn0, okIn8, okZ0, okZ1, okZ2, okZ3, okZ4, okZ5, rfl, by framecalc using hmZ5⟩

private theorem bssl_gcmGctrCore_finish_mem
    {out j0_ws144 : BitVec 64} {gctrPre xChunk : List UInt8}
    {off : Nat} {c0 c1 : AesBlock} {iv12 : List UInt8} {ctr : BitVec 32} {F : Mem 64 → Prop}
    {m2 : Mem 64} (hpreL : gctrPre.length = off) (_hxL : xChunk.length ≤ 16)
    (hfit : off + xChunk.length ≤ 2 ^ 64)
    (hm2 : (Eq (xChunk.At (out + BitVec.ofNat 64 off)) ⋆ Eq (gctrPre.At out) ⋆
      Eq (c0.toBytes.At (j0_ws144 + 80)) ⋆ Eq (c1.toBytes.At (j0_ws144 + 80 + 16)) ⋆
      Eq ((c1.toBytes ++ c1.toBytes).At (j0_ws144 + 80 + 32)) ⋆
      word8Array (j0_ws144 + 16)
        (blocks4Words (inc32Block iv12 ctr) AesBlock.zero AesBlock.zero AesBlock.zero) ⋆ F) m2) :
    ∃ ws128' : List UInt8, ws128'.length = 128 ∧
      (Eq ((gctrPre ++ xChunk).At out) ⋆ Eq (ws128'.At (j0_ws144 + 16)) ⋆ F) m2 := by
  let in64 := j0_ws144 + 16; let out64 := j0_ws144 + 80
  let in64Bs := (inc32Block iv12 ctr).toBytes ++
    AesBlock.zero.toBytes ++ AesBlock.zero.toBytes ++ AesBlock.zero.toBytes
  let out64Bs := c0.toBytes ++ c1.toBytes ++ (c1.toBytes ++ c1.toBytes)
  have hin64BsL : in64Bs.length = 64 := by simp [in64Bs, AesBlock.toBytes_length]
  have hout64BsL : out64Bs.length = 64 := by simp [out64Bs, AesBlock.toBytes_length]
  have hIn64Re : word8Array in64 (blocks4Words (inc32Block iv12 ctr)
      AesBlock.zero AesBlock.zero AesBlock.zero) = Eq (in64Bs.At in64) := by
    rw [word8Array_eq in64 _ (by simp [blocks4Words_length]), bytesN8_blocks4Words]
  have hOut64Re : (Eq (c0.toBytes.At out64) ⋆ Eq (c1.toBytes.At (out64 + 16)) ⋆
      Eq ((c1.toBytes ++ c1.toBytes).At (out64 + 32))) = Eq (out64Bs.At out64) := by
    rw [← blocks4_word8Array_to_bytes, word8Array_eq out64 _ (by simp [blocks4Words_length]),
      bytesN8_blocks4Words, List.append_assoc]
  rw [hIn64Re] at hm2
  have hmA : ((Eq (gctrPre.At out) ⋆ Eq (xChunk.At (out + BitVec.ofNat 64 off))) ⋆
      ((Eq (c0.toBytes.At out64) ⋆ Eq (c1.toBytes.At (out64 + 16)) ⋆
        Eq ((c1.toBytes ++ c1.toBytes).At (out64 + 32))) ⋆
       Eq (in64Bs.At in64) ⋆ F)) m2 := by framecalc using hm2
  rw [← hpreL, ← eq_append_At out gctrPre xChunk (by omega), hOut64Re] at hmA
  have hmB : ((Eq (in64Bs.At in64) ⋆ Eq (out64Bs.At out64)) ⋆
      Eq ((gctrPre ++ xChunk).At out) ⋆ F) m2 := by framecalc using hmA
  have houtEq : out64 = in64 + BitVec.ofNat 64 in64Bs.length := by
    rw [hin64BsL]; dsimp [in64, out64]; rw [BitVec.add_assoc]; rfl
  rw [houtEq, ← eq_append_At in64 in64Bs out64Bs (by omega)] at hmB
  exact ⟨in64Bs ++ out64Bs, by simp [hin64BsL, hout64BsL], by framecalc using hmB⟩

/-- Exact in-place (`out = inp`) functional WP proof for `$gcm_gctr_core`. -/
public theorem gcmGctrCore_inplace_wp (Γ : Env)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, gcmGctrCoreInplaceSpec args m Q X → Func.wp Γ gcmGctrCoreFn.body args m Q X := by
  rintro ⟨out, inp, len, rk_buf, j0_ws144, mid_rounds, ⟨⟩⟩ m Q X
    ⟨hEqPtr, rk0, rkFin, mid, iv12, inBs, ws128, ctr0, R,
     hge1, hle32, hmidEq, hivL, hinLt, rfl, hwsL, hm, hQ⟩
  subst inp
  let rks := rk0 :: (mid ++ [rkFin])
  dsimp only [Func.wp, gcmGctrCoreFn, gcmGctrCoreBody]; t_wp_unfold
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · have hlen0 : inBs.length = 0 := by
      have h1 : (BitVec.ofNat 64 inBs.length).toNat = 0 := by rw [h0]; rfl
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinLt] using h1
    have hnilI := List.eq_nil_of_length_eq_zero hlen0
    rw [hnilI] at hm hQ; rw [gctrWithRks_nil] at hQ; exact hQ ws128 m hwsL hm
  · have hinPos : 0 < inBs.length := by
      rcases Nat.eq_zero_or_pos inBs.length with h0 | hp
      · exact absurd (by rw [h0]; rfl) hne
      · exact hp
    obtain ⟨iv0_7, iv8_11, old12, oldOut64, m1, lj0, lj8, lj12, hiv0_7Bytes, hiv8_11Bytes,
        holdOut64L, okIn0, okIn8, okZ0, okZ1, okZ2, okZ3, okZ4, okZ5, hm1Eq, hmInit⟩ :=
      bssl_gcmGctrCore_init_mem (m := m) hivL hwsL (F := Eq (inBs.At out) ⋆
        word8Array rk_buf (encodeRks rks) ⋆ R) (by framecalc using hm)
    refine ⟨iv0_7, lj0, iv8_11, lj8, bswap32 ctr0, lj12,
      okIn0, okIn8, okZ0, okZ1, okZ2, okZ3, okZ4, okZ5, ?_⟩
    rw [bswapBits32_eq_bswap32, bswap32_bswap32]; erw [← hm1Eq]
    let in64 := j0_ws144 + 16; let out64 := j0_ws144 + 80
    let nblk := (inBs.length + 15) / 16
    have hnblkPos : 0 < nblk := by omega
    refine wp_loop_break_group
      (fun () m' => ∃ ws128' : List UInt8, ws128'.length = 128 ∧
        (Eq ((gctrWithRks rks iv12 ctr0 inBs).At out) ⋆
         word8Array rk_buf (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆
         Eq (ws128'.At (j0_ws144 + 16)) ⋆ R) m')
      (fun n (op, ip, rem, cctr, ()) m' => ∃ k : Nat, k < nblk ∧ n = nblk - 1 - k ∧
        op = out + BitVec.ofNat 64 (16 * k) ∧ ip = out + BitVec.ofNat 64 (16 * k) ∧
        rem = BitVec.ofNat 64 (inBs.length - 16 * k) ∧ cctr = ctr0 + BitVec.ofNat 32 k ∧
        ∃ (gctrPre : List UInt8) (curIn12 : BitVec 32) (curOut64 : List (BitVec 64)),
          gctrPre.length = 16 * k ∧ curOut64.length = 8 ∧
          gctrPre ++ gctrWithRks rks iv12 (ctr0 + BitVec.ofNat 32 k) (inBs.drop (16 * k)) =
            gctrWithRks rks iv12 ctr0 inBs ∧
          (Eq (gctrPre.At out) ⋆ Eq ((inBs.drop (16 * k)).At (out + BitVec.ofNat 64 (16 * k))) ⋆
           Eq ((iv12.take 8).At in64) ⋆ Eq ((iv12.drop 8).At (in64 + 8)) ⋆
           array (t := i32) (in64 + 12) [curIn12] ⋆
           Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆
           Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
           Eq (AesBlock.zero.toBytes.At (in64 + 48)) ⋆ word8Array out64 curOut64 ⋆
           word8Array rk_buf (encodeRks rks) ⋆
           Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ R) m')
      (fun _ () m' ⟨ws128', hws', hm'⟩ => by
        dsimp only [Blocks.get_here]; t_wp_unfold; exact hQ ws128' m' hws' hm')
      ?_ (fun B L _ hL => by
        t_wp_unfold
        exact hL (nblk - 1) (out, out, BitVec.ofNat 64 inBs.length, ctr0, ()) _
          ⟨0, hnblkPos, by omega, by simp, by simp, by simp, by simp,
           [], old12, oldOut64, rfl, holdOut64L, by simp,
           by simp only [Nat.mul_zero, List.drop_zero, BitVec.add_zero]
              rw [← eq_nil_At out, emp_sep]; framecalc using hmInit⟩)
    rintro B L n ⟨op, ip, rem, cctr, ⟨⟩⟩ m' hB hL
      ⟨k, hk, hn, hop, hip, hrem, hcctr, gctrPre, curIn12, curOut64,
       hpreL, hcurOutL, hgctrEq, hm'⟩
    subst hop hip hrem hcctr; dsimp only [Blocks.get_here]; t_wp_unfold
    let off := 16 * k; let remLen := inBs.length - off
    have hremPos : 0 < remLen := by dsimp [remLen, off, nblk] at *; omega
    have hremLt : remLen < 2 ^ 64 := by omega
    rw [bswapBits32_eq_bswap32]
    obtain ⟨okCtr, hmCtr⟩ := store_array (t := i32) (i := 0)
      (bswap32 (ctr0 + BitVec.ofNat 32 k)) (by decide) (by simp)
      (by framecalc using hm' : (array (t := i32) (in64 + 12) [curIn12] ⋆ _) m')
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okCtr hmCtr
    refine ⟨okCtr, ?_⟩
    have hctrBytes : array (t := i32) (in64 + 12) [bswap32 (ctr0 + BitVec.ofNat 32 k)] =
        Eq ((u32ToBEBytes (ctr0 + BitVec.ofNat 32 k).toNat).At (in64 + 12)) := by
      rw [bssl_array_i32_singleton_eq_At, int_toBytes_bswap32_toInt]
    let F_tail := Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ R
    have hmInEnc : (word8Array out64 curOut64 ⋆ word8Array rk_buf (encodeRks rks) ⋆
        word8Array in64 (blocks4Words (inc32Block iv12 (ctr0 + BitVec.ofNat 32 k))
          AesBlock.zero AesBlock.zero AesBlock.zero) ⋆
        (Eq (gctrPre.At out) ⋆ Eq ((inBs.drop off).At (out + BitVec.ofNat 64 off)) ⋆ F_tail))
        (storeMem m' i32 (in64 + 12) (bswap32 (ctr0 + BitVec.ofNat 32 k))) := by
      rw [← in64_blocks4_eq in64 hivL (ctr0 + BitVec.ofNat 32 k), ← hctrBytes]
      dsimp only [F_tail, off, in64, out64, rks] at *; framecalc using hmCtr
    let c0 := aesEncryptWithRks rks (inc32Block iv12 (ctr0 + BitVec.ofNat 32 k))
    let c1 := aesEncryptWithRks rks AesBlock.zero
    refine wp_call4_void _ (hEnc _ _ _ _
        ⟨rk0, rkFin, mid, inc32Block iv12 (ctr0 + BitVec.ofNat 32 k),
        AesBlock.zero, AesBlock.zero, AesBlock.zero, curOut64, _, hge1, hle32, hmidEq, hcurOutL,
        hmInEnc, fun m1 hm1 =>
          show (Eq (gctrPre.At out) ⋆ Eq ((inBs.drop off).At (out + BitVec.ofNat 64 off)) ⋆
            word8Array out64 (blocks4Words c0 c1 c1 c1) ⋆
            word8Array in64 (blocks4Words (inc32Block iv12 (ctr0 + BitVec.ofNat 32 k))
              AesBlock.zero AesBlock.zero AesBlock.zero) ⋆
            (word8Array rk_buf (encodeRks rks) ⋆ F_tail)) m1 by
            dsimp only [c0, c1, F_tail, off, in64, out64, rks] at *; framecalc using hm1⟩)
      fun m1 hm1 => ?_
    t_wp_unfold
    let chunk := min remLen 16
    have hchunkPos : 0 < chunk := by omega
    have hchunkLeRem : chunk ≤ remLen := Nat.min_le_left _ _
    have hchunkLt : chunk < 2 ^ 64 := by omega
    have hultChunk : (if (BitVec.ofNat 64 (inBs.length - 16 * k)).ult (16 : BitVec 64) = true
        then BitVec.ofNat 64 (inBs.length - 16 * k) else (16 : BitVec 64)) =
        BitVec.ofNat 64 chunk := by
      have h16eq : (16 : BitVec 64) = BitVec.ofNat 64 16 := rfl
      by_cases hlt : remLen < 16
      · have htru : ((BitVec.ofNat 64 (inBs.length - 16 * k)).ult (16 : BitVec 64)) = true := by
          rw [h16eq]; exact (bv64_ofNat_ult_iff hremLt (by decide)).mpr hlt
        simp only [htru, ↓reduceIte,
          show chunk = inBs.length - 16 * k by dsimp [chunk, remLen, off]; omega]
      · have hfls : ((BitVec.ofNat 64 (inBs.length - 16 * k)).ult (16 : BitVec 64)) = false := by
          rw [h16eq]
          exact Bool.eq_false_iff.mpr fun ht => hlt ((bv64_ofNat_ult_iff hremLt (by decide)).mp ht)
        simp only [hfls, Bool.false_eq_true, ↓reduceIte,
          show chunk = 16 by dsimp [chunk, remLen, off]; omega]
        rfl
    erw [hultChunk]
    let remIn := inBs.drop off
    have hremInL : remIn.length = remLen := by dsimp [remIn, remLen, off]; rw [List.length_drop]
    let xChunk := xorBytes (remIn.take 16) c0.toBytes
    have hxChunkL : xChunk.length = chunk := by
      dsimp only [xChunk]
      rw [xorBytes_length_left _ _ (by rw [AesBlock.toBytes_length]; exact List.length_take_le _ _),
        List.length_take, hremInL, Nat.min_comm]
    have hmOutSplit := eq_At_split2 (out + BitVec.ofNat 64 off) (bs := remIn)
      (k := chunk) (by omega) (by omega)
    let F_in := Eq ((remIn.drop chunk).At (out + BitVec.ofNat 64 off + BitVec.ofNat 64 chunk)) ⋆
      Eq (gctrPre.At out) ⋆
      (Eq (c0.toBytes.At out64) ⋆ Eq (c1.toBytes.At (out64 + 16)) ⋆
        Eq ((c1.toBytes ++ c1.toBytes).At (out64 + 32))) ⋆
      word8Array in64 (blocks4Words (inc32Block iv12 (ctr0 + BitVec.ofNat 32 k))
        AesBlock.zero AesBlock.zero AesBlock.zero) ⋆
      word8Array rk_buf (encodeRks rks) ⋆ F_tail
    have hm1Out : (Eq ((remIn.take chunk).At (out + BitVec.ofNat 64 off)) ⋆ F_in) m1 := by
      rw [hmOutSplit, blocks4_word8Array_to_bytes] at hm1
      dsimp only [F_in, F_tail, remIn] at *; framecalc using hm1
    refine wp_loop_break_group
      (fun () m2 => (Eq (xChunk.At (out + BitVec.ofNat 64 off)) ⋆ F_in) m2)
      (fun ni (i, ()) m2 => ∃ j : Nat, j < chunk ∧ ni = chunk - 1 - j ∧ i = BitVec.ofNat 64 j ∧
        (Eq ((xChunk.take j ++ (remIn.take chunk).drop j).At
          (out + BitVec.ofNat 64 off)) ⋆ F_in) m2)
      (fun _ () m2 hm2 => ?_) (fun B2 L2 ni ⟨i, ⟨⟩⟩ m2 hB2 hL2 ⟨j, hj, hni, hi, hm2⟩ => ?_)
      (fun B2 L2 _ hL2 => by
        t_wp_unfold
        exact hL2 (chunk - 1) (0#64, ()) m1 ⟨0, hchunkPos, by omega, rfl, by simpa using hm1Out⟩)
    · dsimp only [Blocks.get_here]; t_wp_unfold; let gctrNext := gctrPre ++ xChunk
      have hgctrNextL : gctrNext.length = off + chunk := by
        dsimp only [gctrNext]; rw [List.length_append, hpreL, hxChunkL]
      have hrem1Eq : BitVec.ofNat 64 remLen - BitVec.ofNat 64 chunk =
          BitVec.ofNat 64 (remLen - chunk) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hremLt, Nat.mod_eq_of_lt hchunkLt]; exact hchunkLeRem),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hremLt, Nat.mod_eq_of_lt hchunkLt, Nat.mod_eq_of_lt (by omega)]
      rw [hrem1Eq]
      have hremInNe : remIn ≠ [] := fun hnil => by
        rw [hnil, List.length_nil] at hremInL; omega
      have hstepGctr := gctrWithRks_step1 rks iv12 remIn (ctr0 + BitVec.ofNat 32 k) hremInNe
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hgt16 : 16 < remLen := by
          rcases Nat.lt_or_ge 16 remLen with h16 | hle16
          · exact h16
          · exact False.elim (hmore (by simp [show remLen - chunk = 0 by omega]))
        have hchunk16 : chunk = 16 := Nat.min_eq_right (by omega)
        have hoffNext : 16 * (k + 1) = 16 * k + chunk := by dsimp [remLen, off] at *; omega
        have hdropEq : remIn.drop chunk = inBs.drop (16 * (k + 1)) := by
          dsimp [remIn, off]; rw [List.drop_drop, ← hoffNext]
        have hc1 : ctr0 + BitVec.ofNat 32 k + (1 : BitVec 32) = ctr0 + BitVec.ofNat 32 (k + 1) := by
          rw [BitVec.add_assoc, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
            ← BitVec.ofNat_add]
        have hgctrNextEq : gctrNext ++
            gctrWithRks rks iv12 (ctr0 + BitVec.ofNat 32 (k + 1)) (inBs.drop (16 * (k + 1))) =
            gctrWithRks rks iv12 ctr0 inBs := by
          dsimp only [gctrNext]; rw [List.append_assoc, ← hdropEq, hchunk16, ← hc1]
          change gctrPre ++ (xChunk ++ gctrWithRks rks iv12 ((ctr0 + BitVec.ofNat 32 k) + 1#32)
            (remIn.drop 16)) = _
          rw [← hstepGctr]; exact hgctrEq
        have hmNext : (Eq (gctrNext.At out) ⋆
            Eq ((inBs.drop (16 * (k + 1))).At (out + BitVec.ofNat 64 (16 * (k + 1)))) ⋆
            Eq ((iv12.take 8).At in64) ⋆ Eq ((iv12.drop 8).At (in64 + 8)) ⋆
            array (t := i32) (in64 + 12) [bswap32 (ctr0 + BitVec.ofNat 32 k)] ⋆
            Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆
            Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
            Eq (AesBlock.zero.toBytes.At (in64 + 48)) ⋆
            word8Array out64 (blocks4Words c0 c1 c1 c1) ⋆
            word8Array rk_buf (encodeRks rks) ⋆
            Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ R) m2 := by
          have hm2' := hm2; dsimp only [F_in, F_tail] at hm2'
          rw [← blocks4_word8Array_to_bytes,
            ← in64_blocks4_eq in64 hivL (ctr0 + BitVec.ofNat 32 k), ← hctrBytes, hdropEq] at hm2'
          have hm2'' : ((Eq (gctrPre.At out) ⋆
              Eq (xChunk.At (out + BitVec.ofNat 64 off))) ⋆
              (Eq ((inBs.drop (16 * (k + 1))).At
                (out + BitVec.ofNat 64 off + BitVec.ofNat 64 chunk)) ⋆
               Eq ((iv12.take 8).At in64) ⋆ Eq ((iv12.drop 8).At (in64 + 8)) ⋆
               array (t := i32) (in64 + 12) [bswap32 (ctr0 + BitVec.ofNat 32 k)] ⋆
               Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆
               Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
               Eq (AesBlock.zero.toBytes.At (in64 + 48)) ⋆
               word8Array out64 (blocks4Words c0 c1 c1 c1) ⋆
               word8Array rk_buf (encodeRks rks) ⋆
               Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ R)) m2 := by
            framecalc using hm2'
          dsimp only [off] at hm2''
          rw [← hpreL, ← eq_append_At out gctrPre xChunk (by omega), hpreL, BitVec.add_assoc,
            bv64_add_ofNat_nat, show 16 * k + chunk = 16 * (k + 1) by
              dsimp [remLen, off] at *; omega] at hm2''
          framecalc using hm2''
        rw [BitVec.add_assoc, bv64_add_ofNat_nat, ← hoffNext, hc1,
          show remLen - chunk = inBs.length - 16 * (k + 1) by dsimp [remLen, off]; omega]
        have hk1 : k + 1 < nblk := by dsimp [nblk] at *; omega
        exact hL (nblk - 1 - (k + 1))
          (out + BitVec.ofNat 64 (16 * (k + 1)), out + BitVec.ofNat 64 (16 * (k + 1)),
           BitVec.ofNat 64 (inBs.length - 16 * (k + 1)), ctr0 + BitVec.ofNat 32 (k + 1), ()) m2
          (by omega) ⟨k + 1, hk1, by omega, rfl, rfl, rfl, rfl,
           gctrNext, bswap32 (ctr0 + BitVec.ofNat 32 k),
           blocks4Words c0 c1 c1 c1, by rw [hgctrNextL, show off + chunk = 16 * (k + 1) by
             dsimp [off]; omega],
           blocks4Words_length _ _ _ _, hgctrNextEq, hmNext⟩
      · have hrem0 : remLen - chunk = 0 := by
          have h0' : (BitVec.ofNat 64 (remLen - chunk)).toNat = 0 := by rw [hdone]; rfl
          simpa [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : remLen - chunk < 2 ^ 64)] using h0'
        have hremDropNil : remIn.drop chunk = [] :=
          List.drop_eq_nil_of_le (by rw [hremInL]; omega)
        rw [List.drop_eq_nil_of_le (by omega), gctrWithRks_nil, List.append_nil] at hstepGctr
        rw [hstepGctr] at hgctrEq
        obtain ⟨ws128', hwsL', hmEnd⟩ := bssl_gcmGctrCore_finish_mem hpreL (by omega) (by omega)
          (by have h2 := hm2; dsimp only [F_in] at h2; rw [hremDropNil, ← eq_nil_At _] at h2
              framecalc using h2 :
                (Eq (xChunk.At (out + BitVec.ofNat 64 off)) ⋆ Eq (gctrPre.At out) ⋆
                 Eq (c0.toBytes.At (j0_ws144 + 80)) ⋆ Eq (c1.toBytes.At (j0_ws144 + 80 + 16)) ⋆
                 Eq ((c1.toBytes ++ c1.toBytes).At (j0_ws144 + 80 + 32)) ⋆
                 word8Array (j0_ws144 + 16)
                   (blocks4Words (inc32Block iv12 (ctr0 + BitVec.ofNat 32 k))
                     AesBlock.zero AesBlock.zero AesBlock.zero) ⋆
                 (word8Array rk_buf (encodeRks rks) ⋆ F_tail)) m2)
        rw [hgctrEq] at hmEnd
        exact hB () m2 ⟨ws128', hwsL', by dsimp only [F_tail, rks] at hmEnd; framecalc using hmEnd⟩
    · subst hi; dsimp only [Blocks.get_here]; t_wp_unfold
      have htkC : (remIn.take chunk).length = chunk := List.length_take_of_le (by omega)
      have hcurL : (xChunk.take j ++ (remIn.take chunk).drop j).length = chunk := by
        rw [List.length_append, List.length_take_of_le (by omega), List.length_drop, htkC]; omega
      have hcurJ : (xChunk.take j ++ (remIn.take chunk).drop j)[j]'(by omega) =
          (remIn.take 16)[j]'(by rw [List.length_take, hremInL]; omega) := by
        have htkJ : (xChunk.take j).length = j := List.length_take_of_le (by omega)
        have hleJ : (xChunk.take j).length ≤ j := by omega
        rw [List.getElem_append_right hleJ]
        simp only [htkJ, Nat.sub_self, List.getElem_drop, Nat.add_zero, List.getElem_take]
      have hlIn := loadu8_At (i := j) (by omega) (by omega) hm2
      rw [hcurJ] at hlIn
      have hlKey := loadu8_At (i := j) (by rw [AesBlock.toBytes_length]; omega)
        (by rw [AesBlock.toBytes_length]; decide)
        (show (Eq (c0.toBytes.At out64) ⋆ _) m2 by dsimp only [F_in] at hm2; framecalc using hm2)
      obtain ⟨okSt, hm2'⟩ := storeu8_At (i := j)
        (BitVec.ofNat 8 ((remIn.take 16)[j]'(by rw [List.length_take, hremInL]; omega)).toNat ^^^
          BitVec.ofNat 8 (c0.toBytes[j]'(by rw [AesBlock.toBytes_length]; omega)).toNat)
        (by omega) (by omega) hm2
      refine ⟨BitVec.ofNat 8 ((remIn.take 16)[j]'(by rw [List.length_take, hremInL]; omega)).toNat,
        hlIn,
        BitVec.ofNat 8 (c0.toBytes[j]'(by rw [AesBlock.toBytes_length]; omega)).toNat,
        hlKey, okSt, ?_⟩
      have hxElem : UInt8.ofNat
          ((BitVec.ofNat 8 ((remIn.take 16)[j]'(by rw [List.length_take, hremInL]; omega)).toNat ^^^
            BitVec.ofNat 8 (c0.toBytes[j]'(by rw [AesBlock.toBytes_length]; omega)).toNat).toNat) =
          xChunk[j]'(by omega) := by
        rw [bssl_uint8_bv8_xor]
        exact (bssl_xorBytes_getElem (remIn.take 16) c0.toBytes j
          (by rw [List.length_take, hremInL]; omega) (by rw [AesBlock.toBytes_length]; omega)).symm
      rw [hxElem, take_append_drop_set xChunk (remIn.take chunk) j (by omega)
        (by rw [hxChunkL, htkC])] at hm2'
      obtain ⟨hi1, hlt1, heq1⟩ := bv64_cultl_step1 hchunkLt hj
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hj1 : j + 1 < chunk := hlt1 hmore
        exact hi1 ▸ hL2 (chunk - 1 - (j + 1)) (BitVec.ofNat 64 (j + 1), ()) _ (by omega)
          ⟨j + 1, hj1, by omega, rfl, hm2'⟩
      · rw [heq1 hdone, List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
          List.append_nil] at hm2'; exact hB2 () _ hm2'

/-- Disjunctive WP proof for `$gcm_gctr_core`: supports both disjoint and exact in-place. -/
public theorem gcmGctrCoreBssl_wp (Γ : Env)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, gcmGctrCoreBsslSpec args m Q X → Func.wp Γ gcmGctrCoreFn.body args m Q X :=
  Spec.impl_or (gcmGctrCoreFn_wp Γ hEnc) (gcmGctrCore_inplace_wp Γ hEnc)


/-! ## 5. BoringSSL-Fidelity Seal WP Proofs (`aes{128,256}_gcm_bssl_seal`) -/

public theorem bssl_wp_call2_void {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a0 a1 : Arg Val i64} {k : Unit → Expr Val Cont rs}
    (P : Mem 64 → Prop)
    (hp : Γ f [i64, i64] [] (a0.val, a1.val, ()) m (fun () m' => P m') (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call f (as := [i64, i64]) (bs := []) (a0, a1, ()) k) m :=
  ⟨fun () m' => P m', fun _ _ _ _ => False, hp, fun () m' h => hk m' h,
    fun _ _ _ _ hf => False.elim hf⟩

public theorem bssl_wp_call3_void {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a0 a1 a2 : Arg Val i64} {k : Unit → Expr Val Cont rs}
    (P : Mem 64 → Prop)
    (hp : Γ f [i64, i64, i64] [] (a0.val, a1.val, a2.val, ()) m
      (fun () m' => P m') (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call f (as := [i64, i64, i64]) (bs := []) (a0, a1, a2, ()) k) m :=
  ⟨fun () m' => P m', fun _ _ _ _ => False, hp, fun () m' h => hk m' h,
    fun _ _ _ _ hf => False.elim hf⟩

public theorem bssl_wp_call3_ret1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a0 a1 a2 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (P : Post [i64])
    (hp : Γ f [i64, i64, i64] [i64] (a0.val, a1.val, a2.val, ()) m P (fun _ _ _ _ => False))
    (hk : ∀ v m', P (v, ()) m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call f (as := [i64, i64, i64]) (bs := [i64]) (a0, a1, a2, ()) k) m :=
  ⟨P, fun _ _ _ _ => False, hp, fun ⟨v, ⟨⟩⟩ m' h => hk v m' h, fun _ _ _ _ hf => False.elim hf⟩

public theorem bssl_wp_call4_ret1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a0 a1 a2 a3 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (P : Post [i64])
    (hp : Γ f [i64, i64, i64, i64] [i64] (a0.val, a1.val, a2.val, a3.val, ()) m P
      (fun _ _ _ _ => False))
    (hk : ∀ v m', P (v, ()) m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call f (as := [i64, i64, i64, i64]) (bs := [i64]) (a0, a1, a2, a3, ()) k) m :=
  ⟨P, fun _ _ _ _ => False, hp, fun ⟨v, ⟨⟩⟩ m' h => hk v m' h, fun _ _ _ _ hf => False.elim hf⟩

public theorem bssl_wp_call6_ret1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a0 a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (P : Post [i64])
    (hp : Γ f [i64, i64, i64, i64, i64, i64] [i64]
      (a0.val, a1.val, a2.val, a3.val, a4.val, a5.val, ()) m P (fun _ _ _ _ => False))
    (hk : ∀ v m', P (v, ()) m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call f (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (a0, a1, a2, a3, a4, a5, ()) k) m :=
  ⟨P, fun _ _ _ _ => False, hp, fun ⟨v, ⟨⟩⟩ m' h => hk v m' h, fun _ _ _ _ hf => False.elim hf⟩

private theorem bssl_iv12_be32_words_eq (p : BitVec 64) {iv12 : List UInt8}
    (hivL : iv12.length = 12) {iv0_7 : BitVec 64} {iv8_11 : BitVec 32}
    (h0 : Int.toBytes 8 iv0_7.toNat = iv12.take 8) (h8 : Int.toBytes 4 iv8_11.toInt = iv12.drop 8)
    (be32 : BitVec 32) (c : BitVec 32) (hbe : bytesOf (t := i32) [be32] = u32ToBEBytes c.toNat) :
    (word8Array p [iv0_7] ⋆ array (t := i32) (p + 8) [iv8_11] ⋆ array (t := i32) (p + 12) [be32]) =
      Eq ((iv12 ++ u32ToBEBytes c.toNat).At p) := by
  rw [word8Array_eq p [iv0_7] (by simp), bytesN, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, h0, bssl_array_i32_singleton_eq_At (p + 8) iv8_11, h8,
    bssl_array_i32_singleton_eq_At (p + 12) be32, ← bytesOf_i32_singleton, hbe,
    eq_At_12_u32be_merge p hivL c]

public theorem bssl_gcmInitWsK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    {iv12_ptr rk_buf j0_ws tag_ws : BitVec 64} {rk0 rkFin : AesBlock} {mid : List AesBlock}
    {iv12 j0Bs tagWsBs : List UInt8} {R : Mem 64 → Prop}
    (hge1 : 1 ≤ mid.length) (hle32 : mid.length ≤ 32)
    (hivL : iv12.length = 12) (hj0L : j0Bs.length = 144) (htagL : tagWsBs.length = 80)
    (hm : (Eq (iv12.At iv12_ptr) ⋆ word8Array rk_buf (encodeRks (rk0 :: (mid ++ [rkFin]))) ⋆
      Eq (j0Bs.At j0_ws) ⋆ Eq (tagWsBs.At tag_ws) ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ (ws128 scr48 : List UInt8) m',
      ws128.length = 128 → scr48.length = 48 →
      let rks := rk0 :: (mid ++ [rkFin])
      let h := GhashBlock.ofBytes (aesEncryptWithRks rks AesBlock.zero).toBytes
      let s0Bs := (aesEncryptWithRks rks (inc32Block iv12 1#32)).toBytes
      (Eq (iv12.At iv12_ptr) ⋆ word8Array rk_buf (encodeRks rks) ⋆
        Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128.At (j0_ws + 16)) ⋆
        Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
        Eq (scr48.At (tag_ws + 32)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (gcmInitWsK iv12_ptr rk_buf j0_ws tag_ws (BitVec.ofNat 64 mid.length) k) m := by
  let rks := rk0 :: (mid ++ [rkFin]); let in64 := j0_ws + 16; let out64 := j0_ws + 80
  let R0 := Eq (iv12.At iv12_ptr) ⋆ word8Array rk_buf (encodeRks rks) ⋆ R
  obtain ⟨iv0_7, iv8_11, hiv0_7Bytes, hiv8_11Bytes, li0, li8⟩ := gcm_iv_load_elim hivL
    (by framecalc using hm : (Eq (iv12.At iv12_ptr) ⋆
      (word8Array rk_buf (encodeRks rks) ⋆ Eq (j0Bs.At j0_ws) ⋆ Eq (tagWsBs.At tag_ws) ⋆ R)) m)
  dsimp only [gcmInitWsK]; t_wp_unfold; refine ⟨iv0_7, li0, iv8_11, li8, ?_⟩
  have htagSplit := eq_At_split2 tag_ws (bs := tagWsBs) (k := 32) (by omega) (by omega)
  have hreg1 := eq_At_to_region_sep (List.length_take_of_le (by omega : 32 ≤ tagWsBs.length))
    (show (Eq ((tagWsBs.take 32).At tag_ws) ⋆ (Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆
        Eq (j0Bs.At j0_ws) ⋆ R0)) m by rw [htagSplit] at hm; dsimp only [R0]; framecalc using hm)
  have hreg2 := eq_At_to_region_sep hj0L (show (Eq (j0Bs.At j0_ws) ⋆ (region tag_ws 32 ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ R0)) m by framecalc using hreg1)
  have hj0Regs : region j0_ws 144 = (region j0_ws 16 ⋆ region in64 16 ⋆ region (in64 + 16) 16 ⋆
       region (in64 + 32) 32 ⋆ region out64 64) := by
    have s1 := region_split (a := j0_ws) (n1 := 16) (n2 := 128) (by decide)
    have s2 := region_split (a := in64) (n1 := 16) (n2 := 112) (by decide)
    have s3 := region_split (a := in64 + 16) (n1 := 16) (n2 := 96) (by decide)
    have s4 := region_split (a := in64 + 32) (n1 := 32) (n2 := 64) (by decide)
    rw [show (16 + 128 : Nat) = 144 from rfl, show BitVec.ofNat 64 16 = 16 from rfl] at s1
    rw [show (16 + 112 : Nat) = 128 from rfl, show BitVec.ofNat 64 16 = 16 from rfl] at s2
    rw [show (16 + 96 : Nat) = 112 from rfl, BitVec.add_assoc in64 16 16#64,
      show (16 : BitVec 64) + BitVec.ofNat 64 16 = 32 from rfl] at s3
    rw [show (32 + 64 : Nat) = 96 from rfl, BitVec.add_assoc in64 32 32#64,
      show (32 : BitVec 64) + BitVec.ofNat 64 32 = 64 from rfl,
      show in64 + 64 = out64 by dsimp [in64, out64]; rw [BitVec.add_assoc]; rfl] at s4
    rw [s1, show j0_ws + 16 = in64 from rfl, s2, s3, s4, ← sep_assoc, ← sep_assoc, ← sep_assoc]
  rw [hj0Regs] at hreg2
  let R_tag := Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ R0
  obtain ⟨j0w0, j0w8, j0w12, hmJ0⟩ := region16_to_split j0_ws
    (by dsimp only [R_tag, R0] at *; framecalc using hreg2 : (region j0_ws 16 ⋆ (region in64 16 ⋆
      region (in64 + 16) 16 ⋆ region (in64 + 32) 32 ⋆ region out64 64 ⋆ region tag_ws 32 ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆
      word8Array rk_buf (encodeRks rks) ⋆ R)) m)
  let J0A := word8Array j0_ws [j0w0] ⋆ array (t := i32) (j0_ws + 8) [j0w8] ⋆
    array (t := i32) (j0_ws + 12) [j0w12]
  obtain ⟨in0W, hin0L, hmIn0⟩ := region_to_word8Array_sep in64 2 (by decide)
    (by dsimp only [J0A, R_tag, R0] at *; framecalc using hmJ0 : (region in64 (8 * 2) ⋆
      ((word8Array j0_ws [j0w0] ⋆ array (t := i32) (j0_ws + 8) [j0w8] ⋆
        array (t := i32) (j0_ws + 12) [j0w12]) ⋆ region (in64 + 16) 16 ⋆
      region (in64 + 32) 32 ⋆ region out64 64 ⋆ region tag_ws 32 ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆
      word8Array rk_buf (encodeRks rks) ⋆ R)) m)
  obtain ⟨in16w0, in16w8, in16w12, hmIn16⟩ := region16_to_split (in64 + 16)
    (by dsimp only [J0A, R_tag, R0] at *; framecalc using hmIn0 : (region (in64 + 16) 16 ⋆
      ((word8Array j0_ws [j0w0] ⋆ array (t := i32) (j0_ws + 8) [j0w8] ⋆
        array (t := i32) (j0_ws + 12) [j0w12]) ⋆ word8Array in64 in0W ⋆
      region (in64 + 32) 32 ⋆ region out64 64 ⋆ region tag_ws 32 ⋆ R_tag)) m)
  let In16A := word8Array (in64 + 16) [in16w0] ⋆
    array (t := i32) (in64 + 16 + 8) [in16w8] ⋆ array (t := i32) (in64 + 16 + 12) [in16w12]
  obtain ⟨in32W, hin32L, hmIn32⟩ := region_to_word8Array_sep (in64 + 32) 4 (by decide)
    (by dsimp only [J0A, In16A] at *; framecalc using hmIn16 : (region (in64 + 32) (8 * 4) ⋆
      (J0A ⋆ word8Array in64 in0W ⋆
      (word8Array (in64 + 16) [in16w0] ⋆ array (t := i32) (in64 + 16 + 8) [in16w8] ⋆
        array (t := i32) (in64 + 16 + 12) [in16w12]) ⋆
      region out64 64 ⋆ region tag_ws 32 ⋆ R_tag)) m)
  obtain ⟨out64W, hout64L, hmOut64⟩ := region_to_word8Array_sep out64 8 (by decide)
    (by dsimp only [In16A] at *; framecalc using hmIn32 : (region out64 (8 * 8) ⋆
      (J0A ⋆ word8Array in64 in0W ⋆ In16A ⋆ word8Array (in64 + 32) in32W ⋆
       region tag_ws 32 ⋆ R_tag)) m)
  obtain ⟨tagW, htagWL, hmTag⟩ := region_to_word8Array_sep tag_ws 4 (by decide)
    (by framecalc using hmOut64 : (region tag_ws (8 * 4) ⋆ (J0A ⋆ word8Array in64 in0W ⋆
      In16A ⋆ word8Array (in64 + 32) in32W ⋆ word8Array out64 out64W ⋆ R_tag)) m)
  rcases tagW with _ | ⟨tw0, _ | ⟨tw1, _ | ⟨tw2, _ | ⟨tw3, _ | _⟩⟩⟩⟩ <;> simp at htagWL
  let T_fix := J0A ⋆ word8Array out64 out64W ⋆ word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆ R_tag
  obtain ⟨ok0, ok1, hmS1⟩ := gcm_store_zero_aes16 in64 hin0L
    (by dsimp only [T_fix] at *; framecalc using hmTag : (word8Array in64 in0W ⋆
      (In16A ⋆ word8Array (in64 + 32) in32W ⋆
      (J0A ⋆ word8Array out64 out64W ⋆ word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆ R_tag))) m)
  let mS1 := storeMem (storeMem m i64 in64 0#64) i64 (in64 + 8) 0#64
  have hmS1' : (word8Array (in64 + 16) [in16w0] ⋆
      (array (t := i32) (in64 + 16 + 8) [in16w8] ⋆ array (t := i32) (in64 + 16 + 12) [in16w12] ⋆
       Eq (AesBlock.zero.toBytes.At in64) ⋆ word8Array (in64 + 32) in32W ⋆ T_fix)) mS1 := by
    dsimp only [mS1, In16A, T_fix] at *; framecalc using hmS1
  obtain ⟨ok2, hmS2⟩ := store_word8Array (i := 0) iv0_7 (by simp) hmS1'
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok2 hmS2
  let mS2 := storeMem mS1 i64 (in64 + 16) iv0_7
  have hmS2' : (array (t := i32) (in64 + 24) [in16w8] ⋆
      (word8Array (in64 + 16) [iv0_7] ⋆ array (t := i32) (in64 + 16 + 12) [in16w12] ⋆
       Eq (AesBlock.zero.toBytes.At in64) ⋆ word8Array (in64 + 32) in32W ⋆ T_fix)) mS2 := by
    rw [BitVec.add_assoc in64 16 8, show (16 : BitVec 64) + 8 = 24 from rfl] at hmS2
    dsimp only [mS2]; framecalc using hmS2
  obtain ⟨ok3, hmS3⟩ := store_array (t := i32) (i := 0) iv8_11 (by decide) (by simp) hmS2'
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok3 hmS3
  let mS3 := storeMem mS2 i32 (in64 + 24) iv8_11
  have hmS3' : (array (t := i32) (in64 + 28) [in16w12] ⋆
      (word8Array (in64 + 16) [iv0_7] ⋆ array (t := i32) (in64 + 24) [iv8_11] ⋆
       Eq (AesBlock.zero.toBytes.At in64) ⋆ word8Array (in64 + 32) in32W ⋆ T_fix)) mS3 := by
    rw [BitVec.add_assoc in64 16 12, show (16 : BitVec 64) + 12 = 28 from rfl] at hmS3
    dsimp only [mS3]; framecalc using hmS3
  obtain ⟨ok4, hmS4⟩ := store_array (t := i32) (i := 0) 0x01000000#32 (by decide) (by simp) hmS3'
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok4 hmS4
  let mS4 := storeMem mS3 i32 (in64 + 28) 0x01000000#32
  have hmS4' : (word8Array (in64 + 32) in32W ⋆
      (Eq (AesBlock.zero.toBytes.At in64) ⋆ word8Array (in64 + 16) [iv0_7] ⋆
       array (t := i32) (in64 + 24) [iv8_11] ⋆ array (t := i32) (in64 + 28) [0x01000000#32] ⋆
       T_fix)) mS4 := by dsimp only [mS4]; framecalc using hmS4
  obtain ⟨ok5, ok6, ok7, ok8, hmS8⟩ := gcm_store_zero_aes32 (in64 + 32) hin32L hmS4'
  refine ⟨ok0, by simpa [in64, BitVec.add_assoc] using ok1, ok2,
    by simpa [mS2, mS1, in64, BitVec.add_assoc] using ok3,
    by simpa [mS3, mS2, mS1, in64, BitVec.add_assoc] using ok4, ok5,
    by simpa [mS4, mS3, mS2, mS1, in64, BitVec.add_assoc] using ok6,
    by simpa [mS4, mS3, mS2, mS1, in64, BitVec.add_assoc] using ok7,
    by simpa [mS4, mS3, mS2, mS1, in64, BitVec.add_assoc] using ok8, ?_⟩
  have hb1 := bssl_iv12_be32_words_eq (in64 + 16) hivL hiv0_7Bytes hiv8_11Bytes 0x01000000#32 1#32
    (by rw [bytesOf_i32_singleton]; decide)
  rw [← inc32Block_toBytes hivL 1#32] at hb1
  have hinEq : (Eq (AesBlock.zero.toBytes.At in64) ⋆
      Eq ((inc32Block iv12 1#32).toBytes.At (in64 + 16)) ⋆
      Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆ Eq (AesBlock.zero.toBytes.At (in64 + 48))) =
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) := by
    rw [blocks4_word8Array_to_bytes, eq_append_At (in64 + 32) AesBlock.zero.toBytes _
      (by simp [AesBlock.toBytes_length]), AesBlock.toBytes_length, BitVec.add_assoc in64 32 16#64,
      show (32 : BitVec 64) + BitVec.ofNat 64 16 = 48 by decide, sep_assoc]
  let mS8 := storeMem (storeMem (storeMem (storeMem mS4 i64 (in64 + 32) 0#64) i64
    (in64 + 32 + 8) 0#64) i64 (in64 + 32 + 16) 0#64) i64 (in64 + 32 + 24) 0#64
  have hmCall : (word8Array out64 out64W ⋆ word8Array rk_buf (encodeRks rks) ⋆
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆
      (J0A ⋆ word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆
       Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) mS8 := by
    have hmS8' : ((Eq (AesBlock.zero.toBytes.At in64) ⋆
          (word8Array (in64 + 16) [iv0_7] ⋆ array (t := i32) (in64 + 16 + 8) [iv8_11] ⋆
           array (t := i32) (in64 + 16 + 12) [0x01000000#32]) ⋆
          Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
          Eq (AesBlock.zero.toBytes.At (in64 + 48))) ⋆
        (word8Array out64 out64W ⋆ word8Array rk_buf (encodeRks rks) ⋆
         J0A ⋆ word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆
         Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) mS8 := by
      rw [show (in64 + 32) + 16 = in64 + 48 by rw [BitVec.add_assoc]; rfl] at hmS8
      rw [BitVec.add_assoc in64 16 8, BitVec.add_assoc in64 16 12,
        show (16 : BitVec 64) + 8 = 24 from rfl, show (16 : BitVec 64) + 12 = 28 from rfl]
      dsimp only [mS8, T_fix, R_tag, R0] at *; framecalc using hmS8
    rw [hb1, hinEq] at hmS8'; framecalc using hmS8'
  dsimp only [mS8, mS4, mS3, mS2, mS1, in64, out64, rks] at hmCall
  rw [show (j0_ws + 16 + 32) + 8 = j0_ws + 16 + 40 by rw [BitVec.add_assoc]; rfl,
    show (j0_ws + 16 + 32) + 16 = j0_ws + 16 + 48 by rw [BitVec.add_assoc]; rfl,
    show (j0_ws + 16 + 32) + 24 = j0_ws + 16 + 56 by rw [BitVec.add_assoc]; rfl] at hmCall
  refine wp_call4_void (fun m1 => (word8Array out64 (blocks4Words
        (aesEncryptWithRks rks AesBlock.zero) (aesEncryptWithRks rks (inc32Block iv12 1#32))
        (aesEncryptWithRks rks AesBlock.zero) (aesEncryptWithRks rks AesBlock.zero)) ⋆
      word8Array rk_buf (encodeRks rks) ⋆
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆
      (J0A ⋆ word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆
       Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) m1)
    (hEnc _ _ _ _ ⟨rk0, rkFin, mid, AesBlock.zero, inc32Block iv12 1#32,
      AesBlock.zero, AesBlock.zero, out64W, _, hge1, hle32, rfl, hout64L, hmCall,
      fun m1 hm1 => hm1⟩) fun m1 hm1 => ?_
  t_wp_unfold
  let c0 := aesEncryptWithRks rks AesBlock.zero
  let c1 := aesEncryptWithRks rks (inc32Block iv12 1#32)
  simp only [sep_assoc] at hm1
  have hl0 := load_word8Array (i := 0) (by simp [blocks4Words_length]) hm1
  have hl1 := load_word8Array (i := 1) (by simp [blocks4Words_length]) hm1
  have hl2 := load_word8Array (i := 2) (by simp [blocks4Words_length]) hm1
  have hl3 := load_word8Array (i := 3) (by simp [blocks4Words_length]) hm1
  simp only [blocks4Words, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at hl0 hl1 hl2 hl3
  have hmTag1 : (word8Array tag_ws [tw0, tw1, tw2, tw3] ⋆
      (word8Array out64 (blocks4Words c0 c1 c0 c0) ⋆ word8Array rk_buf (encodeRks rks) ⋆
       word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
         AesBlock.zero AesBlock.zero) ⋆
       J0A ⋆ Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) m1 := by
    framecalc using hm1
  obtain ⟨okT0, hmT0⟩ := store_word8Array (i := 0) c0.toWords64LE.1 (by simp) hmTag1
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okT0 hmT0
  obtain ⟨okT1, hmT1⟩ := store_word8Array (i := 1) c0.toWords64LE.2 (by simp) hmT0
  obtain ⟨okT2, hmT2⟩ := store_word8Array (i := 2) c1.toWords64LE.1 (by simp) hmT1
  obtain ⟨okT3, hmT3⟩ := store_word8Array (i := 3) c1.toWords64LE.2 (by simp) hmT2
  simp only [List.set_cons_succ, List.set_cons_zero] at okT1 okT2 okT3 hmT3
  let mT3 := storeMem (storeMem (storeMem (storeMem m1 i64 tag_ws c0.toWords64LE.1) i64
    (tag_ws + BitVec.ofNat 64 (8 * 1)) c0.toWords64LE.2) i64
    (tag_ws + BitVec.ofNat 64 (8 * 2)) c1.toWords64LE.1) i64
    (tag_ws + BitVec.ofNat 64 (8 * 3)) c1.toWords64LE.2
  have hmJ0Pre : (word8Array j0_ws [j0w0] ⋆ (array (t := i32) (j0_ws + 8) [j0w8] ⋆
      array (t := i32) (j0_ws + 12) [j0w12] ⋆
      word8Array out64 (blocks4Words c0 c1 c0 c0) ⋆ word8Array rk_buf (encodeRks rks) ⋆
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆
      word8Array tag_ws [c0.toWords64LE.1, c0.toWords64LE.2, c1.toWords64LE.1, c1.toWords64LE.2] ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) mT3 := by
    dsimp only [mT3, J0A] at *; framecalc using hmT3
  obtain ⟨okJ0, hmJ0⟩ := store_word8Array (i := 0) iv0_7 (by simp) hmJ0Pre
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okJ0 hmJ0
  let mJ0 := storeMem mT3 i64 j0_ws iv0_7
  have hmJ8Pre : (array (t := i32) (j0_ws + 8) [j0w8] ⋆ (word8Array j0_ws [iv0_7] ⋆
      array (t := i32) (j0_ws + 12) [j0w12] ⋆
      word8Array out64 (blocks4Words c0 c1 c0 c0) ⋆ word8Array rk_buf (encodeRks rks) ⋆
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆
      word8Array tag_ws [c0.toWords64LE.1, c0.toWords64LE.2, c1.toWords64LE.1, c1.toWords64LE.2] ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) mJ0 := by
    dsimp only [mJ0]; framecalc using hmJ0
  obtain ⟨okJ8, hmJ8⟩ := store_array (t := i32) (i := 0) iv8_11 (by decide) (by simp) hmJ8Pre
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okJ8 hmJ8
  let mJ8 := storeMem mJ0 i32 (j0_ws + 8) iv8_11
  have hmJ12Pre : (array (t := i32) (j0_ws + 12) [j0w12] ⋆ (word8Array j0_ws [iv0_7] ⋆
      array (t := i32) (j0_ws + 8) [iv8_11] ⋆
      word8Array out64 (blocks4Words c0 c1 c0 c0) ⋆ word8Array rk_buf (encodeRks rks) ⋆
      word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆
      word8Array tag_ws [c0.toWords64LE.1, c0.toWords64LE.2, c1.toWords64LE.1, c1.toWords64LE.2] ⋆
      Eq ((tagWsBs.drop 32).At (tag_ws + 32)) ⋆ Eq (iv12.At iv12_ptr) ⋆ R)) mJ8 := by
    dsimp only [mJ8]; framecalc using hmJ8
  obtain ⟨okJ12, hmJ12⟩ := store_array (t := i32) (i := 0) 0x02000000#32 (by decide) (by simp)
    hmJ12Pre
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okJ12 hmJ12
  refine ⟨c0.toWords64LE.1, hl0, c0.toWords64LE.2, by simpa [out64, c0, BitVec.add_assoc] using hl1,
    c1.toWords64LE.1, by simpa [out64, c1, BitVec.add_assoc] using hl2,
    c1.toWords64LE.2, by simpa [out64, c1, BitVec.add_assoc] using hl3,
    okT0, okT1, okT2, okT3, okJ0, okJ8, okJ12, ?_⟩
  let h := GhashBlock.ofBytes c0.toBytes
  have htagRe : word8Array tag_ws [c0.toWords64LE.1, c0.toWords64LE.2,
      c1.toWords64LE.1, c1.toWords64LE.2] =
      (Eq (h.toBytes.At tag_ws) ⋆ Eq (c1.toBytes.At (tag_ws + 16))) := by
    rw [show [c0.toWords64LE.1, c0.toWords64LE.2, c1.toWords64LE.1, c1.toWords64LE.2] =
        [c0.toWords64LE.1, c0.toWords64LE.2] ++ [c1.toWords64LE.1, c1.toWords64LE.2] from rfl,
      word8Array_append tag_ws [c0.toWords64LE.1, c0.toWords64LE.2] _ (by simp),
      aesBlock_word8Array_eq_At, aesBlock_word8Array_eq_At,
      GhashBlock.toBytes_ofBytes _ (AesBlock.toBytes_length _),
      show BitVec.ofNat 64 (8 * [c0.toWords64LE.1, c0.toWords64LE.2].length) = 16 from rfl]
  have hj0Re := bssl_iv12_be32_words_eq j0_ws hivL hiv0_7Bytes hiv8_11Bytes 0x02000000#32 2#32
    (by rw [bytesOf_i32_singleton]; decide)
  let out64Bs := c0.toBytes ++ c1.toBytes ++ (c0.toBytes ++ c0.toBytes)
  let in64Bs := AesBlock.zero.toBytes ++ ((inc32Block iv12 1#32).toBytes ++
    (AesBlock.zero.toBytes ++ AesBlock.zero.toBytes))
  have hws128Re : (word8Array in64 (blocks4Words AesBlock.zero (inc32Block iv12 1#32)
        AesBlock.zero AesBlock.zero) ⋆ word8Array out64 (blocks4Words c0 c1 c0 c0)) =
      Eq ((in64Bs ++ out64Bs).At in64) := by
    have hinL : in64Bs.length = 64 := by simp [in64Bs, AesBlock.toBytes_length]
    have houtL : out64Bs.length = 64 := by simp [out64Bs, AesBlock.toBytes_length]
    rw [eq_append_At in64 in64Bs out64Bs (by rw [hinL, houtL]; decide), hinL,
      show in64 + BitVec.ofNat 64 64 = out64 by dsimp [in64, out64]; rw [BitVec.add_assoc]; rfl,
      word8Array_eq in64 _ (by simp [blocks4Words_length]), bytesN8_blocks4Words,
      word8Array_eq out64 _ (by simp [blocks4Words_length]), bytesN8_blocks4Words]
    simp only [in64Bs, out64Bs, List.append_assoc]
  rw [htagRe] at hmJ12
  exact hk (in64Bs ++ out64Bs) (tagWsBs.drop 32) _
    (by simp [in64Bs, out64Bs, AesBlock.toBytes_length]) (by rw [List.length_drop, htagL])
    (by rw [← hj0Re, ← hws128Re]; dsimp only [mJ8, mJ0, mT3, h, c0, c1] at hmJ12 ⊢
        framecalc using hmJ12)

public theorem bssl_callExpandKeyK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (is256 : Bool)
    (hExp128 : is256 = false → ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hExp256 : is256 = true → ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    {rk_buf key_ptr : BitVec 64} {rkBs keyBs : List UInt8} {R : Mem 64 → Prop}
    (hrkL : rkBs.length = if is256 then aes256GcmRkBytes else aes128GcmRkBytes)
    (hkeyL : keyBs.length = if is256 then 32 else 16)
    (hm : (Eq (rkBs.At rk_buf) ⋆ Eq (keyBs.At key_ptr) ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m',
      let rks := if is256 then
          expandKey256 ⟨AesBlock.ofBytes (keyBs.take 16), AesBlock.ofBytes (keyBs.drop 16)⟩
        else expandKey128 (AesBlock.ofBytes keyBs)
      (word8Array rk_buf (encodeRks rks) ⋆ Eq (keyBs.At key_ptr) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (callExpandKeyK is256 rk_buf key_ptr k) m := by
  cases is256 <;> dsimp only [callExpandKeyK]
  · simp only [Bool.false_eq_true, ↓reduceIte] at hrkL hkeyL ⊢
    obtain ⟨oldW, holdL, hmW⟩ := region_to_word8Array_sep rk_buf 88 (by decide)
      (eq_At_to_region_sep (p := rk_buf) (n := 8 * 88) hrkL
        (by framecalc using hm : (Eq (rkBs.At rk_buf) ⋆ (Eq (keyBs.At key_ptr) ⋆ R)) m))
    let key := AesBlock.ofBytes keyBs
    have hm' : (word8Array rk_buf oldW ⋆
        word8Array key_ptr [key.toWords64LE.1, key.toWords64LE.2] ⋆ R) m := by
      rw [← eq_At_to_word8Array_aes16 key_ptr keyBs hkeyL]; framecalc using hmW
    refine bssl_wp_call2_void _ (hExp128 rfl _ m _ _ ⟨key, oldW, R, holdL, hm', fun _ h => h⟩)
      fun m' hm' => ?_
    dsimp only [Arg.val] at hm'
    rw [← eq_At_to_word8Array_aes16 key_ptr keyBs hkeyL] at hm'; exact hk m' hm'
  · simp only [↓reduceIte] at hrkL hkeyL ⊢
    obtain ⟨oldW, holdL, hmW⟩ := region_to_word8Array_sep rk_buf 120 (by decide)
      (eq_At_to_region_sep (p := rk_buf) (n := 8 * 120) hrkL
        (by framecalc using hm : (Eq (rkBs.At rk_buf) ⋆ (Eq (keyBs.At key_ptr) ⋆ R)) m))
    let key : Aes256Key := ⟨AesBlock.ofBytes (keyBs.take 16), AesBlock.ofBytes (keyBs.drop 16)⟩
    have hm' : (word8Array rk_buf oldW ⋆ word8Array key_ptr [key.lo.toWords64LE.1,
        key.lo.toWords64LE.2, key.hi.toWords64LE.1, key.hi.toWords64LE.2] ⋆ R) m := by
      rw [← eq_At_to_word8Array_key32 key_ptr keyBs hkeyL]; framecalc using hmW
    refine bssl_wp_call2_void _ (hExp256 rfl _ m _ _ ⟨key, oldW, R, holdL, hm', fun _ h => h⟩)
      fun m' hm' => ?_
    dsimp only [Arg.val] at hm'
    rw [← eq_At_to_word8Array_key32 key_ptr keyBs hkeyL] at hm'; exact hk m' hm'

public theorem bssl_gcm_rks_parts (is256 : Bool) (keyBs : List UInt8) :
    let midN := if is256 then 13 else 9
    let rks := if is256 then
        expandKey256 ⟨AesBlock.ofBytes (keyBs.take 16), AesBlock.ofBytes (keyBs.drop 16)⟩
      else expandKey128 (AesBlock.ofBytes keyBs)
    ∃ (rk0 rkFin : AesBlock) (mid : List AesBlock),
      1 ≤ mid.length ∧ mid.length ≤ 32 ∧ mid.length = midN ∧
      rks = rk0 :: (mid ++ [rkFin]) ∧
      rks.length = midN + 2 ∧
      (if is256 then 13#64 else 9#64) = BitVec.ofNat 64 mid.length := by
  cases is256
  · let rks := expandKey128 (AesBlock.ofBytes keyBs)
    have hl : rks.length = 11 := by simp [rks, expandKey128]
    refine ⟨rks[0]'(by omega), rks[10]'(by omega), rks.tail.dropLast,
      by simp [rks, expandKey128], by simp [rks, expandKey128], by simp [rks, expandKey128],
      rfl, hl, by simp [rks, expandKey128]⟩
  · let rks := expandKey256 ⟨AesBlock.ofBytes (keyBs.take 16), AesBlock.ofBytes (keyBs.drop 16)⟩
    have hl : rks.length = 15 := by simp [rks, expandKey256]
    refine ⟨rks[0]'(by omega), rks[14]'(by omega), rks.tail.dropLast,
      by simp [rks, expandKey256], by simp [rks, expandKey256], by simp [rks, expandKey256],
      rfl, hl, by simp [rks, expandKey256]⟩

public theorem bssl_ws_full_collapse (is256 : Bool) (ws : BitVec 64)
    {rk0 rkFin : AesBlock} {mid : List AesBlock}
    {calcBs iv12 ws128' s0Bs scr48' : List UInt8} {h : GhashBlock}
    (hcalcL : calcBs.length = 16)
    (hrksLen : (rk0 :: (mid ++ [rkFin])).length = (if is256 then 13 else 9) + 2)
    (hivL : iv12.length = 12) (hws128'L : ws128'.length = 128) (hs0L : s0Bs.length = 16)
    (hscr48'L : scr48'.length = 48) :
    let rkN := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let rk_buf := ws + 16#64
    let j0_ws := rk_buf + BitVec.ofNat 64 rkN
    let tag_ws := j0_ws + 144#64
    let rkAll := bytesN 8 (encodeRks (rk0 :: (mid ++ [rkFin])))
    let j0All := (iv12 ++ u32ToBEBytes (2#32).toNat) ++ ws128'
    let tagAll := h.toBytes ++ s0Bs ++ scr48'
    let full := calcBs ++ rkAll ++ j0All ++ tagAll
    full.length = (if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes) ∧
    (Eq (calcBs.At ws) ⋆ word8Array rk_buf (encodeRks (rk0 :: (mid ++ [rkFin]))) ⋆
      Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
      Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32))) =
    Eq (full.At ws) := by
  let rkN := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
  let rk_buf := ws + 16#64
  let j0_ws := rk_buf + BitVec.ofNat 64 rkN
  let tag_ws := j0_ws + 144#64
  let rkAll := bytesN 8 (encodeRks (rk0 :: (mid ++ [rkFin])))
  let j0All := (iv12 ++ u32ToBEBytes (2#32).toNat) ++ ws128'
  let tagAll := h.toBytes ++ s0Bs ++ scr48'
  have hrkAllL : rkAll.length = rkN := by
    dsimp only [rkAll]; rw [bytesN_length, encodeRks_length, hrksLen]; cases is256 <;> decide
  have hj0AllL : j0All.length = 144 := by simp [j0All, hivL, u32ToBEBytes_length, hws128'L]
  have htagAllL : tagAll.length = 80 := by simp [tagAll, GhashBlock.toBytes_length, hs0L, hscr48'L]
  obtain ⟨hfullL, hmerge⟩ := stackalloc_ws_merge is256 ws hcalcL hrkAllL hj0AllL htagAllL
  refine ⟨hfullL, ?_⟩
  rw [← hmerge, word8Array_eq rk_buf _ (by rw [encodeRks_length, hrksLen]; cases is256 <;> decide)]
  have hj0R : (Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
      Eq (ws128'.At (j0_ws + 16))) = Eq (j0All.At j0_ws) := by
    dsimp only [j0All]
    rw [eq_append_At j0_ws (iv12 ++ u32ToBEBytes (2#32).toNat) ws128'
        (by rw [List.length_append, hivL, u32ToBEBytes_length, hws128'L]; decide),
      List.length_append, hivL, u32ToBEBytes_length]; rfl
  have htagR : (Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
      Eq (scr48'.At (tag_ws + 32))) = Eq (tagAll.At tag_ws) := by
    dsimp only [tagAll]
    rw [eq_append_At tag_ws (h.toBytes ++ s0Bs) scr48'
        (by simp [GhashBlock.toBytes_length, hs0L, hscr48'L]),
      eq_append_At tag_ws h.toBytes s0Bs (by simp [GhashBlock.toBytes_length, hs0L]),
      List.length_append, GhashBlock.toBytes_length, hs0L]
    have h16 : BitVec.ofNat 64 16 = 16 := rfl
    have h32 : BitVec.ofNat 64 (16 + 16) = 32 := rfl
    rw [h16, h32]
  rw [← hj0R, ← htagR]
  funext M; apply propext; constructor <;> (intro h'; framecalc using h')

public theorem bssl_cfg_load3 (is256 : Bool) (cfg : BitVec 64)
    {key iv12 : List UInt8} {nonceLen tagLen maxOutLen : Nat} {Rcfg : Mem 64 → Prop} {m : Mem 64}
    (hk : key.length = if is256 then 32 else 16) (hiv : iv12.length = 12)
    (hnl : nonceLen < 2 ^ 64) (htl : tagLen < 2 ^ 64) (hmo : maxOutLen < 2 ^ 64)
    (hm : (Eq ((if is256 then aes256GcmBsslCfg key iv12 nonceLen tagLen maxOutLen
                else aes128GcmBsslCfg key iv12 nonceLen tagLen maxOutLen).At cfg) ⋆ Rcfg) m) :
    let nlOff : BitVec 64 := if is256 then 44#64 else 28#64
    let tlOff : BitVec 64 := if is256 then 52#64 else 36#64
    let moOff : BitVec 64 := if is256 then 60#64 else 44#64
    loadVal m i64 (cfg + nlOff) = some (BitVec.ofNat 64 nonceLen) ∧
    loadVal m i64 (cfg + tlOff) = some (BitVec.ofNat 64 tagLen) ∧
    loadVal m i64 (cfg + moOff) = some (BitVec.ofNat 64 maxOutLen) := by
  have hsp := aesGcmBsslCfg_split is256 cfg hk hiv hnl htl hmo
  dsimp only at hsp
  rw [hsp] at hm
  have l1 := load_word8Array (i := 0) (by simp)
    (by framecalc using hm : (word8Array (cfg + (if is256 then 44#64 else 28#64))
      [BitVec.ofNat 64 nonceLen] ⋆ _) m)
  have l2 := load_word8Array (i := 0) (by simp)
    (by framecalc using hm : (word8Array (cfg + (if is256 then 52#64 else 36#64))
      [BitVec.ofNat 64 tagLen] ⋆ _) m)
  have l3 := load_word8Array (i := 0) (by simp)
    (by framecalc using hm : (word8Array (cfg + (if is256 then 60#64 else 44#64))
      [BitVec.ofNat 64 maxOutLen] ⋆ _) m)
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at l1 l2 l3
  exact ⟨l1, l2, l3⟩

public theorem bssl_ult_ofNat_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hle : b ≤ a) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false := by
  apply Bool.eq_false_iff.mpr; intro ht
  have := (bv64_ofNat_ult_iff ha hb).mp ht; omega


end LeanQbe.T.Examples.Crypto.AesGcm
