/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdf
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Functional `ModuleOk`, Closed `ObsSem.ct` `ModuleOkG`, & `wp_and_ct` (`BoringHkdfProofs`)

Proves end-to-end functional correctness and constant-time noninterference for the 20-function
upstream BoringSSL-fidelity module `bsslHmacHkdfMod`:
- `hkdfExtractBssl_wp`, `hkdfExtractBsslOutlen_wp`, `hkdfExpandBssl_wp` (permitting all
  `0 ≤ prk_len < maxMsgBytes`, including short `prk_len < 32`), and `bsslHmacHkdfMod_ok`.
- `hmacHkdfCtEnv_refines_bssl`, `hkdfExtractBssl_ct`, `hkdfExtractBsslOutlen_ct`,
  `hkdfExpandBssl_ct`, and `bsslHmacHkdfMod_ct_ok`.
- SmoothCT `Func.IsCT`, 2-run `noninterference`, and `wp_and_ct` product theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.HmacHkdf

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.CtKit

/-! ## 1. Workspace Split/Collapse Helpers -/

private theorem split_work680_bssl (ws : BitVec 64) : region ws hkdfExpandWorkBytes =
    (region ws 256 ⋆ region (ws + 256) 160 ⋆ region (ws + 416) 64 ⋆
      region (ws + 480) 64 ⋆ region (ws + 544) 64 ⋆ region (ws + 608) 32 ⋆
      region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7) := by
  rw [show hkdfExpandWorkBytes = 256 + (160 + (64 + (64 + (64 + (32 + (32 + (1 + 7))))))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide),
      bv_add_ofNat_add, bv_add_ofNat_add, bv_add_ofNat_add, bv_add_ofNat_add,
      bv_add_ofNat_add, bv_add_ofNat_add, bv_add_ofNat_add]
  simp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩

private theorem collapse_work680_bssl {ws : BitVec 64} {k0 ip op : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k0.length = 64) (hip : ip.length = 64) (hop : op.length = 64)
    (hm : ((array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆ Eq (k0.At (ws + 416)) ⋆
      Eq (ip.At (ws + 480)) ⋆ Eq (op.At (ws + 544)) ⋆ region (ws + 608) 32 ⋆
      region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7) ⋆ R) m) :
    (region ws hkdfExpandWorkBytes ⋆ R) m := by
  refine sep_mono (fun f hf => ?_) hm; rw [split_work680_bssl ws]
  have d1 := sep_array_to_region (t := i32) (n := 256) (by rw [KList_length]; rfl) (by decide)
    (sep_ac hf : (array (t := i32) ws KList ⋆ (region (ws + 256) 160 ⋆ Eq (k0.At (ws + 416)) ⋆
      Eq (ip.At (ws + 480)) ⋆ Eq (op.At (ws + 544)) ⋆ region (ws + 608) 32 ⋆
      region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7)) f)
  have d2 := sep_bytes_to_region hk (sep_ac d1 : (Eq (k0.At (ws + 416)) ⋆ (region ws 256 ⋆
    region (ws + 256) 160 ⋆ Eq (ip.At (ws + 480)) ⋆ Eq (op.At (ws + 544)) ⋆
    region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7)) f)
  have d3 := sep_bytes_to_region hip (sep_ac d2 : (Eq (ip.At (ws + 480)) ⋆ (region ws 256 ⋆
    region (ws + 256) 160 ⋆ region (ws + 416) 64 ⋆ Eq (op.At (ws + 544)) ⋆
    region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7)) f)
  have d4 := sep_bytes_to_region hop (sep_ac d3 : (Eq (op.At (ws + 544)) ⋆ (region ws 256 ⋆
    region (ws + 256) 160 ⋆ region (ws + 416) 64 ⋆ region (ws + 480) 64 ⋆
    region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7)) f)
  exact sep_ac d4

/-! ## 2. Functional WP Specifications & Proofs -/

@[expose] public def hkdfExtractBsslSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_key, secret, secret_len, salt, salt_len, work, ()) m Q _ =>
    if salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes then
      ∃ (secBs saltBs : List UInt8) (R : Mem 64 → Prop),
        secret_len.toNat = secBs.length ∧ salt_len.toNat = saltBs.length ∧
        (region out_key 32 ⋆ Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆
          region work hmacWorkBytes ⋆ R) m ∧
        ∀ m', (Eq ((hkdfExtractBssl secBs saltBs).At out_key) ⋆ Eq (secBs.At secret) ⋆
          Eq (saltBs.At salt) ⋆ Eq ((List.replicate hmacWorkBytes 0).At work) ⋆ R) m' →
          Q (1#64, ()) m'
    else Q (0#64, ()) m

public theorem hkdfExtractBssl_wp (Γ : Env)
    (hHmac : ∀ xs m Q X, hmacSha256Spec xs m Q X →
      Γ "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, hkdfExtractBsslSpec xs m Q X → Func.wp Γ hkdfExtractBsslBody xs m Q X := by
  rintro ⟨(out_key : BitVec 64), (secret : BitVec 64), (secret_len : BitVec 64),
    (salt : BitVec 64), (salt_len : BitVec 64), (work : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExtractBsslBody]
  refine stepCall Q (hHmac _ m Q X ?_) (fun ⟨r, ⟨⟩⟩ m' hm' => by t_wp_unfold; exact hm')
  dsimp only [hmacSha256Spec, hkdfExtractBsslSpec, vals, Arg.val] at hspec ⊢
  by_cases hok : salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec ⊢
    rcases hspec with ⟨secBs, saltBs, R, hsecl, hsaltl, hm, hQ⟩
    exact ⟨saltBs, secBs, R, hsaltl, hsecl, sep_ac hm, fun m' hm' => hQ m' (sep_ac hm')⟩
  · rw [ite_eq_right hok] at hspec ⊢; exact hspec

@[expose] public def hkdfExtractBsslOutlenSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, out_len, secret, secret_len, salt, salt_len, ()) m Q _ =>
    if salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes then
      ∃ (secBs saltBs : List UInt8) (R : Mem 64 → Prop),
        secret_len.toNat = secBs.length ∧ salt_len.toNat = saltBs.length ∧
        (region out_ws hkdfExtractOutlenWsBytes ⋆
          (if out_len = 0#64 then emp else region out_len 8) ⋆
          Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆ R) m ∧
        ∀ m', (Eq ((hkdfExtractBssl secBs saltBs).At out_ws) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At (out_ws + 32#64)) ⋆
          (if out_len = 0#64 then emp else cell (t := i64) out_len 32#64) ⋆
          Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

public theorem hkdfExtractBsslOutlen_wp (Γ : Env)
    (hHmac : ∀ xs m Q X, hmacSha256Spec xs m Q X →
      Γ "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, hkdfExtractBsslOutlenSpec xs m Q X →
      Func.wp Γ hkdfExtractBsslOutlenBody xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (out_len : BitVec 64), (secret : BitVec 64),
    (secret_len : BitVec 64), (salt : BitVec 64), (salt_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExtractBsslOutlenBody]
  dsimp only [hkdfExtractBsslOutlenSpec] at hspec
  t_wp_unfold
  by_cases hok : salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec
    rcases hspec with ⟨secBs, saltBs, R, hsecl, hsaltl, hm, hQ⟩
    have hsp : region out_ws hkdfExtractOutlenWsBytes =
        (region out_ws 32 ⋆ region (out_ws + 32#64) hmacWorkBytes) :=
      region_split (a := out_ws) (n1 := 32) (n2 := hmacWorkBytes) (by decide)
    rw [hsp] at hm
    let Rlen := (if out_len = 0#64 then emp else region out_len 8) ⋆ R
    refine stepCall (fun (r, ()) m1 => r = 1#64 ∧
        (Eq ((hkdfExtractBssl secBs saltBs).At out_ws) ⋆ Eq (saltBs.At salt) ⋆
          Eq (secBs.At secret) ⋆ Eq ((List.replicate hmacWorkBytes 0).At (out_ws + 32#64)) ⋆
          Rlen) m1)
      (hHmac _ m _ X (by
        dsimp only [hmacSha256Spec, vals, Arg.val]; rw [ite_eq_left hok]
        exact ⟨saltBs, secBs, Rlen, hsaltl, hsecl, by dsimp only [Rlen]; exact sep_ac hm,
          fun _ h => ⟨rfl, h⟩⟩))
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_
    subst hr; dsimp only [Rlen] at hm1; t_wp_unfold
    refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    by_cases hnull : out_len = 0#64
    · subst hnull; simp only [↓reduceIte] at hm1 hQ ⊢
      refine ⟨fun hne => absurd rfl hne, fun _ => ?_⟩
      exact hQ m1 (sep_ac hm1)
    · simp only [hnull, ↓reduceIte] at hm1 hQ ⊢
      refine ⟨fun _ => ?_, fun heq => absurd heq hnull⟩
      have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
        (sep_ac hm1 : (region out_len 8 ⋆ (Eq ((hkdfExtractBssl secBs saltBs).At out_ws) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At (out_ws + 32#64)) ⋆
          Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆ R)) m1)
      rw [sep_ex_l] at hmC; obtain ⟨v0, hv0⟩ := hmC
      obtain ⟨hokS, hm2⟩ := store_cell (t := i64) 32#64 (by decide) hv0
      exact ⟨hokS, hQ _ (sep_ac hm2)⟩
  · rw [ite_eq_right hok] at hspec
    refine stepCall (fun (r, ()) m1 => r = 0#64 ∧ m1 = m)
      (hHmac _ m _ X (by
        dsimp only [hmacSha256Spec, vals, Arg.val]; rw [ite_eq_right hok]; exact ⟨rfl, rfl⟩))
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_
    subst hr hm1; t_wp_unfold
    exact ⟨fun h => absurd h (by decide), fun _ => hspec⟩

@[expose] public def hkdfExpandBsslSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, okm_len, prk, prk_len, info, info_len, ()) m Q _ =>
    if hkdfExpandBsslValid okm_len prk_len info_len then
      ∃ (pbs ibs : List UInt8) (R : Mem 64 → Prop),
        prk_len.toNat = pbs.length ∧ info_len.toNat = ibs.length ∧
        (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
          Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m ∧
        ∀ m', (Eq ((hkdfExpand pbs ibs okm_len.toNat).At out_ws) ⋆
          Eq ((List.replicate hkdfExpandWorkBytes 0).At (out_ws + okm_len)) ⋆
          Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

public theorem hkdfExpandBssl_wp (Γ : Env)
    (hInitK : ∀ xs m Q X, sha256InitKSpec xs m Q X → Γ "sha256_init_k" [i64] [] xs m Q X)
    (hInitIv : ∀ xs m Q X, sha256InitIvSpec xs m Q X → Γ "sha256_init_iv" [i64] [] xs m Q X)
    (hNormK : ∀ xs m Q X, hmacNormKeySpec xs m Q X →
      Γ "hmac_norm_key" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hXor : ∀ xs m Q X, hmacXorPad64Spec xs m Q X →
      Γ "hmac_xor_pad64" [i64, i64, i64] [] xs m Q X)
    (hUpd : ∀ xs m Q X, sha256CtxUpdateSpec xs m Q X →
      Γ "sha256_ctx_update" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hFin : ∀ xs m Q X, sha256CtxFinalSpec xs m Q X →
      Γ "sha256_ctx_final" [i64, i64, i64, i64] [] xs m Q X)
    (hOuter : ∀ xs m Q X, hmacOuterHashSpec xs m Q X →
      Γ "hmac_outer_hash" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hCopy : ∀ xs m Q X, hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, hkdfExpandBsslSpec xs m Q X → Func.wp Γ hkdfExpandBsslBody xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (okm_len : BitVec 64), (prk : BitVec 64),
    (prk_len : BitVec 64), (info : BitVec 64), (info_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExpandBsslBody]; t_wp_unfold
  dsimp only [hkdfExpandBsslSpec] at hspec
  by_cases h1 : okm_len.toNat ≤ hkdfMaxOkmBytes
  · rw [show (8160 : BitVec 64).ult okm_len = false by
      simp [BitVec.ult, hkdfMaxOkmBytes] at h1 ⊢; omega]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    by_cases h3 : prk_len.toNat < maxMsgBytes
    · rw [show (BitVec.ofNat 64 maxMsgBytes).ule prk_len = false by
        simp [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : maxMsgBytes < 2 ^ 64)]; omega]
      refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
      by_cases h4 : info_len.toNat < maxMsgBytes
      · rw [ite_eq_left ⟨h1, h3, h4⟩] at hspec
        rcases hspec with ⟨pbs, ibs, R, hplen, hilen, hm, hQ⟩
        rw [show (BitVec.ofNat 64 maxMsgBytes).ule info_len = false by
          simp [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : maxMsgBytes < 2 ^ 64)]; omega]
        refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
        let L := okm_len.toNat; have hLle : L ≤ 8160 := h1
        have hokmBv : BitVec.ofNat 64 L = okm_len := BitVec.eq_of_toNat_eq (by simp [L])
        change (region out_ws (L + hkdfExpandWorkBytes) ⋆
          Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m at hm
        rw [region_split (by dsimp [hkdfExpandWorkBytes]; omega), hokmBv] at hm
        by_cases hz : okm_len = 0#64
        · subst hz; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
          have hL0 : L = 0 := rfl; rw [hL0, region_zero] at hm
          refine stepMemzero_wp hZero (n := hkdfExpandWorkBytes) rfl
            (R := emp ⋆ Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) (sep_ac hm) fun m1 hm1 => ?_
          t_wp_unfold
          have hm1' : (emp ⋆ Eq ((List.replicate hkdfExpandWorkBytes 0).At (out_ws + 0#64)) ⋆
              Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m1 := sep_ac hm1
          rw [eq_nil_At out_ws] at hm1'; exact hQ m1 hm1'
        · have hLpos : 0 < L := by
            have : L ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa [L] using h0)); omega
          refine ⟨fun heq => absurd heq hz, fun _ => ?_⟩
          let ws := out_ws + okm_len; have hwsEq : out_ws + okm_len = ws := rfl
          rw [hwsEq] at hm ⊢; let nblk := (L + 31) / 32
          have hnblkPos : 0 < nblk := by dsimp [nblk]; omega
          have hnblkLe : nblk ≤ 255 := by dsimp [nblk]; omega
          let k0 := hmacNormalizeKey pbs; let ipadBs := xorPad k0 0x36
          let opadBs := xorPad k0 0x5c
          have hk0Len : k0.length = 64 := hmacNormalizeKey_length pbs
          have hipadLen : ipadBs.length = 64 := by simp [ipadBs, xorPad_length, hk0Len]
          have hopadLen : opadBs.length = 64 := by simp [opadBs, xorPad_length, hk0Len]
          have hpBound : pbs.length < 2 ^ 60 := hplen ▸ h3
          have hiBound : ibs.length < 2 ^ 60 := hilen ▸ h4
          rw [split_work680_bssl ws] at hm
          let Rinit := region (ws + 256) 160 ⋆ region (ws + 416) 64 ⋆ region (ws + 480) 64 ⋆
            region (ws + 544) 64 ⋆ region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆
            region (ws + 672) 1 ⋆ region (ws + 673) 7 ⋆ region out_ws L ⋆
            Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R
          refine stepCall (fun () m1 => (array (t := i32) ws KList ⋆ Rinit) m1)
            (hInitK _ m _ X ⟨Rinit, by dsimp only [Rinit, Arg.val]; exact sep_ac hm,
              fun _ h => h⟩) fun () m1 hm1 => ?_
          dsimp only [Rinit] at hm1
          let Rnorm := region (ws + 480) 64 ⋆ region (ws + 544) 64 ⋆ region (ws + 608) 32 ⋆
            region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7 ⋆
            region out_ws L ⋆ Eq (ibs.At info) ⋆ R
          refine stepCall (fun () m2 => (Eq (k0.At (ws + 416)) ⋆ Eq (pbs.At prk) ⋆
              array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆ Rnorm) m2)
            (hNormK _ m1 _ X ⟨pbs, Rnorm, hplen,
              Nat.lt_trans hpBound (by decide : 2 ^ 60 < 2 ^ 61),
              by dsimp only [Rnorm, Arg.val]; exact sep_ac hm1, fun _ h => h⟩)
            fun () m2 hm2 => ?_
          dsimp only [Rnorm] at hm2
          let Rx1 := Eq (pbs.At prk) ⋆ array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
            region (ws + 544) 64 ⋆ region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆
            region (ws + 672) 1 ⋆ region (ws + 673) 7 ⋆ region out_ws L ⋆ Eq (ibs.At info) ⋆ R
          refine stepCall (fun () m3 =>
              (Eq (ipadBs.At (ws + 480)) ⋆ Eq (k0.At (ws + 416)) ⋆ Rx1) m3)
            (hXor _ m2 _ X ⟨k0, 0x36, Rx1, ipadWord64_eq_rep, hk0Len,
              by dsimp only [Rx1, Arg.val]; exact sep_ac hm2, fun _ h => h⟩) fun () m3 hm3 => ?_
          dsimp only [Rx1] at hm3
          let Rx2 := Eq (ipadBs.At (ws + 480)) ⋆ Eq (pbs.At prk) ⋆ array (t := i32) ws KList ⋆
            region (ws + 256) 160 ⋆ region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆
            region (ws + 672) 1 ⋆ region (ws + 673) 7 ⋆ region out_ws L ⋆ Eq (ibs.At info) ⋆ R
          refine stepCall (fun () m4 =>
              (Eq (opadBs.At (ws + 544)) ⋆ Eq (k0.At (ws + 416)) ⋆ Rx2) m4)
            (hXor _ m3 _ X ⟨k0, 0x5c, Rx2, opadWord64_eq_rep, hk0Len,
              by dsimp only [Rx2, Arg.val]; exact sep_ac hm3, fun _ h => h⟩) fun () m4 hm4 => ?_
          dsimp only [Rx2] at hm4; t_wp_unfold
          have hnblkBv : ((okm_len + 31) >>> (5 : Nat)) = BitVec.ofNat 64 nblk := by
            rw [← hokmBv, add_u64_nat L (c := 31) 31 (by omega) rfl,
              bv64_lshr5_nat (L + 31) (by omega)]
          let Rconst := Eq (k0.At (ws + 416)) ⋆ region (ws + 673) 7 ⋆ Eq (pbs.At prk) ⋆ R
          refine wp_loop_break_group (fun () mEnd => (Eq ((hkdfExpand pbs ibs L).At out_ws) ⋆
              array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆ Eq (ipadBs.At (ws + 480)) ⋆
              Eq (opadBs.At (ws + 544)) ⋆ region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆
              region (ws + 672) 1 ⋆ Eq (ibs.At info) ⋆ Rconst) mEnd)
            (fun rem (idxv, plenv, ()) mL => ∃ (i : Nat) (tbufBs : List UInt8),
              i < nblk ∧ rem = nblk - i ∧ idxv = BitVec.ofNat 64 i ∧
              let st := hkdfExpandLoopState pbs ibs L i
              plenv = BitVec.ofNat 64 st.2.length ∧
              tbufBs.length = 32 ∧ tbufBs.take st.2.length = st.2 ∧
              (Eq (st.1.At out_ws) ⋆ region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
                array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
                Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
                region (ws + 608) 32 ⋆ Eq (tbufBs.At (ws + 640)) ⋆
                region (ws + 672) 1 ⋆ Eq (ibs.At info) ⋆ Rconst) mL) ?_ ?_ ?_
          · intro _ () mEnd hmEnd; dsimp only [Blocks.get_here, Rconst] at hmEnd ⊢
            refine stepMemzero_wp hZero (n := hkdfExpandWorkBytes) rfl
              (collapse_work680_bssl (R := Eq ((hkdfExpand pbs ibs L).At out_ws) ⋆
                Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R)
                hk0Len hipadLen hopadLen (sep_ac hmEnd)) fun mFin hmFin => ?_
            t_wp_unfold; exact hQ mFin (sep_ac hmFin)
          · rintro B Lp rem ⟨idxv, plenv, ⟨⟩⟩ mL hB hLp
              ⟨i, tbufBs, hilt, hrem, rfl, hplenv, htbufLen, htbufTake, hmL⟩
            let st := hkdfExpandLoopState pbs ibs L i; let accOut := st.1; let prevT := st.2
            have hprevLenLe : prevT.length ≤ 32 := by
              have := hkdfExpandLoopState_snd_length pbs ibs L i
              dsimp [prevT, st]; rw [this]; split <;> omega
            have haccLen : accOut.length = 32 * i := by
              have := hkdfExpandLoopState_fst_length pbs ibs L i (by omega)
              dsimp [accOut, st]; rw [this, Nat.min_eq_left (by dsimp [nblk] at hilt; omega)]
            change plenv = BitVec.ofNat 64 prevT.length at hplenv; subst hplenv
            dsimp only [Blocks.get_here]; t_wp_unfold; rw [add_u64_nat i (c := 1) 1 (by omega),
                show BitVec.setWidth 8 (BitVec.ofNat 64 (i + 1)) =
                  (UInt8.ofNat (i + 1)).toBitVec by
                  apply BitVec.eq_of_toNat_eq
                  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i + 1 < 256)]]
            obtain ⟨hokCtr, hm1⟩ := store_region1_u8 (UInt8.ofNat (i + 1)) (sep_ac hmL :
              (region (ws + 672) 1 ⋆ (Eq (st.1.At out_ws) ⋆
                region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
                array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
                Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
                region (ws + 608) 32 ⋆ Eq (tbufBs.At (ws + 640)) ⋆
                Eq (ibs.At info) ⋆ Rconst)) mL)
            let Rlp := Eq (st.1.At out_ws) ⋆
              region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
              Eq (opadBs.At (ws + 544)) ⋆ region (ws + 608) 32 ⋆ Rconst
            refine ⟨hokCtr, stepInitCtx_wp hInitIv
              (Eq (ipadBs.At (ws + 480)) ⋆ Eq (tbufBs.At (ws + 640)) ⋆
                Eq (ibs.At info) ⋆ Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆
                array (t := i32) ws KList ⋆ Rlp)
              (by dsimp only [Rlp]; exact sep_ac hm1) fun m2 hm2 => ?_⟩
            refine stepUpdate_wp hUpd [] ipadBs 64
              (Eq (tbufBs.At (ws + 640)) ⋆ Eq (ibs.At info) ⋆
                Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆ Rlp)
              rfl rfl (by rw [hipadLen]; exact Nat.le_refl _) (by rw [hipadLen]; decide)
              (by decide) (sep_ac hm2) fun m3 hm3 => ?_
            rw [List.nil_append,
                List.take_of_length_le (by rw [hipadLen]; exact Nat.le_refl _)] at hm3
            refine stepUpdate_wp hUpd ipadBs tbufBs prevT.length
              (Eq (ipadBs.At (ws + 480)) ⋆ Eq (ibs.At info) ⋆
                Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆ Rlp)
              (by dsimp [Arg.val]; rw [hipadLen])
              (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              (by omega) (by rw [htbufLen]; decide) (by rw [hipadLen]; omega)
              (sep_ac hm3) fun m4 hm4 => ?_
            rw [htbufTake] at hm4
            refine stepUpdate_wp hUpd (ipadBs ++ prevT) ibs ibs.length
              (Eq (ipadBs.At (ws + 480)) ⋆ Eq (tbufBs.At (ws + 640)) ⋆
                Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆ Rlp)
              (by dsimp [Arg.val]; rw [List.length_append, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by rw [hipadLen]; omega)])
              (by dsimp [Arg.val]; exact hilen) (Nat.le_refl _) (by omega)
              (by rw [List.length_append, hipadLen]; omega) (sep_ac hm4) fun m5 hm5 => ?_
            rw [List.take_of_length_le (Nat.le_refl _)] at hm5
            refine stepUpdate_wp hUpd (ipadBs ++ prevT ++ ibs) [UInt8.ofNat (i + 1)] 1
              (Eq (ipadBs.At (ws + 480)) ⋆ Eq (tbufBs.At (ws + 640)) ⋆ Eq (ibs.At info) ⋆ Rlp)
              (by dsimp [Arg.val]; rw [List.length_append, List.length_append,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hipadLen]; omega)]
                  simp [hipadLen])
              rfl (Nat.le_refl _) (by simp)
              (by rw [List.length_append, List.length_append, hipadLen]; omega)
              (sep_ac hm5) fun m6 hm6 => ?_
            dsimp only [List.take] at hm6
            let innerMsg := ipadBs ++ prevT ++ ibs ++ [UInt8.ofNat (i + 1)]
            change (Sha256CtxMem innerMsg (ws + 256) ⋆ _ ⋆ _ ⋆ _) m6 at hm6
            have hinnerLen : innerMsg.length = 64 + prevT.length + ibs.length + 1 := by
              simp [innerMsg, hipadLen]; omega
            let Rfin := Eq (ipadBs.At (ws + 480)) ⋆ Eq (tbufBs.At (ws + 640)) ⋆
              Eq (ibs.At info) ⋆ Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆
              Eq (st.1.At out_ws) ⋆ region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
              Eq (opadBs.At (ws + 544)) ⋆ Rconst
            refine stepFinal_wp hFin innerMsg Rfin
              (by dsimp [Arg.val]; rw [hinnerLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                      (by rw [List.length_append, List.length_append, hipadLen]; omega)]
                  simp [hipadLen]; omega)
              (by rw [hinnerLen]; omega)
              (by dsimp only [Rlp, Rfin] at hm6 ⊢; exact sep_ac hm6) fun m7 hm7 => ?_
            dsimp only [Rfin] at hm7; let idigBs := sha256Digest innerMsg
            let ti := hmacSha256 pbs (prevT ++ ibs ++ [UInt8.ofNat (i + 1)])
            have htiDef : sha256Digest (opadBs ++ idigBs) = ti := by
              dsimp only [ti, hmacSha256, idigBs, innerMsg, opadBs, ipadBs, k0]
              simp [List.append_assoc]
            have htiLen : ti.length = 32 := hmacSha256_length _ _
            have hm7T := sep_bytes_to_region htbufLen (sep_ac hm7 :
              (Eq (tbufBs.At (ws + 640)) ⋆ (Eq (idigBs.At (ws + 608)) ⋆ region (ws + 256) 160 ⋆
                array (t := i32) ws KList ⋆ Eq (opadBs.At (ws + 544)) ⋆
                Eq (ipadBs.At (ws + 480)) ⋆ Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆
                Eq (st.1.At out_ws) ⋆ region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
                Eq (ibs.At info) ⋆ Rconst)) m7)
            let Router := Eq (ipadBs.At (ws + 480)) ⋆ Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆
              Eq (st.1.At out_ws) ⋆ region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
              Eq (ibs.At info) ⋆ Rconst
            refine stepCall (fun () m8 => (Eq (ti.At (ws + 640)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
                Eq (idigBs.At (ws + 608)) ⋆ array (t := i32) ws KList ⋆
                region (ws + 256) 160 ⋆ Router) m8)
              (hOuter _ m7 _ X ⟨opadBs, idigBs, Router, hopadLen, sha256Digest_length _,
                by dsimp only [Router, Arg.val]; exact sep_ac hm7T,
                fun _ h => by rwa [htiDef] at h⟩) fun () m8 hm8 => ?_
            dsimp only [Router] at hm8; t_wp_unfold
            let remOut := L - 32 * i; let takeLen := min 32 remOut
            rw [bv64_shl5_nat i (by omega), ← hokmBv,
              bv64_sub_nat L (32 * i) (by omega) (by omega), show L - 32 * i = remOut from rfl,
              bv64_ult_const_decide remOut (k := 32) 32 (by omega) rfl, hokmBv]
            have hregRem : region (out_ws + BitVec.ofNat 64 (32 * i)) remOut =
                (region (out_ws + BitVec.ofNat 64 (32 * i)) takeLen ⋆
                  region (out_ws + BitVec.ofNat 64 (32 * i + takeLen)) (remOut - takeLen)) := by
              have hs := (region_merge_eq (a := out_ws + BitVec.ofNat 64 (32 * i))
                (n1 := takeLen) (n2 := remOut - takeLen) (n := remOut)
                (by dsimp [takeLen]; omega) (by dsimp [remOut]; omega)).symm
              rwa [bv_add_ofNat_add] at hs
            rw [show st.1 = accOut from rfl, show L - 32 * i = remOut from rfl, hregRem] at hm8
            let Rcp := Eq (opadBs.At (ws + 544)) ⋆ Eq (idigBs.At (ws + 608)) ⋆
              array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
              Eq (ipadBs.At (ws + 480)) ⋆ Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆
              Eq (accOut.At out_ws) ⋆
              region (out_ws + BitVec.ofNat 64 (32 * i + takeLen)) (remOut - takeLen) ⋆
              Eq (ibs.At info) ⋆ Rconst
            refine stepCopy_wp hCopy (n := takeLen) (R := Rcp)
              (by by_cases hlt : remOut < 32 <;>
                simp [hlt, takeLen, Nat.mod_eq_of_lt (by omega : remOut < 2 ^ 64)] <;> omega)
              (by rw [htiLen]; dsimp [takeLen]; omega) (by rw [htiLen]; decide)
              (by dsimp only [Rcp]; exact sep_ac hm8) fun m9 hm9 => ?_
            dsimp only [Rcp] at hm9; t_wp_unfold
            have hm9C1 := sep_bytes_to_region (n := 1) rfl (sep_ac hm9 :
              (Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆ (Eq (idigBs.At (ws + 608)) ⋆
                  Eq ((ti.take takeLen).At (out_ws + BitVec.ofNat 64 (32 * i))) ⋆
                  Eq (accOut.At out_ws) ⋆
                  region (out_ws + BitVec.ofNat 64 (32 * i + takeLen)) (remOut - takeLen) ⋆
                  array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
                  Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
                  Eq (ti.At (ws + 640)) ⋆ Eq (ibs.At info) ⋆ Rconst)) m9)
            have hm9C2 := sep_bytes_to_region (sha256Digest_length innerMsg) (sep_ac hm9C1 :
              (Eq (idigBs.At (ws + 608)) ⋆ (region (ws + 672) 1 ⋆
                  Eq ((ti.take takeLen).At (out_ws + BitVec.ofNat 64 (32 * i))) ⋆
                  Eq (accOut.At out_ws) ⋆
                  region (out_ws + BitVec.ofNat 64 (32 * i + takeLen)) (remOut - takeLen) ⋆
                  array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
                  Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
                  Eq (ti.At (ws + 640)) ⋆ Eq (ibs.At info) ⋆ Rconst)) m9)
            have hEqAccNext : Eq ((hkdfExpandLoopState pbs ibs L (i + 1)).1.At out_ws) =
                (Eq (accOut.At out_ws) ⋆
                  Eq ((ti.take takeLen).At (out_ws + BitVec.ofNat 64 (32 * i)))) := by
              change Eq ((accOut ++ ti.take takeLen).At out_ws) = _
              rw [eq_append_At out_ws accOut (ti.take takeLen)
                    (by rw [haccLen, List.length_take]; dsimp [takeLen, remOut]; omega), haccLen]
            have hm9M : ((Eq (accOut.At out_ws) ⋆
                Eq ((ti.take takeLen).At (out_ws + BitVec.ofNat 64 (32 * i)))) ⋆
                region (out_ws + BitVec.ofNat 64 (32 * i + takeLen)) (remOut - takeLen) ⋆
                array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
                Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
                region (ws + 608) 32 ⋆ Eq (ti.At (ws + 640)) ⋆
                region (ws + 672) 1 ⋆ Eq (ibs.At info) ⋆ Rconst) m9 := sep_ac hm9C2
            rw [← hEqAccNext] at hm9M; rw [add_u64_nat i (c := 1) 1 (by omega), hnblkBv,
                bv64_ult_const_decide (i + 1) (k := nblk) (BitVec.ofNat 64 nblk) (by omega)
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
            refine ⟨fun hmore => ?_, fun hdone => ?_⟩
            · have hi1Lt : i + 1 < nblk := of_decide_eq_true hmore
              rw [show takeLen = 32 by dsimp [takeLen, remOut]; dsimp [nblk] at hi1Lt; omega,
                  show 32 * i + 32 = 32 * (i + 1) by omega,
                  show remOut - 32 = L - 32 * (i + 1) by dsimp [remOut]; omega] at hm9M
              exact hLp (nblk - (i + 1)) _ m9 (by omega) ⟨i + 1, ti, hi1Lt, rfl, rfl,
                by change (32 : BitVec 64) = BitVec.ofNat 64 ti.length; rw [htiLen]; rfl,
                htiLen, by change ti.take ti.length = ti
                           exact List.take_of_length_le (Nat.le_refl _), hm9M⟩
            · have hi1Eq : i + 1 = nblk := by have := of_decide_eq_false hdone; omega
              rw [show takeLen = remOut by dsimp [takeLen, remOut]; dsimp [nblk] at hi1Eq; omega,
                  Nat.sub_self, region_zero, hi1Eq,
                  hkdfExpandLoopState_eq_hkdfExpand pbs ibs L] at hm9M
              have hm9End := sep_bytes_to_region htiLen (sep_ac hm9M :
                (Eq (ti.At (ws + 640)) ⋆ (Eq ((hkdfExpand pbs ibs L).At out_ws) ⋆ emp ⋆
                  array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
                  Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
                  region (ws + 608) 32 ⋆ region (ws + 672) 1 ⋆ Eq (ibs.At info) ⋆ Rconst)) m9)
              rw [sep_emp] at hm9End; exact hB () m9 (sep_ac hm9End)
          · intro _ Lp _ hLp; t_wp_unfold
            have hm4' : (region (ws + 640) 32 ⋆ (region out_ws L ⋆ array (t := i32) ws KList ⋆
                region (ws + 256) 160 ⋆ Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
                region (ws + 608) 32 ⋆ region (ws + 672) 1 ⋆ Eq (ibs.At info) ⋆ Rconst)) m4 := by
              dsimp only [Rconst]; exact sep_ac hm4
            obtain ⟨tbuf0, htbuf0Len, hm4T⟩ := region_sep_elim hm4'
            refine hLp nblk (0#64, 0#64, ()) m4
              ⟨0, tbuf0, hnblkPos, by omega, rfl, rfl, htbuf0Len, rfl, ?_⟩
            dsimp only [hkdfExpandLoopState]
            rw [← eq_nil_At out_ws, Nat.mul_zero, Nat.sub_zero,
                show out_ws + BitVec.ofNat 64 0 = out_ws from BitVec.add_zero out_ws]
            exact sep_ac hm4T
      · rw [ite_eq_right (fun hv => h4 hv.2.2)] at hspec
        rw [show (BitVec.ofNat 64 maxMsgBytes).ule info_len = true by
          simp [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : maxMsgBytes < 2 ^ 64)]; omega]
        exact ⟨fun _ => hspec, fun hf => Bool.noConfusion hf⟩
    · rw [ite_eq_right (fun hv => h3 hv.2.1)] at hspec
      rw [show (BitVec.ofNat 64 maxMsgBytes).ule prk_len = true by
        simp [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : maxMsgBytes < 2 ^ 64)]; omega]
      exact ⟨fun _ => hspec, fun hf => Bool.noConfusion hf⟩
  · rw [ite_eq_right (fun hv => h1 hv.1)] at hspec
    rw [show (8160 : BitVec 64).ult okm_len = true by
      simp [BitVec.ult, hkdfMaxOkmBytes] at h1 ⊢; omega]
    exact ⟨fun _ => hspec, fun hf => Bool.noConfusion hf⟩

/-- Functional `Env` extending `hmacHkdfEnv` with the 3 BoringSSL HKDF specs. -/
@[expose] public def bsslHmacHkdfEnv : Env :=
  fun f as bs => match f, as, bs with
    | "hkdf_extract_sha256_bssl",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExtractBsslSpec
    | "hkdf_extract_sha256_bssl_outlen",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExtractBsslOutlenSpec
    | "hkdf_expand_sha256_bssl",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExpandBsslSpec
    | f', as', bs' => hmacHkdfEnv f' as' bs'

public theorem bsslHmacHkdfMod_ok : ModuleOk bsslHmacHkdfEnv bsslHmacHkdfMod :=
  Module.moduleOk_of_checkAcyclic bsslHmacHkdfMod_acyclic bsslHmacHkdfMod_fn_wf
    (fun _ h xs m Q X hc => by
      simp only [bsslHmacHkdfMod, bsslHmacHkdfFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sha256InitK_wp bsslHmacHkdfEnv xs m Q X hc
      · exact sha256InitIv_wp bsslHmacHkdfEnv xs m Q X hc
      · exact sha256StoreBe_wp bsslHmacHkdfEnv xs m Q X hc
      · exact ctEq32_wp bsslHmacHkdfEnv xs m Q X hc
      · exact hmacMemzero_wp bsslHmacHkdfEnv xs m Q X hc
      · exact hmacCopyBytes_wp bsslHmacHkdfEnv xs m Q X hc
      · exact hmacXorPad64_wp bsslHmacHkdfEnv xs m Q X hc
      · exact sha256CompressW_wp bsslHmacHkdfEnv xs m Q X hc
      · exact sha256CompressBlocks_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256CtxUpdate_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256CtxFinal_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256HashK_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256Hash_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacNormKey_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacOuterHash_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacSha256_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacSha256Verify_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExtractBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExtractBsslOutlen_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExpandBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc)

/-! ## 3. Closed `ObsSem.ct` Constant-Time Proofs & `ModuleOkG` -/

/-- `bsslHmacHkdfCtEnv` refines `hmacHkdfCtEnv` (agrees on all 17 base primitives and extends
the 3 fresh BoringSSL HKDF symbols where `hmacHkdfCtEnv` is `False`). -/
public theorem hmacHkdfCtEnv_refines_bssl : hmacHkdfCtEnv.Refines bsslHmacHkdfCtEnv := by
  intro f as bs xs m tr Q X h
  dsimp only [bsslHmacHkdfCtEnv]
  split
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact h

private theorem hkdfExtractBssl_ct_base :
    ∀ xs m tr Q X, hkdfExtractBsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv hkdfExtractBsslBody xs m tr Q X := by
  rintro ⟨out_key, secret, secret_len, salt, salt_len, work, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExtractBsslBody]
  refine wpGen_ct_call_has (fun r m1 tr1 => Q r m1 tr1) ?_
    (fun ⟨r, ⟨⟩⟩ m1 tr1 h => by t_ct_unfold; exact h)
  rw [show hmacHkdfCtEnv.call "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] =
        hmacSha256CtSpec from rfl]
  dsimp only [hmacSha256CtSpec, hkdfExtractBsslCtSpec, ctSpecCond1, hkdfExtractBsslLeak,
    vals, Arg.val] at hpre ⊢
  by_cases hok : salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hpre ⊢; rcases hpre with ⟨R, hm, hQ⟩
    exact ⟨R, sep_ac hm, fun m' hm' => by simpa only [List.append_assoc] using hQ m' (sep_ac hm')⟩
  · rw [ite_eq_right hok] at hpre ⊢; simpa only [List.append_assoc] using hpre

public theorem hkdfExtractBssl_ct :
    ∀ xs m tr Q X, hkdfExtractBsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct bsslHmacHkdfCtEnv hkdfExtractBsslBody xs m tr Q X :=
  fun xs m tr Q X h =>
    Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl hkdfExtractBssl_wf
      (hkdfExtractBssl_ct_base xs m tr Q X h)

private theorem hkdfExtractBsslOutlen_ct_base :
    ∀ xs m tr Q X, hkdfExtractBsslOutlenCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv hkdfExtractBsslOutlenBody xs m tr Q X := by
  rintro ⟨(out_ws : BitVec 64), (out_len : BitVec 64), (secret : BitVec 64),
    (secret_len : BitVec 64), (salt : BitVec 64), (salt_len : BitVec 64), ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExtractBsslOutlenBody]
  dsimp only [hkdfExtractBsslOutlenCtSpec, ctSpecCond1] at hpre
  t_ct_unfold
  by_cases hok : salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    have hsp : region out_ws hkdfExtractOutlenWsBytes =
        (region out_ws 32 ⋆ region (out_ws + 32#64) hmacWorkBytes) :=
      region_split (a := out_ws) (n1 := 32) (n2 := hmacWorkBytes) (by decide)
    have hm0 := hm; rw [hsp] at hm0
    let Rlen := (if out_len = 0#64 then emp else region out_len 8) ⋆ R
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (1#64, ()) ∧
        (region out_ws 32 ⋆ region salt salt_len.toNat ⋆ region secret secret_len.toNat ⋆
          region (out_ws + 32#64) hmacWorkBytes ⋆ Rlen) m1 ∧
        tr1 = (tr ++ [.call "hmac_sha256"]) ++
          hmacSha256Leak out_ws salt salt_len secret secret_len (out_ws + 32#64))
      (by rw [show hmacHkdfCtEnv.call "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] =
            hmacSha256CtSpec from rfl]
          dsimp only [hmacSha256CtSpec, ctSpecCond1, vals, Arg.val]
          rw [ite_eq_left hok]
          exact ⟨Rlen, by dsimp only [Rlen]; exact sep_ac hm0, fun _ h => ⟨rfl, h, rfl⟩⟩) ?_
    rintro _ m1 _ ⟨rfl, hm1, rfl⟩; dsimp only [Rlen] at hm1
    t_ct_unfold; dsimp only [CmpOp.evalBits]
    rw [show decide (1#64 = 1#64) = true from rfl]
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    by_cases hnull : out_len = 0#64
    · subst hnull
      simp only [↓reduceIte, decide_eq_false (by decide : ¬ (0#64 ≠ 0#64))] at hm1 hQ ⊢
      refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      have hm1M : ((region out_ws 32 ⋆ region (out_ws + 32#64) hmacWorkBytes) ⋆
          emp ⋆ region secret secret_len.toNat ⋆ region salt salt_len.toNat ⋆ R) m1 := sep_ac hm1
      rw [← hsp] at hm1M
      simpa [hkdfExtractBsslOutlenLeak, hok, List.append_assoc, BitVec.ofNat_eq_ofNat]
        using hQ m1 hm1M
    · simp only [hnull, ↓reduceIte, decide_eq_true (show out_len ≠ 0#64 from hnull)] at hm1 hQ ⊢
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      have hst := store_region_u64 32#64 (a := out_len) (len := 8) (off := 0) (by decide)
        (by decide) (sep_ac hm1 : (region out_len 8 ⋆ (region out_ws 32 ⋆
          region (out_ws + 32#64) hmacWorkBytes ⋆ region secret secret_len.toNat ⋆
          region salt salt_len.toNat ⋆ R)) m1)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst
      refine ⟨hst.1, ?_⟩
      have hm2M : ((region out_ws 32 ⋆ region (out_ws + 32#64) hmacWorkBytes) ⋆
          region out_len 8 ⋆ region secret secret_len.toNat ⋆ region salt salt_len.toNat ⋆ R)
          (storeMem m1 i64 out_len 32#64) := sep_ac hst.2
      rw [← hsp] at hm2M
      simpa [hkdfExtractBsslOutlenLeak, hok, hnull, List.append_assoc, BitVec.ofNat_eq_ofNat]
        using hQ _ hm2M
  · rw [ite_eq_right hok] at hpre
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (0#64, ()) ∧ m1 = m ∧
        tr1 = (tr ++ [.call "hmac_sha256"]) ++
          hmacSha256Leak out_ws salt salt_len secret secret_len (out_ws + 32#64))
      (by rw [show hmacHkdfCtEnv.call "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] =
            hmacSha256CtSpec from rfl]
          dsimp only [hmacSha256CtSpec, ctSpecCond1, vals, Arg.val]
          rw [ite_eq_right hok]; exact ⟨rfl, rfl, by simp only [List.append_assoc]⟩) ?_
    rintro _ m1 _ ⟨rfl, rfl, rfl⟩; t_ct_unfold; dsimp only [CmpOp.evalBits]
    rw [show decide (0#64 = 1#64) = false from rfl]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    simpa [hkdfExtractBsslOutlenLeak, hok, List.append_assoc, BitVec.ofNat_eq_ofNat] using hpre

public theorem hkdfExtractBsslOutlen_ct :
    ∀ xs m tr Q X, hkdfExtractBsslOutlenCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct bsslHmacHkdfCtEnv hkdfExtractBsslOutlenBody xs m tr Q X :=
  fun xs m tr Q X h =>
    Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl hkdfExtractBsslOutlen_wf
      (hkdfExtractBsslOutlen_ct_base xs m tr Q X h)

private theorem hkdfExpandBssl_ct_base :
    ∀ xs m tr Q X, hkdfExpandBsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv hkdfExpandBsslBody xs m tr Q X := by
  rintro ⟨(out_ws : BitVec 64), (okm_len : BitVec 64), (prk : BitVec 64), (prk_len : BitVec 64),
    (info : BitVec 64), (info_len : BitVec 64), ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExpandBsslBody]
  dsimp only [hkdfExpandBsslCtSpec, ctSpecCond1] at hpre
  t_ct_unfold; dsimp only [CmpOp.evalBits]
  change ((8160#64).ult okm_len = true → _) ∧ ((8160#64).ult okm_len = false → _)
  by_cases h1 : (8160#64).ult okm_len = true
  · rw [h1]; have hnv : ¬ hkdfExpandBsslValid okm_len prk_len info_len := fun hv => by
      have : 8160 < okm_len.toNat := by simpa [BitVec.ult] using h1
      dsimp [hkdfExpandBsslValid, hkdfMaxOkmBytes] at hv; omega
    rw [ite_eq_right hnv] at hpre
    exact ⟨fun _ => by simpa [hkdfExpandBsslLeak, h1] using hpre, fun h => Bool.noConfusion h⟩
  · have h1F : (8160#64).ult okm_len = false := Bool.eq_false_iff.mpr h1
    have hLMax : okm_len.toNat ≤ hkdfMaxOkmBytes := by
      have : ¬ 8160 < okm_len.toNat := by simpa [BitVec.ult] using h1
      dsimp [hkdfMaxOkmBytes]; omega
    rw [h1F]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hup := bv64_ule_maxMsg prk_len
    refine ⟨fun h3 => ?_, fun h3F => ?_⟩
    · have hnp := hup.1.mp h3
      rw [ite_eq_right (fun hv => hnp hv.2.1)] at hpre
      simpa [hkdfExpandBsslLeak, h1F, h3, List.append_assoc] using hpre
    · have hpok := hup.2.mp h3F; rw [h3F]; have hui := bv64_ule_maxMsg info_len
      refine ⟨fun h4 => ?_, fun h4F => ?_⟩
      · have hni := hui.1.mp h4
        rw [ite_eq_right (fun hv => hni hv.2.2)] at hpre
        simpa [hkdfExpandBsslLeak, h1F, h3F, h4, List.append_assoc] using hpre
      · have hiok := hui.2.mp h4F; rw [h4F]
        have hvOk : hkdfExpandBsslValid okm_len prk_len info_len := ⟨hLMax, hpok, hiok⟩
        rw [ite_eq_left hvOk] at hpre; rcases hpre with ⟨R, hm, hQ⟩
        have hokmBv : BitVec.ofNat 64 okm_len.toNat = okm_len := BitVec.eq_of_toNat_eq (by simp)
        have hspOut : region out_ws (okm_len.toNat + hkdfExpandWorkBytes) =
            (region out_ws okm_len.toNat ⋆ region (out_ws + okm_len) hkdfExpandWorkBytes) := by
          have hs := region_split (a := out_ws) (n1 := okm_len.toNat) (n2 := hkdfExpandWorkBytes)
            (by dsimp [hkdfExpandWorkBytes, hkdfMaxOkmBytes] at *; omega)
          rwa [hokmBv] at hs
        have hm0 := hm; rw [hspOut] at hm0
        change (decide (okm_len = 0#64) = true → _) ∧ (decide (okm_len = 0#64) = false → _)
        by_cases hz : okm_len = 0#64
        · rw [decide_eq_true hz]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
          refine ctCallMemzero (blen := hkdfExpandWorkBytes)
            (R := region out_ws okm_len.toNat ⋆ region prk prk_len.toNat ⋆
              region info info_len.toNat ⋆ R)
            (by decide) (by decide) (by dsimp only [Arg.val]; exact sep_ac hm0) fun m1 hm1 => ?_
          t_ct_unfold; dsimp only [Arg.val] at hm1
          have hm1M : ((region out_ws okm_len.toNat ⋆
              region (out_ws + okm_len) hkdfExpandWorkBytes) ⋆
              region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R) m1 := sep_ac hm1
          rw [← hspOut] at hm1M
          simpa [hkdfExpandBsslLeak, h1F, h3F, h4F, hz, List.append_assoc,
            BitVec.ofNat_eq_ofNat] using hQ m1 hm1M
        · rw [decide_eq_false hz]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
          let ws := out_ws + okm_len; let L := okm_len.toNat
          have hLpos : 0 < L := by
            have : L ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa [L] using h0)); omega
          have hLle : L ≤ 8160 := hLMax; let nblk := (L + 31) / 32
          have hnblkPos : 0 < nblk := by dsimp [nblk]; omega
          have hnblkBv : ((okm_len + 31#64) >>> ((5#64).toNat % 64)) = BitVec.ofNat 64 nblk := by
            rw [← hokmBv]
            change ((BitVec.ofNat 64 L + 31) >>> (5 : Nat)) = BitVec.ofNat 64 nblk
            rw [add_u64_nat L (c := 31) 31 (by omega) rfl, bv64_lshr5_nat (L + 31) (by omega)]
          have hnblkNat : ((okm_len + 31#64) >>> (5 : Nat)).toNat = nblk := by
            change ((okm_len + 31#64) >>> ((5#64).toNat % 64)).toNat = nblk
            rw [hnblkBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nblk]; omega)]
          have hspWs := split_work680_bssl ws; simp only [BitVec.ofNat_eq_ofNat] at hspWs
          let pad7 := region (ws + 673#64) 7; have hpad7 : region (ws + 673#64) 7 = pad7 := rfl
          rw [hpad7] at hspWs
          have hm1 : (region out_ws L ⋆ (region ws hkdfExpandWorkBytes ⋆
              (region prk prk_len.toNat ⋆ (region info info_len.toNat ⋆ R)))) m := by
            dsimp only [ws, L]; exact sep_ac hm0
          rw [hspWs] at hm1
          let ctx := ws + 256#64; let kblk := ws + 416#64; let ipad := ws + 480#64
          let opad := ws + 544#64; let idig := ws + 608#64; let tbuf := ws + 640#64
          let cbuf := ws + 672#64
          refine ctCall0 (P := region ws 256)
            (R := region ctx 160 ⋆ region kblk 64 ⋆ region ipad 64 ⋆ region opad 64 ⋆
              region idig 32 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆ pad7 ⋆
              region out_ws L ⋆ region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)
            (fun _ _ h => h)
            (by dsimp only [ctx, kblk, ipad, opad, idig, tbuf, cbuf]; exact sep_ac hm1)
            fun m2 hm2 => ?_
          refine ctCall0 (P := region kblk 64 ⋆ region prk prk_len.toNat ⋆
              region ws 256 ⋆ region ctx 160)
            (R := region ipad 64 ⋆ region opad 64 ⋆ region idig 32 ⋆ region tbuf 32 ⋆
              region cbuf 1 ⋆ pad7 ⋆ region out_ws L ⋆ region info info_len.toNat ⋆ R)
            (fun _ _ h => h) (sep_ac hm2) fun m3 hm3 => ?_
          refine ctCall0 (P := region ipad 64 ⋆ region kblk 64)
            (R := region ws 256 ⋆ region ctx 160 ⋆ region opad 64 ⋆ region idig 32 ⋆
              region tbuf 32 ⋆ region cbuf 1 ⋆ pad7 ⋆ region out_ws L ⋆
              region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)
            (fun _ _ h => h) (sep_ac hm3) fun m4 hm4 => ?_
          refine ctCall0 (P := region opad 64 ⋆ region kblk 64)
            (R := region ws 256 ⋆ region ctx 160 ⋆ region ipad 64 ⋆ region idig 32 ⋆
              region tbuf 32 ⋆ region cbuf 1 ⋆ pad7 ⋆ region out_ws L ⋆
              region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)
            (fun _ _ h => h) (sep_ac hm4) fun m5 hm5 => ?_
          t_ct_unfold; let InvM : Mem 64 → Prop :=
            region ws 256 ⋆ region ctx 160 ⋆ region kblk 64 ⋆ region ipad 64 ⋆ region opad 64 ⋆
              region idig 32 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆ pad7 ⋆
              region out_ws L ⋆ region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R
          let body := hkdfExpandIterLeak out_ws okm_len info info_len
          let trPfx := ((((((tr ++ [.branch false]) ++ [.branch false]) ++ [.branch false]) ++
            [.branch false]) ++ [.call "sha256_init_k"]) ++
            sha256InitKLeak ws ++ [.call "hmac_norm_key"]) ++
            hmacNormKeyLeak kblk prk prk_len ws ctx ++ [.call "hmac_xor_pad64"] ++
            hmacXorPad64Leak ipad kblk ++ [.call "hmac_xor_pad64"] ++ hmacXorPad64Leak opad kblk
          refine wpGen_ct_loop_break_group (lpTs := [i64, i64])
            (fun () mEnd trEnd => InvM mEnd ∧ trEnd = trPfx ++ doWhileLeak 0 nblk body)
            (fun n (idxv, plenv, ()) mL trL => 1 ≤ n ∧ n ≤ nblk ∧
              idxv = BitVec.ofNat 64 (nblk - n) ∧
              plenv = (if nblk - n = 0 then 0#64 else 32#64) ∧ InvM mL ∧
              trL = trPfx ++ iterLeak 0 (nblk - n) fun j =>
                body j ++ [.branch (decide (j + 1 < nblk))])
            (fun _ () mEnd trEnd ⟨hmE, htrE⟩ => by
              dsimp only [Blocks.get_here, InvM] at hmE ⊢
              have hmW : (region ws hkdfExpandWorkBytes ⋆ (region out_ws L ⋆
                  region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)) mEnd := by
                rw [hspWs]; dsimp only [ctx, kblk, ipad, opad, idig, tbuf, cbuf] at hmE
                exact sep_ac hmE
              refine ctCallMemzero (blen := hkdfExpandWorkBytes)
                (R := region out_ws L ⋆ region prk prk_len.toNat ⋆
                  region info info_len.toNat ⋆ R)
                (by decide) (by decide) hmW fun mFin hmFin => ?_
              t_ct_unfold; dsimp only [Arg.val] at hmFin; rw [htrE]
              have hmFinM : ((region out_ws L ⋆ region ws hkdfExpandWorkBytes) ⋆
                  region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R) mFin := sep_ac hmFin
              dsimp only [ws, L] at hmFinM; rw [← hspOut] at hmFinM
              simpa [hkdfExpandBsslLeak, h1F, h3F, h4F, hz, hnblkNat, trPfx, ws, ctx, kblk,
                ipad, opad, body, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ mFin hmFinM)
            ?_ (fun _ Lp _ hLp => by
              t_ct_unfold; exact hLp nblk (0#64, 0#64, ()) m5 _ ⟨hnblkPos, Nat.le_refl _,
                by simp [Nat.sub_self], by simp [Nat.sub_self],
                by dsimp only [InvM]; exact sep_ac hm5,
                by rw [Nat.sub_self]
                   dsimp only [trPfx, ws, ctx, kblk, ipad, opad, iterLeak]
                   simp only [List.append_nil, List.append_assoc]⟩)
          rintro B Lp n ⟨idxv, plenv, ⟨⟩⟩ mL trL hB hLp ⟨hn1, hnLe, rfl, rfl, hmL, htrL⟩
          t_ct_unfold; dsimp only [InvM] at hmL; let i := nblk - n
          have hiLt : i < nblk := by omega
          let cv8 := BitVec.setWidth 8 (BitVec.ofNat 64 (nblk - n) + 1#64)
          obtain ⟨hokC, hmC0⟩ := store_region_u8 cv8 (a := cbuf) (len := 1) (off := 0)
            (by decide) (by decide)
            (sep_ac hmL : (region cbuf 1 ⋆ (region ws 256 ⋆ region ctx 160 ⋆ region kblk 64 ⋆
              region ipad 64 ⋆ region opad 64 ⋆ region idig 32 ⋆ region tbuf 32 ⋆
              pad7 ⋆ region out_ws L ⋆ region prk prk_len.toNat ⋆
              region info info_len.toNat ⋆ R)) mL)
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hokC hmC0
          refine ⟨hokC, ?_⟩
          have hspCtx : region ctx 160 = (region ctx 32 ⋆ region (ctx + 32#64) 128) :=
            region_split (a := ctx) (n1 := 32) (n2 := 128) (by decide)
          have hmC := hmC0; rw [hspCtx] at hmC
          let Rfix := region kblk 64 ⋆ region opad 64 ⋆ pad7 ⋆
            region out_ws L ⋆ region prk prk_len.toNat ⋆ R
          refine ctCall0 (P := region ctx 32)
            (R := region (ctx + 32#64) 128 ⋆ region ws 256 ⋆ region ipad 64 ⋆ region idig 32 ⋆
              region tbuf 32 ⋆ region cbuf 1 ⋆ region info info_len.toNat ⋆ Rfix)
            (fun _ _ h => h) (by dsimp only [Rfix]; exact sep_ac hmC) fun mA hmA => ?_
          have hmA' : (region ctx 160 ⋆ region ipad 64 ⋆ region ws 256 ⋆
              (region idig 32 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆
                region info info_len.toNat ⋆ Rfix)) mA := by rw [hspCtx]; exact sep_ac hmA
          refine ctCallUpdate (dlen := 64)
            (R := region idig 32 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆
              region info info_len.toNat ⋆ Rfix)
            (by decide) (by decide) (by dsimp only [Arg.val]; exact hmA') fun mB hmB => ?_
          dsimp only [Arg.val] at hmB ⊢; rw [show (0#64 + 64#64 : BitVec 64) = 64#64 from rfl]
          let plen : BitVec 64 := if i = 0 then 0#64 else 32#64
          have hplenLe : plen.toNat ≤ 32 := by dsimp [plen]; split <;> decide
          refine ctCallUpdate (dlen := 32)
            (R := region ipad 64 ⋆ region idig 32 ⋆ region cbuf 1 ⋆
              region info info_len.toNat ⋆ Rfix)
            (by dsimp only [Arg.val]; exact hplenLe) (by decide)
            (by dsimp only [Arg.val, ws, ctx, ipad, idig, tbuf, cbuf, Rfix] at hmB ⊢
                exact sep_ac hmB) fun mC hmC => ?_
          dsimp only [Arg.val] at hmC ⊢
          refine ctCallUpdate (dlen := info_len.toNat)
            (R := region ipad 64 ⋆ region idig 32 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆ Rfix)
            (by dsimp only [Arg.val]; exact Nat.le_refl _) (Nat.le_of_lt info_len.isLt)
            (by dsimp only [Arg.val, ws, ctx, ipad, idig, tbuf, cbuf, Rfix] at hmC ⊢
                exact sep_ac hmC) fun mD hmD => ?_
          dsimp only [Arg.val] at hmD ⊢
          refine ctCallUpdate (dlen := 1)
            (R := region ipad 64 ⋆ region idig 32 ⋆ region tbuf 32 ⋆
              region info info_len.toNat ⋆ Rfix)
            (by decide) (by decide)
            (by dsimp only [Arg.val, ws, ctx, ipad, idig, tbuf, cbuf, Rfix] at hmD ⊢
                exact sep_ac hmD) fun mE hmE => ?_
          dsimp only [Arg.val] at hmE ⊢
          refine ctCall0 (P := region idig 32 ⋆ region ctx 160 ⋆ region ws 256)
            (R := region ipad 64 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆
              region info info_len.toNat ⋆ Rfix)
            (fun _ _ h => h)
            (by dsimp only [ws, ctx, ipad, idig, tbuf, cbuf, Rfix] at hmE ⊢; exact sep_ac hmE)
            fun mF hmF => ?_
          dsimp only [Rfix] at hmF
          refine ctCall0 (P := region tbuf 32 ⋆ region opad 64 ⋆ region idig 32 ⋆
              region ws 256 ⋆ region ctx 160)
            (R := region kblk 64 ⋆ region ipad 64 ⋆ region cbuf 1 ⋆ pad7 ⋆
              region out_ws L ⋆ region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)
            (fun _ _ h => h)
            (by dsimp only [ws, ctx, kblk, ipad, opad, idig, tbuf, cbuf] at hmF ⊢
                exact sep_ac hmF) fun mG hmG => ?_
          t_ct_unfold
          have hwrEq : (BitVec.ofNat 64 i) <<< ((5#64).toNat % 64) = BitVec.ofNat 64 (32 * i) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]
          have h32iLt : 32 * i < L := by dsimp [nblk] at hiLt; omega
          let written := (BitVec.ofNat 64 i) <<< (5 : Nat); let rem_out := okm_len - written
          have hremNat : rem_out.toNat = L - 32 * i := by
            dsimp [rem_out, written]; rw [← hokmBv]
            change (BitVec.ofNat 64 L - (BitVec.ofNat 64 i <<< ((5#64).toNat % 64))).toNat = _
            rw [hwrEq, bv64_sub_nat L (32 * i) (by omega) (by omega),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          let take_l := if rem_out.ult 32#64 then rem_out else 32#64
          have htakeLe : take_l.toNat ≤ L - 32 * i ∧ take_l.toNat ≤ 32 := by
            dsimp only [take_l]
            by_cases hp : rem_out.ult 32#64 = true
            · have hlt32 : L - 32 * i < 32 := by rw [← hremNat]; simpa [BitVec.ult] using hp
              rw [ite_eq_left hp, hremNat]; omega
            · have hge32 : ¬ L - 32 * i < 32 := by rw [← hremNat]; simpa [BitVec.ult] using hp
              rw [ite_eq_right hp, show (32#64).toNat = 32 from rfl]; omega
          have hspOkm : region out_ws L = (region out_ws (32 * i) ⋆
              region (out_ws + written) (L - 32 * i)) := by
            have hs : region out_ws (32 * i + (L - 32 * i)) = region out_ws (32 * i) ⋆
                  region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) :=
              region_split (by omega)
            rw [show 32 * i + (L - 32 * i) = L by omega, ← hwrEq] at hs; exact hs
          have hmGS := hmG; rw [hspOkm] at hmGS; rw [show nblk - n = i from rfl]
          refine ctCallCopy (dlen := L - 32 * i) (slen := 32)
            (R := region ws 256 ⋆ region ctx 160 ⋆ region kblk 64 ⋆ region ipad 64 ⋆
              region opad 64 ⋆ region idig 32 ⋆ region cbuf 1 ⋆ pad7 ⋆
              region out_ws (32 * i) ⋆ region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)
            (by dsimp [Arg.val, take_l, rem_out, written] at htakeLe ⊢; exact htakeLe.1)
            (by dsimp [Arg.val, take_l, rem_out, written] at htakeLe ⊢; exact htakeLe.2)
            (by omega) (by decide)
            (by dsimp only [Arg.val, written, ws, ctx, kblk, ipad, opad, idig, tbuf, cbuf]
                  at hmGS ⊢; exact sep_ac hmGS)
            fun mH hmH => ?_
          t_ct_unfold; dsimp only [Arg.val] at hmH; have hmHM : InvM mH := by
            dsimp only [InvM, ws, ctx, kblk, ipad, opad, idig, tbuf, cbuf] at hmH hspOkm ⊢
            rw [hspOkm]; dsimp only [written]; exact sep_ac hmH
          rw [hnblkBv, bv64_add1_ult (i := i) (by dsimp [nblk] at hiLt; omega)
                (BitVec.ofNat 64 nblk),
              bv64_ofNat_add1 i (by dsimp [nblk] at hiLt; omega),
              show (BitVec.ofNat 64 nblk).toNat = nblk by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nblk]; omega)]]
          refine ⟨fun hlt => ?_, fun hge => ?_⟩
          · rw [hlt]; have hi1 : i + 1 < nblk := of_decide_eq_true hlt
            have hsub : nblk - (nblk - (i + 1)) = i + 1 := by omega
            refine hLp (nblk - (i + 1)) _ _ _ (by omega) ⟨by omega, by omega, by rw [hsub],
                by rw [hsub, ite_eq_right (by omega : i + 1 ≠ 0)], hmHM, ?_⟩
            rw [hsub, htrL]; have hstep := doWhileLeak_step trPfx 0 i nblk body hi1
            dsimp only [body, hkdfExpandIterLeak, ws, ctx, ipad, opad, idig, tbuf, cbuf, plen,
              written, rem_out, take_l] at hstep ⊢
            simp only [Nat.zero_add, List.append_assoc, BitVec.ofNat_eq_ofNat] at hstep ⊢
            exact hstep
          · rw [hge]; have heq : i + 1 = nblk := by have := of_decide_eq_false hge; omega
            refine hB () _ _ ⟨hmHM, ?_⟩
            rw [htrL]; have hlast := doWhileLeak_last trPfx 0 i nblk body heq
            dsimp only [body, hkdfExpandIterLeak, ws, ctx, ipad, opad, idig, tbuf, cbuf, plen,
              written, rem_out, take_l] at hlast ⊢
            simp only [Nat.zero_add, List.append_assoc, BitVec.ofNat_eq_ofNat] at hlast ⊢
            exact hlast

public theorem hkdfExpandBssl_ct :
    ∀ xs m tr Q X, hkdfExpandBsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct bsslHmacHkdfCtEnv hkdfExpandBsslBody xs m tr Q X :=
  fun xs m tr Q X h =>
    Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl hkdfExpandBssl_wf
      (hkdfExpandBssl_ct_base xs m tr Q X h)

public theorem bsslHmacHkdfMod_ct_ok : ModuleOkG ObsSem.ct bsslHmacHkdfCtEnv bsslHmacHkdfMod :=
  moduleOkG_of_checkAcyclic bsslHmacHkdfMod_acyclic bsslHmacHkdfMod_fn_wf
    (fun _ h xs m tr Q X hc => by
      simp only [bsslHmacHkdfMod, bsslHmacHkdfFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sha256InitK_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact sha256InitIv_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact sha256StoreBe_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact ctEq32_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact hmacMemzero_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact hmacCopyBytes_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact hmacXorPad64_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact sha256CompressW_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl
          sha256CompressBlocks_wf (sha256CompressBlocks_ct xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl
          sha256CtxUpdate_wf (sha256CtxUpdate_ct xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl
          sha256CtxFinal_wf (sha256CtxFinal_ct xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl
          sha256HashK_wf (sha256HashK_ct xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl
          sha256Hash_wf (sha256Hash_ct xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl
          hmacNormKey_wf (hmacNormKey_ct xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl
          hmacOuterHash_wf (hmacOuterHash_ct xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl
          hmacSha256_wf (hmacSha256_ct xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono hmacHkdfCtEnv_refines_bssl
          hmacSha256Verify_wf (hmacSha256Verify_ct xs m tr Q X hc)
      · exact hkdfExtractBssl_ct xs m tr Q X hc
      · exact hkdfExtractBsslOutlen_ct xs m tr Q X hc
      · exact hkdfExpandBssl_ct xs m tr Q X hc)

/-! ## 4. SmoothCT `Func.IsCT`, 2-Run Noninterference, & Product `wp_and_ct` -/

public theorem hkdfExtractBssl_isCT : Func.IsCT bsslHmacHkdfCtEnv hkdfExtractBsslBody
    (fun (out_key, secret, secret_len, salt, salt_len, work)
      (_ : Mem 64 × (Mem 64 → Prop)) => (out_key, secret, secret_len, salt, salt_len, work, ()))
    (fun _ (m, _) => m)
    (fun (out_key, secret, secret_len, salt, salt_len, work) (m, R) =>
      salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes ∧
      (region out_key 32 ⋆ region secret secret_len.toNat ⋆ region salt salt_len.toNat ⋆
        region work hmacWorkBytes ⋆ R) m)
    (fun (out_key, secret, secret_len, salt, salt_len, work) =>
      hkdfExtractBsslLeak out_key secret secret_len salt salt_len work) :=
  fun (out_key, secret, secret_len, salt, salt_len, work) (m, R) tr₀ ⟨hs, hsec, hm⟩ =>
    hkdfExtractBssl_ct (out_key, secret, secret_len, salt, salt_len, work, ()) m tr₀ _ _
      (by dsimp [hkdfExtractBsslCtSpec, ctSpecCond1]; rw [ite_eq_left ⟨hs, hsec⟩]
          exact ⟨R, hm, fun _ _ => rfl⟩)

public theorem hkdfExtractBssl_noninterference
    {out_key secret secret_len salt salt_len work : BitVec 64}
    {m₁ m₂ : Mem 64} {R₁ R₂ : Mem 64 → Prop}
    (hs : salt_len.toNat < maxMsgBytes) (hsec : secret_len.toNat < maxMsgBytes)
    (h₁ : (region out_key 32 ⋆ region secret secret_len.toNat ⋆ region salt salt_len.toNat ⋆
      region work hmacWorkBytes ⋆ R₁) m₁)
    (h₂ : (region out_key 32 ⋆ region secret secret_len.toNat ⋆ region salt salt_len.toNat ⋆
      region work hmacWorkBytes ⋆ R₂) m₂) :
    ∃ tr, hkdfExtractBsslBody.wpGen ObsSem.ct bsslHmacHkdfCtEnv
        (out_key, secret, secret_len, salt, salt_len, work, ()) m₁ []
        (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) ∧
      hkdfExtractBsslBody.wpGen ObsSem.ct bsslHmacHkdfCtEnv
        (out_key, secret, secret_len, salt, salt_len, work, ()) m₂ []
        (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hkdfExtractBssl_isCT
    (pub := (out_key, secret, secret_len, salt, salt_len, work))
    (sec₁ := (m₁, R₁)) (sec₂ := (m₂, R₂)) ⟨hs, hsec, h₁⟩ ⟨hs, hsec, h₂⟩

public theorem hkdfExpandBssl_isCT : Func.IsCT bsslHmacHkdfCtEnv hkdfExpandBsslBody
    (fun (out_ws, okm_len, prk, prk_len, info, info_len) (_ : Mem 64 × (Mem 64 → Prop)) =>
      (out_ws, okm_len, prk, prk_len, info, info_len, ()))
    (fun _ (m, _) => m)
    (fun (out_ws, okm_len, prk, prk_len, info, info_len) (m, R) =>
      hkdfExpandBsslValid okm_len prk_len info_len ∧
      (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
        region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R) m)
    (fun (out_ws, okm_len, prk, prk_len, info, info_len) =>
      hkdfExpandBsslLeak out_ws okm_len prk prk_len info info_len) :=
  fun (out_ws, okm_len, prk, prk_len, info, info_len) (m, R) tr₀ ⟨hv, hm⟩ =>
    hkdfExpandBssl_ct (out_ws, okm_len, prk, prk_len, info, info_len, ()) m tr₀ _ _
      (by dsimp [hkdfExpandBsslCtSpec, ctSpecCond1]; rw [ite_eq_left hv]
          exact ⟨R, hm, fun _ _ => rfl⟩)

public theorem hkdfExpandBssl_noninterference
    {out_ws okm_len prk prk_len info info_len : BitVec 64}
    {m₁ m₂ : Mem 64} {R₁ R₂ : Mem 64 → Prop}
    (hv : hkdfExpandBsslValid okm_len prk_len info_len)
    (h₁ : (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R₁) m₁)
    (h₂ : (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R₂) m₂) :
    ∃ tr, hkdfExpandBsslBody.wpGen ObsSem.ct bsslHmacHkdfCtEnv
        (out_ws, okm_len, prk, prk_len, info, info_len, ()) m₁ []
        (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) ∧
      hkdfExpandBsslBody.wpGen ObsSem.ct bsslHmacHkdfCtEnv
        (out_ws, okm_len, prk, prk_len, info, info_len, ()) m₂ []
        (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hkdfExpandBssl_isCT
    (pub := (out_ws, okm_len, prk, prk_len, info, info_len))
    (sec₁ := (m₁, R₁)) (sec₂ := (m₂, R₂)) ⟨hv, h₁⟩ ⟨hv, h₂⟩

public theorem hkdfExtractBssl_wp_and_ct
    {out_key secret secret_len salt salt_len work : BitVec 64}
    {secBs saltBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (hsecl : secret_len.toNat = secBs.length) (hsaltl : salt_len.toNat = saltBs.length)
    (hsok : salt_len.toNat < maxMsgBytes) (hsecok : secret_len.toNat < maxMsgBytes)
    (hm : (region out_key 32 ⋆ Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆
      region work hmacWorkBytes ⋆ R) m) :
    hkdfExtractBsslBody.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv bsslHmacHkdfEnv).Prod bsslHmacHkdfCtEnv)
      (out_key, secret, secret_len, salt, salt_len, work, ()) m ((), tr₀)
      (fun r m' w =>
        (r = (1#64, ()) ∧ (Eq ((hkdfExtractBssl secBs saltBs).At out_key) ⋆
          Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At work) ⋆ R) m') ∧
        w.2 = tr₀ ++ hkdfExtractBsslLeak out_key secret secret_len salt salt_len work)
      (fun _ _ _ _ _ => False) := by
  have hr1 := sep_bytes_to_region hsecl.symm (sep_ac hm :
    (Eq (secBs.At secret) ⋆ (region out_key 32 ⋆ Eq (saltBs.At salt) ⋆
      region work hmacWorkBytes ⋆ R)) m)
  have hr2 := sep_bytes_to_region hsaltl.symm (sep_ac hr1 :
    (Eq (saltBs.At salt) ⋆ (region out_key 32 ⋆ region secret secret_len.toNat ⋆
      region work hmacWorkBytes ⋆ R)) m)
  exact wp_and_ct_conj_false hkdfExtractBssl_wf
    (hkdfExtractBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) _ m _ _
      (by dsimp only [hkdfExtractBsslSpec]; rw [ite_eq_left ⟨hsok, hsecok⟩]
          exact ⟨secBs, saltBs, R, hsecl, hsaltl, hm, fun _ h => ⟨rfl, h⟩⟩))
    (hkdfExtractBssl_isCT (out_key, secret, secret_len, salt, salt_len, work) (m, R) tr₀
      ⟨hsok, hsecok, sep_ac hr2⟩)

public theorem hkdfExpandBssl_wp_and_ct
    {out_ws okm_len prk prk_len info info_len : BitVec 64}
    {pbs ibs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (hv : hkdfExpandBsslValid okm_len prk_len info_len)
    (hplen : prk_len.toNat = pbs.length) (hilen : info_len.toNat = ibs.length)
    (hm : (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m) :
    hkdfExpandBsslBody.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv bsslHmacHkdfEnv).Prod bsslHmacHkdfCtEnv)
      (out_ws, okm_len, prk, prk_len, info, info_len, ()) m ((), tr₀)
      (fun r m' w =>
        (r = (1#64, ()) ∧ (Eq ((hkdfExpand pbs ibs okm_len.toNat).At out_ws) ⋆
          Eq ((List.replicate hkdfExpandWorkBytes 0).At (out_ws + okm_len)) ⋆
          Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m') ∧
        w.2 = tr₀ ++ hkdfExpandBsslLeak out_ws okm_len prk prk_len info info_len)
      (fun _ _ _ _ _ => False) := by
  have hr1 := sep_bytes_to_region hplen.symm (sep_ac hm :
    (Eq (pbs.At prk) ⋆ (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      Eq (ibs.At info) ⋆ R)) m)
  have hr2 := sep_bytes_to_region hilen.symm (sep_ac hr1 :
    (Eq (ibs.At info) ⋆ (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      region prk prk_len.toNat ⋆ R)) m)
  exact wp_and_ct_conj_false hkdfExpandBssl_wf
    (hkdfExpandBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _
      (by dsimp only [hkdfExpandBsslSpec]; rw [ite_eq_left hv]
          exact ⟨pbs, ibs, R, hplen, hilen, hm, fun _ h => ⟨rfl, h⟩⟩))
    (hkdfExpandBssl_isCT (out_ws, okm_len, prk, prk_len, info, info_len) (m, R) tr₀
      ⟨hv, sep_ac hr2⟩)

end LeanQbe.T.Examples.Crypto.HmacHkdf
